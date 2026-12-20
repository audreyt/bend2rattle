import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import type { IrDef, IrExpr, IrModule, IrType } from "./ir.ts";
import { loadVerifiedBendBundle, sha256Hex } from "./loader.ts";
import { quoteString } from "./string-literals.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

function reject(reason: string): never {
  throw new Bend2RattleUnsupportedError("translation validation", reason);
}

function typeName(type: IrType): string {
  return type.kind === "Adt" ? `K.${type.name}` : type.kind;
}

function alternatives(type: IrType, ir: IrModule): string[] {
  if (type.kind === "Bool") return ["False{}", "True{}"];
  if (type.kind !== "Adt") return [];
  const adt = ir.adtByName.get(type.name) ?? reject(type.name);
  return adt.ctors.map(c => `K.${c.shortName}{}`);
}

// Reify the same IR consumed by the two emitters. Never use the original
// implementation on the right, including in calls to other definitions.
function projection(d: IrDef, names: ReadonlyMap<string, string>): string {
  const args = d.params.map((_, n) => `p${n}`);
  const params = d.params.map((p, n) => `+p${n}: ${typeName(p.type)}`);
  function expr(e: IrExpr): string {
    switch (e.kind) {
      case "Var": return args[d.params.findIndex(p => p.rustName === e.name)] ?? reject(e.name);
      case "NatLit": return `${e.value}n`;
      case "BoolLit": return e.value ? "True{}" : "False{}";
      case "StrLit": return quoteString(e.value);
      case "Ctor":
        if (e.args.length) reject(`payload constructor ${e.ctor}`);
        return `K.${e.ctor}{}`;
      case "Prim":
        if (!/^(?:Nat|Bool|String)\.\w+$/.test(e.op)) reject(e.op);
        return `${e.op}(${e.args.map(expr).join(", ")})`;
      case "Call":
        return `${names.get(e.fn) ?? reject(e.fn)}(${e.args.map(expr).join(", ")})`;
      case "If":
        return `Bool.pick(${typeName(e.resultType)}, ${expr(e.cond)}, ${expr(e.thenBranch)}, ${expr(e.elseBranch)})`;
      case "Match": {
        const yes = e.arms.find(a => a.pattern.kind === "Bool" && a.pattern.value);
        const no = e.arms.find(a => a.pattern.kind === "Bool" && !a.pattern.value);
        if (e !== d.body || !yes || !no || e.arms.length !== 2) reject(`match in ${d.shortName}`);
        return expr({ kind: "If", resultType: d.returnType, cond: e.scrutinee, thenBranch: yes.body, elseBranch: no.body });
      }
      default: return reject(`${e.kind} in ${d.shortName}`);
    }
  }
  if (d.recursive) reject(`recursive scalar ${d.shortName}`);
  const signature = `def ${names.get(d.shortName)}(${params.join(", ")}) -> ${typeName(d.returnType)}:`;
  if (d.body.kind === "Match" && d.body.arms[0]?.pattern.kind === "Ctor") {
    const lines = [signature, `  match ${expr(d.body.scrutinee)}:`];
    for (const { pattern, body } of d.body.arms) {
      if (pattern.kind !== "Ctor" || pattern.binds.length) reject(d.shortName);
      lines.push(`    case K.${pattern.ctor}{}:`, `      ${expr(body)}`);
    }
    return lines.join("\n") + "\n";
  }
  return `${signature}\n  ${expr(d.body)}\n`;
}

function equality(d: IrDef, name: string, ir: IrModule): string {
  if (!/^[A-Za-z_]\w*(?:\.\w+)*$/.test(d.shortName)) reject(d.shortName);
  const args = d.params.map((_, i) => `p${i}`);
  const values = args.join(", ");
  const split: string[] = [];
  let cases = [""];
  d.params.forEach((p, index) => {
    const options = alternatives(p.type, ir);
    if (!options.length) return;
    if (cases.length * options.length > 256) reject(`too many alternatives in ${d.shortName}`);
    split.push(`p${index}`);
    cases = cases.flatMap(prefix => options.map(c => `${prefix} ${c}`));
  });
  const lines = [`law check_${name}:`];
  d.params.forEach((p, i) => lines.push(`  for p${i}: ${typeName(p.type)}`));
  lines.push(`  {K.${d.shortName}(${values}) == ${name}(${values}) : ${typeName(d.returnType)}}`);
  lines.push("", `def check_${name}(${values}):`);
  if (!split.length) lines.push("  {==}");
  else {
    lines.push(`  match ${split.join(" ")}:`);
    for (const pattern of cases) lines.push(`    case${pattern}:`, "      {==}");
  }
  return lines.join("\n") + "\n";
}

export async function validateScalars(
  ir: IrModule,
  source: { readonly kernel: string; readonly digest: string },
  compiler: { readonly compilerLockPath: string; readonly compilerCacheDir?: string },
) {
  const scalar = (type: IrType) => type.kind === "Bool" || type.kind === "Nat" ||
    type.kind === "String" || (type.kind === "Adt" &&
      ir.adtByName.get(type.name)?.ctors.every(c => c.fields.length === 0));
  const defs = ir.defs.filter(d => scalar(d.returnType) && d.params.every(p => scalar(p.type)));
  const names = new Map(defs.map((d, i) => [d.shortName, `ir${i}`]));
  const proofs = defs.filter(d => !d.fullName.includes("~"));
  if (!proofs.length) reject("no scalar entry points");
  const script = [
    "import Base\nimport ./kernel.bend as K\n",
    ...defs.map(d => projection(d, names)),
    ...proofs.map(d => equality(d, names.get(d.shortName) ?? reject(d.shortName), ir)),
  ].join("\n");
  const bytes = readFileSync(source.kernel);
  if (sha256Hex(bytes) !== source.digest) reject(`changed ${basename(source.kernel)}`);
  const dir = mkdtempSync(join(tmpdir(), "b2r-validate-"));
  try {
    const kernelPath = join(dir, "kernel.bend");
    const lawsPath = join(dir, "equivalence.bend");
    writeFileSync(kernelPath, bytes);
    writeFileSync(lawsPath, script);
    const checked = await loadVerifiedBendBundle({
      compilerLockPath: compiler.compilerLockPath, compilerCacheDir: compiler.compilerCacheDir,
      kernelPath, lawsPath, allowUnprovedLaws: false,
    });
    if (checked.book.open || checked.book.hols) reject("unfinished validation");
    return {
      checked: proofs.map(d => d.shortName),
      files: [
        { relPath: "validation/kernel.bend", content: bytes.toString("utf8") },
        { relPath: "validation/equivalence.bend", content: script },
      ],
    };
  } finally {
    rmSync(dir, { recursive: true });
  }
}
