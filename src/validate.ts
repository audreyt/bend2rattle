import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import type { IrDef, IrExpr, IrModule, IrType } from "./ir.ts";
import { loadVerifiedBendBundle, sha256Hex } from "./loader.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

function reject(reason: string): never {
  throw new Bend2RattleUnsupportedError("translation validation", reason);
}

function scalar(type: IrType): boolean {
  return type.kind === "Bool" || type.kind === "Nat";
}

// Reify the same IR consumed by the two emitters. Never use the original
// implementation on the right, including in calls to other definitions.
function projection(d: IrDef, names: ReadonlyMap<string, string>): string {
  const args = d.params.map((_, n) => `p${n}`);
  const params = d.params.map((p, n) => `+p${n}: ${p.type.kind}`);
  function expr(e: IrExpr): string {
    switch (e.kind) {
      case "Var": return args[d.params.findIndex(p => p.rustName === e.name)] ?? reject(e.name);
      case "NatLit": return `${e.value}n`;
      case "BoolLit": return e.value ? "True{}" : "False{}";
      case "Prim":
        if (!/^(?:Nat|Bool)\.\w+$/.test(e.op)) reject(e.op);
        return `${e.op}(${e.args.map(expr).join(", ")})`;
      case "Call":
        return `${names.get(e.fn) ?? reject(e.fn)}(${e.args.map(expr).join(", ")})`;
      case "If":
        return `Bool.pick(${d.returnType.kind}, ${expr(e.cond)}, ${expr(e.thenBranch)}, ${expr(e.elseBranch)})`;
      case "Match": {
        const yes = e.arms.find(a => a.pattern.kind === "Bool" && a.pattern.value);
        const no = e.arms.find(a => a.pattern.kind === "Bool" && !a.pattern.value);
        if (!yes || !no || e.arms.length !== 2) reject(`match in ${d.shortName}`);
        return expr({ kind: "If", cond: e.scrutinee, thenBranch: yes.body, elseBranch: no.body });
      }
      default: return reject(`${e.kind} in ${d.shortName}`);
    }
  }
  if (d.recursive) reject(`recursive scalar ${d.shortName}`);
  return `def ${names.get(d.shortName)}(${params.join(", ")}) -> ${d.returnType.kind}:\n  ${expr(d.body)}\n`;
}

function equality(d: IrDef, name: string): string {
  if (!/^[A-Za-z_]\w*(?:\.\w+)*$/.test(d.shortName)) reject(d.shortName);
  const args = d.params.map((_, i) => `p${i}`);
  const values = args.join(", ");
  const bools = args.filter((_, i) => d.params[i]?.type.kind === "Bool");
  if (bools.length > 8) reject(`too many Boolean inputs in ${d.shortName}`);
  const lines = [`law check_${name}:`];
  d.params.forEach((p, i) => lines.push(`  for p${i}: ${p.type.kind}`));
  lines.push(`  {K.${d.shortName}(${values}) == ${name}(${values}) : ${d.returnType.kind}}`);
  lines.push("", `def check_${name}(${values}):`);
  if (!bools.length) lines.push("  {==}");
  else {
    lines.push(`  match ${bools.join(" ")}:`);
    for (let n = 0; n < 2 ** bools.length; n++) {
      const cases = bools.map((_, i) => (n & (1 << i)) ? "True{}" : "False{}");
      lines.push(`    case ${cases.join(" ")}:`, "      {==}");
    }
  }
  return lines.join("\n") + "\n";
}

export async function validateScalars(
  ir: IrModule,
  source: { readonly kernel: string; readonly digest: string },
  compiler: { readonly compilerLockPath: string; readonly compilerCacheDir?: string },
) {
  const defs = ir.defs.filter(d => scalar(d.returnType) && d.params.every(p => scalar(p.type)));
  const names = new Map(defs.map((d, i) => [d.shortName, `ir${i}`]));
  const proofs = defs.filter(d => !d.fullName.includes("~"));
  if (!proofs.length) reject("no scalar entry points");
  const script = [
    "import Base\nimport ./kernel.bend as K\n",
    ...defs.map(d => projection(d, names)),
    ...proofs.map(d => equality(d, names.get(d.shortName) ?? reject(d.shortName))),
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
