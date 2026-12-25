// Write a WebAssembly module and its JavaScript interface next to the crate. The
// Rust in it is the kernel without its contracts: rustc compiles it, not Rattle.
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { emitWasmKernel } from "./emit_rattle.ts";
import { stripPrefix, type IrAdt, type IrDef, type IrModule, type IrType } from "./ir.ts";
import type { BendDef, LoadedBendBundle } from "./loader.ts";
import { qualifyPrefix, StructuralNames } from "./names.ts";
import { plainRust } from "./plain-rust.ts";
import { StructuralTypes, telescope } from "./structural.ts";
import { flatArrays } from "./wasm_arrays.ts";
import { isLink, wireRust } from "./wasm_codec.ts";

/** How Bend's runtime marks a constructor: without the name of its module. */
export const runtimeTag = (name: string): string => name.slice(name.indexOf(":") + 1);

/** A proof, or a type that is held as a value. Bend's runtime has null for both. */
export const isProof = (adt: IrAdt): boolean => adt.ctors[0]?.fullName === "EqProof.Shown";

/** How JavaScript calls a definition: Bend passes no argument for an erased parameter, and a filler for a proof. */
export function hostCall(bundle: LoadedBendBundle, def: BendDef) {
  const types = new StructuralTypes(bundle, new StructuralNames(bundle, () => true, false));
  const { binders, result } = telescope(types.normalize(bundle.bend.term_lower(def.T, 0), true));
  const live = binders.filter((b) => b.q.$ !== "None");
  return {
    live,
    /** For each argument, whether it is a proof. */
    proofs: live.map((b) => b.A.$ === "Eql"),
    /** How many arguments come at once. The others go to the function that this returns. */
    arity: def.n - binders.slice(0, def.n).filter((b) => b.q.$ === "None").length,
    result: types.normalize(result, true),
  };
}

/** Why a value of this type cannot go between JavaScript and the module, if it cannot. */
function obstacle(type: IrType, ir: IrModule, seen: Set<string>): string | undefined {
  if (type.kind !== "Adt" || seen.has(type.name)) return;
  seen.add(type.name);
  const adt = ir.adtByName.get(type.name);
  if (!adt) throw new Error(`unknown type ${type.name}`);
  if (adt.fullName === "IO.OP" || adt.given?.program || adt.given?.io) return "it is a program in IO";
  if (adt.given) return "it takes or returns a function";
  if (adt.handle) return `it has a ${stripPrefix(adt.fullName, "")}, which only a host can make`;
  if (adt.empty) return `it has a value of ${stripPrefix(adt.fullName, "")}, and there is none`;
  if (adt.union) return "it has a type that depends on a value";
  for (const ctor of adt.ctors) for (const field of ctor.fields) {
    const found = obstacle(field.type, ir, seen);
    if (found) return found;
  }
}

interface HostFunction {
  readonly name: string;
  readonly def: IrDef;
  /** The type of each argument, or null for a proof. */
  readonly params: readonly (IrType | null)[];
  readonly arity: number;
}

export interface WasmModule {
  readonly files: readonly { readonly relPath: string; readonly content: string }[];
  readonly exported: readonly string[];
  readonly leftOut: readonly { readonly name: string; readonly reason: string }[];
}

/** The definitions of the kernel's own file that JavaScript can call, and the reason for each that it cannot. */
function select(bundle: LoadedBendBundle, ir: IrModule) {
  const found: HostFunction[] = [];
  const leftOut: { name: string; reason: string }[] = [];
  const prefix = qualifyPrefix(bundle.kernelNamespace);
  for (const [fullName, tld] of Object.entries(bundle.book.tlds)) {
    const name = fullName.slice(prefix.length);
    if (tld.$ !== "Def" || !fullName.startsWith(prefix) || name.includes(":") || bundle.baseNames.has(fullName) || bundle.libraryNames.has(fullName)) continue;
    // A type, a proof or a generic definition is not there by its own name.
    const def = ir.defByName.get(name);
    if (!def) continue;
    const { proofs, arity } = hostCall(bundle, tld);
    const seen = new Set<string>();
    const reason = [...def.params.map((p) => p.type), def.returnType].map((t) => obstacle(t, ir, seen)).find((r) => r !== undefined)
      ?? (proofs.filter((p) => !p).length === def.params.length ? undefined : "it has a parameter that is no value at run time");
    if (reason) {
      leftOut.push({ name, reason });
      continue;
    }
    const values = def.params.values();
    found.push({ name, def, arity, params: proofs.map((proof) => (proof ? null : values.next().value?.type ?? null)) });
  }
  return { found, leftOut };
}

const view = (adt: IrAdt) => isProof(adt) ? "proof" : adt.fullName === "String" ? "text" : adt.fullName === "Array" ? "array" : undefined;

/** The type in index.d.ts. */
function declared(type: IrType | null, ir: IrModule): string {
  if (type === null) return "null";
  switch (type.kind) {
    case "Bool": return "boolean";
    case "Nat": case "U32": case "F32": return "number";
    case "Char": return "string";
    case "Adt": {
      const adt = ir.adtByName.get(type.name);
      if (!adt) throw new Error(`unknown type ${type.name}`);
      switch (view(adt)) {
        case "proof": return "null";
        case "text": return "string";
        case "array": return `readonly (${declared(adt.ctors[0]?.fields[0]?.type ?? null, ir)})[]`;
        case undefined: return adt.shortName;
      }
    }
    default: throw new Error(`${type.kind} is not a type of structural mode`);
  }
}

function declarations(functions: readonly HostFunction[], adts: readonly IrAdt[], ir: IrModule): string {
  const types = adts.filter((adt) => !view(adt)).map((adt) => `export type ${adt.shortName} =${adt.ctors.map((c) =>
    `\n  | { ${[`readonly $: ${JSON.stringify(runtimeTag(c.fullName))}`, ...c.fields.map((f) => `readonly ${JSON.stringify(f.name)}: ${declared(f.type, ir)}`)].join("; ")} }`).join("")};\n`);
  const signatures = functions.map(({ name, params, arity, def }) => {
    const args = params.map((p, i) => `a${i}: ${declared(p, ir)}`);
    const heads = [args.slice(0, arity).join(", "), ...args.slice(arity)];
    return `  readonly ${JSON.stringify(name)}: ${heads.map((h) => `(${h}) => `).join("")}${declared(def.returnType, ir)};\n`;
  });
  return `// Written by bend2rattle; do not edit.\n${types.join("")}declare const module: {\n${signatures.join("")}};\nexport default module;\n`;
}

/** The sources of the module. `buildWasm` compiles them. */
export function wasmModule(bundle: LoadedBendBundle, ir: IrModule, kernel: string): WasmModule {
  const { found, leftOut } = select(bundle, ir);
  const used = new Set<string>();
  for (const { def } of found) for (const type of [def.returnType, ...def.params.map((p) => p.type)]) obstacle(type, ir, used);
  const adts = ir.adts.filter((adt) => used.has(adt.shortName));
  const index = new Map(adts.map((adt, i) => [adt.shortName, i]));
  const ref = (type: IrType | null) => type?.kind === "Adt" ? index.get(type.name) : type?.kind ?? null;
  const types = adts.map((adt) => ({
    name: adt.shortName,
    view: view(adt),
    chain: adt.ctors.some((c) => isLink(adt, c)),
    ctors: adt.ctors.map((c) => ({ tag: runtimeTag(c.fullName), link: isLink(adt, c), fields: c.fields.map((f) => [f.name, ref(f.type)]) })),
  }));
  const functions = found.map(({ name, def, params, arity }, call) =>
    // As a computed key, __proto__ is a name like any other.
    `  [${JSON.stringify(name)}]: define(${JSON.stringify({ name, call, arity, params: params.map(ref), answer: ref(def.returnType) })}),\n`);
  // JavaScript sees the same values either way. Only the Rust differs, where an Array can be one block.
  const flat = flatArrays(bundle, ir);
  const wire = wireRust(ir, found.map((f) => f.def), adts.filter((adt) => !flat?.has(adt.shortName))) + (flat?.wire(adts) ?? "");
  const js = `// Written by bend2rattle; do not edit.
import { connect, load } from "./host.js";

const define = connect(await load(new URL("./index.wasm", import.meta.url)), [
${types.map((t) => `  ${JSON.stringify(t)},\n`).join("")}]);

export default {
${functions.join("")}};
`;
  return {
    files: [
      { relPath: "wasm/kernel.rs", content: plainRust(flat ? emitWasmKernel(ir, flat) : kernel) },
      { relPath: "wasm/lib.rs", content: wire },
      { relPath: "wasm/host.js", content: readFileSync(join(import.meta.dir, "wasm-host.js"), "utf8") },
      { relPath: "wasm/index.js", content: js },
      { relPath: "wasm/index.d.ts", content: declarations(found, adts, ir) },
    ],
    exported: found.map((f) => f.name),
    leftOut,
  };
}

/** Compile a crate root for the browser. It has kernel.rs next to it. */
export async function buildWasm(dir: string, root = "lib.rs"): Promise<Uint8Array> {
  const rustc = process.env.RUSTC ?? "rustc";
  if (!Bun.which(rustc)) throw new Error(`--wasm needs Rust, and there is no ${rustc}. See https://rustup.rs`);
  const child = Bun.spawn([rustc, "--edition=2021", "--crate-type=cdylib", "--crate-name=index", "--target=wasm32-unknown-unknown",
    // Nobody checks `requires` here, so a sum that does not fit has to stop.
    "-Copt-level=2", "-Coverflow-checks=on", "-Cpanic=abort", "-Cstrip=symbols", root, "-o", "index.wasm"],
  { cwd: dir, env: process.env, stdin: "ignore", stdout: "ignore", stderr: "pipe" });
  const [errors, code] = await Promise.all([new Response(child.stderr).text(), child.exited]);
  if (code !== 0) {
    const hint = errors.includes("E0463") ? "\nTry: rustup target add wasm32-unknown-unknown" : "";
    throw new Error(`rustc could not build the WebAssembly module:\n${errors.trim().slice(0, 2000)}${hint}`);
  }
  return new Uint8Array(await Bun.file(join(dir, "index.wasm")).arrayBuffer());
}

/** Compile these sources in a directory of their own, so that a failure leaves nothing behind. */
export async function compileWasm({ files }: WasmModule): Promise<Uint8Array> {
  const dir = mkdtempSync(join(tmpdir(), "bend2rattle-wasm-"));
  try {
    for (const { relPath, content } of files) if (relPath.endsWith(".rs")) writeFileSync(join(dir, basename(relPath)), content);
    return await buildWasm(dir);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}
