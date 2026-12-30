// not Bend: b2r's Wasm printer and the file layout of the generated JavaScript host.
// Write a WebAssembly module and its JavaScript interface next to the crate. The
// Rust in it is the kernel without its contracts: rustc compiles it, not Rattle.
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import { emitWasmKernel } from "./emit_rattle.ts";
import { stripPrefix, type IrAdt, type IrDef, type IrModule, type IrType } from "./ir.ts";
import type { BendDef, LoadedBendBundle } from "./loader.ts";
import { qualifyPrefix, StructuralNames } from "./names.ts";
import { slot } from "./parallel.ts";
import { plainRust } from "./plain-rust.ts";
import { mentions } from "./preconditions.ts";
import { gpuKernels, type GpuKernel } from "./gpu.ts";
import { StructuralTypes, telescope } from "./structural.ts";
import { flatArrays } from "./wasm_arrays.ts";
import { bangRust, type BangTarget } from "./wasm_bang.ts";
import { isLink, wireRust } from "./wasm_codec.ts";
import { scalarRust } from "./wasm_scalar.ts";
import { batchAbi, batchRows } from "./wasm_batch.ts";
import { cpuForks } from "./cpu_fork.ts";
import { stateAbi } from "./wasm_state.ts";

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
  /** The functions that Bend calls with `!`, and the reason for each that no GPU can run. */
  readonly kernels: readonly { readonly fn: string; readonly reason?: string }[];
}

type Kernel = GpuKernel | { readonly fn: string; readonly reason: string };

/** The functions after `!`, each with its kernel, in the order of the numbers that the Rust and the JavaScript use. */
function marked(ir: IrModule): (BangTarget & { readonly kernel: Kernel })[] {
  const names = new Set<string>();
  for (const def of ir.defs) mentions(def.body, (e) => {
    if (e.kind === "Call" && e.bang) names.add(e.fn);
    return false;
  });
  if (!names.size) return [];
  const { kernels, refused } = gpuKernels(ir);
  const known = new Map<string, Kernel>([...kernels, ...refused].map((k) => [k.fn, k]));
  return [...names].map((name) => {
    const called = ir.defByName.get(name);
    if (!called) throw new Error(`unknown function ${name}`);
    // Where arrays are shared, the call goes to a worker, and the kernel is that of Bend's function.
    const def = ir.shared && !ir.shared.defByName.has(name) ? ir.shared.defByName.get(name.replace(/\.with_cells(?=\d*$)/, "")) : called;
    if (!def) throw new Error(`no function behind ${name}`);
    const kernel = known.get(def.shortName) ?? { fn: def.shortName, reason: "there is no kernel for it" };
    return { def, worker: def === called ? undefined : called, able: "wgsl" in kernel, kernel };
  });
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
    if (!def || def.typeParams?.length) continue;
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

/** Reuse the source ABI for Python pools. The IR alone has lost proof positions,
 * curried arities and the distinction between public names and private helpers. */
export function cpuEntries(bundle: LoadedBendBundle, ir: IrModule) {
  return batchRows(select(bundle, ir).found, ir);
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

function declarations(functions: readonly HostFunction[], adts: readonly IrAdt[], ir: IrModule, bangs: boolean): string {
  const types = adts.filter((adt) => !view(adt)).map((adt) => `export type ${adt.shortName} =${adt.ctors.map((c) =>
    `\n  | { ${[`readonly $: ${JSON.stringify(runtimeTag(c.fullName))}`, ...c.fields.map((f) => `readonly ${JSON.stringify(f.name)}: ${declared(f.type, ir)}`)].join("; ")} }`).join("")};\n`);
  const signatures = functions.map(({ name, params, arity, def }) => {
    const args = params.map((p, i) => `a${i}: ${declared(p, ir)}`);
    const heads = [args.slice(0, arity).join(", "), ...args.slice(arity)];
    return `  readonly ${JSON.stringify(name)}: ${heads.map((h) => `(${h}) => `).join("")}${declared(def.returnType, ir)};\n`;
  });
  return `// Written by bend2rattle; do not edit.\n${types.join("")}declare const b2r_module: {\n${signatures.join("")}};\nexport default b2r_module;\n/** The same functions, using the word ABI for every call. */\nexport declare const stock: typeof b2r_module;\n${bangs ? GPU_TYPES : ""}`;
}

const GPU_TYPES = `
type b2r_Later<F> = F extends (...args: infer A) => infer R ? (...args: A) => R extends (...args: never) => unknown ? b2r_Later<R> : Promise<R> : never;
type b2r_Async = { readonly [K in keyof typeof b2r_module]: b2r_Later<(typeof b2r_module)[K]> };
export interface GpuOptions {
  /** Let kernels with F32 run. Their last digits can differ from those of WebAssembly. */
  readonly approximate?: boolean;
  /** Maximum bytes per GPU buffer when growing automatically, clamped to what the adapter allows. */
  readonly maxBuffer?: number;
  /** Stop waiting for a GPU call. Rejects with the signal's reason instead of falling back to WebAssembly. */
  readonly signal?: AbortSignal;
  /** Called for each \`!\` of a call, with where it ran. */
  readonly report?: (ran: { readonly call: string; readonly where: "gpu" | "wasm"; readonly reason?: string; readonly dispatches?: number }) => void;
}
/** The same functions. What Bend marks with \`!\` runs on the GPU if it can, and in WebAssembly if not. */
export declare const onGpu: (options?: GpuOptions) => b2r_Async;
export declare const gpu: b2r_Async;
`;

/** The sources of the module. `buildWasm` compiles them. */
export function wasmModule(bundle: LoadedBendBundle, ir: IrModule, _kernel?: string): WasmModule {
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
  const targets = marked(ir);
  const bangs = targets.length > 0;
  const batch = batchAbi(found, ir, bangs);
  const plans = batch.enabled ? cpuForks(ir, batch.names) : [];
  const states = stateAbi(bangs ? [] : found, ir);
  // Leave modules with GPU callbacks, and calls with proof fillers, on the word ABI.
  const scalar = found.map(({ def, params }, call) =>
    !bangs && params.every((p) => p !== null) ? scalarRust(def, call) : undefined);
  const functions = found.map(({ name, def, params, arity }, call) =>
    // As a computed key, __proto__ is a name like any other.
    `  [${JSON.stringify(name)}]: ${JSON.stringify({ name, call, arity, params: params.map(ref), answer: ref(def.returnType), scalar: scalar[call] ? true : undefined })},\n`);
  // JavaScript sees the same values either way. Only the Rust differs, where an Array can be one block.
  const flat = flatArrays(bundle, ir);
  const sharedTrees = new Set(bangs ? [] : ir.adts.filter(adt =>
    ir.trees?.sizes.has(adt.shortName) && !adt.typeParams?.length &&
    adt.fullName !== "Array" && !flat?.isCells(adt.shortName)).map(adt => adt.shortName));
  const wire = wireRust(ir, found.map((f) => f.def), adts.filter((adt) => !flat?.has(adt.shortName)), sharedTrees) + (flat?.wire(adts) ?? "");
  const copy = (name: string) => readFileSync(join(import.meta.dir, name), "utf8");
  const js = `// Written by bend2rattle; do not edit.
import { connect, connectRetained, load } from "./host.js";
${bangs ? 'import { withGpu } from "./gpu.js";\nimport kernels from "./kernels.js";\n' : ""}${batch.enabled ? 'import { connectBatch } from "./batch.js";\n' : ""}
const b2r_compiled = await load(new URL("./index.wasm", import.meta.url));
const types = [
${types.map((t) => `  ${JSON.stringify(t)},\n`).join("")}];
const define = connect(b2r_compiled, types);

const functions = {
${functions.join("")}};
const all = (wait, forceWire) => Object.fromEntries(Object.entries(functions).map(([name, f]) => [name, define(f, wait, forceWire)]));

export default all();
export const stock = all(undefined, true);
${states.plan.length ? `export const retain = connectRetained(b2r_compiled, types, functions, ${JSON.stringify(states.plan)});` : ""}
export const batch = ${batch.enabled ? `connectBatch(b2r_compiled, ${batch.metadata})` : "Object.freeze(Object.create(null))"};
${bangs ? `
/** The same functions, each with a promise. What Bend marks with \`!\` runs on the GPU if it can, and here if not. */
export const onGpu = (options) => all((attempt) => withGpu(attempt, kernels, options));
export const gpu = onGpu();
` : ""}`;
  return {
    files: [
      { relPath: "wasm/kernel.rs", content: plainRust(emitWasmKernel(ir, { flat, bangs, loops: true, sharedTrees })) },
      { relPath: "wasm/lib.rs", content: wire + scalar.join("") + bangRust(ir, targets) + batch.rust + states.rust },
      { relPath: "wasm/host.js", content: copy("wasm-host.js") },
      ...(batch.enabled ? [
        { relPath: "wasm/batch.js", content: copy("wasm-batch.js") },
        { relPath: "wasm/worker.js", content: copy("wasm-worker.js") },
        { relPath: "wasm/cpu-policy.js", content: copy("policy/cpu/policy.mjs") },
        { relPath: "wasm/fork.js", content: copy("wasm-fork.js") },
        { relPath: "wasm/pool.js", content: `const signatures = ${batch.metadata};\nconst plans = ${JSON.stringify(plans)};\n${copy("wasm-pool.js")}` },
        { relPath: "wasm/pool.d.ts", content: `import type { default as kernel, batch } from "./index.js";
type Columns = typeof batch;
type Scalars = typeof kernel;
export declare const forks: readonly (keyof Columns)[];
interface Pool {
  /** Entries in forks may split at a parallel let. All other calls run locally. */
  readonly call: { readonly [K in keyof Columns]: (...args: Parameters<Scalars[K]>) => Promise<ReturnType<Scalars[K]>> };
  readonly batch: { readonly [K in keyof Columns]: (...args: Parameters<Columns[K]>) => Promise<ReturnType<Columns[K]>> };
  close(): void;
}
/** Use exactly \`size\` workers, or one for each row if there are fewer rows. */
export declare function createPool(size: number): Pool;
export interface AutoPoolOptions {
  /** At most this many workers, from 1 to 256, also capped by the host and by 8. */
  readonly maxWorkers?: number;
  /** How many rows make a worker worth it. The default is 1024. */
  readonly minRows?: number;
}
/** Use as many workers as the rows and the cores are worth. Small batches, and hosts without workers, run on this thread. */
export declare function createAutoPool(options?: AutoPoolOptions): Pool;
` },
      ] : []),
      { relPath: "wasm/index.js", content: js },
      { relPath: "wasm/index.d.ts", content: declarations(found, adts, ir, bangs) + batch.declaration + states.declaration },
      ...(bangs ? [
        { relPath: "wasm/kernels.js", content: `// Written by bend2rattle; do not edit.\nexport default [\n${targets.map((t) => `  ${JSON.stringify(t.kernel)},\n`).join("")}];\n` },
        { relPath: "wasm/gpu.js", content: copy("wasm-gpu.js") },
        { relPath: "wasm/gpu-host.js", content: copy("gpu-host.js") },
      ] : []),
    ],
    exported: found.map((f) => f.name),
    leftOut,
    kernels: targets.map(({ kernel }) => ("reason" in kernel ? { fn: kernel.fn, reason: kernel.reason } : { fn: kernel.fn })),
  };
}

/** Compile a crate root for the browser. It has kernel.rs next to it. */
export function buildWasm(dir: string, root = "lib.rs"): Promise<Uint8Array> {
  return slot(signal => compileRoot(dir, root, signal));
}

async function compileRoot(dir: string, root: string, signal: AbortSignal): Promise<Uint8Array> {
  const rustc = process.env.RUSTC ?? "rustc";
  if (!Bun.which(rustc)) throw new Error(`--wasm needs Rust, and there is no ${rustc}. See https://rustup.rs`);
  const child = Bun.spawn([rustc, "--edition=2021", "--crate-type=cdylib", "--crate-name=index", "--target=wasm32-unknown-unknown",
    // Nobody checks `requires` here, so a sum that does not fit has to stop.
    "-Copt-level=2", "-Coverflow-checks=on", "-Cpanic=abort", "-Cstrip=symbols", root, "-o", "index.wasm"],
  { cwd: dir, signal, env: process.env, stdin: "ignore", stdout: "ignore", stderr: "pipe" });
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
