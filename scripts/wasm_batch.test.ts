import { afterAll, beforeAll, expect, test } from "bun:test";
import { copyFileSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import type { IrDef, IrExpr, IrModule, IrPrimitiveOp, IrType } from "../src/ir.ts";
import { compilerCache, defaultLock, type BendDef, type LoadedBendBundle, type LTerm } from "../src/loader.ts";
import { StructuralNames } from "../src/names.ts";
import { buildWasm, wasmModule } from "../src/wasm.ts";

const u32 = { kind: "U32" } as const;
const nat = { kind: "Nat" } as const;
const bool = { kind: "Bool" } as const;
const f32 = { kind: "F32" } as const;
const char = { kind: "Char" } as const;
const a = (i: number): IrExpr => ({ kind: "Var", name: `p${i}` });
const prim = (op: IrPrimitiveOp, ...args: IrExpr[]): IrExpr => ({ kind: "Prim", op, args });
const def = (name: string, types: readonly IrType[], returnType: IrType, body: IrExpr): IrDef => ({
  fullName: name, shortName: name, rustName: name, anttName: name, returnType, body,
  params: types.map((type, i) => ({ name: `p${i}`, rustName: `p${i}`, quant: "Many", type })),
  calls: new Set(body.kind === "Call" ? [body.fn] : []), recursive: false,
});
const add = prim("U32.add", a(0), a(1));
const defs = [
  def("add", [u32, u32], u32, add),
  def("pick", [bool, f32, nat, u32], f32, { kind: "If", resultType: f32, cond: a(0), thenBranch: a(1),
    elseBranch: prim("U32.to_f32", prim("U32.add", prim("U32.from_nat", a(2)), a(3))) }),
  def("square", [nat], nat, prim("Nat.mul", a(0), a(0))),
  def("same_nat", [nat], nat, a(0)),
  def("quot", [nat, nat], nat, prim("Nat.div", a(0), a(1))),
  def("invert", [bool], bool, prim("Bool.not", a(0))),
  def("bits", [f32], u32, prim("F32.bits", a(0))),
  def("no_args", [], u32, { kind: "U32Lit", value: 42 }),
  def("curried", [u32, u32], u32, add),
  def("letter", [char], char, a(0)),
  def("has_proof", [u32], u32, a(0)),
];

// Contract fixture at the checked IR boundary. The real Wasm generator, rustc,
// and the emitted public JS and declarations all run without a compiler cache.
function generate(mode: "plain" | "bang" | "inlined") {
  const functions = mode === "bang" ? [...defs,
    def("marked", [char], char, { kind: "Call", fn: "letter", args: [a(0)], bang: true })] : defs;
  const tlds: Record<string, BendDef> = Object.fromEntries(functions.map((f) => {
    const base = (kind: string): LTerm => ({ $: "ADT", k: kind, x: [], r: [] });
    const binder = (A: LTerm, B: LTerm, i: number): LTerm => ({ $: "All", q: { $: "Many" }, k: `p${i}`, i, A, B });
    const domains = f.params.map((p) => base(p.type.kind));
    if (f.shortName === "has_proof") {
      const x: LTerm = { $: "Var", k: "p0", i: 0 };
      domains.push({ $: "Eql", a: x, b: x, T: base("U32") });
    }
    const signature = domains.reduceRight<LTerm>((B, A, i) => binder(A, B, i), base(f.returnType.kind));
    const n = f.shortName === "curried" ? 1 : domains.length;
    return [f.shortName, { $: "Def", n, x: 0, T: signature, v: null }];
  }));
  const unused = (): never => { throw new Error("the IR fixture does not load Bend sources"); };
  const bundle: LoadedBendBundle = {
    ...compilerCache(defaultLock, import.meta.dir),
    bend: {
      notes: new WeakMap(), book_nil: unused, book_load: unused, book_valid: unused,
      book_rename: unused, book_within: unused, term_lower: (t) => t as LTerm, term_show: unused, err_show: unused,
    },
    book: { tlds, order: Object.keys(tlds), ctrs: {}, tmps: {}, hols: 0 },
    baseNames: new Set(), libraryNames: new Set(), implemented: new Map(), kernelNamespace: "", lawsNamespace: null,
    unsafeDefs: [], outsideLaws: [], inputHashes: {}, proofVerified: false, lawsProved: false,
  };
  const ir: IrModule = {
    structural: true, ownedMode: true, defs: functions, defByName: new Map(functions.map((f) => [f.shortName, f])),
    support: new StructuralNames(bundle, () => true, false).support(functions.flatMap((f) => f.params.map((p) => p.rustName))),
    adts: [], adtByName: new Map(), ctorToAdt: new Map(), erasedTypeDefs: [], specialized: [], laws: [],
    stringLiterals: new Map(), usesListLastStr: false, usesListContainsStr: false, listGetElems: new Set(), recursiveGroups: [],
    ...(mode === "inlined" ? { lostMarks: ["square"] } : {}),
  };
  return wasmModule(bundle, ir);
}

interface Batches {
  readonly add: (a: Uint32Array, b: Uint32Array) => Uint32Array;
  readonly pick: (b: Uint8Array, x: Float32Array, n: Float64Array, u: Uint32Array) => Float32Array;
  readonly square: (n: Float64Array) => Float64Array;
  readonly same_nat: (n: Float64Array) => Float64Array;
  readonly quot: (a: Float64Array, b: Float64Array) => Float64Array;
  readonly invert: (b: Uint8Array) => Uint8Array;
  readonly bits: (a: Float32Array) => Uint32Array;
}
type Stock = {
  add(a: number, b: number): number;
  pick(b: boolean, x: number, n: number, u: number): number;
  quot(a: number, b: number): number;
  square(n: number): number;
  invert(b: boolean): boolean;
  bits(a: number): number;
};
interface Entry { readonly batch: Batches; readonly default: Stock; readonly stock?: Stock }

const dir = mkdtempSync(join(import.meta.dir, ".wasm-batch-"));
const entry = (mode = "plain") => pathToFileURL(join(dir, mode, "wasm/index.js")).href;
async function build(mode: Parameters<typeof generate>[0]) {
  const folder = join(dir, mode);
  mkdirSync(join(folder, "wasm"), { recursive: true });
  for (const f of generate(mode).files) writeFileSync(join(folder, f.relPath), f.content);
  await buildWasm(join(folder, "wasm"));
}
let Batch: Batches;
let stock: Stock;
beforeAll(async () => {
  await build("plain");
  const mod: Entry = await import(entry());
  Batch = mod.batch;
  stock = mod.stock ?? mod.default;
});
afterAll(() => rmSync(dir, { recursive: true, force: true }));

test("module workers split uneven columns without transferring caller storage, and recover after a trap", async () => {
  const { createPool } = await import(new URL("pool.js", entry()).href);
  const pool = createPool(3);
  // Await the actual promise first. Bun's rejects matcher cannot drive
  // another worker message from within a worker continuation.
  const failure = (promise: Promise<unknown>) => promise.then(() => undefined, (cause: unknown) => cause);
  try {
    const x = Uint32Array.from({ length: 17 }, (_, i) => i + 3);
    const left = x.subarray(0, 13);
    const right = x.subarray(4);
    const expected = Batch.add(left, right);
    const job = pool.batch.add(left, right);
    x.fill(0);
    expect(await job).toEqual(expected);
    expect(x.byteLength).toBe(68);
    const division = pool.batch.quot(new Float64Array([6, 3]), new Float64Array([2, 0]));
    const recovery = pool.batch.quot(new Float64Array([6, 3]), new Float64Array([2, 3]));
    expect(await failure(division)).toMatchObject({ message: expect.stringContaining("quot stopped") });
    expect(await recovery).toEqual(new Float64Array([3, 1]));
    expect(await failure(pool.batch.invert(new Uint8Array([0, 1, 2])))).toBeInstanceOf(TypeError);
    expect(await failure(pool.batch.add(x, left))).toBeInstanceOf(RangeError);
    expect(await pool.batch.add(new Uint32Array(), new Uint32Array())).toEqual(new Uint32Array());
  } finally {
    pool.close();
  }
  expect(await failure(pool.batch.square(new Float64Array([3])))).toMatchObject({ message: "Wasm pool closed" });
}, 30_000);

test("packs mixed columns, preserving wrapping, NaN, signed zero, and stock row results", () => {
  const x = new Uint32Array([0xffffffff, 10, 42]);
  const y = new Uint32Array([3, 4, 20]);
  expect(Batch.add(x, y)).toEqual(Uint32Array.from(x, (n, i) => stock.add(n, y[i] ?? 0)));
  const b = new Uint8Array([1, 1, 0, 1, 0]);
  const f = new Float32Array([-0, NaN, 1.5, Infinity, -1]);
  const n = new Float64Array([0, 0, Number.MAX_SAFE_INTEGER, 0, 2 ** 32 + 5]);
  const u = new Uint32Array([9, 0, 1, 0, 2]);
  const result = Batch.pick(b, f, n, u);
  expect(result).toBeInstanceOf(Float32Array);
  for (const [i, value] of result.entries()) expect(Object.is(value, stock.pick(b[i] === 1, f[i] ?? 0, n[i] ?? 0, u[i] ?? 0))).toBe(true);
  expect(Object.is(result[0], -0)).toBe(true);
  expect(result[1]).toBeNaN();
  expect(Batch.invert(b)).toEqual(Uint8Array.from(b, (bit) => Number(stock.invert(bit === 1))));
  const payload = new Float32Array(new Uint32Array([0xffc01234, 0x7fa00001, 0x80000000]).buffer);
  expect(Batch.bits(payload)).toEqual(Uint32Array.from(payload, stock.bits));
  expect(Batch.same_nat(new Float64Array([-0, 2 ** 32 + 1, Number.MAX_SAFE_INTEGER]))).toEqual(
    new Float64Array([0, 2 ** 32 + 1, Number.MAX_SAFE_INTEGER]));
});

test("validates arity, brands, lengths, invalid views and scalar domains including empty inputs", () => {
  const empty = new Uint32Array();
  expect(Batch.add(empty, empty)).toEqual(new Uint32Array());
  expect(Batch.invert(new Uint8Array())).toEqual(new Uint8Array());
  expect(Batch.square(new Float64Array())).toEqual(new Float64Array());
  expect(() => Reflect.apply(Batch.add, null, [empty])).toThrow(TypeError);
  expect(() => Reflect.apply(Batch.add, null, [empty, empty, empty])).toThrow(TypeError);
  for (const wrong of [[], new Int32Array(), { [Symbol.toStringTag]: "Uint32Array" }]) {
    expect(() => Reflect.apply(Batch.add, null, [empty, wrong])).toThrow(TypeError);
  }
  expect(() => Batch.add(empty, new Uint32Array(1))).toThrow("same length");
  const detached = new Uint32Array(1);
  structuredClone(detached.buffer, { transfer: [detached.buffer] });
  expect(() => Batch.add(detached, empty)).toThrow(TypeError);
  const shrinking = new ArrayBuffer(8, { maxByteLength: 8 });
  const stale = new Uint32Array(shrinking, 4, 1);
  shrinking.resize(0);
  expect(() => Batch.add(stale, empty)).toThrow(TypeError);
  expect(() => Batch.invert(new Uint8Array([1, 2]))).toThrow(TypeError);
  for (const invalid of [-1, 1.5, NaN, Infinity, 2 ** 53]) {
    expect(() => Batch.same_nat(new Float64Array([0, invalid]))).toThrow(TypeError);
  }
  expect(Batch.invert(new Uint8Array([0, 1]))).toEqual(new Uint8Array([1, 0]));
});

test("overlapping input subviews and sequential calls never alias a returned column", () => {
  const source = new Uint32Array([4, 9, 16, 25, 36]);
  const first = Batch.add(source.subarray(1, 4), source.subarray(2));
  expect(first).toEqual(new Uint32Array([25, 41, 61]));
  expect(Batch.add(first, first)).toEqual(new Uint32Array([50, 82, 122]));
  const many = new Uint32Array(100_000).fill(3);
  expect(Batch.add(many, many).at(-1)).toBe(6);
  expect(Batch.add(source, source)).toEqual(new Uint32Array([8, 18, 32, 50, 72]));
  expect(first).toEqual(new Uint32Array([25, 41, 61]));
  expect(source).toEqual(new Uint32Array([4, 9, 16, 25, 36]));
});

test("preserves stock range errors and traps, then runs the next batch", () => {
  expect(() => stock.square(2 ** 27)).toThrow(RangeError);
  expect(() => Batch.square(new Float64Array([2, 2 ** 27, 2 ** 40]))).toThrow(RangeError);
  expect(() => stock.square(2 ** 40)).toThrow("square stopped");
  expect(() => Batch.square(new Float64Array([2, 2 ** 40]))).toThrow("square stopped");
  expect(Batch.square(new Float64Array([3, 6]))).toEqual(new Float64Array([9, 36]));
  expect(() => stock.quot(3, 0)).toThrow("quot stopped");
  expect(() => Batch.quot(new Float64Array([6, 3]), new Float64Array([2, 0]))).toThrow("quot stopped");
  expect(Batch.quot(new Float64Array([100]), new Float64Array([20]))).toEqual(new Float64Array([5]));
});

test("crosses into the actual batch kernel once per nonempty call and reuses reserved memory", async () => {
  const wasmDir = join(dir, "plain/wasm");
  const watched = join(wasmDir, "count-dispatches.js");
  copyFileSync(join(wasmDir, "index.js"), watched);
  const fresh: Entry = await import(pathToFileURL(watched).href);
  const Instance = WebAssembly.Instance;
  const dispatches: number[] = [];
  let reservations = 0;
  let scalarCalls = 0;
  WebAssembly.Instance = new Proxy(Instance, { construct(target, args) {
    const instance = Reflect.construct(target, args) as WebAssembly.Instance;
    const exports = Object.fromEntries(Object.entries(instance.exports).map(([name, fn]) => {
      if (typeof fn !== "function") return [name, fn];
      return [name, (...args: number[]) => {
        if (name === "b2r_batch_call") dispatches.push(args[1] ?? -1);
        if (name === "b2r_batch_room") reservations++;
        if (/^b2r_call\d+$/.test(name)) scalarCalls++;
        return fn(...args);
      }];
    }));
    return Object.defineProperty(instance, "exports", { value: exports });
  } });
  try {
    const x = new Uint32Array(8_193).fill(7);
    expect(fresh.batch.add(x, x).at(-1)).toBe(14);
    expect(fresh.batch.add(x.subarray(1), x.subarray(1)).at(-1)).toBe(14);
    expect(fresh.batch.add(new Uint32Array(), new Uint32Array())).toHaveLength(0);
    expect(dispatches).toEqual([8_193, 8_192]);
    expect(reservations).toBe(1);
    expect(scalarCalls).toBe(0);
  } finally {
    WebAssembly.Instance = Instance;
  }
});

test("publishes only first-order scalar signatures and never batches programs with a bang", async () => {
  const names = ["add", "bits", "invert", "pick", "quot", "same_nat", "square"];
  expect(Object.keys(Batch).sort()).toEqual(names);
  expect("toString" in Batch).toBe(false);
  const probe = join(dir, "plain/probe.ts");
  writeFileSync(probe, `
import { batch } from "./wasm/index.js";
const a = new Uint32Array();
const b = new Uint8Array();
const f = new Float32Array();
const n = new Float64Array();
export const types: [Uint32Array, Uint32Array, Uint8Array, Float32Array, Float64Array, Float64Array, Float64Array] =
  [batch.add(a, a), batch.bits(f), batch.invert(b), batch.pick(b, f, n, a), batch.quot(n, n), batch.same_nat(n), batch.square(n)];
export const names: Record<keyof typeof batch, true> = { ${names.map((name) => `${name}: true`).join(", ")} };
`);
  const check = Bun.spawnSync([process.execPath, "check", "--no-script", probe], { env: process.env });
  expect(check.exitCode, check.stderr.toString() + check.stdout.toString()).toBe(0);
  for (const mode of ["bang", "inlined"] as const) {
    await build(mode);
    const m: Entry = await import(entry(mode));
    expect(m.default.add(2, 5)).toBe(7);
    expect(Object.keys(m.batch)).toEqual([]);
  }
});
