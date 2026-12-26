import { afterAll, beforeAll, expect, test } from "bun:test";
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { buildWasm } from "../src/wasm.ts";

const SOURCE = `import Base

def flip(b: Bool) -> Bool:
  Bool.not(b)

def uword(x: U32) -> U32:
  x

def float_id(x: F32) -> F32:
  x

def float_bits(x: F32) -> U32:
  F32.bits(x)

def mixed(b: Bool, n: Nat, u: U32, f: F32) -> F32:
  match b:
    case True{}:
      F32.add(F32.add(F32.from_nat(n), f), F32.from_nat(U32.to_nat(u)))
    case False{}:
      F32.neg(F32.add(F32.add(F32.from_nat(n), f), F32.from_nat(U32.to_nat(u))))

def wide(n: Nat) -> Nat:
  n

def square(+n: Nat) -> Nat:
  Nat.mul(n, n)

def inc(n: Nat) -> Nat:
  Nat.add(n, 1n)

def uadd(a: U32, b: U32, c: U32) -> U32:
  (a + b + c : U32)

def adder(k: Nat) -> Nat -> Nat:
  x => Nat.add(x, k)

def constant() -> U32:
  4294967295

def character(c: Char) -> Char:
  c

def proved(+n: Nat, e: {n == 0n : Nat}) -> Nat:
  n
`;

interface Kernel {
  readonly flip: (b: unknown) => boolean;
  readonly uword: (x: unknown) => number;
  readonly float_id: (x: unknown) => number;
  readonly float_bits: (x: number) => number;
  readonly mixed: (b: boolean, n: number, u: number, f: number) => number;
  readonly wide: (n: unknown) => number;
  readonly square: (n: number) => number;
  readonly inc: (n: number) => number;
  readonly uadd: (a: number, b: number) => (c: number) => number;
  readonly adder: (x: number) => (y: number) => number;
  readonly constant: () => number;
  readonly character: (x: string) => string;
  readonly proved: (n: number, proof: null) => number;
}

interface Glue {
  readonly default: Kernel;
  readonly stock: Kernel;
}

const dir = mkdtempSync(join(tmpdir(), "b2r-scalar-"));
const built = join(dir, "scalar/wasm");
let glue: Glue;

async function runBun(args: readonly string[]) {
  const child = Bun.spawn([process.execPath, ...args],
  { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  const [stdout, stderr, code] = await Promise.all([new Response(child.stdout).text(), new Response(child.stderr).text(), child.exited]);
  if (code !== 0) throw new Error(stderr + stdout);
}

async function translate(name: string, source: string) {
  const kernel = join(dir, `${name}.bend`);
  const out = join(dir, name);
  writeFileSync(kernel, source);
  await runBun([join(import.meta.dir, "../src/cli.ts"), "--structural", "--wasm", "--kernel", kernel, "--out", out]);
  return join(out, "wasm");
}

beforeAll(async () => {
  await translate("scalar", SOURCE);
  glue = await import(join(built, "index.js"));
}, 60_000);
afterAll(() => rmSync(dir, { recursive: true, force: true }));

test("scalar and stock calls agree on Boolean, U32, Nat and zero-argument results", () => {
  const { default: fast, stock } = glue;
  expect(Object.keys(fast)).toEqual(Object.keys(stock));
  for (const api of [fast, stock]) {
    expect([api.flip(true), api.flip(false)]).toEqual([false, true]);
    const words = [0, -1, 2 ** 31, 2 ** 32 - 1, 2 ** 32 + 3.75, -3.75, NaN, Infinity, -0];
    expect(words.map(api.uword)).toEqual([0, 4294967295, 2147483648, 4294967295, 3, 4294967293, 0, 0, 0]);
    expect(api.wide(2 ** 32 + 1)).toBe(2 ** 32 + 1);
    expect(api.wide(Number.MAX_SAFE_INTEGER)).toBe(Number.MAX_SAFE_INTEGER);
    expect(api.wide(-0)).toBe(0);
    expect(api.constant()).toBe(4294967295);
    expect(api.mixed(true, 8, 5, 0.5)).toBe(13.5);
    expect(api.mixed(false, 8, 5, 0.5)).toBe(-13.5);
  }
});

test("F32 calls preserve signed zero, F32 rounding, subnormals, infinities and NaN", () => {
  const bits = new DataView(new ArrayBuffer(8));
  bits.setBigUint64(0, 0xfff8_2468_0000_0000n);
  const payloadNaN = bits.getFloat64(0);
  for (const api of [glue.default, glue.stock]) {
    for (const value of [0, -0, 1 + 2 ** -24, 1 + 3 * 2 ** -24, 2 ** -149, -(2 ** -150), Infinity, -Infinity, NaN, payloadNaN]) {
      expect(api.float_id(value)).toBe(Math.fround(value));
    }
    expect(api.float_bits(-0)).toBe(0x8000_0000);
    expect(api.float_bits(payloadNaN)).toBe(0x7fc0_0000);
  }
});

test("both paths retain partial application, Bend currying and wire-only calls", () => {
  for (const api of [glue.default, glue.stock]) {
    expect(api.uadd(1, 2)(3)).toBe(6);
    expect(api.adder(2 ** 32)(3)).toBe(2 ** 32 + 3);
    expect(api.character("\ud800")).toBe("\ufffd");
    expect(api.proved(0, null)).toBe(0);
  }
});

test("the generated declaration gives stock the same public types as the default", async () => {
  const consumer = join(built, "consumer.ts");
  writeFileSync(consumer, `import fast, { stock } from "./index.js";
export const useStock: typeof fast = stock;
export const useFast: typeof stock = fast;
export const result: number = stock.adder(2)(3);
`);
  await runBun(["check", "--no-script", consumer]);
});

function errorOf(call: () => unknown): Error {
  try {
    call();
  } catch (error) {
    if (error instanceof Error) return error;
    throw error;
  }
  throw new Error("call did not throw");
}

test("invalid scalar arguments give the same diagnostics before touching Wasm", () => {
  const { default: fast, stock } = glue;
  const invalid = [
    ["flip", 1, "expected a boolean, got number 1"],
    ["uword", "4", "expected a number, got string 4"],
    ["float_id", null, "expected a number, got null"],
    ["wide", -1, "expected a Nat, a whole number from 0 to 2^53 - 1, got number -1"],
    ["wide", 1.5, "expected a Nat, a whole number from 0 to 2^53 - 1, got number 1.5"],
    ["wide", 2 ** 53, "expected a Nat, a whole number from 0 to 2^53 - 1, got number 9007199254740992"],
    ["wide", 2n, "expected a Nat, a whole number from 0 to 2^53 - 1, got bigint 2"],
  ] as const;
  for (const [name, input, message] of invalid) {
    for (const api of [fast, stock]) {
      const error = errorOf(() => api[name](input));
      expect(error).toBeInstanceOf(TypeError);
      expect(error.message).toBe(message);
    }
  }
});

test("both paths distinguish an oversized Nat answer from a Rust trap and recover", () => {
  const { default: fast, stock } = glue;
  for (const [api, other] of [[fast, stock], [stock, fast]] as const) {
    const tooBig = "the answer has a Nat above 2^53 - 1, which a JavaScript number cannot hold";
    // The result of square has its i64 sign bit set but is still a valid u64 in Rust.
    for (const call of [() => api.inc(Number.MAX_SAFE_INTEGER), () => api.square(2 ** 32 - 1)]) {
      const error = errorOf(call);
      expect(error).toBeInstanceOf(RangeError);
      expect(error.message).toBe(tooBig);
    }
    const trap = errorOf(() => api.square(2 ** 32));
    expect(trap.message).toBe("square stopped: a number was too large, the recursion too deep, or a precondition not met");
    expect(trap.cause).toBeInstanceOf(WebAssembly.RuntimeError);
    expect(other.square(12)).toBe(144);
    expect(api.square(13)).toBe(169);
  }
});

test("the actual generated default bypasses the wire ABI even when wire functions trap", async () => {
  const cut = join(dir, "cut");
  cpSync(built, cut, { recursive: true });
  const root = join(cut, "lib.rs");
  let lib = readFileSync(root, "utf8");
  const wireFunctions = [
    'fn b2r_room(words: usize) -> *mut u32 {',
    'fn b2r_answer() -> *const u32 {',
    'fn call<T: Wire>(f: impl FnOnce(&mut Words) -> T) -> usize {',
  ];
  for (const start of wireFunctions) {
    if (!lib.includes(start)) throw new Error(`cannot poison the wire entry ${start}`);
    lib = lib.replace(start, `${start}\n    panic!("wire disabled");`);
  }
  writeFileSync(root, lib);
  await buildWasm(cut);
  const { default: fast, stock }: Glue = await import(join(cut, "index.js"));
  expect(fast.wide(2 ** 32 + 1)).toBe(2 ** 32 + 1);
  expect(errorOf(() => stock.wide(-1))).toBeInstanceOf(TypeError);
  expect(errorOf(() => stock.wide(2 ** 32 + 1)).cause).toBeInstanceOf(WebAssembly.RuntimeError);
  expect(fast.flip(false)).toBe(true);
  expect(fast.uword(-1)).toBe(4294967295);
  expect(Object.is(fast.float_id(-0), -0)).toBe(true);
  expect(errorOf(() => fast.character("水")).cause).toBeInstanceOf(WebAssembly.RuntimeError);
  expect(errorOf(() => fast.proved(0, null)).cause).toBeInstanceOf(WebAssembly.RuntimeError);
}, 60_000);

test("a module with a GPU-marked call keeps all its exports on the wire ABI", async () => {
  const folder = await translate("marked", `import Base

def bump(x: U32) -> U32:
  U32.add(x, 1)

def marked(x: U32) -> U32:
  bump!(x)
`);
  const wasm = await WebAssembly.compile(readFileSync(join(folder, "index.wasm")));
  const symbols = WebAssembly.Module.exports(wasm).map((entry) => entry.name);
  expect(symbols.filter((symbol) => symbol.startsWith("b2r_scalar"))).toEqual([]);
  const api = await import(join(folder, "index.js"));
  expect(api.default.marked(41)).toBe(42);
  expect(api.stock.marked(41)).toBe(42);
}, 60_000);
