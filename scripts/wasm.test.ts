// Build a module with --wasm and call it from JavaScript. This needs rustc and its
// wasm32-unknown-unknown target. differential.ts --wasm compares answers with Bend;
// here is what those inputs do not reach.
import { afterAll, beforeAll, expect, test } from "bun:test";
import { existsSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const SOURCE = `import Base

def square(+n: Nat) -> Nat:
  Nat.mul(n, n)

def same(xs: List<&2, Nat>) -> List<&2, Nat>:
  xs

def join(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      ys
    case x <> rest:
      x <> join(rest, ys)

def echo(s: String) -> String:
  s

def lopsided(a: Array<Nat>) -> Array<Nat>:
  ANode{ALeaf{1n}, a}

def add3(a: U32, b: U32, c: U32) -> U32:
  (a + b + c : U32)
`;

type List = { readonly $: "Nil" } | { readonly $: "Con"; readonly head: number; readonly tail: List };
interface Module {
  readonly square: (n: number) => number;
  readonly same: (xs: unknown) => List;
  readonly join: (xs: List, ys: List) => List;
  readonly echo: (s: string) => string;
  readonly lopsided: (a: readonly number[]) => readonly number[];
  readonly add3: (a: number, b: number, c?: number) => unknown;
}

const numbers = (length: number): List => {
  let list: List = { $: "Nil" };
  for (let i = 0; i < length; i++) list = { $: "Con", head: i, tail: list };
  return list;
};

const dir = mkdtempSync(join(tmpdir(), "b2r-wasm-"));
const translate = async (out: string, env: Record<string, string> = {}, ...more: string[]) => {
  const child = Bun.spawn([process.execPath, join(import.meta.dir, "../src/cli.ts"), "--structural", "--wasm",
    "--kernel", join(dir, "kernel.bend"), "--out", join(dir, out), ...more],
  { env: { ...process.env, ...env }, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  const [errors, code] = await Promise.all([new Response(child.stderr).text(), child.exited]);
  return { code, errors };
};
let K: Module;

beforeAll(async () => {
  writeFileSync(join(dir, "kernel.bend"), SOURCE);
  const { code, errors } = await translate("built");
  if (code !== 0) throw new Error(errors);
  K = (await import(join(dir, "built/wasm/index.js"))).default;
}, 60_000);
afterAll(() => rmSync(dir, { recursive: true, force: true }));

test("stops at a product above 2^64 instead of giving a wrong one, and then goes on", () => {
  expect(() => K.square(2 ** 40)).toThrow("square stopped");
  expect(K.square(12)).toBe(144);
});

test("goes on after recursions that were too deep", () => {
  // Each leaves the stack pointer where it stopped, so a second or third would break the instance for good.
  for (let i = 0; i < 5; i++) expect(() => K.join(numbers(300_000), numbers(1))).toThrow("join stopped");
  expect(K.join(numbers(1), numbers(1))).toEqual({ $: "Con", head: 0, tail: numbers(1) });
});

test("carries a Nat that needs more than 32 bits", () => {
  const list: List = { $: "Con", head: 2 ** 53 - 1, tail: { $: "Nil" } };
  expect(K.same(list)).toEqual(list);
});

test("refuses an answer that a JavaScript number cannot hold", () => {
  expect(() => K.square(2 ** 27 + 1)).toThrow(RangeError);
});

test("carries a list that is longer than the stack is deep", () => {
  const length = 300_000;
  let seen = 0;
  for (let rest = K.same(numbers(length)); rest.$ === "Con"; rest = rest.tail) {
    if (rest.head !== length - 1 - seen) throw new Error(`item ${seen} is ${rest.head}`);
    seen++;
  }
  expect(seen).toBe(length);
});

test("replaces half a surrogate pair, as Bend does", () => {
  expect(K.echo("水\ud800🦀")).toBe("水\ufffd🦀");
});

test("refuses an array that is no longer divided in halves", () => {
  expect(K.lopsided([2])).toEqual([1, 2]);
  expect(() => K.lopsided([2, 3])).toThrow("halves differ");
  expect(() => K.lopsided([2, 3, 4])).toThrow(TypeError);
});

test("refuses a value of another type", () => {
  expect(() => K.same({ $: "Cons", head: 1, tail: { $: "Nil" } })).toThrow("expected ListNat (Nil, Con)");
  expect(() => K.same({ $: "Con", head: -1, tail: { $: "Nil" } })).toThrow("expected a Nat");
});

test("takes arguments some at a time", () => {
  const rest = K.add3(1, 2);
  if (typeof rest !== "function") throw new Error("not a function");
  expect(rest(3)).toBe(6);
});

test("writes nothing without a Rust compiler", async () => {
  const { code, errors } = await translate("none", { RUSTC: join(dir, "no-rustc") });
  expect(code).toBe(1);
  expect(errors).toContain("rustup");
  expect(existsSync(join(dir, "none"))).toBe(false);
});

test("--check compares the sources without compiling them", async () => {
  expect(await translate("built", { RUSTC: join(dir, "no-rustc") }, "--check")).toEqual({ code: 0, errors: "" });
  writeFileSync(join(dir, "built/wasm/index.js"), "");
  expect((await translate("built", {}, "--check")).errors).toContain("wasm/index.js");
});
