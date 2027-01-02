import { expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { emitRattleCrate } from "./emit_rattle.ts";
import { extractIrModule } from "./ir.ts";
import { loadVerifiedBendBundle } from "./loader.ts";
import { wasmModule } from "./wasm.ts";

const compilerLockPath = join(import.meta.dir, "../bend-compiler.lock.json");

async function translate(source: string) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-wasm-"));
  try {
    const kernelPath = join(dir, "kernel.bend");
    writeFileSync(kernelPath, `import Base\n\n${source}\n`);
    const bundle = await loadVerifiedBendBundle({ compilerLockPath, kernelPath, structural: true });
    const ir = extractIrModule(bundle, { structural: true });
    const { files } = emitRattleCrate(bundle, ir, { crateName: "tiny" });
    return wasmModule(bundle, ir, files.find((f) => f.relPath === "src/kernel.rt")!.content);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("leaves out what JavaScript cannot call, and says why", async () => {
  const { exported, leftOut } = await translate(
    "def plain(n: Nat) -> Nat:\n  n\n" +
    "def takes(f: Nat -> Nat, n: Nat) -> Nat:\n  f(n)\n" +
    "def hello() -> IO(Unit):\n  IO.print(\"hi\")\n" +
    "def same_file(f: File) -> File:\n  f");
  expect(exported).toEqual(["plain"]);
  expect(new Map(leftOut.map((d) => [d.name, d.reason]))).toEqual(new Map([
    ["takes", "it takes or returns a function"],
    ["hello", "it is a program in IO"],
    ["same_file", "it has a File, which only a host can make"],
  ]));
});

test("declares texts, arrays, proofs and the arguments past the arity as JavaScript sees them", async () => {
  const { files } = await translate(
    "type Card is Data:\n  Card{name: String, age: U32}\n" +
    "def older(c: Card) -> Card:\n  match c:\n    case Card{name, age}:\n      Card{name, (age + 1 : U32)}\n" +
    "def first(a: Array<U32>) -> Array<U32>:\n  a\n" +
    "def zero(+n: Nat, e: {n == 0n : Nat}) -> Nat:\n  n\n" +
    "def adder(k: Nat) -> Nat -> Nat:\n  x => Nat.add(x, k)");
  const types = files.find((f) => f.relPath === "wasm/index.d.ts")!.content;
  expect(types).toContain('{ readonly $: "Card"; readonly "name": string; readonly "age": number }');
  expect(types).toContain('"older": (a0: Card) => Card;');
  expect(types).toContain('"first": (a0: readonly (number)[]) => readonly (number)[];');
  expect(types).toContain('"zero": (a0: number, a1: null) => number;');
  expect(types).toContain('"adder": (a0: number) => (a1: number) => number;');
});

test("escapes user names that collide with writer or glue identifiers", async () => {
  const { files } = await translate(
    "type Later is Data:\n  Later{x: U32}\n" +
    "type Async is Data:\n  Async{x: U32}\n" +
    "type GpuOptions is Data:\n  GpuOptions{x: U32}\n" +
    "type Promise is Data:\n  Promise{x: U32}\n" +
    "type AbortSignal is Data:\n  AbortSignal{x: U32}\n" +
    "type B2r_box is Data:\n  B2r_box{b2r_v: U32}\n" +
    "def wants(+b2r_gpu0: U32, +b2r_local0: U32, +b2r_items: U32, +b2r_loop0: U32, +b2r_unused: U32, +rt_list_get_nat: U32) -> U32:\n" +
    "  U32.add(U32.add(b2r_gpu0, b2r_local0), U32.add(U32.add(b2r_items, b2r_loop0), U32.add(b2r_unused, rt_list_get_nat)))\n" +
    "def ask(x: U32) -> U32:\n  U32.add(x, 1)\n" +
    "def bang(x: U32) -> U32:\n  U32.add(x, 2)\n" +
    "def unfit(x: U32) -> U32:\n  U32.add(x, 3)\n" +
    "def kernel(x: U32) -> U32:\n  U32.add(x, 4)\n" +
    "def probe(a: Later, b: Async, c: GpuOptions, d: Promise, e: AbortSignal, f: B2r_box, +x: U32) -> U32:\n" +
    "  U32.add(wants!(x, x, x, x, x, x), U32.add(ask!(x), U32.add(bang!(x), U32.add(unfit!(x), kernel!(x)))))");
  const lib = files.find((f) => f.relPath === "wasm/lib.rs")!.content;
  const kernelRs = files.find((f) => f.relPath === "wasm/kernel.rs")!.content;
  const dts = files.find((f) => f.relPath === "wasm/index.d.ts")!.content;
  expect(lib).not.toContain("use super::*;");
  expect(lib).toContain("super::ask(");
  expect(lib).toContain("super::kernel::ask(");
  expect(kernelRs).toContain("b_b2r_gpu0");
  expect(kernelRs).toContain("b_b2r_local0");
  expect(kernelRs).toContain("b_b2r_items");
  expect(kernelRs).toContain("b_rt_list_get_nat");
  expect(dts).toContain("export type OwnGpuOptions =");
  expect(dts).toContain("export type OwnPromise =");
  expect(dts).toContain("export type OwnAbortSignal =");
  expect(dts).toContain("export type OwnB2r_box =");
  expect(dts).toContain("type b2r_Later<F>");
  expect(dts).toContain("type b2r_Async =");
});

test("passes recursive values through the shared array heap without shadowing the Wasm helpers", async () => {
  const { files, kernels } = await translate(`type Rows is Type:
  Stop{}
  Row{a: Array<U32>, rest: Rows}

def ask(xs: Rows) -> Rows:
  xs

def alias(p: Array<U32> & Array<U32>) -> Rows:
  (a, b) = p
  ask!(Row{a, Row{b, Stop{}}})

def probe(a: Array<U32>) -> Rows:
  alias(Array.fork(U32, a))`);
  expect(kernels).toEqual([{ fn: "ask" }]);
  const lib = files.find((f) => f.relPath === "wasm/lib.rs")?.content;
  expect(lib).toContain("super::Shelf::new(cells)");
  expect(lib).toContain("crate::lay_in_Rows(&**f1, shelf, &mut fw)");
  expect(lib).toContain("crate::pick_in_Rows(&node[2..], shelf)");
  expect(lib).toContain("super::kernel::ask");
});

test("renames user types that collide with Rust prelude, primitives, or support code", async () => {
  const prelude = [
    "Copy", "Send", "Sized", "Sync", "Unpin", "Drop",
    "Fn", "FnMut", "FnOnce", "AsyncFn", "AsyncFnMut", "AsyncFnOnce",
    "Box", "ToOwned", "Clone", "PartialEq", "PartialOrd", "Eq", "Ord",
    "AsRef", "AsMut", "Into", "From", "Default",
    "Iterator", "Extend", "IntoIterator", "DoubleEndedIterator", "ExactSizeIterator",
    "Option", "ToString", "Vec", "TryFrom", "TryInto", "FromIterator",
    "Future", "IntoFuture",
    "bool", "char", "str", "i8", "i16", "i32", "i64", "i128", "isize",
    "u8", "u16", "u32", "u64", "u128", "usize", "f32", "f64",
    "std", "core", "alloc",
    "Self", "Model", "Infallible", "MaybeNan", "FloatCast",
  ];
  const types = prelude.map((n, i) => `type ${n} is Data:\n  C${i}{x: Nat}\ndef get${i}(p: ${n}) -> Nat:\n  match p:\n    case C${i}{x}: x`).join("\n");
  const { files } = await translate(types);
  const kernelRs = files.find((f) => f.relPath === "wasm/kernel.rs")!.content;
  for (const n of prelude) {
    expect(kernelRs).not.toMatch(new RegExp(`^pub struct ${n} \\{`, "m"));
  }
});

test("keeps user types named like the glue's own, which stands outside the kernel module", async () => {
  const names = ["Wire", "Flat", "Words", "Shelf", "Place"];
  const { files } = await translate(names.map((n, i) =>
    `type ${n} is Data:\n  Here${i}{}\n  There${i}{x: Nat}\ndef turn${i}(p: ${n}) -> ${n}:\n  p`).join("\n"));
  const text = (path: string) => files.find((f) => f.relPath === path)!.content;
  for (const [i, n] of names.entries()) {
    expect(text("wasm/kernel.rs")).toMatch(new RegExp(`^pub enum ${n} \\{`, "m"));
    expect(text("wasm/kernel.rs")).toContain(`pub fn turn${i}(p: ${n}) -> ${n}`);
    expect(text("wasm/lib.rs")).toContain(`impl Wire for kernel::${n} {`);
  }
});

test("a constructor named Flat makes room for the variant of a flat list", async () => {
  const { files } = await translate("type Chain is Data:\n  Stop{}\n  Flat{x: U32, more: Chain}\ndef keep(c: Chain) -> Chain:\n  c");
  const kernel = files.find((f) => f.relPath === "wasm/kernel.rs")!.content;
  expect(kernel).toContain("MkFlat(");
  expect(kernel).not.toMatch(/^    Flat\(u32/m);
});
