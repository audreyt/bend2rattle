// What the WebAssembly kernel says about arrays, without compiling it.
// scripts/wasm.test.ts runs such a module, and differential.ts --wasm compares it with Bend.
import { expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { emitRattleCrate } from "./emit_rattle.ts";
import { extractIrModule } from "./ir.ts";
import { loadVerifiedBendBundle } from "./loader.ts";
import { wasmModule } from "./wasm.ts";

const compilerLockPath = join(import.meta.dir, "../bend-compiler.lock.json");

/** The kernel that Rattle reads, and the one of the WebAssembly crate. */
async function kernels(source: string) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-arrays-"));
  try {
    const kernelPath = join(dir, "kernel.bend");
    writeFileSync(kernelPath, `import Base\n\n${source}\n`);
    const bundle = await loadVerifiedBendBundle({ compilerLockPath, kernelPath, structural: true });
    const ir = extractIrModule(bundle, { structural: true });
    const rattle = emitRattleCrate(bundle, ir, { crateName: "tiny" }).files.find((f) => f.relPath === "src/kernel.rt")!.content;
    const { files } = wasmModule(bundle, ir, rattle);
    return { rattle, wasm: files.find((f) => f.relPath === "wasm/kernel.rs")!.content, edge: files.find((f) => f.relPath === "wasm/lib.rs")!.content };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/** The functions of a kernel whose text passes this test, by name. */
const functions = (kernel: string, wanted: (text: string) => boolean): string[] =>
  [...kernel.matchAll(/^pub fn (\w+)\(.*\n\{\n[^]*?\n\}\n/gm)].filter(([text]) => wanted(text)).map(([, name]) => name!).sort();

const EVERY_OPERATION =
  "def first(r: Array<U32> & U32) -> Array<U32>:\n  (a, x) = r\n  a\n" +
  "def all(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & Array<U32>:\n" +
  "  Array.clone(U32, Array.set(U32, first(Array.swap(U32, first(Array.get(U32, first(Array.size(U32, a)), i)), i, v)), i, v))\n" +
  "def fresh(+d: Nat) -> Array<U32>:\n  Array.new(U32, d, 0)\n" +
  "def halves(a: Array<U32>) -> U32:\n  match a:\n    case ALeaf{x}:\n      x\n    case ANode{l, r}:\n      halves(l)\n" +
  "def beside(a: Array<U32>) -> Array<U32>:\n  ANode{ALeaf{1}, a}";

test("an Array is one block in the WebAssembly kernel, and a tree for Rattle", async () => {
  const { rattle, wasm, edge } = await kernels(EVERY_OPERATION);
  expect(rattle).not.toContain("Flat");
  expect(rattle).not.toContain(".open()");
  expect(wasm).toContain("    Flat(Vec<u32>),\n");
  expect(edge).toContain("Self::Flat(items) =>");
});

test("opens an array before each match on it, and builds one with leaf and node", async () => {
  const { wasm } = await kernels(EVERY_OPERATION);
  const arms = wasm.match(/^ +ArrayU32::ALeafU32\(\w+\) =>/gm) ?? [];
  expect(arms.length).toBeGreaterThan(3);
  expect(wasm.match(/\.open\(\) \{\n +ArrayU32::ALeafU32\(\w+\) =>/g)).toHaveLength(arms.length);
  // Outside of a pattern, a constructor would make a tree where a block is due.
  expect(wasm.match(/ArrayU32::A(?:Leaf|Node)U32\((?!\w+(?:, \w+)?\) =>)/g)).toBeNull();
  expect(wasm).toContain("ArrayU32::node(ArrayU32::leaf(1u32), a)");
});

test("gives the functions of Base a path on the block, and their helpers none", async () => {
  const { wasm } = await kernels(EVERY_OPERATION);
  expect(functions(wasm, (text) => /b2r_(items|length)/.test(text))).toEqual([
    "array_clone_u32", "array_get_u32", "array_new_u32", "array_set_u32", "array_size_u32", "array_swap_u32",
  ]);
});

test("refuses Array.get_unchecked on the WebAssembly array path while keeping Array.get", async () => {
  await expect(kernels(
    "def bad(a: Array<U32>, +i: U32) -> Array<U32> & U32:\n  Array.get_unchecked(U32, a, i)",
  )).rejects.toThrow(/Array\.get_unchecked/);
});

test("leaves all to the tree code if the program has a name like one of Base", async () => {
  const { wasm } = await kernels(
    "def Array.get.mine(a: Array<U32>, +i: U32) -> Array<U32> & U32:\n  Array.get(U32, a, U32.inc(i))\n" +
    "def write(a: Array<U32>, +i: U32) -> Array<U32>:\n  Array.set(U32, a, i, 7)");
  expect(functions(wasm, (text) => text.includes("b2r_items"))).toEqual([]);
  expect(wasm).toContain("    Flat(Vec<u32>),\n");
});

test("keeps an array as a tree if its items hold such arrays again", async () => {
  const { wasm, edge } = await kernels(
    "type Rose is Type:\n  Bud{n: U32}\n  Rose{kids: Array<Rose>}\n" +
    "def first(a: Array<Rose>) -> Rose:\n  match a:\n    case ALeaf{x}:\n      x\n    case ANode{l, r}:\n      first(l)\n" +
    "def write(a: Array<U32>, +i: U32) -> Array<U32>:\n  Array.set(U32, a, i, 7)");
  expect(wasm).toContain("impl ArrayU32 {");
  expect(wasm).not.toContain("impl ArrayRose {");
  expect(edge).toContain("Self::ANodeRose(Wire::get(r), Box::new(x))");
});

test("moves a shared block out of the store and back, without a copy", async () => {
  const { wasm } = await kernels(
    "def both(p: Array<U32> & Array<U32>, +i: U32) -> Array<U32> & U32:\n  (x, y) = p\n  Array.get(U32, Array.join(U32, Array.set(U32, x, i, 3), y), i)\n" +
    "def probe(a: Array<U32>, +i: U32) -> Array<U32> & U32:\n  both(Array.fork(U32, a), i)");
  const store = functions(wasm, (text) => /^pub fn (take_block|put_block|array_[sg]et_u32_with_cells)\(/.test(text));
  expect(store).toEqual(["array_get_u32_with_cells", "array_set_u32_with_cells", "put_block", "take_block"]);
  expect(functions(wasm, (text) => store.some((name) => text.startsWith(`pub fn ${name}(`)) && text.includes(".clone()"))).toEqual([]);
});
