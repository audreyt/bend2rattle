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
