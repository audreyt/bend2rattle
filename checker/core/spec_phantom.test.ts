// not Bend: b2r's own CLI fixture and mutation harness; Bend checks the generated laws.
import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkSpecCore } from "./spec.ts";

const engine = await compiler();
const library = `import Base
type Box<-n: Nat> is Data:
  Box{x: Nat}
def get(-n: Nat, b: Box<n>) -> Nat:
  match b:
    case Box{x}: x
def bits(-n: Nat, w: Word(n)) -> Word(n):
  w
def apply(f: Box<1n> -> Nat, b: Box<1n>) -> Nat:
  f(b)
`;
const program = `def from_bits(w: Word(32n)) -> U32:
  U32{H.bits(32n, w)}
def probe(b: H.Box<1n>, pick: Bool, x: U32) -> Nat:
  match x:
    case U32{w}:
      f = Bool.pick(H.Box<1n> -> Nat, pick, y => H.get(1n, y), y => Nat.add(H.get(1n, y), 1n))
      Nat.add(H.apply(f, b), U32.to_nat(from_bits(w)))
`;

async function fixture(body: string, check: (kernel: string, dir: string) => Promise<void>) {
  const root = mkdtempSync(join(tmpdir(), "spec-phantom-"));
  try {
    const kernel = join(root, "kernel.bend");
    const dir = join(root, "crate");
    writeFileSync(join(root, "helper.bend"), library);
    writeFileSync(kernel, `import Base\n\nimport ./helper.bend as H\n${body}`);
    const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
      "--kernel", kernel, "--crate-name", "phantom", "--out", dir], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
    expect(made.exitCode, made.stderr.toString()).toBe(0);
    await check(kernel, dir);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

// For every n and payload x, the table AND the emitted get equation must
// return x. At the call site both flags retain the word; only false adds one.
test("opened library call inside U32 and closure has core meanings for both paths", async () => {
  await fixture(program, async (kernel, dir) => {
    const report = await roundtrip(engine, kernel, dir);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.fallback ?? []).toEqual([]);
    expect(report.checkedBy).toEqual({ helper_bits: "core", from_bits: "core", helper_get: "core", probe: "core" });
    expect(report.confirmed).toBe(report.equations);
    expect(report.confirmed).toBe(5);
  });
}, 30_000);

test("a different literal still requires a payload-preserving table for every index", async () => {
  await fixture(`def read_box(b: H.Box<7n>) -> Nat:
  H.get(7n, b)
`, async (kernel, dir) => {
    const work = join(dir, "proof");
    const result = await checkSpecCore(engine, kernel, dir, { workDir: work });
    expect(result.errors).toEqual([]);
    expect(result.outside).toEqual([]);
    expect(result.fallback).toEqual([]);
    expect(result.wholeFileChecked).toBe(true);
    expect(result.checked.toSorted()).toEqual(["helper_get", "read_box"]);
    if (!result.proofFile) throw new Error("missing checked proof");
    const proof = readFileSync(result.proofFile, "utf8");
    const forged = proof.replace(/(def reindex_helper_get\(.*\n +match .*\n +case .*: [\w.]+\{)payload\}/,
      (_, prefix: string) => `${prefix}0n}`);
    expect(forged).not.toBe(proof);
    const copy = join(work, "Forged.bend");
    writeFileSync(copy, forged);
    await expect(new Source(engine, kernel).checkFile(copy)).rejects.toThrow(/call_index_helper_get/);
  });
}, 30_000);

test("a changed callback, projection or word conversion fails its own Bend equation", async () => {
  await fixture(program, async (kernel, dir) => {
    const path = join(dir, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    for (const [name, equation, changed] of [
      ["probe", "back_probe_2", original.replace(/^(probe .+? = .*?false ↦ .*?\+ )\(1\)/m, "$1(2)")],
      ["helper_get", "back_helper_get_1", original.replace(/^(helper_get .+? =) .+$/m, "$1 0")],
      ["from_bits", "back_from_bits_1", original.replace(/^(from_bits .+? =) .+$/m, "$1 0")],
    ] as const) {
      expect(changed, name).not.toBe(original);
      writeFileSync(path, changed);
      const bad = await roundtrip(engine, kernel, dir);
      expect(bad.confirmed).toBe(0);
      expect(bad.unread).toContainEqual({ name, reason: expect.stringContaining(`Bend rejected ${equation}:`) });
    }
  });
}, 30_000);

test("the selected callback's overflow test must describe the same addition", async () => {
  await fixture(program, async (kernel, dir) => {
    const path = join(dir, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    const changed = original.replace(/^(probe_fits .+? = .*?false ↦ .*?\+ )\(1\)/m, "$1(2)");
    expect(changed).not.toBe(original);
    writeFileSync(path, changed);
    const bad = await checkSpecCore(engine, kernel, dir);
    expect(bad.wholeFileChecked).toBe(false);
    expect(bad.checked).toEqual([]);
    expect(bad.errors).toContainEqual({ name: "core", reason: expect.stringContaining("file_guards_ok") });
  });
}, 30_000);

test("two distinct source indices do not authorize a monomorphic call table", async () => {
  await fixture(`def one(b: H.Box<1n>) -> Nat:
  H.get(1n, b)
def two(b: H.Box<2n>) -> Nat:
  H.get(2n, b)
`, async (kernel, dir) => {
    const result = await checkSpecCore(engine, kernel, dir);
    expect(result.errors).toEqual([]);
    expect(result.checked).toEqual([]);
    expect(result.fallback).toContainEqual({ name: "helper_get", reason: "called fn helper_get has free erased/proof param" });
  });
}, 30_000);
