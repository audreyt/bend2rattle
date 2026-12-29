// not Bend: b2r's own integration harness; the effects core checks the Bend laws.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";

const kernel = `import Base

def first(a: Array<(U32 -> U32)>, n: U32) -> U32:
  match a:
    case ALeaf{f}:
      f(n)
    case ANode{l, r}:
      first(l, n)
def probe(x: U32, n: U32) -> U32:
  first(ALeaf{y => U32.add(x, y)}, n)
`;

function emit(candidate: string) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-array-closure-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const source = join(dir, "source.bend");
  const input = join(dir, "candidate.bend");
  const crate = join(dir, "crate");
  writeFileSync(source, kernel);
  writeFileSync(input, candidate);
  const result = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", ...(candidate === kernel ? ["--read-back", "--require-core"] : []),
    "--kernel", input, "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 12_000 });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  return { source, crate, workDir: join(dir, "work") };
}

test("core checks the stored wrapping adder, both array arms and its caller", async () => {
  const { source, crate, workDir } = emit(kernel);
  const engine = await compiler();
  const result = await checkEffectsCore(engine, source, crate, { workDir });
  expect(result.errors).toEqual([]);
  expect(result.outside).toEqual([]);
  expect(result.fallback).toEqual([]);
  expect(result.wholeFileChecked).toBe(true);
  expect(result.checked).toContain("apply_FnU32ToU32");
  expect(result.checked).toContain("first");
  expect(result.checked).toContain("probe");
  expect(result.equations).toBe(3);

  // Keep the honest spec and hints. Bend itself must notice a faulty decoder.
  const proof = readFileSync(join(workDir, "EffectsCore.bend"), "utf8");
  const replay = new Source(engine, source);
  for (const [wrong, law] of [
    [proof.replace("U32.add(B.u32_from_bin(x), y)", "U32.mul(B.u32_from_bin(x), y)"), "mean_apply_FnU32ToU32"],
    [proof.replace(/ANode\{(dec_\w+)\(l\), \1\(r\)\}/, "ANode{$1(r), $1(l)}"), "mean_first"],
  ] as const) {
    expect(wrong).not.toBe(proof);
    const path = join(workDir, "Changed.bend");
    writeFileSync(path, wrong);
    await expect(replay.checkFile(path)).rejects.toThrow(new RegExp(law));
  }
}, 30_000);

// The wrapper only constructs a leaf: testing its answer cannot see a wrong subtree.
for (const [fault, changed, owner] of [
  ["right subtree", kernel.replace("first(l, n)", "first(r, n)"), "first"],
  ["wrong capture", kernel.replace("x: U32, n:", "x: U32, +n:").replace("add(x, y)", "add(n, y)"), "probe"],
  ["wrong dispatch", kernel.replace("U32.add", "U32.mul"), "probe"],
] as const) {
  test(`read-back rejects a well-formed translation with ${fault}`, async () => {
    const { source, crate } = emit(changed);
    const report = await roundtrip(await compiler(), source, crate);
    expect(report.unread.some(row => row.name === owner || row.name.startsWith(`back_${owner}_`))).toBe(true);
    expect(report.checkedBy?.[owner]).toBeUndefined();
  });
}
