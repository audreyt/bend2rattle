// not Bend: b2r's own TS harness runs the CLI and replays a forged Bend proof.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkSpecCore } from "./spec.ts";

const kernel = `import Base

type Step is Data:
  Go{}
  Stop{}
def Proof(s: Step) -> Data:
  match s:
    case Go{}:
      Bool
    case Stop{}:
      Bool
def proof(s: Step) -> Proof(s):
  match s:
    case Go{}:
      True{}
    case Stop{}:
      False{}
def probe(s: Step) -> Proof(s):
  proof(s)
`;

function emit(source: string, strict = false) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-uniform-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const path = join(dir, "kernel.bend");
  const crate = join(dir, "crate");
  writeFileSync(path, source);
  const result = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    ...(strict ? ["--read-back", "--require-core"] : []), "--kernel", path, "--out", crate,
  ], { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 20_000 });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  return { dir, path, crate, stdout: result.stdout.toString() };
}

test("one type in every case: core ties both the case split and its forwarder to the indexed source", () => {
  const { crate, stdout } = emit(kernel, true);
  expect(stdout).toContain("CHECKED proof_2: core");
  expect(stdout).toContain("CHECKED probe: core");
  expect(stdout).toContain("core=2 reader=0 outside=0 unread=0");
  const back = readFileSync(join(crate, "roundtrip/Back.bend"), "utf8");
  for (const name of ["proof_2", "probe"]) {
    expect(back).toContain(`law recover_uniform_${name}:`);
    expect(back).toContain(`law mean_${name}:`);
  }
});

test("the same result type does not license exchanging the two answers", async () => {
  const flipped = kernel.replace("True{}", "False{}").replace("Stop{}:\n      False{}", "Stop{}:\n      True{}");
  const { dir, crate } = emit(flipped);
  const original = join(dir, "original.bend");
  writeFileSync(original, kernel);
  const report = await roundtrip(await compiler(), original, crate);
  expect(report.unread).toContainEqual({ name: "proof_2", reason: expect.stringMatching(/Bend rejected back_proof_2_/) });
  expect(report.confirmed).toBe(0);
});

test("a Bool candidate needs the same type at the third constructor too", async () => {
  const three = `import Base

type Mode is Data:
  Idle{}
  Pending{}
  ReadyNow{}
def Answer(m: Mode) -> Data:
  match m:
    case Idle{}: Bool
    case Pending{}: Bool
    case ReadyNow{}: Bool
def active(m: Mode) -> Answer(m):
  match m:
    case Idle{}: False{}
    case Pending{}: True{}
    case ReadyNow{}: False{}
`;
  const { crate, dir, stdout } = emit(three, true);
  expect(stdout).toContain("core=1 reader=0 outside=0 unread=0");
  const original = join(dir, "different.bend");
  writeFileSync(original, three.replace("ReadyNow{}: Bool", "ReadyNow{}: Nat").replace("ReadyNow{}: False{}", "ReadyNow{}: 0n"));
  const engine = await compiler();
  const report = await checkSpecCore(engine, original, crate);
  expect(report.checked).toEqual([]);
  expect(report.errors).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.fallback.some(p => p.reason.includes("dependent result type"))).toBe(true);
  const replay = await roundtrip(engine, original, crate);
  expect(replay.unread.length).toBeGreaterThan(0);
  expect(replay.checkedBy?.active).toBeUndefined();
});

test("Bend rejects an adapter that reads the other index even with all back equations unchanged", async () => {
  const { path, crate } = emit(kernel, true);
  const work = join(crate, "roundtrip");
  const back = readFileSync(join(work, "Back.bend"), "utf8");
  const wrong = back.replace("case K.Go{}: K.proof(K.Go{})", "case K.Go{}: K.proof(K.Stop{})");
  expect(wrong).not.toBe(back);
  const forged = join(work, "Forged.bend");
  writeFileSync(forged, wrong);
  await expect(new Source(await compiler(), path).checkFile(forged)).rejects.toThrow(/recover_uniform_proof_2/);
});

test("the forwarding meaning proof detects a table call that always passes Stop", async () => {
  const { path, crate } = emit(kernel, true);
  const work = join(crate, "roundtrip");
  const back = readFileSync(join(work, "Back.bend"), "utf8");
  // Change only the evaluator entry. Leave the source tie and back laws intact.
  const wrong = back.replace(": Ok{Boo{}, uniform_proof_2(a0)}", ": Ok{Boo{}, uniform_proof_2(K.Stop{})}");
  expect(wrong).not.toBe(back);
  const forged = join(work, "Forged.bend");
  writeFileSync(forged, wrong);
  await expect(new Source(await compiler(), path).checkFile(forged)).rejects.toThrow(/mean_probe/);
});
