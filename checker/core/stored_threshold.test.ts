// not Bend: test IO translates a temporary crate and replays Bend proofs against isolated mutations.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";

const engine = await compiler();

function fixture() {
  const root = mkdtempSync(join(tmpdir(), "b2r-stored-threshold-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "probe.bend");
  const crate = join(root, "crate");
  writeFileSync(kernel, `import Base

type Job is Type:
  Run{task: IO(Nat)}
def make(s: String) -> Job:
  Run{do IO<Nat>:
    IO.print(s)
    IO.now()}
def check(job: Job, n: Nat) -> IO(Bool):
  match job:
    case Run{task}:
      do IO<Bool>:
        t : Nat <- task
        return Nat.is_lt(t, n)
def probe(s: String, n: Nat) -> IO(Bool):
  check(make(s), n)
`);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--kernel", kernel, "--crate-name", "roundtrip", "--out", crate],
  { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { kernel, crate };
}

test("stored print + clock returns the Nat itself, then a Bool under the captured threshold", async () => {
  const { kernel, crate } = fixture();
  const report = await roundtrip(engine, kernel, crate);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.fallback ?? []).toEqual([]);
  expect(report.checkedBy).toEqual({ make: "core", probe: "core" });
  expect(report.expanded).toContainEqual({ name: "K.check", reason: "uses covered by K.probe" });
  expect(report.confirmed).toBe(2);
  expect(report.equations).toBe(2);
  const dir = join(crate, "roundtrip");
  const proof = readFileSync(join(dir, "Back.bend"), "utf8");
  const replay = join(dir, "Replay.bend");
  writeFileSync(replay, proof + `
law saved_task:
  for +s: String
  {dec_Val_Job(run(d_make(), "make", [Ok{T_Text{}, enc_Text(s)}])) == Some{K.Run{(r => k => IO.print(s)(r, u => IO.now()(r, t => k(t))))}} : Maybe<&1, K.Job>}
def saved_task(s):
  mean_make(s)

law task_result:
  for +s: String
  {dec_StepNat(7n, run(d_start_IONat(), "start_IONat", [Ok{T_IONat{}, M_IONat1{enc_Text(s)}}])) == IO.print(s)(Maybe<&1, Nat>, u => IO.now()(Maybe<&1, Nat>, t => Emit{Some{t}})) : IO.OP<Maybe<&1, Nat>>}
def task_result(s):
  %dec_enc_Text(s) : {dec_StepNat(7n, run(d_start_IONat(), "start_IONat", [Ok{T_IONat{}, M_IONat1{enc_Text(s)}}])) == IO.print(_)(Maybe<&1, Nat>, u => IO.now()(Maybe<&1, Nat>, t => Emit{Some{t}})) : IO.OP<Maybe<&1, Nat>>}
  mean_start_IONat_IONat1(s)

law caller_result:
  for +s: String
  for +n: Nat
  {dec_StepBool(7n, run(d_probe(), "probe", [Ok{Num{}, n}, Ok{T_Text{}, enc_Text(s)}])) == IO.print(s)(Maybe<&1, Bool>, u => IO.now()(Maybe<&1, Bool>, t => Emit{Some{Nat.is_lt(t, n)}})) : IO.OP<Maybe<&1, Bool>>}
def caller_result(s, n):
  mean_probe(s, n)

law resumed_clock:
  for +n: Nat
  for +t: Nat
  {dec_StepBool(7n, run(d_resume_AfterNatInBool(), "resume_AfterNatInBool", [Ok{Num{}, t}, Ok{T_AfterNatInBool{}, M_AfterNatInBool0{M_FramesNatInBool0{n}, M_AfterNatInNat0{}}}])) == Emit{Some{Nat.is_lt(t, n)}} : IO.OP<Maybe<&1, Bool>>}
def resumed_clock(n, t):
  {==}
`);
  const book = await new Source(engine, kernel).checkFile(replay);
  expect(book.hols).toBe(0);
  expect(Object.keys(book.tlds)).toEqual(expect.arrayContaining([
    "saved_task", "task_result", "caller_result", "resumed_clock",
    "threshold_inner_unit", "threshold_inner_time", "threshold_outer_unit", "threshold_outer_time",
    "threshold_bind_emit", "threshold_bind_print", "threshold_bind_now", "threshold_bind_halt", "threshold_bind_exit",
    "mean_resume_FramesNatInBool",
  ]));

  // Change the evaluator only. The AST, captures, source and reader still agree.
  const lost = proof.replace(/case BindTime\{a, t, k\}: [^\n]+/, line => line.replace("Ok{Num{}, t}", "Ok{Num{}, 0n}"));
  expect(lost).not.toBe(proof);
  writeFileSync(replay, lost);
  await expect(new Source(engine, kernel).checkFile(replay)).rejects.toThrow(/Location: threshold_(force_time|bool_trace)\b/);
}, 30_000);

// The entry program never exits or halts. Leave its spec and the raw
// forwarding equations untouched and change just one outer observation.
for (const [label, before, after, reason] of [
  ["exit code", "M_ExitBool{c}}:\n      Exit{U32.from_nat(c)}",
    "M_ExitBool{c}}:\n      Exit{U32.from_nat(0n)}", /Location: threshold_decode_exit\b/],
  ["halt message", "M_HaltBool{c, m}}:\n      Halt{U32.from_nat(c), dec_Text(m)}",
    "M_HaltBool{c, m}}:\n      Halt{U32.from_nat(c), SNil{}}", /Location: threshold_decode_halt\b/],
  ["delayed threshold", "Ok{TC_bind_NatInBool{}, BindTime{a, t, k}}",
    "Ok{TC_bind_NatInBool{}, BindTime{a, t, M_FramesNatInBool0{0n}}}", /Location: threshold_outer_time\b/],
] as const) {
  test(`stored threshold detects a lost ${label} in the decoder`, async () => {
    const { kernel, crate } = fixture();
    const report = await roundtrip(engine, kernel, crate);
    expect(report.checkedBy).toEqual({ make: "core", probe: "core" });
    expect(report.unread).toEqual([]);
    const dir = join(crate, "roundtrip");
    const original = readFileSync(join(dir, "Back.bend"), "utf8");
    expect(original.split(before)).toHaveLength(2);
    const replay = join(dir, "Wrong.bend");
    writeFileSync(replay, original.replace(before, after));
    await expect(new Source(engine, kernel).checkFile(replay).then(() => undefined)).rejects.toThrow(reason);
  }, 30_000);
}

for (const [label, before, after, reason] of [
  // None of these substitutions changes what the reader sees at the end.
  ["invented Unit", "resume_AfterUnitInNat (next_2) (b2r_answer)", "resume_AfterUnitInNat (next_2) (MkUnit)", /Location: threshold_outer_unit\b/],
  ["invented clock continuation", "AfterNatInBool0 (b2r_stack) (next)", "AfterNatInBool0 (b2r_stack) (AfterNatInNat0)", /Location: threshold_bind_now\b/],
  // The local task never takes Exit, but bind must forward its code anyway.
  ["lost exit code", "ExitBool (code_2)", "ExitBool (0)", /changed forwarding of ExitNat/],
] as const) {
  test(`stored threshold rejects ${label}`, async () => {
    const { kernel, crate } = fixture();
    const path = join(crate, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    expect(original.split(before)).toHaveLength(2);
    writeFileSync(path, original.replace(before, after));
    const result = await checkEffectsCore(engine, kernel, crate);
    expect(result.checked).toEqual([]);
    expect(result.fallback).toEqual([]);
    expect(result.outside).toEqual([]);
    expect(result.errors).toHaveLength(1);
    expect(result.errors[0]!.reason).toMatch(reason);
  }, 30_000);
}

for (const [label, before, after, owner] of [
  ["lost stored result", "EmitNat (b2r_answer)", "EmitNat (0)", "make"], // t = 1, before any frame
  ["inclusive threshold", "ltb (b2r_answer) (n)", "leb (b2r_answer) (n)", "probe"], // t = n
  ["lost clock reply", "resume_AfterNatInNat (next) (b2r_answer)", "resume_AfterNatInNat (next) (0)", "probe"], // t = n = 1
  ["lost threshold", "FramesNatInBool0 (n)", "FramesNatInBool0 (0)", "probe"], // t = 0, n = 1
] as const) {
  test(`stored threshold gives no caller or inlining credit for ${label}`, async () => {
    const { kernel, crate } = fixture();
    const path = join(crate, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    expect(original.split(before)).toHaveLength(2);
    writeFileSync(path, original.replace(before, after));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.map(p => p.name)).toContain(owner);
    expect(bad.unread.map(p => p.name)).toContain("K.check");
    expect(bad.checkedBy?.probe).toBeUndefined();
    expect(bad.confirmed).toBe(0);
    expect(bad.fallback ?? []).toEqual([]);
    expect(bad.outside).toEqual([]);
  }, 30_000);
}
