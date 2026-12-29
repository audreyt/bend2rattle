// not Bend: b2r test glue generates a fresh crate and rechecks the Bend laws under mutation.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";

const engine = await compiler();

function fixture() {
  const root = mkdtempSync(join(tmpdir(), "b2r-stored-bind-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const crate = join(root, "crate");
  writeFileSync(kernel, `import Base

type Wrap is Type:
  Hold{x: IO(Unit)}
def make(s: String) -> Wrap:
  Hold{IO.print(s)}
def run(w: Wrap) -> IO(Unit):
  match w:
    case Hold{x}:
      do IO<Unit>:
        x
        IO.print("done")
def probe(s: String) -> IO(Unit):
  run(make(s))
`);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--kernel", kernel, "--crate-name", "stored_bind", "--out", crate],
  { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { kernel, crate };
}

test("the stored print precedes the frame, and a suspended return still runs its frame", async () => {
  const { kernel, crate } = fixture();
  const report = await roundtrip(engine, kernel, crate);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.fallback ?? []).toEqual([]);
  expect(report.checkedBy).toEqual({ make: "core", probe: "core" });
  expect(report.confirmed).toBe(report.equations);

  const dir = join(crate, "roundtrip");
  const proof = readFileSync(join(dir, "Back.bend"), "utf8");
  const replay = join(dir, "Replay.bend");
  writeFileSync(replay, proof + `
law stored_sequence:
  for +s: String
  {dec_StepUnit(8n, run(d_probe(), "probe", [Ok{T_Text{}, enc_Text(s)}])) == IO.print(s)(Maybe<&1, Unit>, u => IO.print("done")(Maybe<&1, Unit>, v => Emit{Some{v}})) : IO.OP<Maybe<&1, Unit>>}
def stored_sequence(s):
  mean_probe(s)

law suspended_print:
  for +x: Unit
  {dec_StepUnit(8n, Ok{T_StepUnit{}, M_ContinueUnitInUnit2{x, M_AfterUnitInUnit4{M_FramesUnitInUnit0{}, M_AfterUnitInUnit0{}}}}) == IO.print("done")(Maybe<&1, Unit>, v => Emit{Some{v}}) : IO.OP<Maybe<&1, Unit>>}
def suspended_print(x):
  {==}

law suspended_answer:
  for +f: Nat
  for +x: Unit
  for +a: M_AfterUnitInUnit
  {dec_StepUnit(1n+f, Ok{T_StepUnit{}, M_ContinueUnitInUnit2{x, a}}) == dec_StepUnit(f, run(d_resume_AfterUnitInUnit(), "resume_AfterUnitInUnit", [Ok{T_Unit{}, x}, Ok{T_AfterUnitInUnit{}, a}])) : IO.OP<Maybe<&1, Unit>>}
def suspended_answer(f, x, a):
  stored_continue(f, x, a)
`);
  await new Source(engine, kernel).checkFile(replay);

  // The honest trace never takes this edge. Its independent transport
  // obligation must reject a decoder that makes Continue into Emit.
  const terminal = proof.replace(/(case 1n\+f Ok\{T_StepUnit\{\}, M_ContinueUnitInUnit2\{x, a\}\}:\n +)[^\n]+/, "$1Emit{Some{x}}");
  expect(terminal).not.toBe(proof);
  writeFileSync(replay, terminal);
  await expect(new Source(engine, kernel).checkFile(replay)).rejects.toThrow(/stored_continue/);
}, 30_000);

test("forcing BindFrame must resume the inner slot before binding the outer slot", async () => {
  const { kernel, crate } = fixture();
  const report = await roundtrip(engine, kernel, crate);
  expect(report.checkedBy).toEqual({ make: "core", probe: "core" });
  const dir = join(crate, "roundtrip");
  const proof = readFileSync(join(dir, "Back.bend"), "utf8");
  const replay = join(dir, "Frames.bend");
  writeFileSync(replay, proof + `
law three_prints:
  for +x: Unit
  {dec_StepUnit(8n, Ok{T_StepUnit{}, M_ContinueUnitInUnit2{x, M_AfterUnitInUnit4{M_FramesUnitInUnit0{}, M_AfterUnitInUnit3{M_FramesUnitInUnit0{}, M_FramesUnitInUnit0{}}}}}) == IO.print("done")(Maybe<&1, Unit>, u => IO.print("done")(Maybe<&1, Unit>, v => IO.print("done")(Maybe<&1, Unit>, w => Emit{Some{w}}))) : IO.OP<Maybe<&1, Unit>>}
def three_prints(x):
  stored_nested_print(x, M_FramesUnitInUnit0{}, M_FramesUnitInUnit0{})
`);
  await new Source(engine, kernel).checkFile(replay);

  // Mutate only the evaluator arm, never the capture, spec or obligations.
  const arm = "\n    case 1n+_ Ok{TC_bind_UnitInUnit{}, BindFrame{r, x, k}}: ";
  const pop = (slot: string) =>
    `run(d_resume_FramesUnitInUnit(), "resume_FramesUnitInUnit", [Ok{T_Unit{}, x}, Ok{T_FramesUnitInUnit{}, ${slot}}])`;
  const bind = (inner: string, outer: string) =>
    `stored_finish(run(d_bind_UnitInUnit(), "bind_UnitInUnit", [Ok{T_FramesUnitInUnit{}, ${outer}}, ${pop(inner)}]))`;
  const original = `${arm}${bind("r", "k")}\n`;
  expect(proof.split(original)).toHaveLength(2);
  for (const body of [pop("r"), bind("k", "r")]) {
    const changed = proof.replace(original, `${arm}${body}\n`);
    expect(changed).not.toBe(proof);
    writeFileSync(replay, changed);
    await expect(new Source(engine, kernel).checkFile(replay)).rejects.toThrow(/Location: stored_force_frame\b/);
  }
}, 30_000);

test("a forwarded Continue must not lose its stack and emit the saved Unit", async () => {
  const { kernel, crate } = fixture();
  const path = join(crate, "specs/Lib.antt");
  const original = readFileSync(path, "utf8");
  const changed = original.replace(/(\| ContinueUnitInUnit2 (\w+) \w+ ↦ )\(ContinueUnitInUnit2 [^|\]\n]+(?= \])/, "$1(EmitUnit ($2))");
  expect(changed).not.toBe(original);
  writeFileSync(path, changed);
  const bad = await checkEffectsCore(engine, kernel, crate);
  expect(bad.fallback).toEqual([]);
  expect(bad.checked).toEqual([]);
  expect(bad.errors.some(e => /changed request ContinueUnitInUnit2|stored_bind_after/.test(e.reason))).toBe(true);
}, 30_000);

test("the forwarding table must not alias a suspended return to the print wrapper", async () => {
  const { kernel, crate } = fixture();
  const path = join(crate, "specs/Lib.antt");
  const original = readFileSync(path, "utf8");
  // Both wrappers resume an After with the same payload. Following only
  // the reader's reconstructed request cannot tell these edges apart.
  const changed = original.replace(/(^bind_UnitInUnit .*?)AfterUnitInUnit4 /m, "$1AfterUnitInUnit2 ");
  expect(changed).not.toBe(original);
  writeFileSync(path, changed);
  const bad = await checkEffectsCore(engine, kernel, crate);
  expect(bad.fallback).toEqual([]);
  expect(bad.checked).toEqual([]);
  expect(bad.errors.some(e => e.reason.includes("stored_bind_after"))).toBe(true);
}, 30_000);
