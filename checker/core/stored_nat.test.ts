// not Bend: b2r test IO emits a fresh crate and replays its Bend obligations after isolated mutations.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";

const engine = await compiler();

function fixture() {
  const root = mkdtempSync(join(tmpdir(), "b2r-stored-nat-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "probe.bend");
  const crate = join(root, "crate");
  writeFileSync(kernel, `import Base

type Hook is Type:
  Hook{f: Nat -> IO(Nat)}
def note(b: Bool) -> IO(Unit):
  match b:
    case True{}:
      IO.print("yes")
    case False{}:
      IO.pure(Unit, Unit{})
def run(h: Hook, +n: Nat) -> IO(Nat):
  match h:
    case Hook{f}:
      do IO<Nat>:
        u : Unit <- note(Nat.is_lt(n, 3n))
        u : Unit <- note(Nat.is_lt(n, 1n))
        +x : Nat <- f(n)
        u : Unit <- note(Nat.is_lt(x, 2n))
        u : Unit <- note(Nat.is_lt(n, 2n))
        IO.pure(Nat, x)
def make(b: Bool, +k: Nat) -> Hook:
  match b:
    case True{}:
      Hook{x => IO.pure(Nat, Nat.add(x, k))}
    case False{}:
      Hook{x => IO.bind(Unit, Nat, IO.print("hook"), u => IO.pure(Nat, k))}
def probe(b: Bool, +n: Nat, k: Nat) -> IO(Nat):
  run(make(b, k), n)
`);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--kernel", kernel, "--crate-name", "roundtrip", "--out", crate],
  { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { kernel, crate, dir: join(crate, "roundtrip"), path: join(crate, "specs/Lib.antt") };
}

test("both stored Nat programs preserve the input, the answer, and the print boundary", async () => {
  const { kernel, crate, dir } = fixture();
  const report = await roundtrip(engine, kernel, crate);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.fallback ?? []).toEqual([]);
  expect(report.checkedBy).toEqual({ note: "core", make: "core", probe: "core" });
  expect(report.confirmed).toBeGreaterThan(0);
  expect(report.confirmed).toBe(report.equations);
  const proof = readFileSync(join(dir, "Back.bend"), "utf8");
  const replay = join(dir, "Replay.bend");
  writeFileSync(replay, proof + `
law stored_program:
  for +b: Bool
  for +n: Nat
  for +k: Nat
  {dec_StepNat(15n, run(d_probe(), "probe", [Ok{Num{}, k}, Ok{Num{}, n}, Ok{Boo{}, b}])) == K.probe(b, n, k)(Maybe<&1, Nat>, v => Emit{Some{v}}) : IO.OP<Maybe<&1, Nat>>}
def stored_program(b, n, k):
  mean_probe(b, n, k)

law hook_between:
  for +k: Nat
  {dec_StepNat(15n, run(d_probe(), "probe", [Ok{Num{}, 3n+k}, Ok{Num{}, 0n}, Ok{Boo{}, False{}}])) == IO.print("yes")(Maybe<&1, Nat>, u => IO.print("yes")(Maybe<&1, Nat>, v => IO.print("hook")(Maybe<&1, Nat>, w => IO.print("yes")(Maybe<&1, Nat>, z => Emit{Some{3n+k}})))) : IO.OP<Maybe<&1, Nat>>}
def hook_between(k):
  {==}

law add_without_hook:
  for +k: Nat
  {dec_StepNat(15n, run(d_probe(), "probe", [Ok{Num{}, 2n+k}, Ok{Num{}, 1n}, Ok{Boo{}, True{}}])) == IO.print("yes")(Maybe<&1, Nat>, u => IO.print("yes")(Maybe<&1, Nat>, v => Emit{Some{3n+k}})) : IO.OP<Maybe<&1, Nat>>}
def add_without_hook(k):
  {==}

law actual_nested_return:
  for +x: Nat
  {dec_StepNat(15n, Ok{T_StepNat{}, M_ContinueNatInNat2{3n+x, M_AfterNatInNat1{M_FramesNatInNat0{1n}, M_AfterNatInNat0{M_FramesNatInNat0{3n}, M_FramesNatInNat0{0n}}}}}) == IO.print("yes")(Maybe<&1, Nat>, u => IO.print("yes")(Maybe<&1, Nat>, v => Emit{Some{3n+x}})) : IO.OP<Maybe<&1, Nat>>}
def actual_nested_return(x):
  {==}
`);
  await new Source(engine, kernel).checkFile(replay);

  // Challenge the evaluator alone, including returns not taken by probe.
  // Preserve all of the target equations and all law statements.
  for (const [pattern, change, law] of [
    [/(case 1n\+f Ok\{T_StepNat\{\}, M_ContinueNatInNat2\{x, q\}\}: )[^\n]+/g, "$1Emit{Some{x}}", /Location: hook_continue\b/],
    [/(case 1n\+\+f Ok\{TC_bind_NatInNat\{\}, HookFrame\{r, x, outer\}\}: [^\n]*?T_FramesNatInNat\{\}, )outer(.*?T_FramesNatInNat\{\}, )r\b/g,
      "$1r$2outer", /Location: hook_force_frame\b/],
    [/(case 1n\+\+f Ok\{TC_bind_NatInNat\{\}, HookNext\{q, x, outer\}\}: [^\n]*?Ok\{Num\{\}, )x\b/g,
      "$1(0n)", /Location: hook_force_next\b/],
    [/(case 1n\+\+f Ok\{TC_bind_NatInNat\{\}, HookApply\{g, n, outer\}\}: [^\n]*?Ok\{Num\{\}, )n\b/g,
      "$1(0n)", /Location: hook_force_apply\b/],
  ] as const) {
    expect(proof.match(pattern)).toHaveLength(1);
    writeFileSync(replay, proof.replace(pattern, change));
    await expect(new Source(engine, kernel).checkFile(replay)).rejects.toThrow(law);
  }
}, 30_000);

test("a nested return must keep its middle and outer frames in order", async () => {
  const { kernel, crate, dir } = fixture();
  const report = await roundtrip(engine, kernel, crate);
  expect(report.checkedBy).toEqual({ note: "core", make: "core", probe: "core" });
  expect(report.unread).toEqual([]);
  const proof = readFileSync(join(dir, "Back.bend"), "utf8");
  const arm = "    case 1n+f Ok{TC_bind_NatInNat{}, p}: dec_StepNat(f, hook_force(15n, Ok{TC_bind_NatInNat{}, p}))";
  expect(proof.split(arm)).toHaveLength(2);
  // Either order can print the same two messages at full fuel. The
  // two-step law must hold for every remaining fuel and every stack.
  const swapped = `    case 1n+f Ok{TC_bind_NatInNat{}, HookNext{M_AfterNatInNat0{mid, inner}, x, outer}}: dec_StepNat(f, hook_force(15n, Ok{TC_bind_NatInNat{}, HookNext{M_AfterNatInNat0{outer, inner}, x, mid}}))`;
  const replay = join(dir, "Swapped.bend");
  writeFileSync(replay, proof.replace(arm, `${swapped}\n${arm}`));
  await expect(new Source(engine, kernel).checkFile(replay).then(() => undefined)).rejects.toThrow(/Location: hook_resume_1\b/);
}, 30_000);

test("same-typed exchanges fail at their own transition, not by fallback", async () => {
  const { kernel, crate, path } = fixture();
  const spec = readFileSync(path, "utf8");
  for (const [pattern, change, law] of [
    [/ltb \(b2r_answer\) \(2\)/g, "ltb (n) (2)", /hook_answer\b/],
    [/(^probe_then_3 n (\w+) = .*?ltb )\(n\)/gm, "$1($2)", /hook_last\b/],
    [/(^resume_AfterUnitInNat \(AfterUnitInNat2 n (\w+)\) \w+ = \(probe_then_3 )\(n\) \(\2\)/gm,
      "$1($2) (n)", /hook_reply_2\b/],
    [/AfterNatInNat0 \(b2r_stack\) \(next_2\)/g, "AfterNatInNat0 (next_2) (b2r_stack)", /changed continuation for ContinueNatInNat in bind_NatInNat/],
    [/(^resume_AfterNatInNat \(AfterNatInNat1 .*?resume_AfterNatInNat \(next_3\) )\(b2r_answer\)/gm,
      "$1(0)", /changed forwarding in bind_NatInNat: resume for ContinueNatInNat2/],
  ] as const) {
    expect(spec.match(pattern), pattern.source).toHaveLength(1);
    const changed = spec.replace(pattern, change);
    expect(changed).not.toBe(spec);
    writeFileSync(path, changed);
    const bad = await checkEffectsCore(engine, kernel, crate);
    expect(bad.checked).toEqual([]);
    expect(bad.fallback).toEqual([]);
    expect(bad.errors[0]?.reason).toMatch(law);
  }
  // Preserve even the number and text of the prints. Move both guards
  // with the tests, so guard consistency alone cannot detect the swap.
  const prefix = /ltb \(n\) \(([13])\)/g;
  expect(spec.match(prefix)).toHaveLength(4);
  writeFileSync(path, spec.replace(prefix, (_, cut) => `ltb (n) (${cut === "1" ? "3" : "1"})`));
  const reordered = await checkEffectsCore(engine, kernel, crate);
  expect(reordered.checked).toEqual([]);
  expect(reordered.fallback).toEqual([]);
  expect(reordered.errors[0]?.reason).toContain("Bend rejected hook_order");
}, 30_000);
