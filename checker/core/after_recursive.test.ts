// not Bend: b2r's crate and mutation harness; Bend checks the generated proof and after_walk.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { collectDefs, parseSpecFile } from "./spec_common.ts";

// Read only the decoder fuel from the generated equation. The threshold
// survives both the recursive Nat reply and the write's unrelated Unit reply.
const afterWalk = (fuel: string) => `
law after_walk:
  for xs: List<String>
  for +cut: Nat
  {dec_StepBool(${fuel}, run(d_probe(), "probe", [Ok{Num{}, cut}, Ok{T_ListText{}, enc_ListText(xs)}])) == K.walk(xs)(Maybe<&1, Bool>, n => IO.write("done")(Maybe<&1, Bool>, u => Emit{Some{Nat.is_lt(cut, n)}})) : IO.OP<Maybe<&1, Bool>>}
def after_walk(xs, cut):
  mean_probe(xs, cut)
`;

const engine = await compiler();
const kernel = `import Base

def walk(xs: List<String>) -> IO(Nat):
  match xs:
    case Nil{}:
      IO.now()
    case x <> rest:
      do IO<Nat>:
        IO.print(x)
        n : Nat <- walk(rest)
        IO.pure(Nat, 1n+n)
def probe(xs: List<String>, b2r_answer: Nat) -> IO(Bool):
  do IO<Bool>:
    n : Nat <- walk(xs)
    IO.write("done")
    IO.pure(Bool, Nat.is_lt(b2r_answer, n))
`;

function fixture() {
  const root = mkdtempSync(join(tmpdir(), "b2r-after-recursive-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const path = join(root, "kernel.bend");
  const dir = join(root, "crate");
  writeFileSync(path, kernel);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--kernel", path, "--crate-name", "afterrec", "--out", dir],
  { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { path, dir, workDir: join(root, "work") };
}

test("Nat recursion followed by a write and a Bool comparison proves after_walk", async () => {
  const { path, dir, workDir } = fixture();
  const result = await checkEffectsCore(engine, path, dir, { workDir });
  expect(result.errors).toEqual([]);
  expect(result.fallback).toEqual([]);
  expect(result.outside).toEqual([]);
  expect(result.wholeFileChecked).toBe(true);
  expect(result.equations).toBe(7);
  expect(result.checked).toEqual(expect.arrayContaining([
    "walk", "probe", "walk_into_Bool", "walk_into_Nat",
    "resume_FramesNatInBool", "resume_FramesNatInNat",
    "resume_AfterNatInBool", "resume_AfterNatInNat", "resume_AfterUnitInBool", "resume_AfterUnitInNat",
  ]));

  const proof = readFileSync(join(workDir, "EffectsCore.bend"), "utf8");
  const fuel = /dec_StepBool\((\d+n), run\(d_probe\(\)/.exec(proof)?.[1];
  if (!fuel) throw new Error("missing decoded probe equation");
  const replay = join(workDir, "Replay.bend");
  writeFileSync(replay, proof + afterWalk(fuel));
  const book = await new Source(engine, path).checkFile(replay);
  expect(book.tlds.after_walk?.$).toBe("Def");
  expect(Object.keys(book.tlds)).toEqual(expect.arrayContaining([
    "mean_resume_AfterUnitInBool_AfterUnitInBool0", "mean_resume_AfterUnitInBool_AfterUnitInBool1",
  ]));
}, 30_000);

for (const [label, resume, pattern, replacement, name] of [
  // Empty list, clock reply 7 and cut 7: the strict comparison is false.
  ["inclusive comparison", "resume_AfterUnitInBool", /\bltb(?= \(\w+\) \(\w+\))/, "leb", "probe"],
  // One element, clock reply 7 and cut 8: only the Bool stack adds two.
  ["doubled increment", "resume_FramesNatInBool", /\) \+ \(1\)/, ") + (2)", "walk_into_Bool"],
] as const) {
  test(`rejects a changed translation: ${label}`, async () => {
    const { path, dir } = fixture();
    const spec = join(dir, "specs/Lib.antt");
    const text = readFileSync(spec, "utf8");
    const def = collectDefs(parseSpecFile(text)).find(d => d.name === resume);
    const eq = def?.eqs.find(e => pattern.test(e.rawR));
    if (!eq) throw new Error(`missing mutation site in ${resume}`);
    const original = `${eq.rawL} = ${eq.rawR}`;
    const changed = text.replace(original, `${eq.rawL} = ${eq.rawR.replace(pattern, replacement)}`);
    expect(changed).not.toBe(text);
    writeFileSync(spec, changed);
    const bad = await checkEffectsCore(engine, path, dir);
    expect(bad.fallback).toEqual([]);
    expect(bad.outside).toEqual([]);
    expect(bad.errors).toEqual([{ name, reason: expect.stringContaining(`Bend rejected back_${name}_`) }]);
  }, 30_000);
}
