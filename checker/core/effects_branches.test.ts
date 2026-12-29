// not Bend: Bun drives b2r and mutates the emitted AnTT, not the source programs under proof.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler } from "../book.ts";
import { checkEffectsCore } from "./effects_core.ts";

const program = `import Base

def note(b: Bool) -> IO(Unit):
  match b:
    case True{}:
      IO.print("yes")
    case False{}:
      IO.pure(Unit, Unit{})
def both(a: Bool, b: Bool) -> IO(Bool):
  do IO<Bool>:
    u : Unit <- note(a)
    u : Unit <- note(b)
    IO.pure(Bool, True{})
def probe(+a: Bool, b: Bool) -> IO(Unit):
  do IO<Unit>:
    u : Unit <- IO.spawn(Bool, both(a, b))
    u : Unit <- note(a)
    IO.print("end")
`;

function fixture(source = program) {
  const root = mkdtempSync(join(tmpdir(), "b2r-action-block-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const crate = join(root, "crate");
  writeFileSync(kernel, source);
  const emitted = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    "--kernel", kernel, "--crate-name", "actionblock", "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(emitted.exitCode, emitted.stderr.toString()).toBe(0);
  return { kernel, crate };
}

test("checks in a program for the host: prove the action and refuse a lost conditional print", async () => {
  const { kernel, crate } = fixture();
  const engine = await compiler();
  const honest = await checkEffectsCore(engine, kernel, crate);
  expect(honest.errors).toEqual([]);
  expect(honest.fallback).toEqual([]);
  expect(honest.outside).toEqual([]);
  expect(honest.wholeFileChecked).toBe(true);
  expect(honest.equations).toBe(10);
  expect(honest.checked).toEqual(expect.arrayContaining([
    "note", "both", "both_then", "probe", "resume_AfterUnitInBool", "resume_AfterUnitInUnit",
    "start_IOBool", "start_IOBool_fits",
  ]));

  // In both(false, true) the child must request "yes" even though it returns
  // true either way. In probe(true, false) the parent must retain its own flag.
  const path = join(crate, "specs/Lib.antt");
  const spec = readFileSync(path, "utf8");
  for (const [owner, from] of [
    ["both", /^(both_then \w+ = .*?\belim \()\w+\)/m],
    ["probe", /^(probe \w+ \w+ = .*?\bAfterUnitInUnit\d+ \()\w+\)/m],
  ] as const) {
    const changed = spec.replace(from, "$1false)");
    expect(changed, owner).not.toBe(spec);
    writeFileSync(path, changed);
    const bad = await checkEffectsCore(engine, kernel, crate);
    expect(bad.fallback).toEqual([]);
    expect(bad.errors).toContainEqual({ name: owner, reason: expect.stringContaining(`Bend rejected back_${owner}_`) });
  }

  const guard = spec.replace("IOBoolHandle b2r_unused ↦ false", "IOBoolHandle b2r_unused ↦ true");
  expect(guard).not.toBe(spec);
  writeFileSync(path, guard);
  const admitted = await checkEffectsCore(engine, kernel, crate);
  expect(admitted.fallback).toEqual([]);
  expect(admitted.errors.some(e => /guard_start_IOBool_fits_excludes_handle/.test(e.reason))).toBe(true);
}, 30_000);

test("a third independent parent flag stays outside the action proof", async () => {
  const { kernel, crate } = fixture(program
    .replace("probe(+a: Bool, b: Bool)", "probe(a: Bool, b: Bool, c: Bool)")
    .replace("note(a)\n    IO.print", "note(c)\n    IO.print"));
  const result = await checkEffectsCore(await compiler(), kernel, crate, { deferWholeFile: true });
  expect(result.errors).toEqual([]);
  expect(result.checked).toEqual([]);
  expect(result.fallback).toContainEqual({ name: "probe", reason: "branching .then IO continuation" });
}, 30_000);
