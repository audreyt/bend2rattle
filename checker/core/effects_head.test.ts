// not Bend: b2r's test driver emits and mutates real crates and replays Bend proofs.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";

const engine = await compiler();
const kernel = `import Base

def note(b: Bool, n: Nat) -> IO(Nat):
  match b:
    case True{}:
      do IO<Nat>:
        u : Unit <- IO.print("small")
        IO.pure(Nat, n)
    case False{}:
      IO.pure(Nat, 0n)
def probe(xs: List<&2, Nat>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.print("end")
    case +x <> rest:
      do IO<Unit>:
        u : Unit <- IO.print("next")
        +a : Nat <- note(Nat.is_lt(x, 3n), x)
        b : Nat <- note(Nat.is_lt(a, 2n), a)
        c : Nat <- note(Nat.is_lt(b, 1n), 7n)
        probe(rest)
`;

function fixture(source = kernel) {
  const root = mkdtempSync(join(tmpdir(), "b2r-head-checks-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const path = join(root, "kernel.bend");
  const dir = join(root, "crate");
  writeFileSync(path, source);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--kernel", path, "--crate-name", "head_checks", "--out", dir],
  { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { path, dir, workDir: join(root, "proof") };
}

test("the whole list equation includes the request, all checks and the recursive tail", async () => {
  const { path, dir, workDir } = fixture();
  const core = await checkEffectsCore(engine, path, dir, { workDir });
  expect(core.errors).toEqual([]);
  expect(core.outside).toEqual([]);
  expect(core.fallback).toEqual([]);
  expect([core.wholeFileChecked, core.equations]).toEqual([true, 8]);
  const helpers = ["probe_then", "probe_then_2", "resume_AfterUnitInNat", "resume_AfterUnitInUnit"];
  expect(core.checked).toEqual(expect.arrayContaining(["note", "probe", ...helpers]));

  // Check the actual table in Bend. The saved head is not evidence that a
  // narrower use is safe, even though all the comparison bounds are small.
  const proof = readFileSync(core.proofFile!, "utf8");
  const replay = join(workDir, "Replay.bend");
  writeFileSync(replay, proof + `
def saved_head_for_join() -> {rg_fits(rg_at(rg_fields("AfterUnitInUnit2"), 1n), rg_at(rg_needs("probe_then"), 1n)) == True{} : Bool}:
  {==}

def saved_head_not_u32() -> {rg_fits(rg_at(rg_fields("AfterUnitInUnit3"), 0n), rg_at(rg_needs("ExitUnit"), 0n)) == False{} : Bool}:
  {==}

def saved_head_ranges() -> {rg_same([rg_at(rg_fields("AfterUnitInUnit2"), 1n), rg_at(rg_fields("AfterUnitInUnit3"), 0n), rg_at(rg_fields("AfterUnitInUnit4"), 0n)], [Whole{}, Whole{}, Whole{}]) == True{} : Bool}:
  {==}
`);
  const book = await new Source(engine, path).checkFile(replay);
  const laws = ["mean_note", "mean_probe", "file_ranges_ok", "kernel_fits",
    ...helpers.flatMap(h => [`sig_match_${h}`, `def_eqs_${h}`])];
  expect(laws.filter(name => book.tlds[name]?.$ !== "Def")).toEqual([]);

  // Same spec and proof hints, wrong evaluator: equality at 1 is observable.
  const wrong = proof.replace("Ok{Boo{}, Nat.is_lt(a0, a1)}", "Ok{Boo{}, Nat.is_le(a0, a1)}");
  expect(wrong).not.toBe(proof);
  writeFileSync(replay, wrong);
  await expect(new Source(engine, path).checkFile(replay)).rejects.toThrow(/mean_probe/);

  const report = await roundtrip(engine, path, dir);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.fallback ?? []).toEqual([]);
  expect(report.checkedBy).toEqual({ note: "core", probe: "core" });
  expect([report.functions, report.equations, report.confirmed]).toEqual([2, 8, 8]);
}, 30_000);

test("the last .then cannot print once more on [1n], nor can the first request change", async () => {
  const { path, dir } = fixture();
  const spec = join(dir, "specs/Lib.antt");
  const text = readFileSync(spec, "utf8");
  for (const changed of [
    text.replace(/(ltb \(\w+\) )\(1\)/, "$1(2)"),
    text.replace("SCon (120)", "SCon (115)"), // next -> nest
  ]) {
    expect(changed).not.toBe(text);
    writeFileSync(spec, changed);
    const bad = await checkEffectsCore(engine, path, dir);
    expect(bad.errors.map(e => e.reason).join("\n")).toMatch(/Bend rejected back_probe_|mean_probe/);
    expect(bad.checked).not.toContain("probe");
  }
}, 30_000);

test("the saved head cannot be narrowed in the inline print continuation", async () => {
  const { path, dir } = fixture();
  const kernelPath = join(dir, "src/kernel.rt");
  const text = readFileSync(kernelPath, "utf8");
  const changed = text.replace("AfterUnitInUnit2(ListNat, u64)", "AfterUnitInUnit2(ListNat, u32)");
  expect(changed).not.toBe(text);
  writeFileSync(kernelPath, changed);
  const bad = await checkEffectsCore(engine, path, dir);
  expect(bad.checked).toEqual([]);
  expect(bad.errors.map(e => e.reason).join("\n")).toMatch(/kernel_fits/);
}, 30_000);

test("a large bound still declines the branching continuation proof", async () => {
  const { path, dir } = fixture(kernel.replace("3n", "32n"));
  const result = await checkEffectsCore(engine, path, dir, { deferWholeFile: true });
  expect(result.errors).toEqual([]);
  expect(result.checked).toEqual([]);
  expect(result.fallback).toContainEqual({ name: "probe", reason: "branching .then IO continuation" });
}, 30_000);
