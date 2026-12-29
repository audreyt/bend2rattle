// not Bend: b2r's own test harness drives the emitter and challenges the independent Bend proof.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";

const engine = await compiler();
const program = `import Base

def note(b: Bool) -> IO(Unit):
  match b:
    case True{}:
      IO.print("yes")
    case False{}:
      IO.print("no")
def probe(f: Nat -> IO(Nat), g: Nat -> Nat, +a: Bool, +n: Nat) -> IO(Nat):
  do IO<Nat>:
    u : Unit <- note(a)
    x : Nat <- f(n)
    u : Unit <- note(Nat.is_lt(g(x), 3n))
    u : Unit <- note(a)
    IO.pure(Nat, n)
`;

function fixture(text: string) {
  const root = mkdtempSync(join(tmpdir(), "postcheck-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const dir = join(root, "crate");
  writeFileSync(kernel, text);
  const made = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    "--kernel", kernel, "--crate-name", "postcheck", "--out", dir,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { kernel, dir, path: join(dir, "specs/Lib.antt") };
}

// For every x supplied by the IO callback and every y = g(x), observe y < k,
// replay the saved flag, then return the saved input (not either reply).
test("the checked reply and the captured input survive both joins", async () => {
  const { kernel, dir, path } = fixture(program);
  const report = await roundtrip(engine, kernel, dir);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.fallback ?? []).toEqual([]);
  expect(report.checkedBy).toEqual({ note: "core", probe: "core" });
  expect(report.confirmed).toBeGreaterThan(0);
  expect(report.confirmed).toBe(report.equations);
  expect(report.equations).toBe(12);

  const original = readFileSync(path, "utf8");
  // Copy only the other branch's print, keeping the original continuation.
  const yes = /IOPrintNat \([^|\]\n]*?\)(?= \(\(AfterUnitInNat2\b)/g;
  const no = /IOPrintNat \([^|\]\n]*?\)(?= \(\(AfterUnitInNat3\b)/g;
  const below = original.match(yes)?.[0];
  const above = original.match(no)?.[0];
  if (!below || !above) throw new Error("missing threshold print arm");
  for (const [why, from, to] of [
    ["compare against four instead of three", /(\(ltb \(\w+\) )\(3\)/g, "$1(4)"],
    ["discard the IO reply before applying the pure callback", /(CallFnNatToNatNat \(\w+\) )\(\w+\)/g, "$1(0)"],
    ["wrong text below the threshold", yes, above],
    ["wrong text at or above the threshold", no, below],
    ["lose the original input at the first final resume", /(AfterUnitInNat0\b[^|\]\n]*?EmitNat )\(\w+\)/g, "$1(0)"],
    ["lose the original input at the other final resume", /(AfterUnitInNat1\b[^|\]\n]*?EmitNat )\(\w+\)/g, "$1(0)"],
  ] as const) {
    expect(original.match(from), why).toHaveLength(1);
    const changed = original.replace(from, to);
    expect(changed, why).not.toBe(original);
    writeFileSync(path, changed);
    const bad = await checkEffectsCore(engine, kernel, dir);
    expect(bad.checked, why).toEqual([]);
    expect(bad.fallback, why).toEqual([]);
    expect(bad.errors.length, why).toBeGreaterThan(0);
    expect(bad.errors[0]?.reason, why).toMatch(/Bend rejected back_probe_/);
  }
}, 30_000);

test("Bend itself checks the decoder at the threshold, independent of the reader", async () => {
  const { kernel, dir } = fixture(program.replaceAll("note", "signal").replaceAll("probe", "runIt").replace("3n", "1n"));
  const workDir = join(dir, "proof");
  const result = await checkEffectsCore(engine, kernel, dir, { workDir });
  expect(result.errors).toEqual([]);
  expect(result.fallback).toEqual([]);
  expect(result.outside).toEqual([]);
  expect(result.wholeFileChecked).toBe(true);
  expect(result.checked).toContain("resume_AfterNatInNat");
  const proof = readFileSync(join(workDir, "EffectsCore.bend"), "utf8");
  const threshold = /Nat\.is_lt\(b2r_ans, 1n\)/g;
  const split = /mean_resume_AfterNatInNat_AfterNatInNat0\b/;
  const apply = /mean_resume_AfterNatInNat_AfterNatInNat1\b/;
  for (const [pattern, replacement, law] of [
    [threshold, "Nat.is_lt(b2r_ans, 2n)", split],
    [threshold, "Nat.is_lt(b2r_ans, 0n)", split],
    [/(Nat\.is_lt\(hv_\d+)\(b2r_ans\), 1n\)/g, "$1(0n), 1n)", apply],
  ] as const) {
    expect(proof.match(pattern), pattern.source).toHaveLength(1);
    const forged = proof.replace(pattern, replacement);
    expect(forged).not.toBe(proof);
    const path = join(workDir, "Forged.bend");
    writeFileSync(path, forged);
    await expect(new Source(engine, kernel).checkFile(path)).rejects.toThrow(law);
  }
}, 30_000);

test("a different saved-flag continuation does not inherit the reply proof", async () => {
  const { kernel, dir } = fixture(program.replace("note(a)\n    IO.pure", "note(Bool.not(a))\n    IO.pure"));
  const result = await roundtrip(engine, kernel, dir);
  expect(result.unread).toEqual([]);
  expect(result.outside).toEqual([]);
  expect(result.checkedBy?.probe).toBe("reader");
}, 30_000);
