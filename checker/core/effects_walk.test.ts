// not Bend: b2r's test driver emits and mutates the target; Bend checks the generated meaning proofs.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { collectDefs, parseSpecFile } from "./spec_common.ts";

const engine = await compiler();

function fixture(first: number, second: number) {
  const root = mkdtempSync(join(tmpdir(), "b2r-walk-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const path = join(root, "kernel.bend");
  const dir = join(root, "crate");
  writeFileSync(path, `import Base

type Tree is Data:
  Tip{n: Nat}
  Node{l: Tree, r: Tree}
def note(b: Bool, n: Nat) -> IO(Nat):
  match b:
    case True{}:
      do IO<Nat>:
        u : Unit <- IO.print("small")
        IO.pure(Nat, n)
    case False{}:
      IO.pure(Nat, 0n)
def probe(t: Tree) -> IO(Nat):
  match t:
    case Tip{n}:
      IO.pure(Nat, n)
    case Node{l, r}:
      do IO<Nat>:
        +a : Nat <- probe(l)
        +b : Nat <- note(Nat.is_lt(a, ${first}n), a)
        c : Nat <- note(Nat.is_lt(b, ${second}n), 5n)
        d : Nat <- probe(r)
        IO.pure(Nat, Nat.max(b, Nat.max(c, d)))
`);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--kernel", path, "--crate-name", "ordered", "--out", dir],
  { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { path, dir };
}

async function honest(first: number, second: number) {
  const { path, dir } = fixture(first, second);
  const report = await roundtrip(engine, path, dir);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.fallback ?? []).toEqual([]);
  expect(report.checkedBy).toEqual({ note: "core", probe: "core", probe_into_Nat: "core" });
  expect(report.equations).toBe(18);
  expect(report.confirmed).toBe(report.equations);
  const back = join(dir, "roundtrip/Back.bend");
  const proof = readFileSync(back, "utf8");
  for (const law of ["mean_probe", "mean_probe_into_Nat", "mean_resume_FramesNatInNat",
    "def_eqs_probe_then", "def_eqs_probe_into_Nat_then", "def_eqs_resume_AfterUnitInNat"]) {
    expect(proof).toContain(`law ${law}:`);
  }
  expect(proof.match(/^law mean_resume_AfterUnitInNat_\w+:/gm)).toHaveLength(5);
  return { path, dir, back, proof };
}

test("checks between walks: reject a changed second test only in the recursive join", async () => {
  const { path, dir } = await honest(3, 1);
  const file = join(dir, "specs/Lib.antt");
  const text = readFileSync(file, "utf8");
  const eq = collectDefs(parseSpecFile(text)).find(d => d.name === "probe_into_Nat_then")?.eqs[0];
  if (!eq) throw new Error("missing recursive join");
  // Node(Tip(1),Node(Tip(1),Tip(0))) now prints three times and returns 5, not twice and 1.
  const changed = eq.rawR.replace(/(ltb \(\w+\) )\(1\)/, "$1(2)");
  expect(changed).not.toBe(eq.rawR);
  const wrong = text.replace(`${eq.rawL} = ${eq.rawR}`, `${eq.rawL} = ${changed}`);
  expect(wrong).not.toBe(text);
  writeFileSync(file, wrong);
  const bad = await roundtrip(engine, path, dir);
  expect(bad.outside).toEqual([]);
  expect(bad.fallback ?? []).toEqual([]);
  expect(bad.unread.some(p => /Bend rejected back_probe_into_Nat|mean_resume_FramesNatInNat|mean_probe_into_Nat/.test(p.reason))).toBe(true);
}, 30_000);

test("other thresholds: a forged decoder loses the right result", async () => {
  const { path, back, proof } = await honest(4, 2);
  // Node(Tip(2),Tip(7)) must finish at 7. Change neither the source nor the target.
  const decoder = proof.match(/^def dec_FramesNatInNat\([^\n]*\n(?: +[^\n]*\n)+/m)?.[0];
  if (!decoder) throw new Error("missing frame decoder");
  const wrong = proof.replace(decoder, decoder.replace("v => Emit{Some{v}}", "v => Emit{Some{0n}}"));
  expect(wrong).not.toBe(proof);
  writeFileSync(back, wrong);
  await expect(new Source(engine, path).checkFile(back)).rejects.toThrow(/mean_resume_FramesNatInNat/);
}, 30_000);

test("checks between walks: threshold 9 stays outside the proof budget", async () => {
  const { path, dir } = fixture(9, 1);
  const result = await checkEffectsCore(engine, path, dir, { deferWholeFile: true });
  expect(result.errors).toEqual([]);
  expect(result.checked).toEqual([]);
  expect(result.fallback).toContainEqual({ name: "probe", reason: "branching .then IO continuation" });
}, 30_000);
