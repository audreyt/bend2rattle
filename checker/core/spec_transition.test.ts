// not Bend: b2r test glue translates the source and replays the emitted Bend proof on changed AnTT equations.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkSpecCore } from "./spec.ts";
import { collectDefs, emitWholeFileProofs, isStrHelperDef, parseSpecFile } from "./spec_common.ts";

const source = `import Base

type Steady is Data:
  Steady{}
type Delays is Data:
  Delays{rise: Nat, fall: Nat}
def Transition(a: Bool, b: Bool) -> Data:
  match a b:
    case False{} True{}: Delays
    case True{} False{}: Delays
    case _ _: Steady
def delay(a: Bool, b: Bool, d: Transition(a, b)) -> Nat:
  match a b:
    case False{} True{}:
      Delays{rise, fall} = d
      rise
    case True{} False{}:
      Delays{rise, fall} = d
      fall
    case _ _: 0n
def probe(+x: Nat, +y: Nat) -> Nat & Nat:
  (delay(False{}, True{}, Delays{x, y}), delay(True{}, False{}, Delays{x, y}))
`;

test("equal off-diagonal fibres retain opposite projections and both indexed calls", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-transition-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const crate = join(root, "crate");
  writeFileSync(kernel, source);
  const built = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural", "--read-back", "--require-core",
    "--kernel", kernel, "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(built.exitCode, built.stderr.toString()).toBe(0);
  expect(built.stdout.toString()).toContain("ROUNDTRIP functions=2 equations=5 confirmed=5 core=2 reader=0 outside=0 unread=0");

  const engine = await compiler();
  const dir = join(crate, "roundtrip");
  const proof = readFileSync(join(dir, "Back.bend"), "utf8");
  expect(proof).toContain("Tuple{K.delay(False{}, True{}, K.Delays{x, y}), K.delay(True{}, False{}, K.Delays{x, y})}");
  const path = join(crate, "specs/Lib.antt");
  const spec = readFileSync(path, "utf8");
  const syntax = (text: string) => {
    const file = parseSpecFile(text);
    const refs = new Set(collectDefs(file).filter(d => !isStrHelperDef(d)).map(d => d.name));
    return emitWholeFileProofs(file, text, refs).join("\n");
  };
  const original = syntax(spec);
  expect(proof).toContain(original);
  const wrong = join(dir, "Wrong.bend");
  // The second projection mutant is matrix16/wrong.bend's equation. Change
  // the target alone: both alternatives still have type Nat and pass fits.
  const fall = spec.replace("b2r_local3 b2r_local4 ↦ b2r_local4", "b2r_local3 b2r_local4 ↦ b2r_local3");
  expect(fall).not.toBe(spec);
  writeFileSync(path, fall);
  const rejected = await checkSpecCore(engine, kernel, crate);
  expect(rejected.checked).toEqual([]);
  expect(rejected.errors).toContainEqual({ name: "delay", reason: expect.stringMatching(/Bend rejected back_delay_\d+/) });

  // Retain the honest source laws. Replace both syntax and exact file text
  // so the interpreter proofs themselves must discriminate the equations.
  for (const [changed, failure] of [
    [fall, /\bmean_delay\b/],
    [spec.replace("b2r_local0 b2r_local1 ↦ b2r_local0", "b2r_local0 b2r_local1 ↦ b2r_local1"), /\bmean_delay\b/],
    // No original payload reaches this case; the total dispatch must still agree.
    [spec.replace("MkSteady ↦ 0", "MkSteady ↦ 1"), /\btotal_delay\b/],
    [spec.replaceAll("delay (true) (false)", "delay (false) (true)")
      .replaceAll("delay_fits (true) (false)", "delay_fits (false) (true)"), /\bmean_probe\b/],
  ] as const) {
    expect(changed).not.toBe(spec);
    writeFileSync(wrong, proof.replace(original, () => syntax(changed)));
    await expect(new Source(engine, kernel).checkFile(wrong)).rejects.toThrow(failure);
  }
}, 60_000);
