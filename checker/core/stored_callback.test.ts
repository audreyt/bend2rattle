// not Bend: b2r's own TypeScript harness emits a crate and challenges its Bend meaning laws.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";

const engine = await compiler();
const kernelText = `import Base

type Wrap is Type:
  Hold{x: IO(Nat)}
def probe(f: Nat -> Nat) -> Wrap:
  Hold{do IO<Nat>:
    n : Nat <- IO.now()
    return f(1n+n)}
`;

function translated(text = kernelText) {
  const root = mkdtempSync(join(tmpdir(), "b2r-stored-callback-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const crate = join(root, "crate");
  writeFileSync(kernel, text);
  const made = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    "--kernel", kernel, "--crate-name", "stored_callback", "--out", crate,
  ], { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { kernel, crate, workDir: join(root, "proof") };
}

// For every captured f and clock reply n, resume emits Some{f(1n+n)}.
// The callback's reply must be emitted unchanged by the other resume arm.
test("stored IO proves both resume arms, including the successor under the callback", async () => {
  const { kernel, crate, workDir } = translated();
  const core = await checkEffectsCore(engine, kernel, crate, { workDir });
  expect(core.errors).toEqual([]);
  expect(core.outside).toEqual([]);
  expect(core.fallback).toEqual([]);
  expect(core.wholeFileChecked).toBe(true);
  expect(core.checked).toEqual(expect.arrayContaining(["probe", "start_IONat", "resume_AfterNatInNat"]));
  const proof = readFileSync(join(workDir, "EffectsCore.bend"), "utf8");
  expect(proof.match(/^law mean_resume_AfterNatInNat_After\w+:/gm)).toHaveLength(2);
  // A good reader hint alone must not suffice: remove the pointwise equality step.
  const missing = proof.replace(/^ +%succ\(b2r_ans\) : .*\n/m, "");
  expect(missing).not.toBe(proof);
  const path = join(workDir, "MissingRewrite.bend");
  writeFileSync(path, missing);
  await expect(new Source(engine, kernel).checkFile(path)).rejects.toThrow(/mean_resume_AfterNatInNat/);
});

test("stored callback keeps core attribution for successor and explicit addition", async () => {
  for (const argument of ["1n+n", "Nat.add(n, 1n)"]) {
    const { kernel, crate } = translated(kernelText.replace("1n+n", argument));
    const report = await roundtrip(engine, kernel, crate);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.fallback ?? []).toEqual([]);
    expect(report.equations).toBeGreaterThan(0);
    expect(report.confirmed).toBe(report.equations);
    expect(report.checkedBy).toEqual({ probe: "core" });
  }
});

test("stored IO rejects the wrong callback argument or a discarded callback reply", async () => {
  const { kernel, crate } = translated();
  const path = join(crate, "specs/Lib.antt");
  const spec = readFileSync(path, "utf8");
  for (const changed of [
    spec.replaceAll(") + (1)", ") + (2)"), // change the guard together with the computation
    spec.replace(/EmitNat \([a-z]\w*\)/g, "EmitNat (0)"),
  ]) {
    expect(changed).not.toBe(spec);
    writeFileSync(path, changed);
    const bad = await checkEffectsCore(engine, kernel, crate);
    expect(bad.errors.length).toBeGreaterThan(0);
    expect(bad.checked).toEqual([]);
  }
});
