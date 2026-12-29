// not Bend: drive the real CLI and give the pinned checker wrong AnTT translations.
import { expect, test } from "bun:test";
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler } from "../book.ts";
import { checkEffectsCore } from "./effects_core.ts";

test("IO.join on Chan(Nat) needs core proofs for both replies and the captured Nat", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-join-"));
  try {
    const kernel = join(root, "kernel.bend");
    const crate = join(root, "crate");
    writeFileSync(kernel, `import Base

def probe(+x0: Chan(Nat)) -> IO(Nat):
  IO.join(Nat, x0)
`);
    const result = Bun.spawnSync([
      process.execPath, "src/cli.ts", "--compiler-lock", "bend-compiler.lock.json",
      "--structural", "--read-back", "--require-core", "--kernel", kernel, "--out", crate,
    ], { cwd: resolve(import.meta.dir, "../.."), env: process.env, stdout: "pipe", stderr: "pipe" });
    const log = result.stdout.toString() + result.stderr.toString();
    expect(result.exitCode, log).toBe(0);
    expect(log).toContain("CHECKED probe: core");
    const proof = readFileSync(join(crate, "roundtrip/Back.bend"), "utf8");
    expect(proof).toContain("law mean_resume_AfterMaybeNatInNat_");
    expect(proof).toContain("law mean_resume_AfterUnitInNat_");

    const engine = await compiler();
    const spec = readFileSync(join(crate, "specs/Lib.antt"), "utf8");
    for (const [fault, pattern, replacement] of [
      ["closed", /\bHaltNat \(1\)/, "HaltNat (2)"],
      ["payload", /\bEmitNat \([a-zA-Z_]\w*\)/, "EmitNat (0)"],
    ] as const) {
      const changed = spec.replace(pattern, replacement);
      expect(changed, fault).not.toBe(spec);
      const mutant = join(root, fault);
      cpSync(crate, mutant, { recursive: true });
      writeFileSync(join(mutant, "specs/Lib.antt"), changed);
      const bad = await checkEffectsCore(engine, kernel, mutant);
      expect(bad.checked, fault).toEqual([]);
      expect(bad.fallback, fault).toEqual([]);
      expect(bad.errors, fault).toContainEqual({
        name: "probe", reason: expect.stringContaining("Bend rejected back_probe_"),
      });
    }
    const forged = spec.replace(/(SomeNat \w+ ↦ )/, "$1let fake = (ChanNatHandle (0)) in ");
    expect(forged).not.toBe(spec);
    writeFileSync(join(crate, "specs/Lib.antt"), forged);
    const bad = await checkEffectsCore(engine, kernel, crate);
    expect(bad.checked).toEqual([]);
    expect(bad.errors[0]?.reason).toContain("channel_opaque");
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 30_000);

test("IO.join on Chan(Bool) retains the original continuation fallback", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-join-bool-"));
  try {
    const kernel = join(root, "kernel.bend");
    const crate = join(root, "crate");
    writeFileSync(kernel, `import Base

def receive(+channel: Chan(Bool)) -> IO(Bool):
  IO.join(Bool, channel)
`);
    const result = Bun.spawnSync([
      process.execPath, "src/cli.ts", "--compiler-lock", "bend-compiler.lock.json",
      "--structural", "--kernel", kernel, "--out", crate,
    ], { cwd: resolve(import.meta.dir, "../.."), env: process.env, stdout: "pipe", stderr: "pipe" });
    expect(result.exitCode, result.stderr.toString()).toBe(0);
    const report = await checkEffectsCore(await compiler(), kernel, crate, { deferWholeFile: true });
    expect(report.errors).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.checked).toEqual([]);
    expect(report.fallback).toContainEqual({ name: "receive", reason: "IO.join continuation in receive" });
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 30_000);
