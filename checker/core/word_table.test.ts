// not Bend: b2r's CLI and independent checker regression harness.
import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkSpecCore } from "./spec.ts";

// Law: for every U32, the run of the emitted equation agrees with the
// source, including every open suffix of a prefix missing from the table.
test("hundred word literals: core covers hits and defaults and refuses changed answers", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-word-table-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const out = join(dir, "crate");
    const cases = Array.from({ length: 100 }, (_, i) => `    case ${i + 1}: ${(i + 1) * 10}`);
    writeFileSync(kernel, `import Base

def probe(x: U32) -> U32:
  match x:
${cases.join("\n")}
    case _: 0
`);
    const result = Bun.spawnSync([
      process.execPath, "src/cli.ts", "--structural", "--read-back", "--require-core",
      "--kernel", kernel, "--crate-name", "word_table", "--out", out,
    ], { cwd: resolve(import.meta.dir, "../.."), env: process.env, stdout: "pipe", stderr: "pipe" });
    expect(result.exitCode, result.stderr.toString()).toBe(0);
    expect(result.stdout.toString()).toContain(
      "ROUNDTRIP functions=1 equations=2628 confirmed=2628 core=1 reader=0 outside=0 unread=0",
    );

    const engine = await compiler();
    const path = join(out, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    for (const [label, mutant] of [
      ["last hit returns the previous result", original.replace("(1000)", "(990)")],
      ["default returns the first result", original.replace("\n  (0)))", "\n  (10)))")],
    ] as const) {
      expect(mutant, label).not.toBe(original);
      writeFileSync(path, mutant);
      const bad = await checkSpecCore(engine, kernel, out);
      expect(bad.checked, label).toEqual([]);
      expect(bad.errors[0]?.reason, label).toContain("Bend rejected literal case");
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 30_000);

test("a forged table witness fails against run even with all original branch proofs intact", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-word-witness-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const out = join(dir, "crate");
    const workDir = join(dir, "proof");
    // 11 consecutive keys: 324 leaves, the first such table over 300.
    const cases = Array.from({ length: 11 }, (_, i) => `    case ${i + 1}: ${30 - i}`);
    writeFileSync(kernel, `import Base

def choose(x: U32) -> U32:
  match x:
${cases.join("\n")}
    case _: 7
`);
    const result = Bun.spawnSync([
      process.execPath, "src/cli.ts", "--structural", "--kernel", kernel, "--out", out,
    ], { cwd: resolve(import.meta.dir, "../.."), env: process.env, stdout: "pipe", stderr: "pipe" });
    expect(result.exitCode, result.stderr.toString()).toBe(0);
    const engine = await compiler();
    const honest = await checkSpecCore(engine, kernel, out, { workDir });
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.checked).toContain("choose");
    expect(honest.equations).toBe(324);

    const text = readFileSync(join(workDir, "CoreSpec.bend"), "utf8");
    const forged = text.replace("WordRow{11, 20n}", "WordRow{11, 21n}");
    expect(forged).not.toBe(text);
    const path = join(workDir, "ForgedTable.bend");
    writeFileSync(path, forged);
    await expect(new Source(engine, kernel).checkFile(path)).rejects.toThrow(/wt_run/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 30_000);
