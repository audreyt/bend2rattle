// not Bend: b2r's test harness drives the structural CLI and the pinned Bend checker.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkSpecCore } from "./spec.ts";

const engine = await compiler();

test("core proves the 600-element U32 pool and rejects a changed element or dropped tail", async () => {
  const root = mkdtempSync(join(tmpdir(), "lists-core-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const dir = join(root, "crate");
  const workDir = join(root, "proof");
  const numbers = Array.from({ length: 600 }, (_, i) => i % 10);
  writeFileSync(kernel, `import Base\n\ndef probe() -> List<U32>:\n  [${numbers.join(", ")}]\n`);
  const made = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    "--kernel", kernel, "--crate-name", "pool", "--out", dir,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);

  const core = await checkSpecCore(engine, kernel, dir, { workDir });
  expect(core.errors).toEqual([]);
  expect(core.fallback).toEqual([]);
  expect(core.wholeFileChecked).toBe(true);
  expect(core.checked).toContain("probe");
  const source = new Source(engine, kernel);
  const proof = readFileSync(join(workDir, "CoreSpec.bend"), "utf8");
  const forged = join(workDir, "Forged.bend");
  const path = join(dir, "specs/Lib.antt");
  const original = readFileSync(path, "utf8");

  // Break dispatch alone, leaving both the equation and its witness intact.
  const wrongLookup = proof.replace("case Nil{}: Ok{T_ListU32{}, enc_ListU32(pool_0())}", "case Nil{}: Ok{T_ListU32{}, enc_ListU32(Nil{})}");
  writeFileSync(forged, wrongLookup);
  await expect(source.checkFile(forged)).rejects.toThrow(/pool_link_lit_list_u32_part25/);

  // Change the equation tree AND both copies of the printed bytes. Keep
  // back_probe_1 true: only a semantic check of the helper can catch this.
  for (const [from, to, node, replacement, reason] of [
    ["ConU32 (6)", "ConU32 (5)", 'Pa{Nu{"6"}}', 'Pa{Nu{"5"}}', /mean_lit_list_u32_part25/],
    ["(lit_list_u32_part25)", "(NilU32)", 'Pa{Nm{"lit_list_u32_part25"}}', 'Pa{Nm{"NilU32"}}', /mean_lit_list_u32_part24/],
  ] as const) {
    const changed = original.replace(from, to);
    expect(changed).not.toBe(original);
    writeFileSync(path, changed);
    const bad = await checkSpecCore(engine, kernel, dir, { workDir: join(root, "bad") });
    expect(bad.errors[0]?.reason).toMatch(/back_probe_1/);

    const line = original.split("\n").find(s => s.includes(from));
    if (!line) throw new Error(`missing fixture equation for ${from}`);
    writeFileSync(forged, proof.replace(node, replacement).replaceAll(line, line.replace(from, to)));
    await expect(source.checkFile(forged)).rejects.toThrow(reason);
  }
}, 30_000);
