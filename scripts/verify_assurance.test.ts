import { expect, onTestFinished, test } from "bun:test";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT } from "../src/antt_lock.ts";

const hasAnTT = Boolean(resolveAnTT());
const root = join(import.meta.dir, "..");
const reserve = join(root, "examples/reserve");

function trial() {
  const dir = mkdtempSync(join(tmpdir(), "assurance-wasm-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const receipt = join(dir, "report.json");
  function verify(mutants: string) {
    return Bun.spawnSync([process.execPath, join(root, "src/cli.ts"), "verify", "finance.bend",
      "--proof", "antt", "--require-core", "--clients", "proofs", "--mutations", mutants,
      "--compare", "native,wasm,rust", "--receipt", receipt], {
      cwd: reserve, env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 90_000,
    });
  }
  return { dir, receipt, verify };
}

test.if(hasAnTT)("the second month's wrong reserve breaks the named proof and changes all three actual answers", () => {
  const { receipt, verify } = trial();
  const p = verify("mutants");
  expect(p.exitCode, p.stderr.toString()).toBe(0);
  const report = JSON.parse(readFileSync(receipt, "utf8"));
  expect(report.coverage).toHaveLength(3);
  expect(report.comparison.results).toHaveLength(13);
  expect(report.mutations.results).toMatchObject([{
    refuted: [],
    rejection: { file: "Reserve.antt", declName: "reserve_after_each_month",
      diagnostic: { kind: "declaration-rejected", anttKind: "TypeMismatch" } },
    witness: {
      original: { args: [120, 80, 40, 1], native: 80, rust: 80, wasm: 80 },
      changed: { args: [120, 80, 40, 1], native: 79, rust: 79, wasm: 79 },
    },
  }]);
  expect(report.binaryEquivalence).toBe("not-proved");
}, 95_000);

test.if(hasAnTT)("a TypeMismatch alone cannot certify a wrong prediction for a mutant", () => {
  const { dir, receipt, verify } = trial();
  const plan = readFileSync(join(reserve, "mutants/mutations.json"), "utf8");
  const wrong = plan.replace('"changed": 79', '"changed": 78');
  expect(wrong).not.toBe(plan);
  writeFileSync(join(dir, "mutations.json"), wrong);
  const p = verify(dir);
  expect(p.exitCode, p.stderr.toString()).toBe(1);
  expect(JSON.parse(p.stderr.toString()).reason).toMatch(/mismatch.*"expected":78.*"native":79/);
  expect(existsSync(receipt)).toBe(false);
}, 95_000);
