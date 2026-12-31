// not Bend: drives the b2r command line and reads its receipts.
import { expect, onTestFinished, test } from "bun:test";
import { copyFileSync, existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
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

// README.md runs this example under "Try it". The first test is that command, the second is what the changed word does.
const checkin = join(root, "examples/checkin");
const only = "helper_cannot_answer_for_second";

function verifyCheckin(cwd: string, receipt: string, ...more: string[]) {
  return Bun.spawnSync([process.execPath, join(root, "src/cli.ts"), "verify", "kernel.bend", "--proof", "antt",
    "--require-core", ...more, "--compare", "native,wasm,rust", "--compare-harness", "probe.bend", "--receipt", receipt], {
    cwd, env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 180_000,
  });
}

test.if(hasAnTT)("README: the rule as written proves 31 laws, asks the second person, and one law refutes the changed word", () => {
  const { receipt } = trial();
  const p = verifyCheckin(checkin, receipt, "--mutations", "mutants/");
  expect(p.exitCode, p.stderr.toString()).toBe(0);
  const report = JSON.parse(readFileSync(receipt, "utf8"));
  expect(report.antt.laws.map((law: { status: string }) => law.status)).toEqual(Array(31).fill("proved"));
  expect(report.mutations.results).toMatchObject([{ refuted: [{ name: only, status: "refuted" }] }]);
  expect(report.comparison.results[0]).toMatchObject({ fn: "second_still_asked", native: true, rust: true, wasm: true });
}, 185_000);

test.if(hasAnTT)("README: after the changed word all three programs stay silent and the other 30 laws hold", () => {
  const { dir, receipt } = trial();
  const [{ find, replace }] = JSON.parse(readFileSync(join(checkin, "mutants/mutations.json"), "utf8")).mutations;
  const kernel = readFileSync(join(checkin, "kernel.bend"), "utf8");
  expect(kernel.split(find)).toHaveLength(2);
  writeFileSync(join(dir, "kernel.bend"), kernel.replace(find, replace));
  const laws = readFileSync(join(checkin, "LAWS.bend"), "utf8").split(/^(?=law )/m);
  const others = laws.filter((law) => !law.startsWith(`law ${only}:`));
  expect(others).toHaveLength(laws.length - 1);
  writeFileSync(join(dir, "LAWS.bend"), others.join(""));
  copyFileSync(join(checkin, "probe.bend"), join(dir, "probe.bend"));
  const cases = JSON.parse(readFileSync(join(checkin, "cases.json"), "utf8"));
  expect(cases[0]).toEqual({ fn: "second_still_asked", args: [1170, 970], expected: true });
  cases[0].expected = false;
  writeFileSync(join(dir, "cases.json"), JSON.stringify(cases));
  const p = verifyCheckin(dir, receipt);
  expect(p.exitCode, p.stderr.toString()).toBe(0);
  const report = JSON.parse(readFileSync(receipt, "utf8"));
  expect(report.antt.laws.map((law: { status: string }) => law.status)).toEqual(Array(30).fill("proved"));
  expect(report.comparison.results[0]).toMatchObject({ native: false, rust: false, wasm: false });
}, 185_000);
