import { expect, onTestFinished, test } from "bun:test";
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT } from "./antt_lock.ts";

const cli = join(import.meta.dir, "cli.ts");
const hasAnTT = Boolean(resolveAnTT());

function fixture() {
  const dir = mkdtempSync(join(tmpdir(), "assurance-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "rule.bend");
  const laws = join(dir, "LAWS.bend");
  const receipt = join(dir, "assurance.json");
  const plan = join(dir, "mutations.json");
  writeFileSync(kernel, "import Base\n\ndef keep(n: Nat) -> Nat:\n  n\n");
  writeFileSync(laws, `import Base
import ./rule.bend as K

law keep_zero:
  {K.keep(0n) == 0n : Nat}

law keep_one:
  {K.keep(1n) == 1n : Nat}
`);
  function run(...flags: string[]) {
    const result = Bun.spawnSync([process.execPath, cli, "verify", kernel, "--proof", "antt", "--require-core",
      "--receipt", receipt, ...flags], {
      cwd: dir, env: { ...process.env, TMPDIR: dir, BUN_RUNTIME_TRANSPILER_CACHE_PATH: "0" },
      stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 20_000,
    });
    return { code: result.exitCode, error: result.stderr.toString(), out: result.stdout.toString() };
  }
  function mutate(replace: string, law: string) {
    const edit = { name: "changed rule", find: "  n\n", replace, expect: { law } };
    writeFileSync(plan, JSON.stringify({ format: "b2r-mutations-v1", mutations: [edit] }));
    return run("--mutations", dir);
  }
  return { dir, kernel, laws, receipt, run, mutate };
}

test.if(hasAnTT)("verify preserves a proved baseline and requires a refutation of the named changed rule", () => {
  const { kernel, receipt, dir, mutate } = fixture();
  const original = readFileSync(kernel);
  const result = mutate("  Nat.sub(n, 1n)\n", "keep_one");
  expect(result.code, result.error).toBe(0);
  const report = JSON.parse(readFileSync(receipt, "utf8"));
  expect(report.readBack.lawsCheckedBy).toEqual({ keep_zero: "core", keep_one: "core" });
  expect(report.antt.source).toMatchObject({ checkedSpec: true, checkedLaws: true });
  expect(report.antt.trust).toMatchObject({ cacheUsed: false, axioms: [], holes: 0 });
  expect(report.mutations.results[0].refuted).toMatchObject([{ name: "keep_one", status: "refuted" }]);
  expect(report.binaryEquivalence).toBe("not-proved");
  expect(readFileSync(kernel)).toEqual(original);
  expect(readdirSync(dir).sort()).toEqual(["LAWS.bend", "assurance.json", "mutations.json", "rule.bend"]);
}, 25_000);

for (const [kind, replacement, target, reason] of [
  ["wrong target", "  Nat.sub(n, 1n)\n", "keep_zero", /expected refuted, got proved/],
  ["equivalent rewrite", "  Nat.add(n, 0n)\n", "keep_one", /expected refuted, got proved/],
  ["broken source", "  True{}\n", "keep_one", /Bend checker rejected/],
  ["absent target", "  1n+n\n", "keep", /expected one result/],
] as const) {
  test.if(hasAnTT)(`verify issues no receipt for a mutant with ${kind}`, () => {
    const { receipt, mutate } = fixture();
    const result = mutate(replacement, target);
    expect(result.code, result.error).toBe(1);
    expect(result.error).toMatch(reason);
    expect(result.out).toBe("");
    expect(existsSync(receipt)).toBe(false);
  }, 25_000);
}

test("strict verify rejects a reader before running the prover and names the fallback", () => {
  const { kernel, laws, run, receipt } = fixture();
  writeFileSync(kernel, "import Base\n\ndef _keep(n: Nat) -> Nat:\n  n\n");
  writeFileSync(laws, readFileSync(laws, "utf8").replaceAll("K.keep", "K._keep"));
  const result = run();
  expect(result.code).toBe(1);
  expect(JSON.parse(result.error).readerFunctions).toHaveLength(1);
  expect(existsSync(receipt)).toBe(false);
});

test("verify never replaces a previous report or an input", () => {
  const { run, receipt } = fixture();
  writeFileSync(receipt, "prior evidence");
  expect(run()).toMatchObject({ code: 2, error: expect.stringContaining("Refusing to overwrite") });
  expect(readFileSync(receipt, "utf8")).toBe("prior evidence");
});

test.if(hasAnTT)("six automatic proofs and one named induction cover exactly seven source laws", () => {
  const locked = join(import.meta.dir, "../examples/locked");
  const p = Bun.spawnSync([process.execPath, cli, "verify", "kernel.bend", "--proof", "antt",
    "--require-core", "--crate-name", "locked", "--clients", "proofs"], {
    cwd: locked, env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000,
  });
  expect(p.exitCode, p.stderr.toString()).toBe(0);
  const report = JSON.parse(p.stdout.toString());
  expect(report.antt.source.checkedLaws).toBe(true);
  expect(report.coverage).toHaveLength(7);
  expect(report.coverage.filter((row: { proof: unknown }) => row.proof !== "generated")).toEqual([{
    law: "locked_trace_keeps_debt", declaration: "law-locked_trace_keeps_debt", readBack: "core",
    proof: { file: "debt.antt", theorem: "law-locked_trace_keeps_debt", law: "locked_trace_keeps_debt" },
  }]);
}, 35_000);
