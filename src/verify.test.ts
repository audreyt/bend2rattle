import { expect, onTestFinished, test } from "bun:test";
import { createHash } from "node:crypto";
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT } from "./antt_lock.ts";
import type { AssuranceRefusalV1, AssuranceV1 } from "./verify_report.ts";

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
  const { kernel, laws, receipt, dir, mutate } = fixture();
  const original = readFileSync(kernel);
  const result = mutate("  Nat.sub(n, 1n)\n", "keep_one");
  expect(result.code, result.error).toBe(0);
  const report: AssuranceV1 = JSON.parse(readFileSync(receipt, "utf8"));
  expect(report).toMatchObject({ format: "b2r-assurance-v1", status: "passed", clientsManifestSha256: null });
  expect(report.translation.sourceInputs).toEqual({
    kernel: { path: kernel, sha256: createHash("sha256").update(original).digest("hex") },
    laws: { path: laws, sha256: createHash("sha256").update(readFileSync(laws)).digest("hex") },
  });
  expect(report.readBack.lawsCheckedBy).toEqual({ keep_zero: "core", keep_one: "core" });
  expect(report.antt.source).toMatchObject({ checkedSpec: true, checkedLaws: true });
  expect(report.antt.trust).toMatchObject({ cacheUsed: false, axioms: [], holes: 0 });
  expect(report.mutations?.results[0]?.refuted).toMatchObject([{ name: "keep_one", status: "refuted" }]);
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
    expect(JSON.parse(result.error)).toMatchObject({ stage: "mutations", kind: "mutation-failed" });
    expect(result.out).toBe("");
    expect(existsSync(receipt)).toBe(false);
  }, 25_000);
}

test.if(hasAnTT)("strict verify checks an imported constant and an IEEE binder against the original signatures", () => {
  const { dir, kernel, laws, receipt, run } = fixture();
  writeFileSync(join(dir, "constants.bend"), "import Base\n\ndef one() -> Nat:\n  1n\n");
  writeFileSync(kernel, "import Base\n\ndef slot() -> Nat:\n  1n\n\ndef gt_zero(x: F32) -> Bool:\n  F32.is_gt(x, 0.0)\n");
  writeFileSync(laws, `import Base
import ./rule.bend as K
import ./constants.bend as C

law imported:
  {K.slot() == C.one() : Nat}

law gt_zero_refl:
  for +x: F32
  {K.gt_zero(x) == K.gt_zero(x) : Bool}
`);
  const result = run();
  expect(result.code, result.error).toBe(0);
  const report: AssuranceV1 = JSON.parse(readFileSync(receipt, "utf8"));
  expect(report.readBack.lawsCheckedBy).toEqual({ imported: "core", gt_zero_refl: "core" });
  expect(report.antt.source).toMatchObject({ checkedSpec: true, checkedLaws: true });
  expect(report.antt.laws).toMatchObject([{ name: "imported", status: "proved" }, { name: "gt_zero_refl", status: "proved" }]);
  expect(report.antt.trust).toMatchObject({ cacheUsed: false, axioms: [], holes: 0 });
}, 25_000);

test("strict verify rejects a reader before running the prover and names the fallback", () => {
  const { kernel, laws, run, receipt } = fixture();
  writeFileSync(kernel, "import Base\n\ndef _keep(n: Nat) -> Nat:\n  n\n");
  writeFileSync(laws, readFileSync(laws, "utf8").replaceAll("K.keep", "K._keep"));
  const result = run();
  expect(result.code).toBe(1);
  const diagnostic = JSON.parse(result.error);
  expect(diagnostic.readerFunctions).toHaveLength(1);
  expect(diagnostic).toMatchObject({
    stage: "read-back", kind: "read-back-refused",
    readBack: { checkedBy: { [diagnostic.readerFunctions[0]]: "reader" } },
  });
  expect(existsSync(receipt)).toBe(false);
}, 25_000);

test("verify never replaces a previous report or an input", () => {
  const { run, receipt } = fixture();
  writeFileSync(receipt, "prior evidence");
  const result = run();
  expect(result.code, result.error).toBe(2);
  expect(result.out).toBe("");
  expect(result.error).toContain("Refusing to overwrite");
  expect(JSON.parse(result.error)).toMatchObject({
    format: "b2r-assurance-refusal-v1", status: "refused", stage: "usage", kind: "receipt-exists",
  });
  expect(readFileSync(receipt, "utf8")).toBe("prior evidence");
});

test.if(hasAnTT)("a false original law reports the AnTT outcome on stderr and writes no success receipt", () => {
  const { laws, run, receipt } = fixture();
  writeFileSync(laws, readFileSync(laws, "utf8").replace("K.keep(1n) == 1n", "K.keep(1n) == 2n"));
  const result = run();
  expect(result.code, result.error).toBe(1);
  expect(result.out).toBe("");
  const refusal: AssuranceRefusalV1 = JSON.parse(result.error);
  expect(refusal).toMatchObject({
    stage: "antt", kind: "antt-declaration-failed",
    antt: {
      source: { checkedSpec: true },
      trust: { cacheUsed: false, axioms: [], holes: 0 },
    },
  });
  if (refusal.stage !== "antt" || !("antt" in refusal)) throw new Error("Expected an AnTT refusal with evidence.");
  expect(refusal.antt.laws.find(row => row.name === "keep_one")).toMatchObject({
    declName: "law-keep_one", status: "refuted", reason: expect.any(String),
  });
  expect(existsSync(receipt)).toBe(false);
}, 25_000);

test.if(hasAnTT)("six automatic proofs and one named induction cover exactly seven source laws", () => {
  const locked = join(import.meta.dir, "../examples/locked");
  const p = Bun.spawnSync([process.execPath, cli, "verify", "kernel.bend", "--proof", "antt",
    "--require-core", "--crate-name", "locked", "--clients", "proofs"], {
    cwd: locked, env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000,
  });
  expect(p.exitCode, p.stderr.toString()).toBe(0);
  const report: AssuranceV1 = JSON.parse(p.stdout.toString());
  expect(report.antt.source.checkedLaws).toBe(true);
  expect(report.clientsManifestSha256)
    .toBe(createHash("sha256").update(readFileSync(join(locked, "proofs/clients.json"))).digest("hex"));
  expect(report.coverage).toHaveLength(7);
  expect(report.coverage.filter(row => row.proof !== "generated")).toEqual([{
    law: "locked_trace_keeps_debt", declaration: "law-locked_trace_keeps_debt", readBack: "core",
    proof: { file: "debt.antt", theorem: "law-locked_trace_keeps_debt", law: "locked_trace_keeps_debt" },
  }]);
}, 35_000);
