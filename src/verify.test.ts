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

test.if(hasAnTT)("verify refuses @unsafe definitions and laws declared outside LAWS.bend before evaluation", () => {
  const { dir, kernel, laws, receipt, run } = fixture();
  const baseKernel = readFileSync(kernel, "utf8");

  // 1. Inline @unsafe false law in kernel.
  writeFileSync(kernel, `${baseKernel}\nlaw fake:\n  {0n == 1n : Nat}\n@unsafe def fake():\n  fake()\n`);
  let res = run();
  expect(res.code).toBe(1);
  expect(JSON.parse(res.error)).toMatchObject({ stage: "translation", kind: "translation-failed" });
  expect(res.error).toMatch(/@unsafe/);
  expect(existsSync(receipt)).toBe(false);

  // 2. Imported @unsafe false law in helper module.
  writeFileSync(join(dir, "extra.bend"), "import Base\nlaw imp_fake:\n  {0n == 1n : Nat}\n@unsafe def imp_fake():\n  imp_fake()\n");
  writeFileSync(kernel, `import Base\nimport ./extra.bend as E\ndef keep(n: Nat) -> Nat:\n  n\n`);
  res = run();
  expect(res.code).toBe(1);
  expect(JSON.parse(res.error)).toMatchObject({ stage: "translation", kind: "translation-failed" });
  expect(res.error).toMatch(/@unsafe.*imp_fake/);
  expect(existsSync(receipt)).toBe(false);

  // 3. @unsafe non-law looping value in kernel must refuse without hanging.
  writeFileSync(kernel, `${baseKernel}\n@unsafe def spin(n: Nat) -> Nat:\n  spin(n)\n`);
  res = run();
  expect(res.code).toBe(1);
  expect(res.error).toMatch(/@unsafe.*spin/);
  expect(existsSync(receipt)).toBe(false);

  // 4. Non-@unsafe law declared outside LAWS.bend must also be refused.
  writeFileSync(kernel, `${baseKernel}\nlaw inline_ok:\n  {0n == 0n : Nat}\ndef inline_ok():\n  {==}\n`);
  res = run();
  expect(res.code).toBe(1);
  expect(res.error).toMatch(/law declaration\(s\) outside --laws.*inline_ok/);
  expect(existsSync(receipt)).toBe(false);

  // Positive control: clean kernel passes.
  writeFileSync(kernel, baseKernel);
  res = run();
  expect(res.code, res.error).toBe(0);
  expect(JSON.parse(readFileSync(receipt, "utf8"))).toMatchObject({ status: "passed" });
}, 30_000);

test.if(hasAnTT)("verify proves number and string literals inside list matches in core and refutes false laws", () => {
  const { dir, kernel, laws, receipt, run } = fixture();
  writeFileSync(kernel, `import Base

def read_wait(xs: List<Nat>) -> Nat:
  match xs:
    case 1n <> t:
      match t:
        case w <> _: w
        case []: 0n
    case 2n <> t:
      match t:
        case 3n <> u:
          match u:
            case w <> _: w
            case []: 9n
        case _: 0n
    case _: 0n

def read_u32(xs: List<U32>) -> Nat:
  match xs:
    case 1 <> t:
      match t:
        case w <> _: U32.to_nat(w)
        case []: 0n
    case _: 0n

def check_u32() -> Nat:
  read_u32([1, 7])

def read_str(xs: List<String>) -> Nat:
  match xs:
    case "go" <> t:
      match t:
        case _ <> _: 1n
        case []: 2n
    case _: 0n
`);
  writeFileSync(laws, `import Base
import ./rule.bend as K

law wait_one:
  for +w: Nat
  {K.read_wait([1n, w]) == w : Nat}

law wait_zero_head:
  for xs: List<Nat>
  {K.read_wait(0n <> xs) == 0n : Nat}

law wait_two_three:
  for +w: Nat
  {K.read_wait([2n, 3n, w]) == w : Nat}

law wait_u32_one:
  {K.check_u32() == 7n : Nat}

law wait_str_go:
  {K.read_str(["go"]) == 2n : Nat}
`);
  const ok = run();
  expect(ok.code, ok.error).toBe(0);
  const report: AssuranceV1 = JSON.parse(readFileSync(receipt, "utf8"));
  expect(report.readBack.checkedBy).toEqual({
    read_wait: "core", read_u32: "core", check_u32: "core", read_str: "core",
  });
  expect(report.readBack.lawsCheckedBy).toEqual({
    wait_one: "core", wait_zero_head: "core", wait_two_three: "core", wait_u32_one: "core", wait_str_go: "core",
  });

  // Negative control: wrong claim on read_wait must be refuted by AnTT.
  rmSync(receipt);
  const badLaws = join(dir, "bad_laws.bend");
  writeFileSync(badLaws, "import Base\nimport ./rule.bend as K\n\nlaw wait_wrong:\n  for +w: Nat\n  {K.read_wait([1n, w]) == 0n : Nat}\n");
  const bad = run("--laws", badLaws);
  expect(bad.code).toBe(1);
  expect(JSON.parse(bad.error)).toMatchObject({ stage: "antt", kind: "antt-declaration-failed" });
}, 35_000);

test.if(hasAnTT)("verify proves translatable laws and reports skipped custom-proposition laws honestly", () => {
  const { dir, kernel, laws, receipt, run } = fixture();
  writeFileSync(kernel, "import Base\n\ndef pick_first(xs: List<Nat>) -> Nat:\n  match xs:\n    case []: 0n\n    case h <> _: h\n");
  writeFileSync(laws, `import Base
import ./rule.bend as K

def InList(x: Nat, xs: List<Nat>) -> Type:
  match xs:
    case []: Empty
    case h <> t: Either<{x == h : Nat}, InList(x, t)>

type Mem<x: Nat> is Type:
  Here{}

law pick_nil:
  {K.pick_first([]) == 0n : Nat}

law pick_in_list:
  for h: Nat
  for t: List<Nat>
  InList(K.pick_first(h <> t), h <> t)

law custom_adt:
  for +x: Nat
  Mem<x>

law custom_hyp:
  for +x: Nat
  for xs: List<Nat>
  for h: InList(x, xs)
  {K.pick_first(x <> xs) == x : Nat}
`);
  const ok = run();
  expect(ok.code, ok.error).toBe(0);
  const report: AssuranceV1 = JSON.parse(readFileSync(receipt, "utf8"));
  expect(report.readBack.lawsCheckedBy).toEqual({ pick_nil: "core" });
  expect(report.readBack.skippedLaws?.map((p) => p.name)).toEqual([
    "law pick_in_list", "law custom_adt", "law custom_hyp",
  ]);
  expect(ok.out).toContain("skipped-laws=3");

  // Negative control 1: false equational law beside custom prop must still be refuted.
  rmSync(receipt);
  const badLaws = join(dir, "bad.bend");
  writeFileSync(badLaws, `import Base
import ./rule.bend as K
type Mem<x: Nat> is Type:
  Here{}
law custom_adt:
  for +x: Nat
  Mem<x>
law false_eq:
  {K.pick_first([]) == 1n : Nat}
`);
  const bad = run("--laws", badLaws);
  expect(bad.code).toBe(1);
  expect(JSON.parse(bad.error)).toMatchObject({ stage: "antt", kind: "antt-declaration-failed" });

  // Negative control 2: file with only custom-proposition laws (0 translatable) is refused.
  const onlyCustom = join(dir, "only_custom.bend");
  writeFileSync(onlyCustom, "import Base\nimport ./rule.bend as K\ntype Mem<x: Nat> is Type:\n  Here{}\nlaw custom_adt:\n  for +x: Nat\n  Mem<x>\n");
  const none = run("--laws", onlyCustom);
  expect(none.code).toBe(1);
  expect(JSON.parse(none.error)).toMatchObject({ stage: "translation", kind: "translation-failed" });
}, 35_000);

test.if(hasAnTT)("verify checks closed whole-program choice laws compositionally and refutes a wrong closed law", () => {
  const { dir, kernel, laws, receipt, run } = fixture();
  writeFileSync(kernel, `import Base

def lex_lt(a: +List<Nat>, b: +List<Nat>) -> Bool:
  match a b:
    case Nil{} Nil{}: False{}
    case Nil{} Con{_, _}: True{}
    case Con{_, _} Nil{}: False{}
    case Con{+ha, ta} Con{+hb, tb}:
      Bool.or(Nat.is_lt(ha, hb), Bool.and(Nat.is_eq(ha, hb), lex_lt(ta, tb)))

def pick_vec(lt: Bool, a: +List<Nat>, b: +List<Nat>) -> +List<Nat>:
  match lt:
    case True{}: a
    case False{}: b

def min_vec(+a: +List<Nat>, +b: +List<Nat>) -> +List<Nat>:
  pick_vec(lex_lt(a, b), a, b)

def best_row(rows: +List<+List<Nat>>, cur: +List<Nat>) -> +List<Nat>:
  match rows:
    case Nil{}: cur
    case Con{h, t}: best_row(t, min_vec(h, cur))

def head_id(xs: +List<Nat>) -> Nat:
  match xs:
    case Con{_, Con{id, _}}: id
    case _: 0n

def choose(rows: +List<+List<Nat>>, +now: Nat) -> Nat:
  head_id(best_row(rows, [9999n, 0n, now]))

def scene_at(+now: Nat) -> Nat:
  choose([[50n, 1n, now], [30n, 2n, now], [20n, 3n, now], [40n, 4n, now], [15n, 5n, now]], now)
`);
  writeFileSync(laws, `import Base
import ./rule.bend as K

law closed_1:
  {K.scene_at(100n) == 5n : Nat}

law closed_2:
  {K.scene_at(200n) == 5n : Nat}

law closed_3:
  {K.scene_at(300n) == 5n : Nat}

law closed_4:
  {K.scene_at(400n) == 5n : Nat}

law closed_5:
  {K.scene_at(500n) == 5n : Nat}
`);
  const ok = run();
  expect(ok.code, ok.error).toBe(0);
  const report: AssuranceV1 = JSON.parse(readFileSync(receipt, "utf8"));
  expect(report.readBack.checkedBy?.scene_at).toBe("core");
  expect(report.readBack.lawsCheckedBy).toEqual({
    closed_1: "core", closed_2: "core", closed_3: "core", closed_4: "core", closed_5: "core",
  });

  // Negative control: wrong closed outcome is refuted.
  rmSync(receipt);
  const badLaws = join(dir, "bad_closed.bend");
  writeFileSync(badLaws, "import Base\nimport ./rule.bend as K\n\nlaw closed_wrong:\n  {K.scene_at(100n) == 4n : Nat}\n");
  const bad = run("--laws", badLaws);
  expect(bad.code).toBe(1);
  expect(JSON.parse(bad.error)).toMatchObject({ stage: "antt", kind: "antt-declaration-failed" });
}, 35_000);
