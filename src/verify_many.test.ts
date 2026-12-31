import { expect, onTestFinished, test } from "bun:test";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT } from "./antt_lock.ts";

const cli = join(import.meta.dir, "cli.ts");
const locked = join(import.meta.dir, "../examples/locked");
const hasAnTT = Boolean(resolveAnTT());
const file = "Debt.antt";
const inductionLaw = "locked_trace_keeps_debt";
const theorem = (law: string) => `law-${law}`;
const mergeLaws = Array.from({ length: 6 }, (_, i) => `merge_${i}`);
const bindings = Array.from({ length: 14 }, (_, i) => {
  const law = `trace_${i}_keeps_debt`;
  return { file, theorem: theorem(law), law };
});
const declarations = bindings.map(binding => binding.theorem);
const changedTrace = 7;
// 11 s on a laptop, 35 s on a CI runner.
const timeout = 90_000;

// These laws need a proof by hand, or a client would have nothing to add. The count of the edits
// has to be general in the induction and the flag must not be: `queued` is not true for every flag.
// b2r makes the changing arguments general all together or not at all.
const trace = (name: string) => `def ${name}(xs: List<&2, EditStep>, queued: Bool, seen: Nat) -> Bool:
  match xs:
    case Nil{}:
      queued
    case Con{Unrelated{}, tail}:
      ${name}(tail, pending(plan(False{}, False{}, False{}), queued), seen)
    case Con{More{_}, tail}:
      ${name}(tail, pending(plan(True{}, False{}, True{}), queued), 1n+seen)
`;
const traceLaw = (law: string, name: string) => `law ${law}:
  for xs: List<&2, K.EditStep>
  {K.${name}(xs, True{}, 0n) == True{} : Bool}
`;
const traceProof = (declaration: string, name: string) => `pub ${declaration} : (xs : specs.ListEditStep) → ((specs.${name} (xs) (true) (0)) ≡ true)
unfolding specs.${name} specs.pending specs.plan
${declaration} xs = go xs zero
  where
    go : (xs : specs.ListEditStep) (seen : ℕ) → specs.${name} xs true seen ≡ true
    go specs.NilEditStep _ = refl
    go (specs.ConEditStep specs.Unrelated tail) seen = go tail seen
    go (specs.ConEditStep (specs.More _) tail) seen = go tail (seen + 1)
`;

type Variant = "unbound" | "mapped" | "weak" | "missing" | "duplicate" | "helper";

function exampleParts(path: string, marker: string) {
  const text = readFileSync(join(locked, path), "utf8");
  const index = text.indexOf(marker);
  if (index < 0) throw new Error(`Expected ${marker} in examples/locked/${path}`);
  return [text.slice(0, index), text.slice(index)] as const;
}

function verify(variant: Variant) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-verify-many-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const [kernel] = exampleParts("kernel.bend", "def locked(");
  const [laws] = exampleParts("LAWS.bend", `law ${inductionLaw}:`);
  const [imports] = exampleParts("proofs/debt.antt", `pub ${theorem(inductionLaw)}`);
  const automatic = [...Array.from(laws.matchAll(/(?<=^law )\w+(?=:$)/gm), match => match[0]), ...mergeLaws];
  const merges = mergeLaws.map((law, i) =>
    `law ${law}:\n  {K.visible(K.Merge{}, ${i}n, ${i + 1}n) == ${i + 1}n : Nat}\n`);
  // Separate recursive definitions keep each obligation independent.
  writeFileSync(join(dir, "kernel.bend"), kernel +
    bindings.map((_, i) => trace(`trace_${i}`)).join("\n"));
  writeFileSync(join(dir, "LAWS.bend"), laws + merges.join("\n") + "\n" +
    bindings.map(({ law }, i) => traceLaw(law, `trace_${i}`)).join("\n"));

  const clients = join(dir, "clients");
  const receipt = join(dir, "assurance.json");
  mkdirSync(clients);
  writeFileSync(join(clients, "clients.json"), JSON.stringify({
    format: "b2r-clients-v1",
    modules: [{ file, theorems: declarations }],
    bindings: variant === "unbound" ? undefined : variant === "duplicate"
      ? [...bindings, ...bindings.slice(changedTrace, changedTrace + 1)] : bindings,
  }));
  writeFileSync(join(clients, file), `${imports}from Prim.Native.Nat use zero, ℕ, ◌+◌\n\n${bindings.map(({ theorem: name }, i) => {
    if (i === changedTrace && variant === "missing") return "";
    if (i === changedTrace && variant === "weak") {
      return `pub ${name} : (xs : specs.ListEditStep) → true ≡ true\n${name} xs = refl\n`;
    }
    return traceProof(i === changedTrace && variant === "helper" ? "helper_7" : name, `trace_${i}`);
  }).join("\n")}`);

  const p = Bun.spawnSync([process.execPath, cli, "verify", "kernel.bend", "--proof", "antt",
    "--require-core", "--crate-name", "locked", "--clients", clients, "--receipt", receipt], {
    cwd: dir, env: { ...process.env, TMPDIR: dir, BUN_RUNTIME_TRANSPILER_CACHE_PATH: "0" },
    stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout,
  });
  return { automatic, code: p.exitCode, out: p.stdout.toString(), error: p.stderr.toString(), receipt };
}

function refuse(variant: Exclude<Variant, "mapped">) {
  const { automatic, code, out, error, receipt } = verify(variant);
  expect(code, error).toBe(1);
  expect(out).toBe("");
  expect(existsSync(receipt)).toBe(false);
  const failed: import("./verify_report.ts").AssuranceRefusalV1 = JSON.parse(error);
  const { reason, status } = failed;
  expect(status).toBe("refused");
  expect(failed.format).toBe("b2r-assurance-refusal-v1");
  if (variant === "duplicate") {
    expect(failed).toMatchObject({ stage: "clients", kind: "clients-invalid" });
  } else {
    if (!("antt" in failed) || !failed.antt) throw new Error(`No per-law evidence: ${error}`);
    const { spec, laws, theorems, trust } = failed.antt;
    expect(spec.ok).toBe(true);
    expect(trust).toMatchObject({ holes: 0, axioms: [], cacheUsed: false });
    expect(laws).toHaveLength(26);
    const notProved = laws.filter(row => row.status !== "proved");
    if (variant === "unbound") {
      expect(notProved).toHaveLength(14);
      expect(notProved.every(row => row.status === "not found")).toBe(true);
    } else {
      expect(notProved).toMatchObject([{
        name: "trace_7_keeps_debt", status: "unproved",
        diagnostic: { kind: "declaration-rejected", anttKind: variant === "weak" ? "TypeMismatch" : "Scope" },
      }]);
    }
    expect(theorems).toHaveLength(variant === "missing" ? 13 : 14);
    expect(theorems.every(row => row.status === "proved")).toBe(true);
  }
  return { automatic, reason };
}

test.if(hasAnTT)("verify proves only 12 of 26 laws without bindings, even with 14 proved clients", () => {
  const { automatic, reason } = refuse("unbound");
  expect(reason).toMatch(/^Summary: spec=ok laws=12\/26 proved .* theorems=14\/14 proved\b/m);
  const provedLaws = Array.from(reason.matchAll(/^law +proved +(\w+)$/gm), match => match[1]);
  expect(provedLaws.sort()).toEqual(automatic.toSorted());
  const notFound = Array.from(reason.matchAll(/^law +not found +(\w+)\b/gm), match => match[1]);
  expect(notFound.sort()).toEqual(bindings.map(({ law }) => law).sort());
}, timeout + 5_000);

test.if(hasAnTT)("verify reports 26 proved laws, attributing exactly 14 to explicit induction proofs", () => {
  const { automatic, code, out, error, receipt } = verify("mapped");
  expect(code, error).toBe(0);
  expect(out).toMatch(/^Verified: laws=26 client-declarations=14\b/);
  const report = JSON.parse(readFileSync(receipt, "utf8"));
  const coverage = [
    ...automatic.map(law => ({ law, declaration: `law-${law}`, readBack: "core", proof: "generated" })),
    ...bindings.map(binding => ({ law: binding.law, declaration: binding.theorem, readBack: "core", proof: binding })),
  ];
  expect(report).toMatchObject({
    format: "b2r-assurance-v1",
    status: "passed",
    requireCore: true,
    antt: {
      source: { checkedSpec: true, checkedLaws: true },
      trust: { cacheUsed: false, axioms: [], holes: 0 },
    },
  });
  expect(report.coverage).toHaveLength(26);
  expect(report.coverage).toEqual(expect.arrayContaining(coverage));
  expect(report.antt.laws).toHaveLength(26);
  expect(report.antt.laws).toEqual(expect.arrayContaining(coverage.map(({ law, declaration }) =>
    ({ name: law, declName: declaration, status: "proved" }))));
  expect(report.antt.theorems).toHaveLength(14);
  expect(report.antt.theorems).toEqual(expect.arrayContaining(declarations.map(name =>
    ({ file, name, declName: name, status: "proved" }))));
}, timeout + 5_000);

const absent = /^law +unproved +trace_7_keeps_debt — declaration rejected \(Scope\): .* has no `law-trace_7_keeps_debt`/m;
for (const [variant, description, ...diagnostics] of [
  ["weak", "a same-name proof of true ≡ true",
    /^law +unproved +trace_7_keeps_debt — declaration rejected \(TypeMismatch\)/m,
    /^theorem +proved +Debt\.antt:law-trace_7_keeps_debt$/m],
  ["missing", "a missing theorem", absent,
    /^Summary: spec=ok laws=25\/26 proved .* theorems=13\/13 proved\b/m],
  ["duplicate", "a duplicate binding",
    /^Duplicate clients\.json binding for law trace_7_keeps_debt\.$/],
  ["helper", "a renamed helper in place of the bound theorem", absent,
    /^theorem +proved +Debt\.antt:helper_7$/m],
] as const) {
  test.if(hasAnTT)(`verify refuses ${description} without a receipt`, () => {
    const { reason } = refuse(variant);
    for (const diagnostic of diagnostics) expect(reason).toMatch(diagnostic);
  }, timeout + 5_000);
}
