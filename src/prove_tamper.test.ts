import { describe, expect, test } from "bun:test";
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { ANTT_LOCK_PATH, resolveAnTT } from "./antt_lock.ts";
import { runBend2Rattle } from "./cli.ts";
import { formatProveResult, proveCrate } from "./prove.ts";

const REPO = resolve(import.meta.dir, "..");
const LOCK = join(REPO, "bend-compiler.lock.json");

const WALLET_KERNEL = `import Base

def transfer(+amount: Nat, +payer: Nat, +payee: Nat) -> Nat & Nat:
  Bool.pick(Nat & Nat, Nat.is_le(amount, payer),
    (Nat.sub(payer, amount), Nat.add(payee, amount)),
    (payer, payee))

def sum(accounts: Nat & Nat) -> Nat:
  (a, b) = accounts
  Nat.add(a, b)

def payer_after(accounts: Nat & Nat) -> Nat:
  (a, b) = accounts
  a
`;

const WALLET_LAWS = `import Base
import ./kernel.bend as K

law total_unchanged:
  for +amount: Nat
  for +payer: Nat
  for +payee: Nat
  {K.sum(K.transfer(amount, payer, payee)) == Nat.add(payer, payee) : Nat}

law payer_never_gains:
  for +amount: Nat
  for +payer: Nat
  for +payee: Nat
  {Nat.is_le(K.payer_after(K.transfer(amount, payer, payee)), payer) == True{} : Bool}
`;

function replaceOnce(path: string, oldText: string, newText: string): void {
  const src = readFileSync(path, "utf8");
  const count = src.split(oldText).length - 1;
  expect(count).toBe(1);
  writeFileSync(path, src.replace(oldText, newText));
}

describe("bend2rattle prove source verification and tamper resistance", () => {
  const hasAnTT = Boolean(resolveAnTT(ANTT_LOCK_PATH));

  test("refuses tampered law statements and tampered specs while keeping false laws refuted", async () => {
    if (!hasAnTT) return;
    const dir = mkdtempSync(join(tmpdir(), "b2r-tamper-test-"));
    try {
      const kernel = join(dir, "kernel.bend");
      const laws = join(dir, "LAWS.bend");
      const baseOut = join(dir, "out");
      writeFileSync(kernel, WALLET_KERNEL);
      writeFileSync(laws, WALLET_LAWS);

      await runBend2Rattle({
        compilerLock: LOCK,
        kernel,
        laws,
        out: baseOut,
        crateName: "wallet",
        allowUnprovedLaws: true,
        check: false,
        structural: true,
        lawsModule: true,
      });

      const makeCopy = (name: string): string => {
        const copy = join(dir, name);
        cpSync(baseOut, copy, { recursive: true });
        return copy;
      };

      // 1. statement-made-trivial: law body/type changed to `true ≡ true` -> must be refused, exit != 0.
      const trivial = makeCopy("statement-made-trivial");
      replaceOnce(
        join(trivial, "proofs/Lib.antt"),
        "((specs.sum ((specs.transfer (amount) (payer) (payee)))) ≡ ((payer) + (payee)))",
        "(true ≡ true)",
      );
      const trivialRes = await proveCrate({ dir: trivial, kernel, laws });
      expect(trivialRes.exitCode).not.toBe(0);
      expect(trivialRes.laws.find((l) => l.name === "total_unchanged")?.status).not.toBe("proved");
      expect(trivialRes.laws.find((l) => l.name === "total_unchanged")?.detail).toContain("does not match law");
      expect(trivialRes.laws.find((l) => l.name === "payer_never_gains")?.status).toBe("proved");

      // 2. statement-with-false-premise: law gets premise `(true ≡ false) → ` -> must be refused, exit != 0.
      const falsePrem = makeCopy("statement-with-false-premise");
      replaceOnce(
        join(falsePrem, "proofs/Lib.antt"),
        "law-total_unchanged : (amount : ℕ) → (payer : ℕ) → (payee : ℕ) → ",
        "law-total_unchanged : (amount : ℕ) → (payer : ℕ) → (payee : ℕ) → (true ≡ false) → ",
      );
      const premRes = await proveCrate({ dir: falsePrem, kernel, laws });
      expect(premRes.exitCode).not.toBe(0);
      expect(premRes.laws.find((l) => l.name === "total_unchanged")?.status).not.toBe("proved");
      expect(premRes.laws.find((l) => l.name === "payer_never_gains")?.status).toBe("proved");

      // 3. spec-does-nothing: transfer in specs/Lib.antt moves no money -> must be refused, exit != 0.
      const badSpec = makeCopy("spec-does-nothing");
      replaceOnce(
        join(badSpec, "specs/Lib.antt"),
        "((TupleNatNat (((payer) - (amount))) (((payee) + (amount)))))",
        "((TupleNatNat (payer) (payee)))",
      );
      const specRes = await proveCrate({ dir: badSpec, kernel, laws });
      expect(specRes.exitCode).not.toBe(0);
      expect(specRes.spec.ok).toBe(false);
      expect(specRes.message).toContain("specification mismatch");
      expect(specRes.source.checkedLaws).toBe(false);
      expect(specRes.laws.every((l) => l.status !== "proved")).toBe(true);

      // 4. statement-false: law becomes false -> stays refuted, exit 1.
      const falseStmt = makeCopy("statement-false");
      replaceOnce(
        join(falseStmt, "proofs/Lib.antt"),
        "≡ ((payer) + (payee)))",
        "≡ ((payer) + ((payee) + 1)))",
      );
      const falseRes = await proveCrate({ dir: falseStmt, kernel, laws });
      expect(falseRes.exitCode).toBe(1);
      expect(falseRes.laws.find((l) => l.name === "total_unchanged")?.status).toBe("refuted");

      // 5. Deleting a law from BOTH proofs/Lib.antt and bend2rattle.manifest.json must still fail.
      const hidden = makeCopy("deleted-law-and-manifest");
      replaceOnce(
        join(hidden, "proofs/Lib.antt"),
        /law-total_unchanged[\s\S]*?(?=law-payer_never_gains)/.exec(
          readFileSync(join(hidden, "proofs/Lib.antt"), "utf8"),
        )![0],
        "",
      );
      const forgedManifest = JSON.parse(readFileSync(join(hidden, "bend2rattle.manifest.json"), "utf8"));
      forgedManifest.laws = forgedManifest.laws.filter((l: { name: string }) => l.name !== "total_unchanged");
      writeFileSync(join(hidden, "bend2rattle.manifest.json"), JSON.stringify(forgedManifest, null, 2));
      const hiddenRes = await proveCrate({ dir: hidden, kernel, laws });
      expect(hiddenRes.exitCode).not.toBe(0);
      expect(hiddenRes.laws.find((l) => l.name === "total_unchanged")?.status).toBe("unproved");

      // 6. Named false premise `(h : true ≡ false) →` must also be refused.
      const namedPrem = makeCopy("named-false-premise");
      replaceOnce(
        join(namedPrem, "proofs/Lib.antt"),
        "law-total_unchanged : (amount : ℕ) → (payer : ℕ) → (payee : ℕ) → ",
        "law-total_unchanged : (amount : ℕ) → (payer : ℕ) → (payee : ℕ) → (h : true ≡ false) → ",
      );
      const namedPremRes = await proveCrate({ dir: namedPrem, kernel, laws });
      expect(namedPremRes.exitCode).not.toBe(0);
      expect(namedPremRes.laws.find((l) => l.name === "total_unchanged")?.status).not.toBe("proved");

      // 7. Tampered spec with manifest.json deleted altogether must still be refused.
      const noManifest = makeCopy("spec-tampered-no-manifest");
      replaceOnce(
        join(noManifest, "specs/Lib.antt"),
        "((TupleNatNat (((payer) - (amount))) (((payee) + (amount)))))",
        "((TupleNatNat (payer) (payee)))",
      );
      rmSync(join(noManifest, "bend2rattle.manifest.json"));
      const noManRes = await proveCrate({ dir: noManifest, kernel, laws });
      expect(noManRes.exitCode).not.toBe(0);
      expect(noManRes.spec.ok).toBe(false);

      // 8. --laws without --kernel is rejected with exit 2.
      const lawsOnlyRes = await proveCrate({ dir: baseOut, laws });
      expect(lawsOnlyRes.exitCode).toBe(2);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }, 30_000); // Eight end-to-end cases share this fixture and one test clock.

  test("verifies laws with hypotheses against Bend source (examples/lists)", async () => {
    if (!hasAnTT) return;
    const dir = mkdtempSync(join(tmpdir(), "b2r-hyp-verify-"));
    try {
      const kernel = join(REPO, "examples/lists/kernel.bend");
      const laws = join(REPO, "examples/lists/LAWS.bend");
      const out = join(dir, "lists");
      await runBend2Rattle({
        compilerLock: LOCK,
        kernel,
        laws,
        out,
        crateName: "lists",
        allowUnprovedLaws: true,
        check: false,
        structural: true,
        lawsModule: true,
      });
      const ok = await proveCrate({ dir: out, kernel, laws });
      expect(ok.exitCode).toBe(0);
      expect(ok.laws.length).toBe(13);
      expect(ok.laws.every((l) => l.status === "proved")).toBe(true);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  test("accepts hand-written proof bodies and reordered binders in proofs/Lib.antt when statement and spec match", async () => {
    if (!hasAnTT) return;
    const dir = mkdtempSync(join(tmpdir(), "b2r-handproof-test-"));
    try {
      const kernel = join(dir, "kernel.bend");
      const laws = join(dir, "LAWS.bend");
      const out = join(dir, "out");
      writeFileSync(kernel, WALLET_KERNEL);
      writeFileSync(laws, WALLET_LAWS);

      await runBend2Rattle({
        compilerLock: LOCK,
        kernel,
        laws,
        out,
        crateName: "wallet",
        allowUnprovedLaws: true,
        check: false,
        structural: true,
        lawsModule: true,
      });

      // Replace law-total_unchanged with a manual proof (helper lemma + reordered binders),
      // keeping the mathematical statement and specs/Lib.antt intact.
      const proofsPath = join(out, "proofs/Lib.antt");
      const orig = readFileSync(proofsPath, "utf8");
      const edited = orig.replace(
        /law-total_unchanged :[^\n]*\nunfolding[^\n]*\nlaw-total_unchanged [^\n]*/,
        [
          "total_helper : (a p q : ℕ) → specs.sum (specs.transfer a p q) ≡ p + q",
          "unfolding specs.transfer specs.sum",
          "total_helper a p q = grind",
          "",
          "law-total_unchanged : (payer : ℕ) → (amount : ℕ) → (payee : ℕ) → ((specs.sum ((specs.transfer (amount) (payer) (payee)))) ≡ ((payer) + (payee)))",
          "law-total_unchanged payer amount payee = total_helper amount payer payee",
        ].join("\n"),
      );
      expect(edited).not.toBe(orig);
      writeFileSync(proofsPath, edited);

      const res = await proveCrate({ dir: out, kernel, laws });
      expect(res.exitCode).toBe(0);
      expect(res.source.checkedSpec).toBe(true);
      expect(res.source.checkedLaws).toBe(true);
      expect(res.laws.map((l) => [l.name, l.status])).toEqual([
        ["total_unchanged", "proved"],
        ["payer_never_gains", "proved"],
      ]);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  test.each(["neither", "kernel", "both"] as const)("states plainly what was and was not compared with %s source input(s)", async (inputs) => {
    if (!hasAnTT) return;
    const dir = mkdtempSync(join(tmpdir(), "b2r-provenance-test-"));
    try {
      const kernel = join(dir, "kernel.bend");
      const laws = join(dir, "LAWS.bend");
      const out = join(dir, "out");
      writeFileSync(kernel, WALLET_KERNEL);
      writeFileSync(laws, WALLET_LAWS);

      await runBend2Rattle({
        compilerLock: LOCK,
        kernel,
        laws,
        out,
        crateName: "wallet",
        allowUnprovedLaws: true,
        check: false,
        structural: true,
        lawsModule: true,
      });

      const source = inputs === "neither" ? {} : inputs === "kernel" ? { kernel } : { kernel, laws };
      const result = await proveCrate({ dir: out, ...source });
      expect(result.exitCode).toBe(0);
      const report = formatProveResult(result);
      if (inputs === "neither") {
        expect(report).toMatch(/not compared/i);
        expect(report).toContain("--kernel");
        expect(report).toContain("--laws");
      } else if (inputs === "kernel") {
        expect(report).toContain("specs/Lib.antt");
        expect(report).toMatch(/law statements.*not compared/i);
      } else {
        expect(report).toContain("compared specs/Lib.antt and law statements");
        expect(report).not.toMatch(/not compared/i);
      }
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });
});
