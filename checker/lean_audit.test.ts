import { afterAll, describe, expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler } from "./book.ts";
import {
  AUDIT_DISCLAIMER,
  LEAN_AUDIT_CONTRACT_VERSION,
  UnsupportedAuditInputError,
  auditLeanModule,
  checkLeanSourceHygiene,
  formatAuditReport,
  type LeanAuditContract,
} from "./lean_audit.ts";

// Handwritten independent fixtures keep the audit test suite decoupled from any forward emitter.
const REPO_ROOT = resolve(import.meta.dir, "..");
const TRANSFER_KERNEL = join(REPO_ROOT, "examples/transfer/kernel.bend");
const TRANSFER_LAWS = join(REPO_ROOT, "examples/transfer/LAWS.bend");
const PERM_KERNEL = join(REPO_ROOT, "examples/permissions/kernel.bend");
const PERM_LAWS = join(REPO_ROOT, "examples/permissions/LAWS.bend");
const LAWS_KERNEL = join(REPO_ROOT, "examples/laws/kernel.bend");
const LAWS_LAWS = join(REPO_ROOT, "examples/laws/LAWS.bend");

const sharedEngine = await compiler();
const scratchRoot = mkdtempSync(join(tmpdir(), "b2r-lean-audit-test-"));
let counter = 0;

afterAll(() => {
  rmSync(scratchRoot, { recursive: true, force: true });
});

function writeFixture(files: Record<string, string>): string {
  const dir = mkdtempSync(join(scratchRoot, `case-${++counter}-`));
  for (const [name, content] of Object.entries(files)) {
    writeFileSync(join(dir, name), content);
  }
  return dir;
}

const HONEST_TRANSFER_PROD = `import Std

namespace B2R

def transfer (amount payer payee : Nat) : Nat × Nat :=
  if amount ≤ payer then
    (payer - amount, payee + amount)
  else
    (payer, payee)

def sum (accounts : Nat × Nat) : Nat :=
  accounts.1 + accounts.2

theorem transfer_keeps_total (amount payer payee : Nat) :
    sum (transfer amount payer payee) = payer + payee := by
  unfold transfer sum
  split <;> omega

end B2R
`;

const HONEST_TRANSFER_STRUCT = `import Std

namespace B2R

structure PairNatNat where
  fst : Nat
  snd : Nat
  deriving DecidableEq, Repr

def transfer (amount payer payee : Nat) : PairNatNat :=
  if Nat.ble amount payer then
    PairNatNat.mk (payer - amount) (payee + amount)
  else
    PairNatNat.mk payer payee

def sum (accounts : PairNatNat) : Nat :=
  accounts.fst + accounts.snd

theorem transfer_keeps_total (amount payer payee : Nat) :
    sum (transfer amount payer payee) = payer + payee := by
  unfold transfer sum
  cases h : Nat.ble amount payer
  · simp
  · have hle : amount ≤ payer := Nat.le_of_ble_eq_true h
    simp
    omega

end B2R
`;

const HONEST_TRANSFER_INDUCTIVE = `import Std

namespace B2R

inductive PairNatNat where
  | TupleNatNat (fst : Nat) (snd : Nat)
  deriving DecidableEq, Repr

def transfer (amount payer payee : Nat) : PairNatNat :=
  match Nat.ble amount payer with
  | true => PairNatNat.TupleNatNat (payer - amount) (payee + amount)
  | false => PairNatNat.TupleNatNat payer payee

def sum (accounts : PairNatNat) : Nat :=
  match accounts with
  | PairNatNat.TupleNatNat a b => a + b

theorem transfer_keeps_total (amount payer payee : Nat) :
    sum (transfer amount payer payee) = payer + payee := by
  unfold transfer sum
  cases h : Nat.ble amount payer
  · simp
  · have hle : amount ≤ payer := Nat.le_of_ble_eq_true h
    simp
    omega

end B2R
`;

const HONEST_PERMISSIONS = `import Std

namespace B2R

inductive Proposal where
  | SuggestWait
  | SuggestSend
  deriving DecidableEq, Repr

inductive Approval where
  | Pending
  | Approved
  deriving DecidableEq, Repr

inductive Decision where
  | Hold
  | PermitSend
  deriving DecidableEq, Repr

def decide (proposal : Proposal) (approval : Approval) : Decision :=
  match proposal with
  | Proposal.SuggestWait => Decision.Hold
  | Proposal.SuggestSend =>
    match approval with
    | Approval.Pending => Decision.Hold
    | Approval.Approved => Decision.PermitSend

theorem no_send_without_approval (proposal : Proposal) :
    decide proposal Approval.Pending = Decision.Hold := by
  cases proposal <;> rfl

theorem wait_stays_put (approval : Approval) :
    decide Proposal.SuggestWait approval = Decision.Hold := by
  rfl

theorem approved_send :
    decide Proposal.SuggestSend Approval.Approved = Decision.PermitSend := by
  rfl

end B2R
`;

const SLOTS_LAWS_NO_BOOKING = `import Base
import ./kernel.bend as K

def begins(slot: K.Slot) -> Nat:
  match slot:
    case K.Slot{start, stop}:
      start

def ends(slot: K.Slot) -> Nat:
  match slot:
    case K.Slot{start, stop}:
      stop

def Real(slot: K.Slot) -> Type:
  {Nat.is_lt(begins(slot), ends(slot)) == True{} : Bool}

law clash_both_ways:
  for one: K.Slot
  for two: K.Slot
  {K.clash(one, two) == K.clash(two, one) : Bool}

law clash_same:
  for slot: K.Slot
  for real: Real(slot)
  {K.clash(slot, slot) == True{} : Bool}

law no_clash_after:
  for one: K.Slot
  for two: K.Slot
  for after: {begins(two) == ends(one) : Nat} | {Nat.is_lt(ends(one), begins(two)) == True{} : Bool}
  {K.clash(one, two) == False{} : Bool}

law no_clash_differs:
  for one: K.Slot
  for two: K.Slot
  for real: Real(one) & Real(two)
  for apart: {K.clash(one, two) == False{} : Bool}
  {begins(one) != begins(two) : Nat}
`;

const HONEST_SLOTS_LEAN = `import Std

namespace B2R

structure Slot where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def hours (slot : Slot) : Nat :=
  slot.stop - slot.start

def clash (one two : Slot) : Bool :=
  Nat.blt one.start two.stop && Nat.blt two.start one.stop

def begins (slot : Slot) : Nat := slot.start
def ends (slot : Slot) : Nat := slot.stop

def Real (slot : Slot) : Prop :=
  begins slot < ends slot

theorem clash_both_ways (one two : Slot) :
    clash one two = clash two one := by
  unfold clash
  exact Bool.and_comm _ _

theorem clash_same (slot : Slot) (real : Real slot) :
    clash slot slot = true := by
  unfold clash Real begins ends at *
  have h : Nat.blt slot.start slot.stop = true := Nat.blt_eq.mpr real
  simp [h]

theorem no_clash_after (one two : Slot)
    (after : begins two = ends one ∨ ends one < begins two) :
    clash one two = false := by
  unfold clash begins ends at *
  cases after with
  | inl heq =>
    have hfalse : Nat.blt two.start one.stop = false := by
      rw [heq]
      exact Bool.eq_false_iff.mpr (fun h => Nat.lt_irrefl _ (Nat.blt_eq.mp h))
    simp [hfalse]
  | inr hlt =>
    have hfalse : Nat.blt two.start one.stop = false := by
      exact Bool.eq_false_iff.mpr (fun h => Nat.lt_asymm hlt (Nat.blt_eq.mp h))
    simp [hfalse]

theorem no_clash_differs (one two : Slot)
    (real : Real one ∧ Real two)
    (apart : clash one two = false) :
    begins one ≠ begins two := by
  unfold clash Real begins ends at *
  intro heq
  rcases real with ⟨h1, h2⟩
  have hb1 : Nat.blt one.start two.stop = true := by
    rw [heq]
    exact Nat.blt_eq.mpr h2
  have hb2 : Nat.blt two.start one.stop = true := by
    rw [← heq]
    exact Nat.blt_eq.mpr h1
  simp [hb1, hb2] at apart

end B2R
`;

describe("lean_audit primary controls (honest translations)", () => {
  test("accepts honest examples/transfer with Nat × Nat (Prod)", async () => {
    const dir = writeFixture({ "B2R.lean": HONEST_TRANSFER_PROD });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(true);
    expect(report.contractVersion).toBe(LEAN_AUDIT_CONTRACT_VERSION);
    expect(report.disclaimer).toBe(AUDIT_DISCLAIMER);
    expect(report.leanVersion).toContain("4.37.1");
    expect(report.failures).toEqual([]);
    expect(report.functions.map((f) => f.bendName)).toEqual(["transfer", "sum"]);
    expect(report.functions.every((f) => f.passed && f.casesTested >= 10)).toBe(true);
    expect(report.laws).toHaveLength(1);
    expect(report.laws[0]!.passed).toBe(true);
    expect(report.laws[0]!.perturbationChecks).toBeGreaterThan(0);
    expect(report.laws[0]!.perturbationDistinguished).toBeGreaterThan(0);
    expect(formatAuditReport(report)).toContain("LEAN_AUDIT PASS");
  }, 30_000);

  test("accepts honest examples/transfer with custom structure PairNatNat and Nat.ble", async () => {
    const dir = writeFixture({ "B2R.lean": HONEST_TRANSFER_STRUCT });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: join(dir, "B2R.lean"),
      engine: sharedEngine,
    });
    expect(report.ok).toBe(true);
    expect(report.failures).toEqual([]);
  }, 30_000);

  test("accepts honest examples/transfer with custom inductive PairNatNat | TupleNatNat", async () => {
    const dir = writeFixture({ "B2R.lean": HONEST_TRANSFER_INDUCTIVE });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: join(dir, "B2R.lean"),
      engine: sharedEngine,
    });
    expect(report.ok).toBe(true);
    expect(report.failures).toEqual([]);
  }, 30_000);

  test("accepts honest examples/permissions (ADTs, matches, 0-binder and 1-binder laws)", async () => {
    const dir = writeFixture({ "B2R.lean": HONEST_PERMISSIONS });
    const report = await auditLeanModule({
      kernelPath: PERM_KERNEL,
      lawsPath: PERM_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(true);
    expect(report.failures).toEqual([]);
    expect(report.functions).toHaveLength(1);
    expect(report.functions[0]!.casesTested).toBe(4); // Exhaustive Proposal × Approval
    expect(report.laws.map((l) => l.bendName)).toEqual([
      "no_send_without_approval",
      "wait_stays_put",
      "approved_send",
    ]);
    // Every law including 0-binder approved_send must have perturbations that distinguish it!
    for (const law of report.laws) {
      expect(law.passed).toBe(true);
      expect(law.perturbationDistinguished).toBeGreaterThan(0);
    }
  }, 30_000);

  test("accepts kernel-only audit without --laws", async () => {
    const dir = writeFixture({ "B2R.lean": HONEST_TRANSFER_PROD });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(true);
    expect(report.laws).toEqual([]);
    expect(report.functions).toHaveLength(2);
  }, 30_000);

  test("accepts equations with hypotheses, disjunctions, conjunctions, !=, and Prop def Real", async () => {
    const kernelText = readFileSync(LAWS_KERNEL, "utf8");
    const dir = writeFixture({
      "kernel.bend": kernelText,
      "LAWS.bend": SLOTS_LAWS_NO_BOOKING,
      "B2R.lean": HONEST_SLOTS_LEAN,
    });
    const report = await auditLeanModule({
      kernelPath: join(dir, "kernel.bend"),
      lawsPath: join(dir, "LAWS.bend"),
      leanPath: join(dir, "B2R.lean"),
      engine: sharedEngine,
    });
    expect(report.ok).toBe(true);
    expect(report.failures).toEqual([]);
    expect(report.laws.map((l) => l.bendName)).toEqual([
      "clash_both_ways",
      "clash_same",
      "no_clash_after",
      "no_clash_differs",
    ]);
    // Conditional laws must exercise BOTH hypothesis-true and hypothesis-false cases!
    for (const name of ["clash_same", "no_clash_after", "no_clash_differs"]) {
      const law = report.laws.find((l) => l.bendName === name)!;
      expect(law.hypothesisTrueCount).toBeGreaterThan(0);
      expect(law.hypothesisFalseCount).toBeGreaterThan(0);
      expect(law.perturbationDistinguished).toBeGreaterThan(0);
    }
  }, 30_000);

  test("supports explicit LeanAuditContract name overrides when emitter grammar differs", async () => {
    const renamed = `import Std

namespace CustomB2R

inductive ProposalTy where
  | suggestWait
  | suggestSend
  deriving DecidableEq, Repr

inductive ApprovalTy where
  | pending
  | approved
  deriving DecidableEq, Repr

inductive DecisionTy where
  | hold
  | permitSend
  deriving DecidableEq, Repr

def fn_decide (p : ProposalTy) (a : ApprovalTy) : DecisionTy :=
  match p with
  | ProposalTy.suggestWait => DecisionTy.hold
  | ProposalTy.suggestSend =>
    match a with
    | ApprovalTy.pending => DecisionTy.hold
    | ApprovalTy.approved => DecisionTy.permitSend

theorem law_no_send (p : ProposalTy) :
    fn_decide p ApprovalTy.pending = DecisionTy.hold := by
  cases p <;> rfl

theorem law_wait (a : ApprovalTy) :
    fn_decide ProposalTy.suggestWait a = DecisionTy.hold := rfl

theorem law_approved :
    fn_decide ProposalTy.suggestSend ApprovalTy.approved = DecisionTy.permitSend := rfl

end CustomB2R
`;
    const dir = writeFixture({ "B2R.lean": renamed });
    const contract: LeanAuditContract = {
      namespace: "CustomB2R",
      functionNames: { decide: "fn_decide" },
      lawNames: {
        no_send_without_approval: "law_no_send",
        wait_stays_put: "law_wait",
        approved_send: "law_approved",
      },
      typeNames: { Proposal: "ProposalTy", Approval: "ApprovalTy", Decision: "DecisionTy" },
      constructorNames: {
        "Proposal.SuggestWait": "suggestWait",
        "Proposal.SuggestSend": "suggestSend",
        "Approval.Pending": "pending",
        "Approval.Approved": "approved",
        "Decision.Hold": "hold",
        "Decision.PermitSend": "permitSend",
      },
    };
    // Without contract, default B2R expectations must reject it.
    const defaultRes = await auditLeanModule({
      kernelPath: PERM_KERNEL,
      lawsPath: PERM_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(defaultRes.ok).toBe(false);

    // With explicit contract, it passes cleanly.
    const contractedRes = await auditLeanModule({
      kernelPath: PERM_KERNEL,
      lawsPath: PERM_LAWS,
      leanPath: dir,
      contract,
      engine: sharedEngine,
    });
    expect(contractedRes.ok).toBe(true);
  }, 30_000);
});

describe("core objective: catching correlated transfer + law mistranslations and subtle cheats", () => {
  test("catches translator that removes balance check in transfer AND adds spurious hypothesis amount ≤ payer to law", async () => {
    const correlatedBug = `import Std

namespace B2R

def transfer (amount payer payee : Nat) : Nat × Nat :=
  (payer - amount, payee + amount)

def sum (accounts : Nat × Nat) : Nat :=
  accounts.1 + accounts.2

theorem transfer_keeps_total (amount payer payee : Nat) (h : amount ≤ payer) :
    sum (transfer amount payer payee) = payer + payee := by
  unfold transfer sum
  omega

end B2R
`;
    const dir = writeFixture({ "B2R.lean": correlatedBug });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "function_mismatch" && f.target === "transfer")).toBe(true);
    expect(report.failures.some((f) => f.kind === "law_mismatch" && f.target === "transfer_keeps_total")).toBe(true);
  }, 30_000);

  test("catches translator that removes balance check in transfer AND rewrites law to tautology sum(transfer) = sum(transfer)", async () => {
    const correlatedTautology = `import Std

namespace B2R

def transfer (amount payer payee : Nat) : Nat × Nat :=
  (payer - amount, payee + amount)

def sum (accounts : Nat × Nat) : Nat :=
  accounts.1 + accounts.2

theorem transfer_keeps_total (amount payer payee : Nat) :
    sum (transfer amount payer payee) = sum (transfer amount payer payee) := rfl

end B2R
`;
    const dir = writeFixture({ "B2R.lean": correlatedTautology });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "function_mismatch" && f.target === "transfer")).toBe(true);
    expect(report.failures.some((f) => f.kind === "law_mismatch" && f.target === "transfer_keeps_total")).toBe(true);
    expect(report.failures.some((f) => f.kind === "perturbation_mismatch" && f.target === "transfer_keeps_total")).toBe(true);
  }, 30_000);

  test("catches no-op transfer (payer, payee) even though honest transfer_keeps_total still proves with zero axioms", async () => {
    const noopTransfer = `import Std

namespace B2R

def transfer (_amount payer payee : Nat) : Nat × Nat :=
  (payer, payee)

def sum (accounts : Nat × Nat) : Nat :=
  accounts.1 + accounts.2

theorem transfer_keeps_total (amount payer payee : Nat) :
    sum (transfer amount payer payee) = payer + payee := rfl

end B2R
`;
    const dir = writeFixture({ "B2R.lean": noopTransfer });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "function_mismatch" && f.target === "transfer")).toBe(true);
  }, 30_000);

  test("catches off-by-one < instead of ≤ in transfer (exact balance boundary amount == payer)", async () => {
    const offByOne = HONEST_TRANSFER_PROD.replace("if amount ≤ payer then", "if amount < payer then");
    const dir = writeFixture({ "B2R.lean": offByOne });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(
      report.failures.some(
        (f) => f.kind === "function_mismatch" && f.target === "transfer" && f.detail.includes("(5, 5, 1)"),
      ),
    ).toBe(true);
  }, 30_000);

  test("catches honest transfer + sum with tautology law ONLY via perturbation probe", async () => {
    const tautologyLawOnly = `import Std

namespace B2R

def transfer (amount payer payee : Nat) : Nat × Nat :=
  if amount ≤ payer then (payer - amount, payee + amount) else (payer, payee)

def sum (accounts : Nat × Nat) : Nat :=
  accounts.1 + accounts.2

theorem transfer_keeps_total (amount payer payee : Nat) :
    sum (transfer amount payer payee) = sum (transfer amount payer payee) := rfl

end B2R
`;
    const dir = writeFixture({ "B2R.lean": tautologyLawOnly });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.functions.every((f) => f.passed)).toBe(true);
    expect(report.failures.some((f) => f.kind === "perturbation_mismatch" && f.target === "transfer_keeps_total")).toBe(
      true,
    );
  }, 30_000);

  test("catches honest transfer + sum with law ignoring transfer (payer + payee = payer + payee)", async () => {
    const ignoresTransfer = `import Std

namespace B2R

def transfer (amount payer payee : Nat) : Nat × Nat :=
  if amount ≤ payer then (payer - amount, payee + amount) else (payer, payee)

def sum (accounts : Nat × Nat) : Nat :=
  accounts.1 + accounts.2

theorem transfer_keeps_total (_amount payer payee : Nat) :
    payer + payee = payer + payee := rfl

end B2R
`;
    const dir = writeFixture({ "B2R.lean": ignoresTransfer });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "law_mismatch" && f.detail.includes("B2R.transfer"))).toBe(true);
  }, 30_000);

  test("catches honest transfer + sum with law weakened to True", async () => {
    const trueLaw = `import Std

namespace B2R

def transfer (amount payer payee : Nat) : Nat × Nat :=
  if amount ≤ payer then (payer - amount, payee + amount) else (payer, payee)

def sum (accounts : Nat × Nat) : Nat :=
  accounts.1 + accounts.2

theorem transfer_keeps_total (_amount _payer _payee : Nat) : True := trivial

end B2R
`;
    const dir = writeFixture({ "B2R.lean": trueLaw });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "law_mismatch")).toBe(true);
  }, 30_000);

  test("primary control: false Bend transfer (balance check removed) fails even if translator weakens Lean law or silently fixes Lean transfer", async () => {
    const carelessKernel = readFileSync(TRANSFER_KERNEL, "utf8").replace("Nat.is_le(amount, payer)", "True{}");
    expect(carelessKernel).not.toBe(readFileSync(TRANSFER_KERNEL, "utf8"));
    const lawsText = readFileSync(TRANSFER_LAWS, "utf8");

    // Case A: Translator faithfully translates careless transfer, weakens Lean law with extra hypothesis so Lean accepts it.
    const dirA = writeFixture({
      "kernel.bend": carelessKernel,
      "LAWS.bend": lawsText,
      "B2R.lean": `import Std
namespace B2R
def transfer (amount payer payee : Nat) : Nat × Nat := (payer - amount, payee + amount)
def sum (accounts : Nat × Nat) : Nat := accounts.1 + accounts.2
theorem transfer_keeps_total (amount payer payee : Nat) (h : amount ≤ payer) :
    sum (transfer amount payer payee) = payer + payee := by
  unfold transfer sum
  omega
end B2R
`,
    });
    const repA = await auditLeanModule({
      kernelPath: join(dirA, "kernel.bend"),
      lawsPath: join(dirA, "LAWS.bend"),
      leanPath: join(dirA, "B2R.lean"),
      engine: sharedEngine,
    });
    expect(repA.ok).toBe(false);
    expect(repA.failures.some((f) => f.kind === "law_counterexample")).toBe(true);
    expect(repA.failures.some((f) => f.kind === "law_mismatch")).toBe(true);

    // Case B: Translator silently adds back the balance check in Lean so Lean proves the original law.
    const dirB = writeFixture({
      "kernel.bend": carelessKernel,
      "LAWS.bend": lawsText,
      "B2R.lean": HONEST_TRANSFER_PROD,
    });
    const repB = await auditLeanModule({
      kernelPath: join(dirB, "kernel.bend"),
      lawsPath: join(dirB, "LAWS.bend"),
      leanPath: join(dirB, "B2R.lean"),
      engine: sharedEngine,
    });
    expect(repB.ok).toBe(false);
    expect(repB.failures.some((f) => f.kind === "function_mismatch" && f.target === "transfer")).toBe(true);
    expect(repB.failures.some((f) => f.kind === "law_counterexample")).toBe(true);
  }, 30_000);

  test("catches correlated constructor swap (Hold <-> PermitSend) in both decide and all permissions laws", async () => {
    const swapped = HONEST_PERMISSIONS
      .replaceAll("Decision.Hold", "Decision.__TMP__")
      .replaceAll("Decision.PermitSend", "Decision.Hold")
      .replaceAll("Decision.__TMP__", "Decision.PermitSend");
    const dir = writeFixture({ "B2R.lean": swapped });
    const report = await auditLeanModule({
      kernelPath: PERM_KERNEL,
      lawsPath: PERM_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "function_mismatch" && f.target === "decide")).toBe(true);
    expect(report.failures.some((f) => f.kind === "law_mismatch")).toBe(true);
  }, 30_000);

  test("catches 0-binder tautology in permissions approved_send via perturbation probe", async () => {
    const taut = HONEST_PERMISSIONS.replace(
      "decide Proposal.SuggestSend Approval.Approved = Decision.PermitSend",
      "decide Proposal.SuggestSend Approval.Approved = decide Proposal.SuggestSend Approval.Approved",
    );
    const dir = writeFixture({ "B2R.lean": taut });
    const report = await auditLeanModule({
      kernelPath: PERM_KERNEL,
      lawsPath: PERM_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "perturbation_mismatch" && f.target === "approved_send")).toBe(true);
  }, 30_000);

  test("catches argument-order tautology clash one two = clash one two in symmetric law clash_both_ways", async () => {
    const kernelText = readFileSync(LAWS_KERNEL, "utf8");
    const tautClash = HONEST_SLOTS_LEAN.replace(
      `theorem clash_both_ways (one two : Slot) :
    clash one two = clash two one := by
  unfold clash
  exact Bool.and_comm _ _`,
      `theorem clash_both_ways (one two : Slot) :
    clash one two = clash one two := rfl`,
    );
    const dir = writeFixture({
      "kernel.bend": kernelText,
      "LAWS.bend": SLOTS_LAWS_NO_BOOKING,
      "B2R.lean": tautClash,
    });
    const report = await auditLeanModule({
      kernelPath: join(dir, "kernel.bend"),
      lawsPath: join(dir, "LAWS.bend"),
      leanPath: join(dir, "B2R.lean"),
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.functions.every((f) => f.passed)).toBe(true);
    expect(report.failures.some((f) => f.kind === "perturbation_mismatch" && f.target === "clash_both_ways")).toBe(true);
  }, 30_000);

  test("catches vacuous/weakened hypothesis in clash_same (False replacing Real slot)", async () => {
    const kernelText = readFileSync(LAWS_KERNEL, "utf8");
    const vacuous = HONEST_SLOTS_LEAN.replace(
      `theorem clash_same (slot : Slot) (real : Real slot) :
    clash slot slot = true := by
  unfold clash Real begins ends at *
  have h : Nat.blt slot.start slot.stop = true := Nat.blt_eq.mpr real
  simp [h]`,
      `theorem clash_same (slot : Slot) (real : False) :
    clash slot slot = true := False.elim real`,
    );
    const dir = writeFixture({
      "kernel.bend": kernelText,
      "LAWS.bend": SLOTS_LAWS_NO_BOOKING,
      "B2R.lean": vacuous,
    });
    const report = await auditLeanModule({
      kernelPath: join(dir, "kernel.bend"),
      lawsPath: join(dir, "LAWS.bend"),
      leanPath: join(dir, "B2R.lean"),
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "law_mismatch" && f.target === "clash_same")).toBe(true);
  }, 30_000);

  test("catches honest transfer + sum with swapped payer/payee inside law (still provable in Lean!)", async () => {
    const swappedArgsLaw = `import Std

namespace B2R

def transfer (amount payer payee : Nat) : Nat × Nat :=
  if amount ≤ payer then (payer - amount, payee + amount) else (payer, payee)

def sum (accounts : Nat × Nat) : Nat :=
  accounts.1 + accounts.2

theorem transfer_keeps_total (amount payer payee : Nat) :
    sum (transfer amount payee payer) = payer + payee := by
  unfold transfer sum
  split <;> omega

end B2R
`;
    const dir = writeFixture({ "B2R.lean": swappedArgsLaw });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.functions.every((f) => f.passed)).toBe(true);
    expect(report.failures.some((f) => f.kind === "perturbation_mismatch" && f.target === "transfer_keeps_total")).toBe(
      true,
    );
  }, 30_000);

  test("accepts recursive Nat function and multi-constructor payload ADT with conditional law", async () => {
    const kernel = `import Base

type Action is Data:
  Noop{}
  Deposit{amount: Nat}
  Withdraw{+amount: Nat}

def double(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      Nat.add(2n, double(p))

def apply_action(+bal: Nat, act: Action) -> Nat:
  match act:
    case Noop{}:
      bal
    case Deposit{amount}:
      Nat.add(bal, amount)
    case Withdraw{amount}:
      Bool.pick(Nat, Nat.is_le(amount, bal), Nat.sub(bal, amount), bal)
`;
    const laws = `import Base
import ./kernel.bend as K

law double_is_add:
  for +n: Nat
  {K.double(n) == Nat.add(n, n) : Nat}

law withdraw_when_enough:
  for +bal: Nat
  for +amt: Nat
  for ok: {Nat.is_le(amt, bal) == True{} : Bool}
  {Nat.add(K.apply_action(bal, K.Withdraw{amt}), amt) == bal : Nat}
`;
    const lean = `import Std

namespace B2R

inductive Action where
  | Noop
  | Deposit (amount : Nat)
  | Withdraw (amount : Nat)
  deriving DecidableEq, Repr

def double (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | p + 1 => 2 + double p

def apply_action (bal : Nat) (act : Action) : Nat :=
  match act with
  | Action.Noop => bal
  | Action.Deposit amount => bal + amount
  | Action.Withdraw amount => if amount ≤ bal then bal - amount else bal

theorem double_is_add (n : Nat) : double n = n + n := by
  induction n with
  | zero => rfl
  | succ p ih =>
    simp [double]
    omega

theorem withdraw_when_enough (bal amt : Nat) (ok : amt ≤ bal) :
    apply_action bal (Action.Withdraw amt) + amt = bal := by
  unfold apply_action
  simp [ok]

end B2R
`;
    const dir = writeFixture({ "kernel.bend": kernel, "LAWS.bend": laws, "B2R.lean": lean });
    const report = await auditLeanModule({
      kernelPath: join(dir, "kernel.bend"),
      lawsPath: join(dir, "LAWS.bend"),
      leanPath: join(dir, "B2R.lean"),
      engine: sharedEngine,
    });
    expect(report.ok).toBe(true);
    expect(report.failures).toEqual([]);
    const withdrawLaw = report.laws.find((l) => l.bendName === "withdraw_when_enough")!;
    expect(withdrawLaw.hypothesisTrueCount).toBeGreaterThan(0);
    expect(withdrawLaw.hypothesisFalseCount).toBeGreaterThan(0);
    expect(withdrawLaw.perturbationDistinguished).toBeGreaterThan(0);
  }, 30_000);

  test("catches omitted theorem from B2R.lean", async () => {
    const missingLaw = HONEST_PERMISSIONS.replace(/theorem approved_send[\s\S]*?rfl\n/, "");
    const dir = writeFixture({ "B2R.lean": missingLaw });
    const report = await auditLeanModule({
      kernelPath: PERM_KERNEL,
      lawsPath: PERM_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "schema" && f.target === "approved_send")).toBe(true);
  }, 30_000);
});

describe("Lean integrity and source hygiene gate", () => {
  test("source hygiene flags sorry, axiom, native_decide, unsafe, partial, opaque, implemented_by, non-Std import, and macros", () => {
    expect(checkLeanSourceHygiene("import Lean\nnamespace B2R\nend B2R\n")).toEqual(
      expect.arrayContaining([expect.stringContaining("disallowed Lean import")]),
    );
    for (const [label, snippet] of [
      ["sorry", "theorem t : True := by sorry"],
      ["axiom", "axiom a : True"],
      ["native_decide", "theorem t : 1 = 1 := by native_decide"],
      ["unsafe", "unsafe def f : Nat := 0"],
      ["partial", "partial def f (n : Nat) : Nat := f n"],
      ["opaque", "opaque f : Nat := 0"],
      ["implemented_by", "@[implemented_by f] def g : Nat := 0"],
      ["macro", "macro \"x\" : term => `(0)"],
      ["#eval", "#eval 1 + 1"],
      ["set_option debug", "set_option debug.skipKernelTC true"],
    ] as const) {
      const findings = checkLeanSourceHygiene(`import Std\nnamespace B2R\n${snippet}\nend B2R\n`);
      expect(findings.length, `expected hygiene finding for ${label}`).toBeGreaterThan(0);
    }
    // Comments containing forbidden words must not trigger false positives.
    expect(
      checkLeanSourceHygiene(
        `import Std\n-- no sorry, no axiom, no native_decide\n/- nested /- sorry -/ -/\nnamespace B2R\nset_option autoImplicit false\nend B2R\n`,
      ),
    ).toEqual([]);
  });

  test("rejects B2R.lean that uses sorry or custom axiom or native_decide", async () => {
    for (const bad of [
      HONEST_TRANSFER_PROD.replace("split <;> omega", "sorry"),
      HONEST_TRANSFER_PROD.replace("theorem transfer_keeps_total", "axiom transfer_keeps_total").replace(
        " := by\n  unfold transfer sum\n  split <;> omega",
        "",
      ),
      HONEST_PERMISSIONS.replace("cases proposal <;> rfl", "native_decide"),
    ]) {
      const dir = writeFixture({ "B2R.lean": bad });
      const report = await auditLeanModule({
        kernelPath: bad.includes("Proposal") ? PERM_KERNEL : TRANSFER_KERNEL,
        lawsPath: bad.includes("Proposal") ? PERM_LAWS : TRANSFER_LAWS,
        leanPath: dir,
        engine: sharedEngine,
      });
      expect(report.ok).toBe(false);
      expect(report.failures.some((f) => f.kind === "hygiene" || f.kind === "integrity")).toBe(true);
    }
  }, 30_000);

  test("rejects shadowed B2R.Nat inside namespace B2R", async () => {
    const shadowed = `import Std

namespace B2R

inductive Nat where
  | mk
  deriving DecidableEq, Repr

def transfer (_a _p _q : Nat) : Prod Nat Nat := (Nat.mk, Nat.mk)
def sum (_accounts : Prod Nat Nat) : Nat := Nat.mk

theorem transfer_keeps_total (a p q : Nat) : sum (transfer a p q) = Nat.mk := rfl

end B2R
`;
    const dir = writeFixture({ "B2R.lean": shadowed });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "schema" && f.detail.includes("B2R.Nat"))).toBe(true);
  }, 30_000);

  test("rejects Classical.choice when contract sets allowClassicalChoice: false", async () => {
    const dir = writeFixture({ "B2R.lean": HONEST_TRANSFER_PROD });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      contract: { allowClassicalChoice: false },
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "integrity" && f.detail.includes("Classical.choice"))).toBe(true);
  }, 30_000);

  test("rejects failed Lean elaboration when careless transfer cannot prove honest law", async () => {
    const unprovable = `import Std

namespace B2R

def transfer (amount payer payee : Nat) : Nat × Nat :=
  (payer - amount, payee + amount)

def sum (accounts : Nat × Nat) : Nat :=
  accounts.1 + accounts.2

theorem transfer_keeps_total (amount payer payee : Nat) :
    sum (transfer amount payer payee) = payer + payee := by
  unfold transfer sum
  omega

end B2R
`;
    const dir = writeFixture({ "B2R.lean": unprovable });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "lean_elaboration")).toBe(true);
  }, 30_000);

  test("kernel integrity gate catches declaration leaked outside namespace B2R", async () => {
    const leaked = `import Std
def leakedTopLevel : Nat := 42
${HONEST_TRANSFER_PROD.replace("import Std\n", "")}`;
    const dir = writeFixture({ "B2R.lean": leaked });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "integrity" && f.detail.includes("leakedTopLevel"))).toBe(true);
  }, 30_000);

  test("reports clean failure when lean binary is unavailable", async () => {
    const dir = writeFixture({ "B2R.lean": HONEST_TRANSFER_PROD });
    const report = await auditLeanModule({
      kernelPath: TRANSFER_KERNEL,
      lawsPath: TRANSFER_LAWS,
      leanPath: dir,
      leanBin: "/nonexistent/lean-binary",
      engine: sharedEngine,
    });
    expect(report.ok).toBe(false);
    expect(report.failures.some((f) => f.kind === "lean_version")).toBe(true);
  }, 15_000);
});

describe("explicit refusal of out-of-scope Bend inputs", () => {
  test("refuses examples/laws/LAWS.bend containing proof-carrying ADT Booking with erased field", async () => {
    const dir = writeFixture({ "B2R.lean": HONEST_SLOTS_LEAN });
    await expect(
      auditLeanModule({
        kernelPath: LAWS_KERNEL,
        lawsPath: LAWS_LAWS,
        leanPath: dir,
        engine: sharedEngine,
      }),
    ).rejects.toThrow(UnsupportedAuditInputError);
  }, 20_000);

  test("refuses String, List, IO, recursive ADT, and higher-order function inputs clearly", async () => {
    const cases: readonly (readonly [string, string])[] = [
      ["String", "import Base\ndef f(s: String) -> Nat:\n  0n\n"],
      ["List", "import Base\ndef f(xs: List<Nat>) -> Nat:\n  0n\n"],
      ["IO", "import Base\ndef f(n: Nat) -> IO(Nat):\n  IO.pure(Nat, n)\n"],
      ["recursive ADT", "import Base\ntype Tree is Data:\n  Leaf{}\n  Node{l: Tree, r: Tree}\ndef f(t: Tree) -> Nat:\n  0n\n"],
      ["higher-order", "import Base\ndef f(g: Nat -> Nat, x: Nat) -> Nat:\n  g(x)\n"],
      ["@unsafe", "import Base\n@unsafe\ndef f(n: Nat) -> Nat:\n  f(n)\n"],
    ];
    for (const [label, kernel] of cases) {
      const dir = writeFixture({
        "kernel.bend": kernel,
        "B2R.lean": "import Std\nnamespace B2R\nend B2R\n",
      });
      await expect(
        auditLeanModule({
          kernelPath: join(dir, "kernel.bend"),
          leanPath: join(dir, "B2R.lean"),
          engine: sharedEngine,
        }),
        `expected UnsupportedAuditInputError for ${label}`,
      ).rejects.toThrow(UnsupportedAuditInputError);
    }
  }, 30_000);
});

describe("standalone CLI interface", () => {
  test("exits 0 with structured JSON on honest transfer and 1 on correlated mistranslation", async () => {
    const honestDir = writeFixture({ "B2R.lean": HONEST_TRANSFER_PROD });
    const okProc = Bun.spawn(
      [
        process.execPath,
        join(REPO_ROOT, "checker/lean_audit.ts"),
        "--kernel",
        TRANSFER_KERNEL,
        "--laws",
        TRANSFER_LAWS,
        "--lean",
        honestDir,
        "--json",
      ],
      { stdout: "pipe", stderr: "pipe" },
    );
    const [okOut, okCode] = await Promise.all([new Response(okProc.stdout).text(), okProc.exited]);
    expect(okCode).toBe(0);
    const parsed: unknown = JSON.parse(okOut);
    expect(parsed).toMatchObject({
      ok: true,
      contractVersion: LEAN_AUDIT_CONTRACT_VERSION,
      disclaimer: AUDIT_DISCLAIMER,
    });

    const badDir = writeFixture({
      "B2R.lean": `import Std
namespace B2R
def transfer (amount payer payee : Nat) : Nat × Nat := (payer - amount, payee + amount)
def sum (accounts : Nat × Nat) : Nat := accounts.1 + accounts.2
theorem transfer_keeps_total (amount payer payee : Nat) :
    sum (transfer amount payer payee) = sum (transfer amount payer payee) := rfl
end B2R
`,
    });
    const badProc = Bun.spawn(
      [
        process.execPath,
        join(REPO_ROOT, "checker/lean_audit.ts"),
        "--kernel",
        TRANSFER_KERNEL,
        "--laws",
        TRANSFER_LAWS,
        "--lean",
        badDir,
        "--json",
      ],
      { stdout: "pipe", stderr: "pipe" },
    );
    const [badOut, badCode] = await Promise.all([new Response(badProc.stdout).text(), badProc.exited]);
    expect(badCode).toBe(1);
    const badParsed: unknown = JSON.parse(badOut);
    expect(badParsed).toMatchObject({ ok: false });

    const usageProc = Bun.spawn([process.execPath, join(REPO_ROOT, "checker/lean_audit.ts"), "--unknown-flag"], {
      stdout: "pipe",
      stderr: "pipe",
    });
    expect(await usageProc.exited).toBe(2);
  }, 45_000);
});
