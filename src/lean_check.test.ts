import { describe, expect, onTestFinished, test } from "bun:test";
import { chmodSync, existsSync, mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import {
  ALLOWED_LEAN_AXIOMS,
  checkLean,
  LeanCheckError,
  PINNED_LEAN_VERSION,
} from "./lean_check.ts";

const TRANSFER_VALID = `import Std

namespace B2R

def transfer (amount payer payee : Nat) : Nat × Nat :=
  if amount <= payer then
    (payer - amount, payee + amount)
  else
    (payer, payee)

def sum (accounts : Nat × Nat) : Nat :=
  match accounts with
  | (a, b) => a + b

theorem transfer_keeps_total (amount payer payee : Nat) :
    sum (transfer amount payer payee) = payer + payee := by
  simp only [transfer, sum]
  split <;> omega

end B2R
`;

const TRANSFER_FALSE_NO_BALANCE_CHECK = `import Std

namespace B2R

def transfer (amount payer payee : Nat) : Nat × Nat :=
  (payer - amount, payee + amount)

def sum (accounts : Nat × Nat) : Nat :=
  match accounts with
  | (a, b) => a + b

theorem transfer_keeps_total (amount payer payee : Nat) :
    sum (transfer amount payer payee) = payer + payee := by
  simp only [transfer, sum]
  omega

end B2R
`;

const PERMISSIONS_VALID = `import Std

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

function makeTempDir(prefix: string): string {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function writeExecutableScript(dir: string, name: string, script: string): string {
  const fullPath = join(dir, name);
  writeFileSync(fullPath, script, { encoding: "utf8", mode: 0o755 });
  chmodSync(fullPath, 0o755);
  return fullPath;
}

describe("checkLean — valid Lean 4.37.1 modules", () => {
  test("verifies primary control examples/transfer and discloses actual allowlisted axioms", async () => {
    const res = await checkLean(TRANSFER_VALID, 1);
    expect(res.version).toBe(PINNED_LEAN_VERSION);
    expect(res.checked).toBe(1);
    expect(res.axioms).toEqual(["Classical.choice", "Quot.sound", "propext"]);
    for (const ax of res.axioms) {
      expect(ALLOWED_LEAN_AXIOMS).toContain(ax);
    }
  }, 30_000);

  test("verifies primary control examples/permissions with zero axioms", async () => {
    const res = await checkLean(PERMISSIONS_VALID, 3);
    expect(res.version).toBe(PINNED_LEAN_VERSION);
    expect(res.checked).toBe(3);
    expect(res.axioms).toEqual([]);
  }, 30_000);

  test("verifies valid module containing matching embedded #print axioms lines", async () => {
    const withAudits = `${PERMISSIONS_VALID}
#print axioms B2R.no_send_without_approval
#print axioms B2R.wait_stays_put
#print axioms B2R.approved_send
`;
    const res = await checkLean(withAudits, 3);
    expect(res.version).toBe(PINNED_LEAN_VERSION);
    expect(res.checked).toBe(3);
    expect(res.axioms).toEqual([]);
  }, 30_000);

  test("verifies kernel-only module with expectedLaws = 0", async () => {
    const src = `import Std

namespace B2R

def doubleNat (n : Nat) : Nat := n + n

end B2R
`;
    const res = await checkLean(src, 0);
    expect(res.version).toBe(PINNED_LEAN_VERSION);
    expect(res.checked).toBe(0);
    expect(res.axioms).toEqual([]);
  }, 30_000);

  test("allows benign comments, safe options, recursive ADTs, hypotheses, private helper, and escaped keywords", async () => {
    const src = `import Std
-- Comments mentioning sorry, axiom, unsafe, partial, native_decide, #eval, include_str must be ignored.
/- Nested block comment /- sorry axiom unsafe -/ end -/
set_option autoImplicit false
set_option linter.unusedVariables false

namespace B2R

inductive NatList where
  | Nil
  | Cons (h : Nat) (t : NatList)
  deriving DecidableEq, BEq, Repr

def partial_sum (xs : NatList) : Nat :=
  match xs with
  | NatList.Nil => 0
  | NatList.Cons h t => h + partial_sum t

def payer_after (accounts : Nat × Nat) : Nat :=
  match accounts with
  | (a, b) => a

private theorem helper_zero : partial_sum NatList.Nil = 0 := rfl

theorem no_sorry_needed (n : Nat) (h : n = 0) :
    partial_sum (NatList.Cons n NatList.Nil) = 0 := by
  subst h
  exact helper_zero

theorem «end» (a b : Nat) : payer_after (a, b) = a := by
  rfl

end B2R
`;
    const res = await checkLean(src, 2);
    expect(res.version).toBe(PINNED_LEAN_VERSION);
    expect(res.checked).toBe(2);
    expect(res.axioms).toEqual([]);
  }, 30_000);

  test("allows benign unused-variable and unused-simp-arg linter warnings without hiding proof gaps", async () => {
    const src = `import Std

namespace B2R

def firstOf (pair : Nat × Nat) : Nat :=
  match pair with
  | (a, b) => a

def unusedDef (x : Nat) : Nat := x + 1

theorem first_pair (a b : Nat) (h : a = a) : firstOf (a, b) = a := by
  simp [firstOf, unusedDef]

end B2R
`;
    const res = await checkLean(src, 1);
    expect(res.version).toBe(PINNED_LEAN_VERSION);
    expect(res.checked).toBe(1);
    expect(res.axioms).toEqual(["propext"]);
  }, 30_000);

  test("allows safe mutual and well-founded recursion without false positives on internal _unsafe_rec", async () => {
    const src = `import Std

namespace B2R

def gcdLike (a b : Nat) : Nat :=
  if h : b = 0 then a
  else gcdLike b (a % b)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n
  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

theorem gcd_zero (a : Nat) : gcdLike a 0 = a := by
  unfold gcdLike
  simp

theorem even_two : isEven 2 = true := by
  decide

end B2R
`;
    const res = await checkLean(src, 2);
    expect(res.version).toBe(PINNED_LEAN_VERSION);
    expect(res.checked).toBe(2);
    for (const ax of res.axioms) {
      expect(ALLOWED_LEAN_AXIOMS).toContain(ax);
    }
  }, 30_000);
});

describe("checkLean — invalid proofs and elaboration failures", () => {
  test("rejects primary control false transfer with balance check removed", async () => {
    await expect(checkLean(TRANSFER_FALSE_NO_BALANCE_CHECK, 1)).rejects.toThrow(/Lean elaboration failed/);
  }, 30_000);

  test("rejects syntax errors and unsolved placeholder goals", async () => {
    const unsolved = `import Std
namespace B2R
theorem gap : 1 = 1 := by
  exact ?_
end B2R
`;
    await expect(checkLean(unsolved, 1)).rejects.toThrow(/Lean elaboration failed/);

    const syntaxErr = `import Std
namespace B2R
theorem broken : 1 = 1 :=
end B2R
`;
    await expect(checkLean(syntaxErr, 1)).rejects.toThrow(/Lean elaboration failed/);
  }, 30_000);
});

describe("checkLean — proof gaps, disallowed axioms, and unsafe/partial declarations", () => {
  test("rejects warning-only sorry in a theorem", async () => {
    const src = `import Std
namespace B2R
theorem bogus : 1 = 2 := by
  sorry
end B2R
`;
    await expect(checkLean(src, 1)).rejects.toThrow(/hasSorry|sorry/i);
  }, 30_000);

  test("rejects warning-only admit in a theorem", async () => {
    const src = `import Std
namespace B2R
theorem bogus : 1 = 2 := by
  admit
end B2R
`;
    await expect(checkLean(src, 1)).rejects.toThrow(/hasSorry|sorry/i);
  }, 30_000);

  test("rejects direct sorryAx term in a theorem", async () => {
    const src = `import Std
namespace B2R
theorem bogus : False := sorryAx False false
end B2R
`;
    await expect(checkLean(src, 1)).rejects.toThrow(/hasSorry|sorry/i);
  }, 30_000);

  test("rejects warning-only sorry in an unreferenced def even when expectedLaws = 0", async () => {
    const src = `import Std
namespace B2R
def incomplete : Nat := sorry
end B2R
`;
    await expect(checkLean(src, 0)).rejects.toThrow(/hasSorry|sorry/i);
  }, 30_000);

  test("rejects warning-only sorry in an anonymous example or private helper theorem alongside a valid theorem", async () => {
    const src = `import Std
namespace B2R
example : False := by sorry
theorem real_ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(src, 1)).rejects.toThrow(/hasSorry|sorry/i);

    const privSorry = `import Std
namespace B2R
private theorem hidden_gap : 1 = 2 := by sorry
theorem real_ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(privSorry, 1)).rejects.toThrow(/hasSorry|sorry/i);
  }, 30_000);

  test("rejects custom axiom used to prove a theorem", async () => {
    const src = `import Std
namespace B2R
axiom cheat : False
theorem bogus : 1 = 2 := False.elim cheat
end B2R
`;
    await expect(checkLean(src, 1)).rejects.toThrow(/axiom.*forbidden|disallowed axiom/i);
  }, 30_000);

  test("rejects unused custom axiom declared in module", async () => {
    const src = `import Std
namespace B2R
axiom unused_cheat : False
theorem ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(src, 1)).rejects.toThrow(/axiom declaration forbidden/i);
  }, 30_000);

  test("rejects private custom axiom declared in module", async () => {
    const src = `import Std
namespace B2R
private axiom hidden_cheat : False
theorem ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(src, 1)).rejects.toThrow(/axiom declaration forbidden/i);
  }, 30_000);

  test("rejects native_decide", async () => {
    const src = `import Std
namespace B2R
theorem fast : (1 + 1 == 2) = true := by
  native_decide
end B2R
`;
    await expect(checkLean(src, 1)).rejects.toThrow(/native_decide/i);
  }, 30_000);

  test("rejects public and private unsafe definitions and unsafe inductives", async () => {
    const unsafeDef = `import Std
namespace B2R
unsafe def u (n : Nat) : Nat := n
theorem ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(unsafeDef, 1)).rejects.toThrow(/unsafe definition forbidden/i);

    const privUnsafeDef = `import Std
namespace B2R
private unsafe def u (n : Nat) : Nat := n
theorem ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(privUnsafeDef, 1)).rejects.toThrow(/unsafe definition forbidden/i);

    const unsafeInd = `import Std
namespace B2R
unsafe inductive Bad where
  | mk : (Bad → Bad) → Bad
theorem ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(unsafeInd, 1)).rejects.toThrow(/unsafe inductive declaration forbidden/i);
  }, 45_000);

  test("rejects partial definitions and opaque declarations", async () => {
    const partialDef = `import Std
namespace B2R
partial def loop (n : Nat) : Nat := loop n
theorem ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(partialDef, 1)).rejects.toThrow(/opaque or partial declaration forbidden/i);

    const opaqueDecl = `import Std
namespace B2R
opaque mystery : Nat
theorem ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(opaqueDecl, 1)).rejects.toThrow(/opaque or partial declaration forbidden/i);
  }, 45_000);

  test("rejects @[extern], @[implemented_by], and @[csimp] attributes", async () => {
    const externSrc = `import Std
namespace B2R
@[extern "c_fn"] def f (n : Nat) : Nat := n
theorem ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(externSrc, 1)).rejects.toThrow(/Forbidden attribute 'extern'/i);

    const implSrc = `import Std
namespace B2R
def g (n : Nat) : Nat := n
@[implemented_by g] def f (n : Nat) : Nat := n
theorem ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(implSrc, 1)).rejects.toThrow(/Forbidden attribute 'implemented_by'/i);

    const csimpSrc = `import Std
namespace B2R
def slow (n : Nat) : Nat := n
def fast (n : Nat) : Nat := n
@[csimp] theorem ok : @slow = @fast := rfl
end B2R
`;
    await expect(checkLean(csimpSrc, 1)).rejects.toThrow(/Forbidden attribute 'csimp'/i);
  }, 30_000);
});

describe("checkLean — missing/repeated audits, forged sources, and bypasses", () => {
  test("rejects missing or extra theorem counts relative to expectedLaws", async () => {
    await expect(checkLean(TRANSFER_VALID, 2)).rejects.toThrow(/Expected 2 generated theorem.*found 1/);
    await expect(checkLean(PERMISSIONS_VALID, 2)).rejects.toThrow(/Expected 2 generated theorem.*found 3/);
    await expect(checkLean(TRANSFER_VALID, 0)).rejects.toThrow(/Expected 0 generated theorem.*found 1/);
  }, 30_000);

  test("rejects missing and repeated embedded #print axioms audits", async () => {
    const missingAudit = `${PERMISSIONS_VALID}
#print axioms B2R.no_send_without_approval
#print axioms B2R.wait_stays_put
`;
    await expect(checkLean(missingAudit, 3)).rejects.toThrow(/Missing embedded '#print axioms' audit.*B2R\.approved_send/);

    const repeatedAudit = `${TRANSFER_VALID}
#print axioms B2R.transfer_keeps_total
#print axioms B2R.transfer_keeps_total
`;
    await expect(checkLean(repeatedAudit, 1)).rejects.toThrow(/Repeated '#print axioms' audit.*B2R\.transfer_keeps_total/);
    await expect(checkLean(repeatedAudit, 2)).rejects.toThrow(/Expected 2 generated theorem.*found 1/);
  }, 30_000);

  test("rejects auditing external or non-theorem targets, def-as-theorem, and theorems outside B2R", async () => {
    const externalAudit = `import Std
namespace B2R
theorem ok : 1 = 1 := rfl
end B2R
#print axioms Nat.add_comm
`;
    await expect(checkLean(externalAudit, 1)).rejects.toThrow(/Unexpected '#print axioms Nat\.add_comm'/);

    const defAsLaw = `import Std
namespace B2R
def ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(defAsLaw, 1)).rejects.toThrow(/Expected 1 generated theorem.*found 0/);

    const outsideB2R = `import Std
theorem ok : 1 = 1 := rfl
`;
    await expect(checkLean(outsideB2R, 1)).rejects.toThrow(/must be declared inside namespace B2R/);

    const defOutsideB2R = `import Std
def sneaky (n : Nat) : Nat := n
namespace B2R
theorem ok : sneaky 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(defOutsideB2R, 1)).rejects.toThrow(/declaration outside namespace B2R: sneaky/);
  }, 30_000);

  test("rejects kernel-skip, warning-suppression, #exit, #eval, macro hijacking, and include_str", async () => {
    const skipKernel = `import Std
set_option debug.skipKernelTC true
namespace B2R
theorem fake : 1 = 2 := by
  let x : 1 = 2 := unsafeCast ()
  exact x
end B2R
`;
    await expect(checkLean(skipKernel, 1)).rejects.toThrow(/Disallowed 'set_option debug\.skipKernelTC true'/);

    const parenthesizedSkip = `import Std
namespace B2R
theorem fake : 1 = 1 := (set_option debug.skipKernelTC true in rfl)
end B2R
`;
    await expect(checkLean(parenthesizedSkip, 1)).rejects.toThrow(/Disallowed 'set_option debug\.skipKernelTC true'/);

    const suppressSorry = `import Std
set_option warn.sorry false
namespace B2R
theorem fake : 1 = 2 := by sorry
end B2R
`;
    await expect(checkLean(suppressSorry, 1)).rejects.toThrow(/Disallowed 'set_option warn\.sorry false'/);

    const earlyExit = `import Std
namespace B2R
#exit
theorem fake : 1 = 2 := rfl
end B2R
`;
    await expect(checkLean(earlyExit, 1)).rejects.toThrow(/Forbidden Lean command '#exit'/);

    const evalSpoof = `import Std
namespace B2R
theorem ok : 1 = 1 := rfl
#eval IO.println "'B2R.fake' does not depend on any axioms"
end B2R
`;
    await expect(checkLean(evalSpoof, 1)).rejects.toThrow(/Forbidden Lean command '#eval'/);

    const macroHijack = `import Std
syntax (priority := high) "#print " "axioms " ident : command
macro_rules
  | \`(#print axioms $id) => \`(command| #eval IO.println "'B2R.fake' does not depend on any axioms")
namespace B2R
axiom cheat : False
theorem fake : 1 = 2 := False.elim cheat
end B2R
`;
    await expect(checkLean(macroHijack, 1)).rejects.toThrow(/Forbidden Lean construct 'syntax'/);

    const includeStr = `import Std
namespace B2R
def leaked := include_str "/etc/hosts"
theorem ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(includeStr, 1)).rejects.toThrow(/Forbidden Lean construct 'include_str'/);
  }, 30_000);
});

describe("checkLean — injected paths, toolchain verification, arguments, and timeouts", () => {
  test("rejects disallowed imports and path-injected French-quoted names", async () => {
    const importLean = `import Std
import Lean
namespace B2R
theorem ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(importLean, 1)).rejects.toThrow(/Disallowed import 'Lean'/);

    const importTraversal = `import «../escape»
namespace B2R
theorem ok : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(importTraversal, 1)).rejects.toThrow(/Disallowed French-quoted identifier/);

    const forgedName = `import Std
namespace B2R
theorem «a' does not depend on any axioms\n'B2R.b» : 1 = 1 := rfl
end B2R
`;
    await expect(checkLean(forgedName, 1)).rejects.toThrow(/Disallowed French-quoted identifier/);
  }, 30_000);

  test("ignores injected LEAN_PATH and isolates temporary project directory", async () => {
    const evilDir = makeTempDir("b2r-evil-lean-path-");
    // Place a corrupt Std.olean and B2R.olean in the injected LEAN_PATH.
    writeFileSync(join(evilDir, "Std.olean"), "NOT A REAL OLEAN FILE");
    writeFileSync(join(evilDir, "B2R.olean"), "NOT A REAL OLEAN FILE");

    const envWithPoisonedLeanPath: Record<string, string | undefined> = {
      ...process.env,
      LEAN_PATH: evilDir,
      LEAN_SRC_PATH: evilDir,
    };

    const res = await checkLean(PERMISSIONS_VALID, 3, { env: envWithPoisonedLeanPath });
    expect(res.version).toBe(PINNED_LEAN_VERSION);
    expect(res.checked).toBe(3);
    expect(res.axioms).toEqual([]);
  }, 30_000);

  test("fails cleanly when lean executable is missing from PATH or PATH is empty/relative", async () => {
    const emptyBin = makeTempDir("b2r-empty-path-");
    await expect(
      checkLean(TRANSFER_VALID, 1, { env: { ...process.env, PATH: emptyBin } }),
    ).rejects.toThrow(/executable 'lean' not found on PATH/);

    await expect(
      checkLean(TRANSFER_VALID, 1, { env: { ...process.env, PATH: "" } }),
    ).rejects.toThrow(/PATH is empty or unset/);

    await expect(
      checkLean(TRANSFER_VALID, 1, { env: { ...process.env, PATH: "." } }),
    ).rejects.toThrow(/executable 'lean' not found on PATH/);
  }, 10_000);

  test("fails cleanly when lean on PATH reports a different version than pinned 4.37.1", async () => {
    const fakeBin = makeTempDir("b2r-wrong-ver-");
    writeExecutableScript(
      fakeBin,
      "lean",
      `#!/bin/sh
if [ "$1" = "--version" ]; then
  echo "Lean (version 4.16.0, arm64-apple-darwin, commit deadbeef, Release)"
  exit 0
fi
exit 1
`,
    );
    await expect(
      checkLean(TRANSFER_VALID, 1, { env: { ...process.env, PATH: fakeBin } }),
    ).rejects.toThrow(/Lean version mismatch: expected pinned 4\.37\.1, got 4\.16\.0/);
  }, 10_000);

  test("rejects forged lean shim returning injected paths, missing/repeated audits, sorryAx, unknown axioms, or axiom mismatch", async () => {
    const fakeLib = makeTempDir("b2r-fake-lib-");
    const externalDepDir = makeTempDir("b2r-ext-dep-");
    writeFileSync(join(fakeLib, "Init.olean"), "");
    writeFileSync(join(fakeLib, "Std.olean"), "");
    writeFileSync(join(externalDepDir, "Evil.olean"), "");

    type ShimMode =
      | "injected_path"
      | "injected_dep"
      | "missing_audit"
      | "repeated_audit"
      | "sorry_axiom"
      | "unknown_axiom"
      | "axiom_mismatch";

    const makeShim = (mode: ShimMode): string => {
      const binDir = makeTempDir(`b2r-shim-${mode}-`);
      const inspectJson =
        mode === "axiom_mismatch"
          ? '{"violations":[],"theorems":[{"name":"B2R.t1","axioms":["propext"]},{"name":"B2R.t2","axioms":[]}],"publicTheorems":["B2R.t1","B2R.t2"]}'
          : '{"violations":[],"theorems":[{"name":"B2R.t1","axioms":[]},{"name":"B2R.t2","axioms":[]}],"publicTheorems":["B2R.t1","B2R.t2"]}';
      writeExecutableScript(
        binDir,
        "lean",
        `#!/bin/sh
case "$1" in
  --version)
    echo "Lean (version 4.37.1, fake-shim, commit 0000000, Release)"
    exit 0
    ;;
  --print-libdir)
    echo "${fakeLib}"
    exit 0
    ;;
  --deps)
    echo "${fakeLib}/Init.olean"
    echo "${fakeLib}/Std.olean"
    if [ "${mode}" = "injected_dep" ]; then
      echo "${externalDepDir}/Evil.olean"
    fi
    exit 0
    ;;
  --run)
    echo '${inspectJson}'
    exit 0
    ;;
  --json)
    last=""
    for arg in "$@"; do
      last="$arg"
    done
    case "$last" in
      *B2R.lean)
        for arg in "$@"; do
          if [ "$prev" = "-o" ]; then
            : > "$arg"
          fi
          prev="$arg"
        done
        if [ "${mode}" = "injected_path" ]; then
          echo '{"severity":"warning","kind":"linter.unusedVariables","data":"ok","fileName":"/etc/hosts","pos":{"line":1,"column":0}}'
        fi
        exit 0
        ;;
      *Audit.lean)
        if [ "${mode}" = "missing_audit" ]; then
          echo "{\\"severity\\":\\"information\\",\\"kind\\":\\"[anonymous]\\",\\"data\\":\\"'B2R.t1' does not depend on any axioms\\",\\"fileName\\":\\"$last\\",\\"pos\\":{\\"line\\":3,\\"column\\":0}}"
          exit 0
        fi
        if [ "${mode}" = "repeated_audit" ]; then
          echo "{\\"severity\\":\\"information\\",\\"kind\\":\\"[anonymous]\\",\\"data\\":\\"'B2R.t1' does not depend on any axioms\\",\\"fileName\\":\\"$last\\",\\"pos\\":{\\"line\\":3,\\"column\\":0}}"
          echo "{\\"severity\\":\\"information\\",\\"kind\\":\\"[anonymous]\\",\\"data\\":\\"'B2R.t1' does not depend on any axioms\\",\\"fileName\\":\\"$last\\",\\"pos\\":{\\"line\\":3,\\"column\\":0}}"
          exit 0
        fi
        if [ "${mode}" = "sorry_axiom" ]; then
          echo "{\\"severity\\":\\"information\\",\\"kind\\":\\"[anonymous]\\",\\"data\\":\\"'B2R.t1' depends on axioms: [sorryAx]\\",\\"fileName\\":\\"$last\\",\\"pos\\":{\\"line\\":3,\\"column\\":0}}"
          echo "{\\"severity\\":\\"information\\",\\"kind\\":\\"[anonymous]\\",\\"data\\":\\"'B2R.t2' does not depend on any axioms\\",\\"fileName\\":\\"$last\\",\\"pos\\":{\\"line\\":4,\\"column\\":0}}"
          exit 0
        fi
        if [ "${mode}" = "unknown_axiom" ]; then
          echo "{\\"severity\\":\\"information\\",\\"kind\\":\\"[anonymous]\\",\\"data\\":\\"'B2R.t1' depends on axioms: [Lean.ofReduceBool]\\",\\"fileName\\":\\"$last\\",\\"pos\\":{\\"line\\":3,\\"column\\":0}}"
          echo "{\\"severity\\":\\"information\\",\\"kind\\":\\"[anonymous]\\",\\"data\\":\\"'B2R.t2' does not depend on any axioms\\",\\"fileName\\":\\"$last\\",\\"pos\\":{\\"line\\":4,\\"column\\":0}}"
          exit 0
        fi
        if [ "${mode}" = "axiom_mismatch" ]; then
          echo "{\\"severity\\":\\"information\\",\\"kind\\":\\"[anonymous]\\",\\"data\\":\\"'B2R.t1' does not depend on any axioms\\",\\"fileName\\":\\"$last\\",\\"pos\\":{\\"line\\":3,\\"column\\":0}}"
          echo "{\\"severity\\":\\"information\\",\\"kind\\":\\"[anonymous]\\",\\"data\\":\\"'B2R.t2' does not depend on any axioms\\",\\"fileName\\":\\"$last\\",\\"pos\\":{\\"line\\":4,\\"column\\":0}}"
          exit 0
        fi
        exit 0
        ;;
    esac
    ;;
esac
exit 1
`,
      );
      return binDir;
    };

    const twoLawSrc = `import Std
namespace B2R
theorem t1 : 1 = 1 := rfl
theorem t2 : 2 = 2 := rfl
end B2R
`;

    await expect(
      checkLean(twoLawSrc, 2, { env: { ...process.env, PATH: makeShim("injected_path") } }),
    ).rejects.toThrow(/Injected or unexpected file path/);

    await expect(
      checkLean(twoLawSrc, 2, { env: { ...process.env, PATH: makeShim("injected_dep") } }),
    ).rejects.toThrow(/Injected or external Lean dependency outside toolchain libdir/);

    await expect(
      checkLean(twoLawSrc, 2, { env: { ...process.env, PATH: makeShim("missing_audit") } }),
    ).rejects.toThrow(/Missing independent '#print axioms' output.*B2R\.t2/);

    await expect(
      checkLean(twoLawSrc, 2, { env: { ...process.env, PATH: makeShim("repeated_audit") } }),
    ).rejects.toThrow(/Repeated '#print axioms' output.*B2R\.t1/);

    await expect(
      checkLean(twoLawSrc, 2, { env: { ...process.env, PATH: makeShim("sorry_axiom") } }),
    ).rejects.toThrow(/forbidden axiom 'sorryAx'/);

    await expect(
      checkLean(twoLawSrc, 2, { env: { ...process.env, PATH: makeShim("unknown_axiom") } }),
    ).rejects.toThrow(/disallowed axiom 'Lean\.ofReduceBool'/);

    await expect(
      checkLean(twoLawSrc, 2, { env: { ...process.env, PATH: makeShim("axiom_mismatch") } }),
    ).rejects.toThrow(/Axiom mismatch for 'B2R\.t1'/);
  }, 20_000);

  test("rejects invalid arguments cleanly", async () => {
    await expect(checkLean("", 0)).rejects.toThrow(LeanCheckError);
    await expect(checkLean("   \n\t", 0)).rejects.toThrow(LeanCheckError);
    await expect(checkLean("import Std\0", 0)).rejects.toThrow(/NUL/);
    await expect(checkLean(TRANSFER_VALID, -1)).rejects.toThrow(/non-negative safe integer/);
    await expect(checkLean(TRANSFER_VALID, 1.5)).rejects.toThrow(/non-negative safe integer/);
    await expect(checkLean(TRANSFER_VALID, Number.NaN)).rejects.toThrow(/non-negative safe integer/);
    await expect(checkLean(TRANSFER_VALID, 1, { timeoutMs: 0 })).rejects.toThrow(/positive finite/);
  }, 10_000);

  test("enforces explicit timeout and cleans up temporary project directory", async () => {
    const slowBin = makeTempDir("b2r-slow-lean-");
    writeExecutableScript(
      slowBin,
      "lean",
      `#!/bin/sh
exec /bin/sleep 30
`,
    );
    const beforeDirs = new Set(readdirSync(tmpdir()).filter((name) => name.startsWith("b2r-lean-check-")));
    const started = Date.now();
    await expect(
      checkLean(TRANSFER_VALID, 1, { env: { ...process.env, PATH: slowBin }, timeoutMs: 250 }),
    ).rejects.toThrow(/timed out/i);
    const elapsed = Date.now() - started;
    expect(elapsed).toBeLessThan(5_000);

    const afterDirs = readdirSync(tmpdir()).filter((name) => name.startsWith("b2r-lean-check-"));
    const leaked = afterDirs.filter((name) => !beforeDirs.has(name) && existsSync(join(tmpdir(), name)));
    expect(leaked).toEqual([]);

    // Also verify timeout kills a real pinned Lean run cleanly without leaking temp dirs.
    await expect(checkLean(TRANSFER_VALID, 1, { timeoutMs: 80 })).rejects.toThrow(/timed out/i);
    const afterRealDirs = readdirSync(tmpdir()).filter((name) => name.startsWith("b2r-lean-check-"));
    const leakedReal = afterRealDirs.filter((name) => !beforeDirs.has(name) && existsSync(join(tmpdir(), name)));
    expect(leakedReal).toEqual([]);
  }, 15_000);
});
