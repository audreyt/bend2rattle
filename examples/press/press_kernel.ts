/**
 * press_kernel.ts — typed JS adapter over the Bend shipping-decision kernel.
 *
 * Bend (press_kernel.bend) is the sole executable source of every shipping
 * decision. This module keeps the historical public API (argument order,
 * return vocabulary, QA_ROUNDS, PressStages) and only validates the JS/Bend
 * boundary: finite nonnegative safe integers before BigInt, string codecs,
 * JS arrays → Bend List (`Con.head`/`Con.tail`), and stage records.
 * Decision branches live in Bend; the generated module is
 * press_kernel.generated.mjs.
 *
 * Trust boundary (not proved): filesystem, wall clock, child processes,
 * model output, and external delivery. Proofs live in LAWS.bend / PROOF.bend
 * at the package root (build-only, not deployed).
 */

import K from "./press_kernel.generated.mjs";
import type {
  BendList,
  BendStages,
  LoopStatus,
} from "./press_kernel.generated.mjs";

/** Production QA repair rounds before the final sanitize-only check. */
export const QA_ROUNDS = Number(K.QA_ROUNDS());


function natArg(n: number, name: string): bigint {
  if (!Number.isSafeInteger(n) || n < 0) {
    throw new RangeError(
      `press_kernel: ${name} must be a nonnegative safe integer`,
    );
  }
  return BigInt(n);
}

function stringList(xs: readonly string[]): BendList<string> {
  let out: BendList<string> = { $: "Nil" };
  for (let i = xs.length - 1; i >= 0; i--) {
    out = { $: "Con", head: xs[i]!, tail: out };
  }
  return out;
}

function loopStatus(status: string): LoopStatus {
  if (status === "progress") return { $: "LSProgress" };
  if (status === "oscillation") return { $: "LSOscillation" };
  // No LoopStatus.read in the kernel; unknown strings fail closed the way
  // decideQaRound used to treat anything other than "progress".
  return { $: "LSNoProgress" };
}

function stagesArg(s: PressStages): BendStages {
  return {
    $: "Stages",
    opened: s.opened === true,
    gathered: s.gathered === true,
    drafted: s.drafted === true,
    preflighted: s.preflighted === true,
    reviewed: s.reviewed === true,
    arted: s.arted === true,
    qaPassed: s.qaPassed === true,
    finalReviewed: s.finalReviewed === true,
  };
}


// ---------------------------------------------------------------------------
// Route vocabulary
// ---------------------------------------------------------------------------

/**
 * Whether a route string is one the protocol allows a review effect to return.
 * Unknown routes must never reach finish: decideReviewStep fails closed on them.
 */
export function isKnownRoute(route: string): boolean {
  return K.isKnownRoute(route);
}

// ---------------------------------------------------------------------------
// Budget validation. Bend Nat is arbitrary-precision; the JS safe-integer
// bound is this adapter's concern. validBudget returns false for malformed
// numbers; other numeric entry points throw rather than truncate.
// ---------------------------------------------------------------------------

/**
 * A numeric budget is usable only as a non-negative safe integer. The
 * controller enforces Number.isSafeInteger at the trust boundary; this pure
 * range check is what callers use before handing a counter to the kernel.
 */
export function validBudget(n: number): boolean {
  return Number.isSafeInteger(n) && n >= 0;
}

/**
 * Whether the review-repair budget is already consumed. `attempt` counts
 * repairs already performed; `maxAttempts` is min(--max-repairs, policy cap)
 * reported by the open effect.
 */
export function attemptsExhausted(attempt: number, maxAttempts: number): boolean {
  return K.attemptsExhausted(natArg(attempt, "attempt"), natArg(maxAttempts, "maxAttempts"));
}

// ---------------------------------------------------------------------------
// Pre-art editorial review step — the F-advisory / hard-integrity precedence
// (implemented in Bend):
//
//   1. unknown route                     -> fail            (never finish)
//   2. hardBlockers > 0                  -> repair while budget remains,
//                                         fail once exhausted (a hard
//                                         blocker is never advisory and
//                                         never accept, whatever route)
//   3. route pass                        -> accept iff integrity clean
//   4. F && integrity PASS && no blockers -> advisory_accept (taste advisory)
//   5. attempt exhausted || revise_assignment || (stop && !F) -> fail
//   6. otherwise                         -> repair (consumes one attempt)
// ---------------------------------------------------------------------------
export function decideReviewStep(
  route: string,
  failsafe: boolean,
  integrityVerdict: string,
  integrityBlockers: number,
  attempt: number,
  maxAttempts: number,
  hardBlockers: number = 0,
): string {
  return K["ReviewStep.text"](K.decideReviewStep(
    K["Route.read"](route),
    failsafe,
    K["Verdict.read"](integrityVerdict),
    natArg(integrityBlockers, "integrityBlockers"),
    natArg(attempt, "attempt"),
    natArg(maxAttempts, "maxAttempts"),
    natArg(hardBlockers, "hardBlockers"),
  ));
}

/**
 * Hard-blocker count fed to decideReviewStep. The review effect reports
 * developmental blockers separately from per-dimension verdicts; a failed
 * canon-objective dimension must count at least one blocker even when the
 * blockers array is empty, so a hard-dimension FAIL can never collapse to
 * "0 hard blockers" and get advisory-accepted on rung F.
 */
export function hardBlockerCount(
  hardDimensionFailed: boolean,
  blockers: number,
): number {
  return Number(K.hardBlockerCount(
    hardDimensionFailed,
    natArg(blockers, "blockers"),
  ));
}

// ---------------------------------------------------------------------------
// Repair-mode escalation — how a single diagnostic is repaired. A
// deterministic fix is always taken (never refused, never re-asked of a
// model); a diagnostic already seen twice or more with no deterministic fix
// is refused outright; otherwise a model repair while the attempt budget
// remains.
// ---------------------------------------------------------------------------
export function decideRepairMode(
  seenCount: number,
  hasDeterministicFix: boolean,
  attemptsLeft: number,
): string {
  return K["RepairMode.text"](K.decideRepairMode(
    natArg(seenCount, "seenCount"),
    hasDeterministicFix,
    natArg(attemptsLeft, "attemptsLeft"),
  ));
}

/**
 * Whether a diagnostic's repair path still applies to the current candidate.
 * Usable only when the path exists in the current candidate AND the
 * diagnostic was computed at the current revision.
 */
export function repairPathUsable(
  pathPresent: boolean,
  diagnosticRevision: number,
  candidateRevision: number,
): boolean {
  return K.repairPathUsable(
    pathPresent,
    natArg(diagnosticRevision, "diagnosticRevision"),
    natArg(candidateRevision, "candidateRevision"),
  );
}

// ---------------------------------------------------------------------------
// Defect-set progress — equal-to-last is no-progress (checked before
// membership, so the most recent set never reports as oscillation); any
// earlier repeat is oscillation.
// ---------------------------------------------------------------------------
export function repairLoopStatus(seen: string[], current: string): string {
  return K["LoopStatus.text"](K.repairLoopStatus(stringList(seen), current));
}

// ---------------------------------------------------------------------------
// Production QA round decision. Called only after a round that did NOT pass,
// with status already classified by repairLoopStatus. No-progress/oscillation
// refuses first; a sanitize that changed the candidate continues the loop
// even on the last round; only a model repair is forbidden on the last round.
// ---------------------------------------------------------------------------
export function decideQaRound(
  passed: boolean,
  status: string,
  sanitizeChanged: boolean,
  round: number,
  maxRounds: number,
): string {
  return K["QaStep.text"](K.decideQaRound(
    passed,
    loopStatus(status),
    sanitizeChanged,
    natArg(round, "round"),
    natArg(maxRounds, "maxRounds"),
  ));
}

/**
 * Post-loop check: when every QA round failed but each made progress, the
 * controller runs one extra QA only if the last action was a sanitize
 * (a sanitize on round maxRounds leaves the loop with an unverified change).
 * `qaCalls` counts qa effects already invoked; the bound is maxRounds + 1.
 */
export function decideFinalCheck(
  loopCompleted: boolean,
  lastAction: string,
  qaCalls: number,
  maxRounds: number,
): string {
  return K["FinalCheck.text"](K.decideFinalCheck(
    loopCompleted,
    K["QaAction.read"](lastAction),
    natArg(qaCalls, "qaCalls"),
    natArg(maxRounds, "maxRounds"),
  ));
}

// ---------------------------------------------------------------------------
// Final visual review — only PASS finishes. FAIL and unknown verdicts fail
// closed; the rung-F advisory accept was removed (2026-09-19).
// ---------------------------------------------------------------------------
export function decideFinalReview(verdict: string): string {
  return K["FReview.text"](K.decideFinalReview(
    K["FVerdict.read"](verdict),
  ));
}

// ---------------------------------------------------------------------------
// Evidence-completeness contracts — pure counter/conformance predicates the
// pipeline must satisfy before art/content-lock. They assert nothing about
// model truth, only that coverage was exact and nothing stayed unresolved.
// ---------------------------------------------------------------------------

/**
 * Claim-support evidence is complete iff at least one claim was expected,
 * every expected claim was checked, and nothing is unresolved.
 */
export function qualityEvidenceComplete(
  expected: number,
  checked: number,
  unresolved: number,
): boolean {
  return K.qualityEvidenceComplete(
    natArg(expected, "expected"),
    natArg(checked, "checked"),
    natArg(unresolved, "unresolved"),
  );
}

/**
 * Vision evidence is complete iff at least one check was expected, every
 * expected check ran, and the vision conformance flag is true.
 */
export function visionEvidenceComplete(
  expected: number,
  checked: number,
  conformance: boolean,
): boolean {
  return K.visionEvidenceComplete(
    natArg(expected, "expected"),
    natArg(checked, "checked"),
    conformance,
  );
}

// ---------------------------------------------------------------------------
// Artifact identity + finalization gate.
// ---------------------------------------------------------------------------

/**
 * qa.identity is an opaque SHA-256 binding (issue/evidence/context/policy/
 * final outlined HTML/workflow) recomputed by the worker at finish. The
 * controller treats it as a nonempty string and compares by identity only.
 */
export function identityMatches(expected: string, actual: string): boolean {
  return K.identityMatches(expected, actual);
}

/** Stage-completion record; the controller sets each flag exactly once. */
export interface PressStages {
  opened: boolean;
  gathered: boolean;
  drafted: boolean;
  preflighted: boolean;
  reviewed: boolean;
  arted: boolean;
  qaPassed: boolean;
  finalReviewed: boolean;
}

/**
 * Finalization gate: the finish effect may run only when every stage
 * completed for the artifact identity the last QA attested. A stale or empty
 * attestation is rejected by identity equality.
 */
export function mayFinalize(
  stages: PressStages,
  expectedIdentity: string,
  attestedIdentity: string,
): boolean {
  return K.mayFinalize(stagesArg(stages), expectedIdentity, attestedIdentity);
}
