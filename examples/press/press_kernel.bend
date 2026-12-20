# press_kernel.bend — sole executable source of the example press
# shipping-decision kernel. The TypeScript adapter (press_kernel.ts)
# marshals the public API onto the compiler-generated JS module and
# contains no decision branches.
#
# Every function here is a pure decision over values the controller already
# observed; no I/O, no clock, no process. The wire vocabulary (route names,
# verdicts, actions) arrives as strings at the trust boundary; the kernel
# parses them into datatypes so every downstream decision is total and
# proof-checkable. Laws live in LAWS.bend, proofs in PROOF.bend at the
# package root.
#
# Semantics match the retired Python main() exactly, with the deliberate
# strengthenings of 2026-09-13 and 2026-09-19: the rung-F advisory accept
# requires integrity verdict PASS AND zero integrity blockers; a hard
# blocker prevents accept on EVERY route (including pass) and is never
# advisory; unknown routes fail closed; the final visual review never
# advisory-accepts FAIL or unknown verdicts.

import Base

# ---------------------------------------------------------------------------
# Route vocabulary — the five protocol routes plus an explicit unknown case.
# TS compares raw strings; here the boundary parses once and the kernel
# decides over the datatype, so "unknown" is a value, not an absence.
# ---------------------------------------------------------------------------

type Route is Data:
  RPass{}
  RRewrite{}
  RRepair{}
  RStop{}
  RRevise{}
  RUnknown{}

def Route.text(r: Route) -> String:
  match r:
    case RPass{}:
      "pass"
    case RRewrite{}:
      "rewrite"
    case RRepair{}:
      "repair"
    case RStop{}:
      "stop"
    case RRevise{}:
      "revise_assignment"
    case RUnknown{}:
      ""

def Route.read(+s: String) -> Route:
  Bool.pick(Route, String.eq(s, "pass"), RPass{},
    Bool.pick(Route, String.eq(s, "rewrite"), RRewrite{},
      Bool.pick(Route, String.eq(s, "repair"), RRepair{},
        Bool.pick(Route, String.eq(s, "stop"), RStop{},
          Bool.pick(Route, String.eq(s, "revise_assignment"), RRevise{},
            RUnknown{})))))

def Route.is_known(r: Route) -> Bool:
  match r:
    case RUnknown{}:
      False{}
    case _:
      True{}

def Route.is_repairable(r: Route) -> Bool:
  match r:
    case RRewrite{}:
      True{}
    case RRepair{}:
      True{}
    case RStop{}:
      True{}
    case _:
      False{}

def Route.is_work(r: Route) -> Bool:
  match r:
    case RPass{}:
      False{}
    case RUnknown{}:
      False{}
    case _:
      True{}

def Route.is_revise(r: Route) -> Bool:
  match r:
    case RRevise{}:
      True{}
    case _:
      False{}

def Route.is_stop(r: Route) -> Bool:
  match r:
    case RStop{}:
      True{}
    case _:
      False{}

# ---------------------------------------------------------------------------
# Review-step outcomes (TS strings: accept / advisory_accept / repair / fail)
# ---------------------------------------------------------------------------

type ReviewStep is Data:
  RSAccept{}
  RSAdvisory{}
  RSRepair{}
  RSFail{}

def ReviewStep.text(s: ReviewStep) -> String:
  match s:
    case RSAccept{}:
      "accept"
    case RSAdvisory{}:
      "advisory_accept"
    case RSRepair{}:
      "repair"
    case RSFail{}:
      "fail"

def ReviewStep.is_accept(s: ReviewStep) -> Bool:
  match s:
    case RSAccept{}:
      True{}
    case _:
      False{}

def ReviewStep.is_advisory(s: ReviewStep) -> Bool:
  match s:
    case RSAdvisory{}:
      True{}
    case _:
      False{}

def ReviewStep.is_repair(s: ReviewStep) -> Bool:
  match s:
    case RSRepair{}:
      True{}
    case _:
      False{}

def ReviewStep.is_fail(s: ReviewStep) -> Bool:
  match s:
    case RSFail{}:
      True{}
    case _:
      False{}

def ReviewStep.is_decided(s: ReviewStep) -> Bool:
  True{}

# ---------------------------------------------------------------------------
# Repair-mode outcomes (TS strings: deterministic / model / refuse)
# ---------------------------------------------------------------------------

type RepairMode is Data:
  RMDeterministic{}
  RMModel{}
  RMRefuse{}

def RepairMode.text(m: RepairMode) -> String:
  match m:
    case RMDeterministic{}:
      "deterministic"
    case RMModel{}:
      "model"
    case RMRefuse{}:
      "refuse"

def RepairMode.is_deterministic(m: RepairMode) -> Bool:
  match m:
    case RMDeterministic{}:
      True{}
    case _:
      False{}

def RepairMode.is_model(m: RepairMode) -> Bool:
  match m:
    case RMModel{}:
      True{}
    case _:
      False{}

def RepairMode.is_refuse(m: RepairMode) -> Bool:
  match m:
    case RMRefuse{}:
      True{}
    case _:
      False{}

def RepairMode.is_decided(m: RepairMode) -> Bool:
  True{}

# ---------------------------------------------------------------------------
# Integrity verdicts — "PASS" is the only clean verdict; every other string
# (including "FAIL" and malformed output) is hard integrity.
# ---------------------------------------------------------------------------

type Verdict is Data:
  VPass{}
  VOther{}

def Verdict.text(v: Verdict) -> String:
  match v:
    case VPass{}:
      "PASS"
    case VOther{}:
      ""

def Verdict.read(+s: String) -> Verdict:
  Bool.pick(Verdict, String.eq(s, "PASS"), VPass{}, VOther{})

def Verdict.is_pass(v: Verdict) -> Bool:
  match v:
    case VPass{}:
      True{}
    case VOther{}:
      False{}

# ---------------------------------------------------------------------------
# Final visual review verdicts — "PASS" finishes, "FAIL" may be advisory on
# rung F, anything else fails.
# ---------------------------------------------------------------------------

type FVerdict is Data:
  FVPass{}
  FVFail{}
  FVOther{}

def FVerdict.text(v: FVerdict) -> String:
  match v:
    case FVPass{}:
      "PASS"
    case FVFail{}:
      "FAIL"
    case FVOther{}:
      ""

def FVerdict.read(+s: String) -> FVerdict:
  Bool.pick(FVerdict, String.eq(s, "PASS"), FVPass{},
    Bool.pick(FVerdict, String.eq(s, "FAIL"), FVFail{}, FVOther{}))

type FReview is Data:
  FRFinish{}
  FRFail{}

def FReview.text(r: FReview) -> String:
  match r:
    case FRFinish{}:
      "finish"
    case FRFail{}:
      "fail"

# ---------------------------------------------------------------------------
# Defect-set progress classification (TS strings: progress / no-progress /
# oscillation)
# ---------------------------------------------------------------------------

type LoopStatus is Data:
  LSProgress{}
  LSNoProgress{}
  LSOscillation{}

def LoopStatus.text(s: LoopStatus) -> String:
  match s:
    case LSProgress{}:
      "progress"
    case LSNoProgress{}:
      "no-progress"
    case LSOscillation{}:
      "oscillation"

# ---------------------------------------------------------------------------
# QA-round actions and decisions (TS strings: pass / fail / sanitize /
# repair; lastAction is "sanitize" or anything else)
# ---------------------------------------------------------------------------

type QaAction is Data:
  QASanitize{}
  QAOther{}

def QaAction.text(a: QaAction) -> String:
  match a:
    case QASanitize{}:
      "sanitize"
    case QAOther{}:
      ""

def QaAction.read(+s: String) -> QaAction:
  Bool.pick(QaAction, String.eq(s, "sanitize"), QASanitize{}, QAOther{})

def QaAction.is_sanitize(a: QaAction) -> Bool:
  match a:
    case QASanitize{}:
      True{}
    case QAOther{}:
      False{}

type QaStep is Data:
  QSPass{}
  QSFail{}
  QSSanitize{}
  QSRepair{}

def QaStep.text(s: QaStep) -> String:
  match s:
    case QSPass{}:
      "pass"
    case QSFail{}:
      "fail"
    case QSSanitize{}:
      "sanitize"
    case QSRepair{}:
      "repair"


type FinalCheck is Data:
  FCRun{}
  FCPass{}
  FCFail{}

def FinalCheck.text(c: FinalCheck) -> String:
  match c:
    case FCRun{}:
      "run"
    case FCPass{}:
      "pass"
    case FCFail{}:
      "fail"

# ---------------------------------------------------------------------------
# Stage-completion record; the controller sets each flag exactly once.
# ---------------------------------------------------------------------------

type PressStages is Data:
  Stages{
    opened: Bool
    gathered: Bool
    drafted: Bool
    preflighted: Bool
    reviewed: Bool
    arted: Bool
    qaPassed: Bool
    finalReviewed: Bool
  }

def PressStages.complete(s: PressStages) -> Bool:
  match s:
    case Stages{o, g, d, p, r, a, q, f}:
      Bool.and(o, Bool.and(g, Bool.and(d, Bool.and(p,
        Bool.and(r, Bool.and(a, Bool.and(q, f)))))))

# ---------------------------------------------------------------------------
# Decision predicates — classifiers used by the laws in LAWS.bend.
# ---------------------------------------------------------------------------

def FinalCheck.is_run(c: FinalCheck) -> Bool:
  match c:
    case FCRun{}:
      True{}
    case _:
      False{}

def FinalCheck.is_pass(c: FinalCheck) -> Bool:
  match c:
    case FCPass{}:
      True{}
    case _:
      False{}

def FinalCheck.is_fail(c: FinalCheck) -> Bool:
  match c:
    case FCFail{}:
      True{}
    case _:
      False{}

def FinalCheck.is_decided(c: FinalCheck) -> Bool:
  True{}

def FReview.is_finish(r: FReview) -> Bool:
  match r:
    case FRFinish{}:
      True{}
    case _:
      False{}

def FVerdict.is_pass(v: FVerdict) -> Bool:
  match v:
    case FVPass{}:
      True{}
    case _:
      False{}

def FReview.is_fail(r: FReview) -> Bool:
  match r:
    case FRFail{}:
      True{}
    case _:
      False{}

def FReview.is_decided(r: FReview) -> Bool:
  True{}

def LoopStatus.is_progress(s: LoopStatus) -> Bool:
  match s:
    case LSProgress{}:
      True{}
    case _:
      False{}

def LoopStatus.is_decided(s: LoopStatus) -> Bool:
  True{}

def QaStep.is_pass(s: QaStep) -> Bool:
  match s:
    case QSPass{}:
      True{}
    case _:
      False{}

def QaStep.is_fail(s: QaStep) -> Bool:
  match s:
    case QSFail{}:
      True{}
    case _:
      False{}

def QaStep.is_sanitize(s: QaStep) -> Bool:
  match s:
    case QSSanitize{}:
      True{}
    case _:
      False{}

def QaStep.is_repair(s: QaStep) -> Bool:
  match s:
    case QSRepair{}:
      True{}
    case _:
      False{}

def QaStep.is_decided(s: QaStep) -> Bool:
  True{}

# ---------------------------------------------------------------------------
# Proof utilities — implication as a Bool function (laws state conditional
# facts as `implies(p, q) == True`), and discrimination motives that turn a
# clash of constructors into Empty.
# ---------------------------------------------------------------------------

def implies(p: Bool, q: Bool) -> Bool:
  Bool.or(Bool.not(p), q)

def Bool.disc(b: Bool) -> Type:
  match b:
    case False{}:
      Empty
    case True{}:
      Unit

def Cmp.disc(c: Cmp) -> Type:
  match c:
    case LT{}:
      Empty
    case EQ{}:
      Unit
    case GT{}:
      Empty

def Nat.disc(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Empty

def String.disc(s: String) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{h, t}:
      Empty

# ---------------------------------------------------------------------------
# Budget — the controller enforces Number.isSafeInteger at the IO boundary,
# so the TS `validBudget` range check has no kernel counterpart: counters are
# Nat, and every law about them is total over the whole domain.
# ---------------------------------------------------------------------------

def QA_ROUNDS() -> Nat:
  4n

# String-level counterparts of the TS kernel's boundary predicates. The TS
# `validBudget` upper bound is a JS safe-integer concern; Bend Nat is
# arbitrary-precision, so the check is vacuously true over the whole domain.
def isKnownRoute(+route: String) -> Bool:
  Route.is_known(Route.read(route))

def validBudget(n: Nat) -> Bool:
  True{}

def attemptsExhausted(attempt: Nat, maxAttempts: Nat) -> Bool:
  Nat.is_ge(attempt, maxAttempts)

# ---------------------------------------------------------------------------
# Pre-art editorial review step — the F-advisory / hard-integrity precedence.
#
#   1. unknown route                     -> fail            (never finish)
#   2. hardBlockers > 0                  -> repair while budget remains,
#                                         fail once exhausted (a hard
#                                         blocker is never advisory and
#                                         never accept, whatever failsafe)
#   3. route pass                        -> accept iff integrity clean
#   4. F && integrity PASS && no blockers -> advisory_accept (taste advisory)
#   5. attempt exhausted || revise || (stop && !F) -> fail
#   6. otherwise                         -> repair (consumes one attempt)
# ---------------------------------------------------------------------------

def integrityClean(v: Verdict, blockers: Nat) -> Bool:
  Bool.and(Verdict.is_pass(v), Nat.is_eq(blockers, 0n))

# The hard-blocker branch of every known non-pass route: identical for all
# four work routes, so it is factored out — repair while the attempt budget
# remains, fail once exhausted.
def decideReviewStep.hard(attempt: Nat, maxAttempts: Nat) -> ReviewStep:
  Bool.pick(ReviewStep,
    attemptsExhausted(attempt, maxAttempts),
    RSFail{}, RSRepair{})

def decideReviewStep(
  route: Route,
  +failsafe: Bool,
  integrityVerdict: Verdict,
  integrityBlockers: Nat,
  +attempt: Nat,
  +maxAttempts: Nat,
  +hardBlockers: Nat
) -> ReviewStep:
  match route:
    case RPass{}:
      Bool.pick(ReviewStep,
        Nat.is_gt(hardBlockers, 0n),
        decideReviewStep.hard(attempt, maxAttempts),
        Bool.pick(ReviewStep,
          integrityClean(integrityVerdict, integrityBlockers),
          RSAccept{}, RSFail{}))
    case RUnknown{}:
      RSFail{}
    case RRevise{}:
      Bool.pick(ReviewStep,
        Nat.is_gt(hardBlockers, 0n),
        decideReviewStep.hard(attempt, maxAttempts),
        Bool.pick(ReviewStep,
          Bool.and(failsafe, integrityClean(integrityVerdict, integrityBlockers)),
          RSAdvisory{}, RSFail{}))
    case RStop{}:
      Bool.pick(ReviewStep,
        Nat.is_gt(hardBlockers, 0n),
        decideReviewStep.hard(attempt, maxAttempts),
        Bool.pick(ReviewStep,
          Bool.and(failsafe, integrityClean(integrityVerdict, integrityBlockers)),
          RSAdvisory{},
          Bool.pick(ReviewStep,
            Bool.or(Bool.not(failsafe),
              attemptsExhausted(attempt, maxAttempts)),
            RSFail{}, RSRepair{})))
    case RRewrite{}:
      Bool.pick(ReviewStep,
        Nat.is_gt(hardBlockers, 0n),
        decideReviewStep.hard(attempt, maxAttempts),
        Bool.pick(ReviewStep,
          Bool.and(failsafe, integrityClean(integrityVerdict, integrityBlockers)),
          RSAdvisory{},
          Bool.pick(ReviewStep,
            attemptsExhausted(attempt, maxAttempts),
            RSFail{}, RSRepair{})))
    case RRepair{}:
      Bool.pick(ReviewStep,
        Nat.is_gt(hardBlockers, 0n),
        decideReviewStep.hard(attempt, maxAttempts),
        Bool.pick(ReviewStep,
          Bool.and(failsafe, integrityClean(integrityVerdict, integrityBlockers)),
          RSAdvisory{},
          Bool.pick(ReviewStep,
            attemptsExhausted(attempt, maxAttempts),
            RSFail{}, RSRepair{})))

# ---------------------------------------------------------------------------
# Hard-blocker count — the review effect reports developmental blockers
# separately from per-dimension verdicts. A failed canon-objective dimension
# counts at least one blocker even when the blockers array is empty, so a
# hard-dimension FAIL can never collapse to "0 hard blockers" and get
# advisory-accepted on rung F.
# ---------------------------------------------------------------------------

def hardBlockerCount(hardDimensionFailed: Bool, +blockers: Nat) -> Nat:
  match hardDimensionFailed:
    case False{}:
      0n
    case True{}:
      Nat.max(blockers, 1n)

# ---------------------------------------------------------------------------
# Repair-mode escalation — a deterministic fix is always taken (never
# refused, never re-asked of a model); a diagnostic already seen twice or
# more with no deterministic fix is refused outright; otherwise a model
# repair while the attempt budget remains.
# ---------------------------------------------------------------------------

def decideRepairMode(
  seenCount: Nat,
  hasDeterministicFix: Bool,
  attemptsLeft: Nat
) -> RepairMode:
  match hasDeterministicFix:
    case True{}:
      RMDeterministic{}
    case False{}:
      Bool.pick(RepairMode,
        Nat.is_ge(seenCount, 2n),
        RMRefuse{},
        Bool.pick(RepairMode,
          Nat.is_ge(attemptsLeft, 1n),
          RMModel{}, RMRefuse{}))

# ---------------------------------------------------------------------------
# Stale repair paths — a diagnostic's path is usable only when it exists in
# the current candidate AND the diagnostic was computed at the current
# revision. A diagnostic computed before an earlier repair rewrote the
# candidate is stale and must never be applied.
# ---------------------------------------------------------------------------

def repairPathUsable(
  pathPresent: Bool,
  diagnosticRevision: Nat,
  candidateRevision: Nat
) -> Bool:
  Bool.and(pathPresent, Nat.is_eq(diagnosticRevision, candidateRevision))

# ---------------------------------------------------------------------------
# Defect-set progress — equal-to-last is no-progress (checked before
# membership, so the most recent set never reports as oscillation); any
# earlier repeat is oscillation; anything else is progress.
# ---------------------------------------------------------------------------

def repairLoopStatus.go(
  last: Maybe<&2, String>,
  seen: List<&2, String>,
  +current: String
) -> LoopStatus:
  match last:
    case None{}:
      LSProgress{}
    case Some{+l}:
      Bool.pick(LoopStatus, String.eq(l, current), LSNoProgress{},
        Bool.pick(LoopStatus,
          List.contains(~String, ~String.eq, seen, current),
          LSOscillation{}, LSProgress{}))

def repairLoopStatus(+seen: List<&2, String>, +current: String) -> LoopStatus:
  repairLoopStatus.go(List.last(&2, String, seen), seen, current)

# ---------------------------------------------------------------------------
# Production QA round decision. Called only after a round that did NOT pass.
# No-progress/oscillation refuses first; a sanitize that changed the
# candidate continues the loop even on the last round; only a model repair
# is forbidden on the last round.
# ---------------------------------------------------------------------------

def decideQaRound(
  passed: Bool,
  status: LoopStatus,
  sanitizeChanged: Bool,
  round: Nat,
  maxRounds: Nat
) -> QaStep:
  match passed:
    case True{}:
      QSPass{}
    case False{}:
      match status:
        case LSProgress{}:
          match sanitizeChanged:
            case True{}:
              QSSanitize{}
            case False{}:
              Bool.pick(QaStep,
                Nat.is_ge(round, maxRounds),
                QSFail{}, QSRepair{})
        case LSNoProgress{}:
          QSFail{}
        case LSOscillation{}:
          QSFail{}

# ---------------------------------------------------------------------------
# Post-loop check: when every QA round failed but each made progress, run
# one extra QA only if the last action was a sanitize and the qa-call budget
# (maxRounds + 1) is not spent.
# ---------------------------------------------------------------------------

def decideFinalCheck(
  loopCompleted: Bool,
  lastAction: QaAction,
  qaCalls: Nat,
  maxRounds: Nat
) -> FinalCheck:
  match loopCompleted:
    case False{}:
      FCPass{}
    case True{}:
      Bool.pick(FinalCheck,
        Bool.and(QaAction.is_sanitize(lastAction),
          Nat.is_le(qaCalls, maxRounds)),
        FCRun{}, FCFail{})

# ---------------------------------------------------------------------------
# Final visual review — only PASS finishes. FAIL and unknown verdicts fail
# closed: the rung-F advisory accept was removed (2026-09-19) because a
# failed or unparseable visual review must never ship.
# ---------------------------------------------------------------------------

def decideFinalReview(verdict: FVerdict) -> FReview:
  match verdict:
    case FVPass{}:
      FRFinish{}
    case FVFail{}:
      FRFail{}
    case FVOther{}:
      FRFail{}

# ---------------------------------------------------------------------------
# Evidence-completeness contracts — shared obligations the pipeline must
# satisfy before art/content-lock. These are pure counters/conformance
# predicates over values the controller observed; they assert nothing about
# model truth, only that coverage was exact and nothing stayed unresolved.
# ---------------------------------------------------------------------------

# Claim-support evidence is complete iff at least one claim was expected,
# every expected claim was checked, and nothing is unresolved.
def qualityEvidenceComplete(
  +expected: Nat,
  checked: Nat,
  unresolved: Nat
) -> Bool:
  Bool.and(Nat.is_ge(expected, 1n),
    Bool.and(Nat.is_eq(checked, expected), Nat.is_eq(unresolved, 0n)))

# Vision evidence is complete iff at least one check was expected, every
# expected check ran, and the vision conformance flag is true.
def visionEvidenceComplete(
  +expected: Nat,
  checked: Nat,
  conformance: Bool
) -> Bool:
  Bool.and(Nat.is_ge(expected, 1n),
    Bool.and(Nat.is_eq(checked, expected), conformance))

# ---------------------------------------------------------------------------
# Artifact identity + finalization gate. qa.identity is an opaque SHA-256
# binding recomputed by the worker at finish; the controller compares by
# identity only, and a nonempty expected identity is required.
# ---------------------------------------------------------------------------

def identityMatches(+expected: String, +actual: String) -> Bool:
  String.eq(actual, expected)

def mayFinalize(
  stages: PressStages,
  +expectedIdentity: String,
  +attestedIdentity: String
) -> Bool:
  Bool.and(PressStages.complete(stages),
    identityMatches(expectedIdentity, attestedIdentity))
