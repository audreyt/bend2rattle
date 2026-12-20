/**
 * kernel-hardening.test.ts — boundary cases for the 2026-09-19 press-kernel
 * hardening and the Bend-generated ABI: hard blockers vs the rung-F
 * advisory accept, repair-mode escalation, stale repair paths, the
 * hardBlockerCount clamp, Nat/list/stages conversion, and invalid numerics.
 */
import { describe, expect, test } from "bun:test";

import {
  attemptsExhausted,
  decideRepairMode,
  decideReviewStep,
  hardBlockerCount,
  mayFinalize,
  qualityEvidenceComplete,
  repairLoopStatus,
  repairPathUsable,
  validBudget,
  visionEvidenceComplete,
} from "./press_kernel";
import type { PressStages } from "./press_kernel";

describe("decideReviewStep hard blockers", () => {
  test("regression: rung F advisory accept is unchanged at hardBlockers = 0", () => {
    // The pre-hardening result: clean integrity + failsafe + known non-pass
    // route advisory-accepts. Both the defaulted and the explicit-0 call
    // must return the same value.
    expect(decideReviewStep("revise_assignment", true, "PASS", 0, 0, 4)).toBe(
      "advisory_accept",
    );
    expect(
      decideReviewStep("revise_assignment", true, "PASS", 0, 0, 4, 0),
    ).toBe("advisory_accept");
    expect(decideReviewStep("stop", true, "PASS", 0, 1, 4, 0)).toBe(
      "advisory_accept",
    );
  });

  test("hardBlockers = 1 on rung F with clean integrity is never advisory", () => {
    // The 2026-09-19 failure: rung F waived developmental blockers.
    for (const route of ["rewrite", "repair", "stop", "revise_assignment"]) {
      expect(decideReviewStep(route, true, "PASS", 0, 0, 4, 1)).toBe("repair");
    }
  });

  test("hardBlockers > 0 repairs while the attempt budget remains", () => {
    expect(decideReviewStep("repair", true, "PASS", 0, 2, 4, 3)).toBe(
      "repair",
    );
    // failsafe is irrelevant once a hard blocker exists.
    expect(decideReviewStep("repair", false, "PASS", 0, 2, 4, 3)).toBe(
      "repair",
    );
  });

  test("hardBlockers > 0 fails once the budget is exhausted", () => {
    for (const route of ["rewrite", "repair", "stop", "revise_assignment"]) {
      expect(decideReviewStep(route, true, "PASS", 0, 4, 4, 1)).toBe("fail");
      expect(decideReviewStep(route, true, "PASS", 0, 5, 4, 2)).toBe("fail");
    }
  });

  test("pass route cannot bypass repair while hard blockers remain", () => {
    // Hard blockers precede route-pass in the kernel: a "pass" label never
    // accepts while a canon-objective blocker stands — it repairs while the
    // budget remains and fails once exhausted.
    expect(decideReviewStep("pass", true, "PASS", 0, 0, 4, 2)).toBe("repair");
    expect(decideReviewStep("pass", false, "PASS", 0, 0, 4, 2)).toBe("repair");
    expect(decideReviewStep("pass", true, "PASS", 0, 4, 4, 2)).toBe("fail");
    expect(decideReviewStep("pass", true, "FAIL", 0, 0, 4, 2)).toBe("repair");
  });

  test("unknown route still fails closed with hard blockers", () => {
    expect(decideReviewStep("bogus", true, "PASS", 0, 0, 4, 1)).toBe("fail");
  });
});

describe("hardBlockerCount", () => {
  test("no failed hard dimension counts zero", () => {
    expect(hardBlockerCount(false, 0)).toBe(0);
    expect(hardBlockerCount(false, 5)).toBe(0);
  });

  test("a failed hard dimension clamps an empty blockers array to 1", () => {
    // A hard-dimension FAIL with no blockers must not collapse to 0 and get
    // advisory-accepted again.
    expect(hardBlockerCount(true, 0)).toBe(1);
  });

  test("a failed hard dimension preserves a nonempty blocker count", () => {
    expect(hardBlockerCount(true, 1)).toBe(1);
    expect(hardBlockerCount(true, 2)).toBe(2);
    expect(hardBlockerCount(true, 7)).toBe(7);
  });
});

describe("evidence completeness predicates", () => {
  test("qualityEvidenceComplete requires positive expected, exact coverage, zero unresolved", () => {
    expect(qualityEvidenceComplete(3, 3, 0)).toBe(true);
    // No vacuous pass: zero expected is never complete.
    expect(qualityEvidenceComplete(0, 0, 0)).toBe(false);
    // Partial coverage and leftovers are never complete.
    expect(qualityEvidenceComplete(3, 2, 0)).toBe(false);
    expect(qualityEvidenceComplete(3, 4, 0)).toBe(false);
    expect(qualityEvidenceComplete(3, 3, 1)).toBe(false);
  });

  test("visionEvidenceComplete requires positive expected, exact coverage, conformance", () => {
    expect(visionEvidenceComplete(5, 5, true)).toBe(true);
    expect(visionEvidenceComplete(0, 0, true)).toBe(false);
    expect(visionEvidenceComplete(5, 4, true)).toBe(false);
    expect(visionEvidenceComplete(5, 5, false)).toBe(false);
  });

  test("non-integer or negative counters throw at the ABI boundary", () => {
    expect(() => qualityEvidenceComplete(1.5, 1, 0)).toThrow(RangeError);
    expect(() => qualityEvidenceComplete(-1, 0, 0)).toThrow(RangeError);
    expect(() => visionEvidenceComplete(2.5, 2, true)).toThrow(RangeError);
    expect(() => visionEvidenceComplete(-2, 0, true)).toThrow(RangeError);
  });
});

describe("decideRepairMode", () => {
  test("a deterministic fix is always taken", () => {
    expect(decideRepairMode(0, true, 0)).toBe("deterministic");
    expect(decideRepairMode(1, true, 0)).toBe("deterministic");
    expect(decideRepairMode(2, true, 0)).toBe("deterministic");
    expect(decideRepairMode(9, true, 3)).toBe("deterministic");
  });

  test("seenCount 1 without a fix asks the model while budget remains", () => {
    expect(decideRepairMode(1, false, 1)).toBe("model");
    expect(decideRepairMode(0, false, 4)).toBe("model");
  });

  test("seenCount 2 without a fix refuses — the model is never re-asked", () => {
    // The 2026-09-19 failure: the same clause was re-asked until the budget
    // died.
    expect(decideRepairMode(2, false, 4)).toBe("refuse");
    expect(decideRepairMode(3, false, 4)).toBe("refuse");
    expect(decideRepairMode(2, false, 0)).toBe("refuse");
  });

  test("attemptsLeft 0 refuses even on a first-seen diagnostic", () => {
    expect(decideRepairMode(0, false, 0)).toBe("refuse");
    expect(decideRepairMode(1, false, 0)).toBe("refuse");
  });
});

describe("repairPathUsable", () => {
  test("absent path is never usable", () => {
    expect(repairPathUsable(false, 3, 3)).toBe(false);
    expect(repairPathUsable(false, 2, 3)).toBe(false);
  });

  test("stale revision is never usable even when the path exists", () => {
    // The 2026-09-19 failure: a pre-repair diagnostic was applied after the
    // paragraph it named was removed.
    expect(repairPathUsable(true, 2, 3)).toBe(false);
    expect(repairPathUsable(true, 3, 2)).toBe(false);
  });

  test("present path at the current revision is usable", () => {
    expect(repairPathUsable(true, 3, 3)).toBe(true);
    expect(repairPathUsable(true, 0, 0)).toBe(true);
  });
});

describe("generated ABI boundary", () => {
  test("Nat conversion preserves MAX_SAFE_INTEGER", () => {
    expect(validBudget(Number.MAX_SAFE_INTEGER)).toBe(true);
    expect(attemptsExhausted(Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER)).toBe(true);
    expect(attemptsExhausted(Number.MAX_SAFE_INTEGER - 1, Number.MAX_SAFE_INTEGER)).toBe(false);
    expect(hardBlockerCount(true, Number.MAX_SAFE_INTEGER)).toBe(Number.MAX_SAFE_INTEGER);
  });

  test("malformed numbers: validBudget false; other entry points throw", () => {
    expect(validBudget(1.5)).toBe(false);
    expect(validBudget(Number.NaN)).toBe(false);
    expect(validBudget(Number.POSITIVE_INFINITY)).toBe(false);
    expect(validBudget(-0)).toBe(true);
    expect(() => attemptsExhausted(-1, 1)).toThrow(RangeError);
    expect(() => attemptsExhausted(1.5, 2)).toThrow(RangeError);
    expect(() => hardBlockerCount(true, 1.5)).toThrow(RangeError);
    expect(() => decideRepairMode(-1, false, 1)).toThrow(RangeError);
    expect(() => decideReviewStep("pass", false, "PASS", 0.5, 0, 5)).toThrow(RangeError);
  });

  test("List conversion keeps JS array order (head = first, last = current)", () => {
    // A reversed Con chain would report "c" as oscillation and "a" as no-progress.
    expect(repairLoopStatus(["a", "b", "c"], "c")).toBe("no-progress");
    expect(repairLoopStatus(["a", "b", "c"], "a")).toBe("oscillation");
    expect(repairLoopStatus(["a", "b", "c"], "b")).toBe("oscillation");
    expect(repairLoopStatus(["a", "b", "c"], "d")).toBe("progress");
  });

  test("PressStages flags marshal as native Bool on the Stages tag", () => {
    const all: PressStages = {
      opened: true,
      gathered: true,
      drafted: true,
      preflighted: true,
      reviewed: true,
      arted: true,
      qaPassed: true,
      finalReviewed: true,
    };
    expect(mayFinalize(all, "id", "id")).toBe(true);
    expect(mayFinalize({ ...all, opened: false }, "id", "id")).toBe(false);
  });
});
