import Lifetime

namespace Lifetime.NegativeControl

/-!
# Compile-Time Negative Control (`11` Increased to `12`)

This file mirrors `Lifetime.bell1_strict_lifetime` identically, changing only
the fixed-look cap numerator from `11` (`11/1001`) to `12` (`12/1001`).

All probability-space, weighted-union, and schedule-sum steps typecheck;
Lean MUST reject this file solely because the final lifetime bound
`(8 * 12 * (100 * 2^8) + (2^8 - 1) * 1001) * 10 < 1 * (1001 * (100 * 2^8))`
(`27128550 < 25625600`) is false.
-/

theorem bell1_strict_lifetime_cap12_must_fail
    {α : Type u} (S : FiniteProbSpace α)
    (E : Fin 16 → α → Prop) [∀ i, DecidablePred (E i)]
    (hCaps : ∀ i : Fin 16, probLe S (E i) (sixteenCheckCap 12 100 (by decide) i)) :
    probLt S (unionFin E) oneTenth :=
  sixteenCheck_strict_lifetime_of_bound 12 100 (by decide) oneTenth (by
    show (8 * 12 * (100 * 2 ^ 8) + (2 ^ 8 - 1) * 1001) * 10 < 1 * (1001 * (100 * 2 ^ 8))
    decide) S E hCaps

end Lifetime.NegativeControl
