import Lifetime.Schedule

namespace Lifetime

/-!
# Constructive Negative Control & Counterexample (`11` Increased to `12`)

Increasing the first-bell fixed-look numerator from `11` to `12` (`12/1001` × 8
plus `1/(100 * 2^r)` for `r = 1..8`) pushes the sum of caps to
`96/1001 + 255/25600 = 2712855/25625600 > 1/10`.

Here we prove two things:
1. The closed-form cap sum for `fixedNum = 12` fails `< 1/10` (`27128550 > 25625600`).
2. There is a concrete valid `FiniteProbSpace (Fin 17)` with nonnegative integer
   weights and 16 events where EVERY look satisfies the `12/1001` or `1/(100 * 2^r)`
   cap — in fact strictly (`<`) in `cap12StrictSpace` and tightly (`=`) in `cap12ExactSpace` —
   yet the weighted union strictly exceeds `1/10`. Thus no proof of `< 1/10` can exist.
-/

/-- Increasing `11` to `12` violates the closed-form `< 1/10` lifetime bound:
    `2712855 * 10 = 27128550 > 25625600`. -/
theorem bell1_cap12_sum_not_lt_oneTenth :
    ¬ RatBound.lt (sixteenCheckSum 12 100 (by decide)) oneTenth := by
  show ¬ ((8 * 12 * (100 * 2 ^ 8) + (2 ^ 8 - 1) * 1001) * 10 < 1 * (1001 * (100 * 2 ^ 8)))
  decide

/-- Exact-cap weights on `Fin 17` with total weight `25,625,600 = 1001 * 25600`:
    - outcomes `0..7`: `307,200` each (`307,200 / 25,625,600 = 12 / 1001`)
    - outcomes `8..15`: `1001 * 2^(15 - ω)` (`= 1 / (100 * 2^(ω - 7))`)
    - outcome `16`: residual safe mass `22,912,745` -/
def cap12ExactWeight (ω : Fin 17) : Nat :=
  if ω.val < 8 then
    307200
  else if ω.val < 16 then
    1001 * 2 ^ (15 - ω.val)
  else
    22912745

/-- Strict-cap weights on `Fin 17` with total weight `25,625,600`:
    every one of the 16 looks is reduced by `1` so every per-look bound holds strictly (`<`),
    while the residual safe mass gains `16` to keep the same total weight `25,625,600`. -/
def cap12StrictWeight (ω : Fin 17) : Nat :=
  if ω.val < 8 then
    307199
  else if ω.val < 16 then
    1001 * 2 ^ (15 - ω.val) - 1
  else
    22912761

/-- The 16 singleton events `E i ω := (ω.val = i.val)` on `Fin 17`. -/
def cap12Events (i : Fin 16) (ω : Fin 17) : Prop :=
  ω.val = i.val

instance instDecidablePredCap12Events (i : Fin 16) : DecidablePred (cap12Events i) :=
  fun ω => inferInstanceAs (Decidable (ω.val = i.val))

theorem listWeightSum_cap12Exact :
    listWeightSum cap12ExactWeight (List.finRange 17) = 25625600 := by
  decide

theorem listWeightSum_cap12Strict :
    listWeightSum cap12StrictWeight (List.finRange 17) = 25625600 := by
  decide

/-- Finite probability space witnessing exact-cap failure of `fixedNum = 12`. -/
def cap12ExactSpace : FiniteProbSpace (Fin 17) where
  outcomes := List.finRange 17
  nodup := List.nodup_finRange 17
  weight := cap12ExactWeight
  totalWeightPos := by
    rw [listWeightSum_cap12Exact]
    omega

/-- Finite probability space witnessing strict-cap failure of `fixedNum = 12`. -/
def cap12StrictSpace : FiniteProbSpace (Fin 17) where
  outcomes := List.finRange 17
  nodup := List.nodup_finRange 17
  weight := cap12StrictWeight
  totalWeightPos := by
    rw [listWeightSum_cap12Strict]
    omega

theorem cap12Exact_satisfies_caps :
    ∀ i : Fin 16, probLe cap12ExactSpace (cap12Events i) (sixteenCheckCap 12 100 (by omega) i) := by
  unfold probLe
  decide

theorem cap12Events_pairwise_disjoint :
    ∀ i j : Fin 16, i ≠ j → ∀ ω ∈ cap12ExactSpace.outcomes, ¬(cap12Events i ω ∧ cap12Events j ω) := by
  intro i j hne ω _ ⟨hi, hj⟩
  apply hne
  exact Fin.ext (hi.symm.trans hj)

/-- The counterexample attains the union bound with equality because its 16 singleton events
    are pairwise disjoint, and each singleton weight equals `weight i` by `S.nodup`. -/
theorem cap12Exact_union_eq_sum :
    cap12ExactSpace.eventWeight (unionFin cap12Events) =
      sumFin (fun i : Fin 16 => cap12ExactWeight ⟨i.val, by omega⟩) := by
  rw [eventWeight_unionFin_disjoint cap12ExactSpace cap12Events cap12Events_pairwise_disjoint]
  apply sumFin_congr
  intro i
  have hCongr : cap12ExactSpace.eventWeight (cap12Events i) =
      cap12ExactSpace.eventWeight (fun ω : Fin 17 => ω = ⟨i.val, by omega⟩) := by
    apply eventWeight_congr
    intro ω _
    unfold cap12Events
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [hCongr]
  exact eventWeight_singleton cap12ExactSpace ⟨i.val, by omega⟩ (List.mem_finRange _)

theorem cap12Exact_union_weight :
    cap12ExactSpace.eventWeight (unionFin cap12Events) = 2712855 := by
  rw [cap12Exact_union_eq_sum]
  decide

theorem cap12Exact_exceeds_oneTenth :
    ¬ probLt cap12ExactSpace (unionFin cap12Events) oneTenth := by
  unfold probLt oneTenth
  change ¬ (cap12ExactSpace.eventWeight (unionFin cap12Events) * 10 < 1 * cap12ExactSpace.totalWeight)
  rw [cap12Exact_union_weight]
  have htot : cap12ExactSpace.totalWeight = 25625600 := listWeightSum_cap12Exact
  rw [htot]
  omega

theorem cap12Strict_satisfies_strict_caps :
    ∀ i : Fin 16, probLt cap12StrictSpace (cap12Events i) (sixteenCheckCap 12 100 (by omega) i) := by
  unfold probLt
  decide

theorem cap12Strict_union_weight :
    cap12StrictSpace.eventWeight (unionFin cap12Events) = 2712839 := by
  decide

theorem cap12Strict_exceeds_oneTenth :
    ¬ probLt cap12StrictSpace (unionFin cap12Events) oneTenth := by
  unfold probLt oneTenth
  change ¬ (cap12StrictSpace.eventWeight (unionFin cap12Events) * 10 < 1 * cap12StrictSpace.totalWeight)
  rw [cap12Strict_union_weight]
  have htot : cap12StrictSpace.totalWeight = 25625600 := listWeightSum_cap12Strict
  rw [htot]
  omega

/-- **Refutation Theorem (`11 → 12`, non-strict per-look caps)**:
    The universal `< 1/10` lifetime claim is provably false when the fixed-look
    numerator is increased from `11` to `12`. -/
theorem not_bell1_strict_lifetime_cap12 :
    ¬ (∀ (α : Type) (S : FiniteProbSpace α) (E : Fin 16 → α → Prop)
        [∀ i, DecidablePred (E i)],
        (∀ i : Fin 16, probLe S (E i) (sixteenCheckCap 12 100 (by omega) i)) →
        probLt S (unionFin E) oneTenth) := by
  intro hClaim
  have hLt := hClaim (Fin 17) cap12ExactSpace cap12Events cap12Exact_satisfies_caps
  exact cap12Exact_exceeds_oneTenth hLt

/-- **Refutation Theorem (`11 → 12`, even with strict `<` per-look caps)**:
    Even strengthening every per-look hypothesis from `≤` to `<` does not rescue
    `< 1/10` when `11` is increased to `12`. -/
theorem not_bell1_strict_lifetime_cap12_strict :
    ¬ (∀ (α : Type) (S : FiniteProbSpace α) (E : Fin 16 → α → Prop)
        [∀ i, DecidablePred (E i)],
        (∀ i : Fin 16, probLt S (E i) (sixteenCheckCap 12 100 (by omega) i)) →
        probLt S (unionFin E) oneTenth) := by
  intro hClaim
  have hLt := hClaim (Fin 17) cap12StrictSpace cap12Events cap12Strict_satisfies_strict_caps
  exact cap12Strict_exceeds_oneTenth hLt

end Lifetime
