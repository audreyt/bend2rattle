import Lifetime.FiniteProb

namespace Lifetime

/-!
# 16-Check Lifetime Arithmetic for Two Bells

For each bell, 16 looks are bounded without any independence assumption:
- Bell 1 (strict lifetime `< 1/10`):
  - 8 fixed looks, each capped at `11 / 1001`
  - 8 dyadic looks (`r = 1..8`), each capped at `1 / (100 * 2^r)`
- Bell 2 (strict lifetime `< 1/100`):
  - 8 fixed looks, each capped at `1 / 1001`
  - 8 dyadic looks (`r = 1..8`), each capped at `1 / (500 * 2^r)`

Every theorem applies to an arbitrary `FiniteProbSpace α` with nonnegative
integer weights and strictly positive total weight.
-/

/-- Target lifetime threshold `1 / 10` for the first bell. -/
def oneTenth : RatBound := ⟨1, 10, by omega⟩

/-- Target lifetime threshold `1 / 100` for the second bell. -/
def oneHundredth : RatBound := ⟨1, 100, by omega⟩

/--
Parameterized 16-check cap schedule:
- indices `0..7`: 8 fixed looks with cap `fixedNum / 1001`,
- indices `8..15`: 8 dyadic looks (`r = 1..8`, where `r = i.val - 7`)
  with cap `1 / (geoBase * 2^r)`.
-/
def sixteenCheckCap (fixedNum geoBase : Nat) (hBase : 0 < geoBase) (i : Fin 16) : RatBound :=
  if i.val < 8 then
    ⟨fixedNum, 1001, by omega⟩
  else
    dyadicCap geoBase hBase (i.val - 7)

/-- Exact closed-form sum of `sixteenCheckCap fixedNum geoBase hBase`:
    `(8 * fixedNum) / 1001 + 255 / (geoBase * 256)`. -/
def sixteenCheckSum (fixedNum geoBase : Nat) (hBase : 0 < geoBase) : RatBound :=
  RatBound.add
    ⟨8 * fixedNum, 1001, by omega⟩
    ⟨2 ^ 8 - 1, geoBase * 2 ^ 8, Nat.mul_pos hBase (Nat.pow_pos (by omega))⟩

/-- First-bell 16-check schedule: `11/1001` (×8) + `1/(100 * 2^r)` (`r = 1..8`). -/
def bell1Cap (i : Fin 16) : RatBound :=
  sixteenCheckCap 11 100 (by omega) i

/-- Second-bell 16-check schedule: `1/1001` (×8) + `1/(500 * 2^r)` (`r = 1..8`). -/
def bell2Cap (i : Fin 16) : RatBound :=
  sixteenCheckCap 1 500 (by omega) i

/-- Equivalence between the 16-term rational sum `sumRatFin (sixteenCheckCap ...)`
    and its exact closed-form two-term sum `sixteenCheckSum`. -/
theorem sumRatFin_sixteenCheckCap (fixedNum geoBase : Nat) (hBase : 0 < geoBase) :
    RatBound.equiv
      (sumRatFin (sixteenCheckCap fixedNum geoBase hBase))
      (sixteenCheckSum fixedNum geoBase hBase) := by
  have hsplit := sumRatFin_split (m := 8) (n := 8) (sixteenCheckCap fixedNum geoBase hBase)
  have hFixed :
      RatBound.equiv
        (sumRatFin (fun i : Fin 8 => sixteenCheckCap fixedNum geoBase hBase ⟨i.val, by omega⟩))
        ⟨8 * fixedNum, 1001, by omega⟩ := by
    have hEq :
        RatBound.equiv
          (sumRatFin (fun i : Fin 8 => sixteenCheckCap fixedNum geoBase hBase ⟨i.val, by omega⟩))
          (sumRatFin (fun _ : Fin 8 => ⟨fixedNum, 1001, by omega⟩)) := by
      apply sumRatFin_congr_equiv
      intro i
      unfold sixteenCheckCap
      have hi : i.val < 8 := i.isLt
      simp only [hi, ↓reduceIte]
      exact RatBound.equiv_refl _
    exact RatBound.equiv_trans hEq (sumRatFin_const 8 ⟨fixedNum, 1001, by omega⟩)
  have hDyadic :
      RatBound.equiv
        (sumRatFin (fun j : Fin 8 => sixteenCheckCap fixedNum geoBase hBase ⟨8 + j.val, by omega⟩))
        ⟨2 ^ 8 - 1, geoBase * 2 ^ 8, Nat.mul_pos hBase (Nat.pow_pos (by omega))⟩ := by
    have hEq :
        RatBound.equiv
          (sumRatFin (fun j : Fin 8 => sixteenCheckCap fixedNum geoBase hBase ⟨8 + j.val, by omega⟩))
          (sumRatFin (fun j : Fin 8 => dyadicCap geoBase hBase (j.val + 1))) := by
      apply sumRatFin_congr_equiv
      intro j
      unfold sixteenCheckCap
      have hge : ¬ (8 + j.val < 8) := by omega
      simp only [hge, ↓reduceIte]
      have hr : 8 + j.val - 7 = j.val + 1 := by omega
      rw [hr]
      exact RatBound.equiv_refl _
    exact RatBound.equiv_trans hEq (sumRatFin_dyadic geoBase hBase 8)
  exact RatBound.equiv_trans hsplit (RatBound.add_equiv_congr hFixed hDyadic)

/-- General parameterized 16-check strict lifetime theorem:
    any choice of `(fixedNum, geoBase, target)` whose closed-form cap sum is strictly
    below `target` enforces `probLt S (unionFin E) target` on every finite weighted
    probability space without an independence assumption. -/
theorem sixteenCheck_strict_lifetime_of_bound
    (fixedNum geoBase : Nat) (hBase : 0 < geoBase) (target : RatBound)
    (hBound : RatBound.lt (sixteenCheckSum fixedNum geoBase hBase) target)
    {α : Type u} (S : FiniteProbSpace α)
    (E : Fin 16 → α → Prop) [∀ i, DecidablePred (E i)]
    (hCaps : ∀ i : Fin 16, probLe S (E i) (sixteenCheckCap fixedNum geoBase hBase i)) :
    probLt S (unionFin E) target := by
  have hSumLt : RatBound.lt (sumRatFin (sixteenCheckCap fixedNum geoBase hBase)) target :=
    RatBound.lt_of_equiv_left (sumRatFin_sixteenCheckCap fixedNum geoBase hBase) hBound
  exact probLt_unionFin S E (sixteenCheckCap fixedNum geoBase hBase) target hCaps hSumLt

/-- Bell 1 cap sum is strictly less than `1/10`:
    `88/1001 + 255/25600 = 2508055/25625600`, and `2508055 * 10 = 25080550 < 25625600`. -/
theorem bell1_sum_lt_oneTenth :
    RatBound.lt (sixteenCheckSum 11 100 (by decide)) oneTenth := by
  show (8 * 11 * (100 * 2 ^ 8) + (2 ^ 8 - 1) * 1001) * 10 < 1 * (1001 * (100 * 2 ^ 8))
  decide

/-- Bell 2 cap sum is strictly less than `1/100`:
    `8/1001 + 255/128000 = 1279255/128128000`, and `1279255 * 100 = 127925500 < 128128000`. -/
theorem bell2_sum_lt_oneHundredth :
    RatBound.lt (sixteenCheckSum 1 500 (by decide)) oneHundredth := by
  show (8 * 1 * (500 * 2 ^ 8) + (2 ^ 8 - 1) * 1001) * 100 < 1 * (1001 * (500 * 2 ^ 8))
  decide

/-- **First Bell Strict Lifetime Theorem (`< 1/10`)** (unified 16-check family).
    Given any finite probability space with nonnegative integer weights and any 16 events
    whose individual probabilities are bounded by `11/1001` (first 8 looks) and
    `1/(100 * 2^r)` for `r = 1..8` (next 8 looks), the probability of their union is
    strictly less than `1/10`. No independence or disjointness is assumed. -/
theorem bell1_strict_lifetime
    {α : Type u} (S : FiniteProbSpace α)
    (E : Fin 16 → α → Prop) [∀ i, DecidablePred (E i)]
    (hCaps : ∀ i : Fin 16, probLe S (E i) (bell1Cap i)) :
    probLt S (unionFin E) oneTenth :=
  sixteenCheck_strict_lifetime_of_bound 11 100 (by omega) oneTenth bell1_sum_lt_oneTenth S E hCaps

/-- **Second Bell Strict Lifetime Theorem (`< 1/100`)** (unified 16-check family).
    Given any finite probability space with nonnegative integer weights and any 16 events
    whose individual probabilities are bounded by `1/1001` (first 8 looks) and
    `1/(500 * 2^r)` for `r = 1..8` (next 8 looks), the probability of their union is
    strictly less than `1/100`. No independence or disjointness is assumed. -/
theorem bell2_strict_lifetime
    {α : Type u} (S : FiniteProbSpace α)
    (E : Fin 16 → α → Prop) [∀ i, DecidablePred (E i)]
    (hCaps : ∀ i : Fin 16, probLe S (E i) (bell2Cap i)) :
    probLt S (unionFin E) oneHundredth :=
  sixteenCheck_strict_lifetime_of_bound 1 500 (by omega) oneHundredth bell2_sum_lt_oneHundredth S E hCaps

/-- Combine two 8-event families (8 fixed looks + 8 dyadic looks) into one 16-event family. -/
def combineTwoStages {α : Type u} (fixed dyadic : Fin 8 → α → Prop) : Fin 16 → α → Prop :=
  fun i ω =>
    if h : i.val < 8 then
      fixed ⟨i.val, h⟩ ω
    else
      dyadic ⟨i.val - 8, by omega⟩ ω

instance instDecidablePredCombineTwoStages {α : Type u}
    (fixed dyadic : Fin 8 → α → Prop)
    [∀ i, DecidablePred (fixed i)] [∀ j, DecidablePred (dyadic j)]
    (i : Fin 16) : DecidablePred (combineTwoStages fixed dyadic i) :=
  fun ω =>
    if h : i.val < 8 then
      by
        unfold combineTwoStages
        simp only [h, ↓reduceDIte]
        exact inferInstanceAs (Decidable (fixed ⟨i.val, h⟩ ω))
    else
      by
        unfold combineTwoStages
        simp only [h, ↓reduceDIte]
        exact inferInstanceAs (Decidable (dyadic ⟨i.val - 8, by omega⟩ ω))

theorem unionFin_combineTwoStages_iff {α : Type u}
    (fixed dyadic : Fin 8 → α → Prop) (ω : α) :
    unionFin (combineTwoStages fixed dyadic) ω ↔
      union₂ (unionFin fixed) (unionFin dyadic) ω := by
  constructor
  · rintro ⟨i, hi⟩
    unfold combineTwoStages at hi
    if hlt : i.val < 8 then
      simp only [hlt, ↓reduceDIte] at hi
      exact Or.inl ⟨⟨i.val, hlt⟩, hi⟩
    else
      simp only [hlt, ↓reduceDIte] at hi
      exact Or.inr ⟨⟨i.val - 8, by omega⟩, hi⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      unfold combineTwoStages
      have hlt : i.val < 8 := i.isLt
      simp only [hlt, ↓reduceDIte]
      exact hi
    · refine ⟨⟨8 + j.val, by omega⟩, ?_⟩
      unfold combineTwoStages
      have hge : ¬ (8 + j.val < 8) := by omega
      simp only [hge, ↓reduceDIte]
      have hsub : 8 + j.val - 8 = j.val := by omega
      have hfin : (⟨8 + j.val - 8, by omega⟩ : Fin 8) = j := Fin.ext hsub
      rw [hfin]
      exact hj

/-- **First Bell Strict Lifetime Theorem (Explicit Raw-Weight Form)**:
    8 fixed looks each `≤ 11/1001` plus 8 looks `r = 1..8` each `≤ 1/(100 * 2^r)`
    implies the weighted union has strictly `< 1/10` of total weight. -/
theorem bell1_two_stage_strict_lifetime
    {α : Type u} (S : FiniteProbSpace α)
    (fixed dyadic : Fin 8 → α → Prop)
    [∀ i, DecidablePred (fixed i)] [∀ j, DecidablePred (dyadic j)]
    (hFixed : ∀ i : Fin 8, S.eventWeight (fixed i) * 1001 ≤ 11 * S.totalWeight)
    (hDyadic : ∀ j : Fin 8,
      S.eventWeight (dyadic j) * (100 * 2 ^ (j.val + 1)) ≤ S.totalWeight) :
    S.eventWeight (union₂ (unionFin fixed) (unionFin dyadic)) * 10 < S.totalWeight := by
  have hCaps : ∀ i : Fin 16, probLe S (combineTwoStages fixed dyadic i) (bell1Cap i) := by
    intro i
    unfold bell1Cap sixteenCheckCap probLe
    if hlt : i.val < 8 then
      simp only [hlt, ↓reduceIte]
      have hEq : S.eventWeight (combineTwoStages fixed dyadic i) = S.eventWeight (fixed ⟨i.val, hlt⟩) := by
        apply eventWeight_congr
        intro ω _
        unfold combineTwoStages
        simp only [hlt, ↓reduceDIte]
      rw [hEq]
      exact hFixed ⟨i.val, hlt⟩
    else
      simp only [hlt, ↓reduceIte]
      have hEq : S.eventWeight (combineTwoStages fixed dyadic i) =
          S.eventWeight (dyadic ⟨i.val - 8, by omega⟩) := by
        apply eventWeight_congr
        intro ω _
        unfold combineTwoStages
        simp only [hlt, ↓reduceDIte]
      rw [hEq]
      have hr : i.val - 7 = (i.val - 8) + 1 := by omega
      unfold dyadicCap
      dsimp only
      rw [hr, Nat.one_mul]
      exact hDyadic ⟨i.val - 8, by omega⟩
  have hMain := bell1_strict_lifetime S (combineTwoStages fixed dyadic) hCaps
  have hCongr := probLt_congr_event (fun ω _ => unionFin_combineTwoStages_iff fixed dyadic ω) hMain
  unfold probLt oneTenth at hCongr
  simpa only [Nat.one_mul] using hCongr

/-- **Second Bell Strict Lifetime Theorem (Explicit Raw-Weight Form)**:
    8 fixed looks each `≤ 1/1001` plus 8 looks `r = 1..8` each `≤ 1/(500 * 2^r)`
    implies the weighted union has strictly `< 1/100` of total weight. -/
theorem bell2_two_stage_strict_lifetime
    {α : Type u} (S : FiniteProbSpace α)
    (fixed dyadic : Fin 8 → α → Prop)
    [∀ i, DecidablePred (fixed i)] [∀ j, DecidablePred (dyadic j)]
    (hFixed : ∀ i : Fin 8, S.eventWeight (fixed i) * 1001 ≤ S.totalWeight)
    (hDyadic : ∀ j : Fin 8,
      S.eventWeight (dyadic j) * (500 * 2 ^ (j.val + 1)) ≤ S.totalWeight) :
    S.eventWeight (union₂ (unionFin fixed) (unionFin dyadic)) * 100 < S.totalWeight := by
  have hCaps : ∀ i : Fin 16, probLe S (combineTwoStages fixed dyadic i) (bell2Cap i) := by
    intro i
    unfold bell2Cap sixteenCheckCap probLe
    if hlt : i.val < 8 then
      simp only [hlt, ↓reduceIte]
      have hEq : S.eventWeight (combineTwoStages fixed dyadic i) = S.eventWeight (fixed ⟨i.val, hlt⟩) := by
        apply eventWeight_congr
        intro ω _
        unfold combineTwoStages
        simp only [hlt, ↓reduceDIte]
      rw [hEq, Nat.one_mul]
      exact hFixed ⟨i.val, hlt⟩
    else
      simp only [hlt, ↓reduceIte]
      have hEq : S.eventWeight (combineTwoStages fixed dyadic i) =
          S.eventWeight (dyadic ⟨i.val - 8, by omega⟩) := by
        apply eventWeight_congr
        intro ω _
        unfold combineTwoStages
        simp only [hlt, ↓reduceDIte]
      rw [hEq]
      have hr : i.val - 7 = (i.val - 8) + 1 := by omega
      unfold dyadicCap
      dsimp only
      rw [hr, Nat.one_mul]
      exact hDyadic ⟨i.val - 8, by omega⟩
  have hMain := bell2_strict_lifetime S (combineTwoStages fixed dyadic) hCaps
  have hCongr := probLt_congr_event (fun ω _ => unionFin_combineTwoStages_iff fixed dyadic ω) hMain
  unfold probLt oneHundredth at hCongr
  simpa only [Nat.one_mul] using hCongr

end Lifetime
