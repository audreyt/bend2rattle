import Std

namespace Lifetime

/-!
# General Finite Weighted Probability Model (Dependency-Free Lean 4)

A finite sample space carries:
- an arbitrary outcome type `α`,
- a duplicate-free list `outcomes : List α`,
- a nonnegative integer weight `weight : α → Nat`, and
- a proof `totalWeightPos` that the total weight is strictly positive.

All probability comparisons `probLe` and `probLt` are exact cross-multiplied
natural-number inequalities against nonnegative rational bounds `RatBound`,
with no floating-point approximation and no independence assumption for unions.
-/

/-- A nonnegative rational bound `num / den` with strictly positive denominator. -/
structure RatBound where
  num : Nat
  den : Nat
  denPos : 0 < den

namespace RatBound

/-- Zero rational bound `0 / 1`. -/
def zero : RatBound := ⟨0, 1, Nat.zero_lt_one⟩

/-- Cross-multiplied non-strict order `a ≤ b`. -/
def le (a b : RatBound) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Cross-multiplied strict order `a < b`. -/
def lt (a b : RatBound) : Prop :=
  a.num * b.den < b.num * a.den

/-- Cross-multiplied rational equivalence `a = b`. -/
def equiv (a b : RatBound) : Prop :=
  a.num * b.den = b.num * a.den

/-- Exact rational addition `a + b`. -/
def add (a b : RatBound) : RatBound :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

theorem le_refl (a : RatBound) : le a a :=
  Nat.le_refl _

theorem le_of_lt {a b : RatBound} (h : lt a b) : le a b :=
  Nat.le_of_lt h

theorem equiv_refl (a : RatBound) : equiv a a := rfl

theorem equiv_symm {a b : RatBound} (h : equiv a b) : equiv b a :=
  h.symm

theorem equiv_trans {a b c : RatBound} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have h1 : a.num * b.den * c.den = b.num * a.den * c.den := congrArg (· * c.den) hab
  have h2 : b.num * c.den * a.den = c.num * b.den * a.den := congrArg (· * a.den) hbc
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc
      (a.num * c.den) * b.den = a.num * b.den * c.den := by
        rw [Nat.mul_right_comm]
      _ = b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by
        rw [Nat.mul_right_comm]
      _ = c.num * b.den * a.den := h2
      _ = (c.num * a.den) * b.den := by
        rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.denPos hmul

theorem lt_of_equiv_left {a b c : RatBound} (hab : equiv a b) (hbc : lt b c) : lt a c := by
  unfold equiv lt at *
  have h1 : a.num * b.den * c.den = b.num * a.den * c.den := congrArg (· * c.den) hab
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den := Nat.mul_lt_mul_of_pos_right hbc a.denPos
  have hlt : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    calc
      (a.num * c.den) * b.den = a.num * b.den * c.den := by
        rw [Nat.mul_right_comm]
      _ = b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by
        rw [Nat.mul_right_comm]
      _ < c.num * b.den * a.den := h2
      _ = (c.num * a.den) * b.den := by
        rw [Nat.mul_right_comm]
  exact Nat.lt_of_mul_lt_mul_right hlt

theorem add_equiv_congr {a a' b b' : RatBound}
    (ha : equiv a a') (hb : equiv b b') : equiv (add a b) (add a' b') := by
  unfold equiv add at *
  dsimp only
  have h1 : a.num * b.den * (a'.den * b'.den) = a'.num * b'.den * (a.den * b.den) := by
    calc
      a.num * b.den * (a'.den * b'.den)
          = (a.num * a'.den) * (b.den * b'.den) := by ac_rfl
      _ = (a'.num * a.den) * (b.den * b'.den) := by rw [ha]
      _ = a'.num * b'.den * (a.den * b.den) := by ac_rfl
  have h2 : b.num * a.den * (a'.den * b'.den) = b'.num * a'.den * (a.den * b.den) := by
    calc
      b.num * a.den * (a'.den * b'.den)
          = (b.num * b'.den) * (a.den * a'.den) := by ac_rfl
      _ = (b'.num * b.den) * (a.den * a'.den) := by rw [hb]
      _ = b'.num * a'.den * (a.den * b.den) := by ac_rfl
  rw [Nat.add_mul, Nat.add_mul, h1, h2]

theorem add_assoc_equiv (a b c : RatBound) :
    equiv (add (add a b) c) (add a (add b c)) := by
  unfold equiv add
  dsimp only
  simp only [Nat.add_mul]
  have h1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
      a.num * (b.den * c.den) * (a.den * b.den * c.den) := by ac_rfl
  have h2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
      b.num * c.den * a.den * (a.den * b.den * c.den) := by ac_rfl
  have h3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
      c.num * b.den * a.den * (a.den * b.den * c.den) := by ac_rfl
  rw [h1, h2, h3, Nat.add_assoc]

theorem add_zero_left_equiv (a : RatBound) : equiv (add zero a) a := by
  unfold equiv add zero
  dsimp only
  simp

theorem add_zero_right_equiv (a : RatBound) : equiv (add a zero) a := by
  unfold equiv add zero
  dsimp only
  simp

end RatBound

/-- Sum of a `Nat`-valued function over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem sumFin_zero (f : Fin 0 → Nat) : sumFin f = 0 := rfl

theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    sumFin f = sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_mono {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_split {m n : Nat} (f : Fin (m + n) → Nat) :
    sumFin f =
      sumFin (fun i : Fin m => f ⟨i.val, by omega⟩) +
      sumFin (fun j : Fin n => f ⟨m + j.val, by omega⟩) := by
  induction n with
  | zero =>
    simp only [sumFin_zero, Nat.add_zero]
    exact sumFin_congr (fun _ => rfl)
  | succ n ih =>
    change sumFin (fun i : Fin (m + n) => f i.castSucc) + f (Fin.last (m + n)) =
      sumFin (fun i : Fin m => f ⟨i.val, by omega⟩) +
      (sumFin (fun j : Fin n => f ⟨m + j.val, by omega⟩) + f ⟨m + n, by omega⟩)
    rw [ih (fun i : Fin (m + n) => f i.castSucc), Nat.add_assoc]
    rfl

/-- Exact rational sum of a `RatBound`-valued function over `Fin n`. -/
def sumRatFin : {n : Nat} → (Fin n → RatBound) → RatBound
  | 0, _ => RatBound.zero
  | n + 1, f => RatBound.add (sumRatFin (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem sumRatFin_zero (f : Fin 0 → RatBound) : sumRatFin f = RatBound.zero := rfl

theorem sumRatFin_succ {n : Nat} (f : Fin (n + 1) → RatBound) :
    sumRatFin f = RatBound.add (sumRatFin (fun i : Fin n => f i.castSucc)) (f (Fin.last n)) := rfl

theorem sumRatFin_congr_equiv {n : Nat} {f g : Fin n → RatBound}
    (h : ∀ i, RatBound.equiv (f i) (g i)) :
    RatBound.equiv (sumRatFin f) (sumRatFin g) := by
  induction n with
  | zero => exact RatBound.equiv_refl _
  | succ n ih =>
    exact RatBound.add_equiv_congr (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumRatFin_const (n : Nat) (q : RatBound) :
    RatBound.equiv (sumRatFin (fun _ : Fin n => q)) ⟨n * q.num, q.den, q.denPos⟩ := by
  induction n with
  | zero =>
    unfold sumRatFin RatBound.equiv RatBound.zero
    simp
  | succ n ih =>
    rw [sumRatFin_succ]
    apply RatBound.equiv_trans (RatBound.add_equiv_congr ih (RatBound.equiv_refl q))
    unfold RatBound.equiv RatBound.add
    dsimp only
    rw [Nat.succ_mul, Nat.add_mul, Nat.add_mul]
    have h1 : n * q.num * q.den * q.den = n * q.num * (q.den * q.den) := by
      simp only [Nat.mul_assoc]
    have h2 : q.num * q.den * q.den = q.num * (q.den * q.den) := by
      simp only [Nat.mul_assoc]
    rw [h1, h2]

theorem sumRatFin_split {m n : Nat} (f : Fin (m + n) → RatBound) :
    RatBound.equiv (sumRatFin f)
      (RatBound.add
        (sumRatFin (fun i : Fin m => f ⟨i.val, by omega⟩))
        (sumRatFin (fun j : Fin n => f ⟨m + j.val, by omega⟩))) := by
  induction n with
  | zero =>
    rw [sumRatFin_zero]
    apply RatBound.equiv_trans _ (RatBound.equiv_symm (RatBound.add_zero_right_equiv _))
    exact sumRatFin_congr_equiv (fun _ => RatBound.equiv_refl _)
  | succ n ih =>
    rw [sumRatFin_succ, sumRatFin_succ]
    have hcast :
        RatBound.equiv
          (sumRatFin (fun i : Fin (m + n) => f i.castSucc))
          (RatBound.add
            (sumRatFin (fun i : Fin m => f ⟨i.val, by omega⟩))
            (sumRatFin (fun j : Fin n => f ⟨m + j.val, by omega⟩))) := by
      simpa using ih (fun i : Fin (m + n) => f i.castSucc)
    have hstep := RatBound.add_equiv_congr hcast (RatBound.equiv_refl (f (Fin.last (m + n))))
    apply RatBound.equiv_trans hstep
    apply RatBound.equiv_trans (RatBound.add_assoc_equiv _ _ _)
    exact RatBound.add_equiv_congr (RatBound.equiv_refl _) (RatBound.equiv_refl _)

/-- Dyadic cap `1 / (base * 2^r)` for positive `base`. -/
def dyadicCap (base : Nat) (hBase : 0 < base) (r : Nat) : RatBound :=
  ⟨1, base * 2 ^ r, Nat.mul_pos hBase (Nat.pow_pos (by omega))⟩

/-- Closed-form sum of `k` dyadic caps `r = 1, ..., k`:
    `∑_{r=1}^k 1 / (base * 2^r) = (2^k - 1) / (base * 2^k)`. -/
theorem sumRatFin_dyadic (base : Nat) (hBase : 0 < base) (k : Nat) :
    RatBound.equiv
      (sumRatFin (fun i : Fin k => dyadicCap base hBase (i.val + 1)))
      ⟨2 ^ k - 1, base * 2 ^ k, Nat.mul_pos hBase (Nat.pow_pos (by omega))⟩ := by
  induction k with
  | zero =>
    unfold sumRatFin RatBound.equiv RatBound.zero
    simp
  | succ k ih =>
    rw [sumRatFin_succ]
    have hlast : (Fin.last k).val + 1 = k + 1 := rfl
    have hstep :
        RatBound.equiv
          (RatBound.add
            (sumRatFin (fun i : Fin k => dyadicCap base hBase (i.castSucc.val + 1)))
            (dyadicCap base hBase (k + 1)))
          (RatBound.add
            ⟨2 ^ k - 1, base * 2 ^ k, Nat.mul_pos hBase (Nat.pow_pos (by omega))⟩
            (dyadicCap base hBase (k + 1))) :=
      RatBound.add_equiv_congr ih (RatBound.equiv_refl _)
    apply RatBound.equiv_trans hstep
    unfold RatBound.equiv RatBound.add dyadicCap
    dsimp only
    have hpowPos : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
    have hpowSucc : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hnum :
        (2 ^ k - 1) * (base * 2 ^ (k + 1)) + 1 * (base * 2 ^ k) =
          (2 ^ (k + 1) - 1) * (base * 2 ^ k) := by
      rw [hpowSucc, Nat.one_mul]
      have hsub : (2 ^ k - 1) * 2 + 1 = 2 ^ k * 2 - 1 := by omega
      calc
        (2 ^ k - 1) * (base * (2 ^ k * 2)) + base * 2 ^ k
            = ((2 ^ k - 1) * 2) * (base * 2 ^ k) + 1 * (base * 2 ^ k) := by
                rw [Nat.one_mul]
                have : (2 ^ k - 1) * (base * (2 ^ k * 2)) = (2 ^ k - 1) * 2 * (base * 2 ^ k) := by
                  calc
                    (2 ^ k - 1) * (base * (2 ^ k * 2))
                        = (2 ^ k - 1) * ((base * 2 ^ k) * 2) := by rw [Nat.mul_assoc]
                    _ = (2 ^ k - 1) * (2 * (base * 2 ^ k)) := by rw [Nat.mul_comm (base * 2 ^ k) 2]
                    _ = (2 ^ k - 1) * 2 * (base * 2 ^ k) := by rw [Nat.mul_assoc]
                rw [this]
        _ = ((2 ^ k - 1) * 2 + 1) * (base * 2 ^ k) := by rw [Nat.add_mul]
        _ = (2 ^ k * 2 - 1) * (base * 2 ^ k) := by rw [hsub]
    rw [hnum, Nat.mul_assoc]

/-- Sum of nonnegative integer weights over a list of outcomes. -/
def listWeightSum {α : Type u} (w : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => w a + listWeightSum w as

/-- Weighted measure of a decidable event over a list of outcomes. -/
def listEventWeight {α : Type u} (w : α → Nat) (E : α → Prop) [DecidablePred E] : List α → Nat
  | [] => 0
  | a :: as => (if E a then w a else 0) + listEventWeight w E as

/-- Sum of integer weights over a list of outcomes (used for the `Int` bridge). -/
def listIntWeightSum {α : Type u} (w : α → Int) : List α → Int
  | [] => 0
  | a :: as => w a + listIntWeightSum w as

/-- Weighted measure of a decidable event for integer weights (used for the `Int` bridge). -/
def listIntEventWeight {α : Type u} (w : α → Int) (E : α → Prop) [DecidablePred E] : List α → Int
  | [] => 0
  | a :: as => (if E a then w a else 0) + listIntEventWeight w E as

/--
General finite probability space with nonnegative integer weights.
- `outcomes` is the finite duplicate-free sample space.
- `weight` assigns a nonnegative integer weight (`Nat`) to every outcome.
- `totalWeightPos` guarantees a strictly positive total weight.
-/
structure FiniteProbSpace (α : Type u) where
  outcomes : List α
  nodup : outcomes.Nodup
  weight : α → Nat
  totalWeightPos : 0 < listWeightSum weight outcomes

namespace FiniteProbSpace

/-- Total integer weight of the sample space. -/
def totalWeight {α : Type u} (S : FiniteProbSpace α) : Nat :=
  listWeightSum S.weight S.outcomes

/-- Integer weight of a decidable event `E` in `S`. -/
def eventWeight {α : Type u} (S : FiniteProbSpace α) (E : α → Prop) [DecidablePred E] : Nat :=
  listEventWeight S.weight E S.outcomes

theorem totalWeight_pos {α : Type u} (S : FiniteProbSpace α) : 0 < S.totalWeight :=
  S.totalWeightPos

theorem listWeightSum_toNat {α : Type u} (w : α → Int) :
    ∀ (xs : List α), (∀ ω ∈ xs, 0 ≤ w ω) →
      ((listWeightSum (fun ω => (w ω).toNat) xs : Nat) : Int) = listIntWeightSum w xs
  | [], _ => rfl
  | a :: as, hnn => by
    have ha : 0 ≤ w a := hnn a (List.mem_cons_self)
    have has : ∀ ω ∈ as, 0 ≤ w ω := fun ω hω => hnn ω (List.mem_cons_of_mem a hω)
    have ih := listWeightSum_toNat w as has
    unfold listWeightSum listIntWeightSum
    rw [Int.natCast_add, Int.toNat_of_nonneg ha, ih]

theorem listEventWeight_toNat {α : Type u} (w : α → Int) (E : α → Prop) [DecidablePred E] :
    ∀ (xs : List α), (∀ ω ∈ xs, 0 ≤ w ω) →
      ((listEventWeight (fun ω => (w ω).toNat) E xs : Nat) : Int) = listIntEventWeight w E xs
  | [], _ => rfl
  | a :: as, hnn => by
    have ha : 0 ≤ w a := hnn a (List.mem_cons_self)
    have has : ∀ ω ∈ as, 0 ≤ w ω := fun ω hω => hnn ω (List.mem_cons_of_mem a hω)
    have ih := listEventWeight_toNat w E as has
    unfold listEventWeight listIntEventWeight
    if hEa : E a then
      simp only [hEa, ↓reduceIte]
      rw [Int.natCast_add, Int.toNat_of_nonneg ha, ih]
    else
      simp only [hEa, ↓reduceIte]
      rw [Int.natCast_add, ih]
      rfl

/-- Construct a `FiniteProbSpace` from `Int`-valued weights proved nonnegative on `outcomes`. -/
def ofIntWeights {α : Type u}
    (outcomes : List α)
    (nodup : outcomes.Nodup)
    (weight : α → Int)
    (nonneg : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (totalPos : 0 < listIntWeightSum weight outcomes) : FiniteProbSpace α where
  outcomes := outcomes
  nodup := nodup
  weight := fun ω => (weight ω).toNat
  totalWeightPos := by
    have h := listWeightSum_toNat weight outcomes nonneg
    omega

theorem ofIntWeights_totalWeight {α : Type u}
    (outcomes : List α) (nodup : outcomes.Nodup) (weight : α → Int)
    (nonneg : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (totalPos : 0 < listIntWeightSum weight outcomes) :
    (((ofIntWeights outcomes nodup weight nonneg totalPos).totalWeight : Nat) : Int) =
      listIntWeightSum weight outcomes :=
  listWeightSum_toNat weight outcomes nonneg

theorem ofIntWeights_eventWeight {α : Type u}
    (outcomes : List α) (nodup : outcomes.Nodup) (weight : α → Int)
    (nonneg : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (totalPos : 0 < listIntWeightSum weight outcomes)
    (E : α → Prop) [DecidablePred E] :
    ((((ofIntWeights outcomes nodup weight nonneg totalPos).eventWeight E : Nat)) : Int) =
      listIntEventWeight weight E outcomes :=
  listEventWeight_toNat weight E outcomes nonneg

end FiniteProbSpace

/-- Binary union of two events. -/
def union₂ {α : Type u} (A B : α → Prop) : α → Prop :=
  fun ω => A ω ∨ B ω

/-- Binary intersection of two events. -/
def inter₂ {α : Type u} (A B : α → Prop) : α → Prop :=
  fun ω => A ω ∧ B ω

/-- Finite union of an indexed family of `n` events. -/
def unionFin {α : Type u} {n : Nat} (E : Fin n → α → Prop) : α → Prop :=
  fun ω => ∃ i : Fin n, E i ω

instance instDecidablePredUnion₂ {α : Type u} (A B : α → Prop)
    [DecidablePred A] [DecidablePred B] : DecidablePred (union₂ A B) :=
  fun ω => inferInstanceAs (Decidable (A ω ∨ B ω))

instance instDecidablePredInter₂ {α : Type u} (A B : α → Prop)
    [DecidablePred A] [DecidablePred B] : DecidablePred (inter₂ A B) :=
  fun ω => inferInstanceAs (Decidable (A ω ∧ B ω))

/-- Constructive decidability of existential quantification over `Fin n`. -/
def decExistsFin : {n : Nat} → {P : Fin n → Prop} → [∀ i, Decidable (P i)] →
    Decidable (∃ i : Fin n, P i)
  | 0, _, _ => isFalse (fun ⟨i, _⟩ => Fin.elim0 i)
  | n + 1, P, _ =>
    match decExistsFin (n := n) (P := fun i : Fin n => P i.castSucc) with
    | isTrue h =>
      isTrue (let ⟨i, hi⟩ := h; ⟨i.castSucc, hi⟩)
    | isFalse hInit =>
      match inferInstanceAs (Decidable (P (Fin.last n))) with
      | isTrue hLast => isTrue ⟨Fin.last n, hLast⟩
      | isFalse hLast =>
        isFalse (fun ⟨i, hi⟩ =>
          Fin.lastCases (motive := fun j => P j → False)
            (fun h => hLast h)
            (fun j h => hInit ⟨j, h⟩) i hi)

instance instDecidablePredUnionFin {α : Type u} {n : Nat} (E : Fin n → α → Prop)
    [∀ i, DecidablePred (E i)] : DecidablePred (unionFin E) :=
  fun ω => decExistsFin (P := fun i => E i ω)

/-! ### Measure Properties and Finite Union Bound (No Independence Assumption) -/

theorem listEventWeight_false {α : Type u} (w : α → Nat) :
    ∀ xs : List α, listEventWeight w (fun _ => False) xs = 0
  | [] => rfl
  | _ :: as => by
    unfold listEventWeight
    simp [listEventWeight_false w as]

theorem listEventWeight_true {α : Type u} (w : α → Nat) :
    ∀ xs : List α, listEventWeight w (fun _ => True) xs = listWeightSum w xs
  | [] => rfl
  | a :: as => by
    unfold listEventWeight listWeightSum
    simp [listEventWeight_true w as]

theorem listEventWeight_le_total {α : Type u} (w : α → Nat) (E : α → Prop) [DecidablePred E] :
    ∀ xs : List α, listEventWeight w E xs ≤ listWeightSum w xs
  | [] => Nat.le_refl 0
  | a :: as => by
    unfold listEventWeight listWeightSum
    have ih := listEventWeight_le_total w E as
    if h : E a then
      simp only [h, ↓reduceIte]
      exact Nat.add_le_add_left ih (w a)
    else
      simp only [h, ↓reduceIte, Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem listEventWeight_mono {α : Type u} (w : α → Nat)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B] :
    ∀ xs : List α, (∀ ω ∈ xs, A ω → B ω) → listEventWeight w A xs ≤ listEventWeight w B xs
  | [], _ => Nat.le_refl 0
  | a :: as, hsub => by
    unfold listEventWeight
    have ha : A a → B a := hsub a List.mem_cons_self
    have ih := listEventWeight_mono w A B as (fun ω hω => hsub ω (List.mem_cons_of_mem a hω))
    if hA : A a then
      have hB : B a := ha hA
      simp only [hA, hB, ↓reduceIte]
      exact Nat.add_le_add_left ih (w a)
    else
      if hB : B a then
        simp only [hA, hB, ↓reduceIte, Nat.zero_add]
        exact Nat.le_trans ih (Nat.le_add_left _ _)
      else
        simp only [hA, hB, ↓reduceIte, Nat.zero_add]
        exact ih

theorem listEventWeight_congr {α : Type u} (w : α → Nat)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B]
    (xs : List α) (h : ∀ ω ∈ xs, A ω ↔ B ω) :
    listEventWeight w A xs = listEventWeight w B xs :=
  Nat.le_antisymm
    (listEventWeight_mono w A B xs (fun ω hω => (h ω hω).mp))
    (listEventWeight_mono w B A xs (fun ω hω => (h ω hω).mpr))

/-- Exact inclusion-exclusion identity for arbitrary events on any finite weighted list. -/
theorem listEventWeight_union_add_inter {α : Type u} (w : α → Nat)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B] :
    ∀ xs : List α,
      listEventWeight w (union₂ A B) xs + listEventWeight w (inter₂ A B) xs =
        listEventWeight w A xs + listEventWeight w B xs
  | [] => rfl
  | a :: as => by
    unfold listEventWeight
    have ih := listEventWeight_union_add_inter w A B as
    if hA : A a then
      if hB : B a then
        have hU : union₂ A B a := Or.inl hA
        have hI : inter₂ A B a := ⟨hA, hB⟩
        simp only [hA, hB, hU, hI, ↓reduceIte]
        calc
          w a + listEventWeight w (union₂ A B) as + (w a + listEventWeight w (inter₂ A B) as)
              = w a + w a + (listEventWeight w (union₂ A B) as + listEventWeight w (inter₂ A B) as) := by ac_rfl
          _ = w a + w a + (listEventWeight w A as + listEventWeight w B as) := by rw [ih]
          _ = w a + listEventWeight w A as + (w a + listEventWeight w B as) := by ac_rfl
      else
        have hU : union₂ A B a := Or.inl hA
        have hI : ¬ inter₂ A B a := fun h => hB h.2
        simp only [hA, hB, hU, hI, ↓reduceIte, Nat.zero_add]
        calc
          w a + listEventWeight w (union₂ A B) as + listEventWeight w (inter₂ A B) as
              = w a + (listEventWeight w (union₂ A B) as + listEventWeight w (inter₂ A B) as) := by ac_rfl
          _ = w a + (listEventWeight w A as + listEventWeight w B as) := by rw [ih]
          _ = w a + listEventWeight w A as + listEventWeight w B as := by ac_rfl
    else
      if hB : B a then
        have hU : union₂ A B a := Or.inr hB
        have hI : ¬ inter₂ A B a := fun h => hA h.1
        simp only [hA, hB, hU, hI, ↓reduceIte, Nat.zero_add]
        calc
          w a + listEventWeight w (union₂ A B) as + listEventWeight w (inter₂ A B) as
              = w a + (listEventWeight w (union₂ A B) as + listEventWeight w (inter₂ A B) as) := by ac_rfl
          _ = w a + (listEventWeight w A as + listEventWeight w B as) := by rw [ih]
          _ = listEventWeight w A as + (w a + listEventWeight w B as) := by ac_rfl
      else
        have hU : ¬ union₂ A B a := fun h => h.elim hA hB
        have hI : ¬ inter₂ A B a := fun h => hA h.1
        simp only [hA, hB, hU, hI, ↓reduceIte, Nat.zero_add]
        exact ih

theorem listEventWeight_eq_zero_of_not_mem {α : Type u} [DecidableEq α]
    (w : α → Nat) (ω₀ : α) :
    ∀ xs : List α, ω₀ ∉ xs → listEventWeight w (fun ω => ω = ω₀) xs = 0
  | [], _ => rfl
  | a :: as, hnot => by
    unfold listEventWeight
    have hne : a ≠ ω₀ := fun heq => hnot (heq ▸ List.mem_cons_self)
    have hnotTail : ω₀ ∉ as := fun h => hnot (List.mem_cons_of_mem a h)
    simp only [hne, ↓reduceIte, Nat.zero_add]
    exact listEventWeight_eq_zero_of_not_mem w ω₀ as hnotTail

theorem listEventWeight_singleton_of_nodup {α : Type u} [DecidableEq α]
    (w : α → Nat) (ω₀ : α) :
    ∀ xs : List α, xs.Nodup → ω₀ ∈ xs → listEventWeight w (fun ω => ω = ω₀) xs = w ω₀
  | [], _, hmem => False.elim (List.not_mem_nil hmem)
  | a :: as, hnd, hmem => by
    unfold listEventWeight
    have ⟨haNotIn, hndTail⟩ := List.nodup_cons.mp hnd
    if hEq : a = ω₀ then
      subst hEq
      simp only [↓reduceIte]
      rw [listEventWeight_eq_zero_of_not_mem w a as haNotIn, Nat.add_zero]
    else
      have hmemTail : ω₀ ∈ as := by
        cases List.mem_cons.mp hmem with
        | inl h => exact False.elim (hEq h.symm)
        | inr h => exact h
      simp only [hEq, ↓reduceIte, Nat.zero_add]
      exact listEventWeight_singleton_of_nodup w ω₀ as hndTail hmemTail

/-- Because `S.outcomes` is duplicate-free (`S.nodup`), the weight of a singleton event
    `{ω₀}` equals `S.weight ω₀` exactly. -/
theorem eventWeight_singleton {α : Type u} [DecidableEq α]
    (S : FiniteProbSpace α) (ω₀ : α) (hMem : ω₀ ∈ S.outcomes) :
    S.eventWeight (fun ω => ω = ω₀) = S.weight ω₀ :=
  listEventWeight_singleton_of_nodup S.weight ω₀ S.outcomes S.nodup hMem

theorem eventWeight_false {α : Type u} (S : FiniteProbSpace α) :
    S.eventWeight (fun _ => False) = 0 :=
  listEventWeight_false S.weight S.outcomes

theorem eventWeight_true {α : Type u} (S : FiniteProbSpace α) :
    S.eventWeight (fun _ => True) = S.totalWeight :=
  listEventWeight_true S.weight S.outcomes

theorem eventWeight_le_totalWeight {α : Type u} (S : FiniteProbSpace α)
    (E : α → Prop) [DecidablePred E] :
    S.eventWeight E ≤ S.totalWeight :=
  listEventWeight_le_total S.weight E S.outcomes

theorem eventWeight_mono {α : Type u} (S : FiniteProbSpace α)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ ω ∈ S.outcomes, A ω → B ω) :
    S.eventWeight A ≤ S.eventWeight B :=
  listEventWeight_mono S.weight A B S.outcomes h

theorem eventWeight_congr {α : Type u} (S : FiniteProbSpace α)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ ω ∈ S.outcomes, A ω ↔ B ω) :
    S.eventWeight A = S.eventWeight B :=
  listEventWeight_congr S.weight A B S.outcomes h

/-- Inclusion-exclusion for any two events in a finite weighted probability space. -/
theorem eventWeight_union_add_inter {α : Type u} (S : FiniteProbSpace α)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B] :
    S.eventWeight (union₂ A B) + S.eventWeight (inter₂ A B) =
      S.eventWeight A + S.eventWeight B :=
  listEventWeight_union_add_inter S.weight A B S.outcomes

/-- Binary union bound without any independence or disjointness assumption. -/
theorem eventWeight_union_le {α : Type u} (S : FiniteProbSpace α)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B] :
    S.eventWeight (union₂ A B) ≤ S.eventWeight A + S.eventWeight B := by
  have h := eventWeight_union_add_inter S A B
  rw [← h]
  exact Nat.le_add_right _ _

/-- Exact additivity when two events are disjoint on `S.outcomes`. -/
theorem eventWeight_union_disjoint {α : Type u} (S : FiniteProbSpace α)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B]
    (hDisj : ∀ ω ∈ S.outcomes, ¬(A ω ∧ B ω)) :
    S.eventWeight (union₂ A B) = S.eventWeight A + S.eventWeight B := by
  have hIE := eventWeight_union_add_inter S A B
  have hInterZero : S.eventWeight (inter₂ A B) = 0 := by
    rw [eventWeight_congr S (inter₂ A B) (fun _ => False) (fun ω hω => by
      constructor
      · exact hDisj ω hω
      · intro hf; exact False.elim hf)]
    exact eventWeight_false S
  rw [hInterZero, Nat.add_zero] at hIE
  exact hIE

/-- Finite union bound (Boole's inequality) for an arbitrary family of `n` events,
    with no independence or disjointness assumption. -/
theorem eventWeight_unionFin_le {α : Type u} (S : FiniteProbSpace α) :
    ∀ {n : Nat} (E : Fin n → α → Prop) [∀ i, DecidablePred (E i)],
      S.eventWeight (unionFin E) ≤ sumFin (fun i => S.eventWeight (E i))
  | 0, E, _ => by
    have hEq : S.eventWeight (unionFin E) = 0 := by
      rw [eventWeight_congr S (unionFin E) (fun _ => False) (fun _ _ => by
        constructor
        · rintro ⟨i, _⟩; exact Fin.elim0 i
        · intro hf; exact False.elim hf)]
      exact eventWeight_false S
    rw [hEq, sumFin_zero]
    exact Nat.le_refl 0
  | n + 1, E, _ => by
    let Einit : Fin n → α → Prop := fun i => E i.castSucc
    have hUnionEq :
        S.eventWeight (unionFin E) =
          S.eventWeight (union₂ (unionFin Einit) (E (Fin.last n))) := by
      apply eventWeight_congr
      intro ω _
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (motive := fun j => E j ω → union₂ (unionFin Einit) (E (Fin.last n)) ω)
          (fun h => Or.inr h)
          (fun j h => Or.inl ⟨j, h⟩) i hi
      · rintro (⟨j, hj⟩ | hLast)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last n, hLast⟩
    rw [hUnionEq, sumFin_succ]
    have hStep := eventWeight_union_le S (unionFin Einit) (E (Fin.last n))
    have ih := eventWeight_unionFin_le S Einit
    exact Nat.le_trans hStep (Nat.add_le_add_right ih _)

/-- Exact finite additivity for pairwise-disjoint events on `S.outcomes`. -/
theorem eventWeight_unionFin_disjoint {α : Type u} (S : FiniteProbSpace α) :
    ∀ {n : Nat} (E : Fin n → α → Prop) [∀ i, DecidablePred (E i)],
      (∀ i j : Fin n, i ≠ j → ∀ ω ∈ S.outcomes, ¬(E i ω ∧ E j ω)) →
      S.eventWeight (unionFin E) = sumFin (fun i => S.eventWeight (E i))
  | 0, E, _, _ => by
    rw [eventWeight_congr S (unionFin E) (fun _ => False) (fun _ _ => by
      constructor
      · rintro ⟨i, _⟩; exact Fin.elim0 i
      · intro hf; exact False.elim hf)]
    exact eventWeight_false S
  | n + 1, E, _, hDisj => by
    let Einit : Fin n → α → Prop := fun i => E i.castSucc
    have hUnionEq :
        S.eventWeight (unionFin E) =
          S.eventWeight (union₂ (unionFin Einit) (E (Fin.last n))) := by
      apply eventWeight_congr
      intro ω _
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (motive := fun j => E j ω → union₂ (unionFin Einit) (E (Fin.last n)) ω)
          (fun h => Or.inr h)
          (fun j h => Or.inl ⟨j, h⟩) i hi
      · rintro (⟨j, hj⟩ | hLast)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last n, hLast⟩
    rw [hUnionEq, sumFin_succ]
    have hDisjLast : ∀ ω ∈ S.outcomes, ¬(unionFin Einit ω ∧ E (Fin.last n) ω) := by
      intro ω hω ⟨⟨j, hj⟩, hLast⟩
      have hne : j.castSucc ≠ Fin.last n := by
        intro heq
        have hv : j.val = n := congrArg Fin.val heq
        omega
      exact hDisj j.castSucc (Fin.last n) hne ω hω ⟨hj, hLast⟩
    rw [eventWeight_union_disjoint S (unionFin Einit) (E (Fin.last n)) hDisjLast]
    have hDisjInit : ∀ i j : Fin n, i ≠ j → ∀ ω ∈ S.outcomes, ¬(Einit i ω ∧ Einit j ω) := by
      intro i j hne ω hω
      apply hDisj i.castSucc j.castSucc
      intro heq
      apply hne
      have hv : i.castSucc.val = j.castSucc.val := congrArg Fin.val heq
      exact Fin.ext hv
      exact hω
    rw [eventWeight_unionFin_disjoint S Einit hDisjInit]

/-! ### Exact Rational Probability Bounds and Weighted Union Bounds -/

/-- Exact non-strict probability bound `P_S(E) ≤ q`. -/
def probLe {α : Type u} (S : FiniteProbSpace α) (E : α → Prop) [DecidablePred E]
    (q : RatBound) : Prop :=
  S.eventWeight E * q.den ≤ q.num * S.totalWeight

/-- Exact strict probability bound `P_S(E) < q`. -/
def probLt {α : Type u} (S : FiniteProbSpace α) (E : α → Prop) [DecidablePred E]
    (q : RatBound) : Prop :=
  S.eventWeight E * q.den < q.num * S.totalWeight

theorem probLe_of_probLt {α : Type u} {S : FiniteProbSpace α}
    {E : α → Prop} [DecidablePred E] {q : RatBound} (h : probLt S E q) :
    probLe S E q :=
  Nat.le_of_lt h

theorem probLe_congr_event {α : Type u} {S : FiniteProbSpace α}
    {A B : α → Prop} [DecidablePred A] [DecidablePred B] {q : RatBound}
    (hEq : ∀ ω ∈ S.outcomes, A ω ↔ B ω) (hA : probLe S A q) :
    probLe S B q := by
  unfold probLe at *
  rw [← eventWeight_congr S A B hEq]
  exact hA

theorem probLt_congr_event {α : Type u} {S : FiniteProbSpace α}
    {A B : α → Prop} [DecidablePred A] [DecidablePred B] {q : RatBound}
    (hEq : ∀ ω ∈ S.outcomes, A ω ↔ B ω) (hA : probLt S A q) :
    probLt S B q := by
  unfold probLt at *
  rw [← eventWeight_congr S A B hEq]
  exact hA

theorem probLe_of_equiv {α : Type u} {S : FiniteProbSpace α}
    {E : α → Prop} [DecidablePred E] {p q : RatBound}
    (hEq : RatBound.equiv p q) (h : probLe S E p) :
    probLe S E q := by
  unfold probLe RatBound.equiv at *
  have h1 : S.eventWeight E * p.den * q.den ≤ p.num * S.totalWeight * q.den :=
    Nat.mul_le_mul_right q.den h
  have hle : (S.eventWeight E * q.den) * p.den ≤ (q.num * S.totalWeight) * p.den := by
    calc
      (S.eventWeight E * q.den) * p.den
          = S.eventWeight E * p.den * q.den := by rw [Nat.mul_right_comm]
      _ ≤ p.num * S.totalWeight * q.den := h1
      _ = (p.num * q.den) * S.totalWeight := by rw [Nat.mul_right_comm]
      _ = (q.num * p.den) * S.totalWeight := by rw [hEq]
      _ = (q.num * S.totalWeight) * p.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right hle p.denPos

/-- Combining a non-strict probability bound with a strict rational inequality yields a
    strict probability bound. Requires `0 < S.totalWeight`. -/
theorem probLt_of_probLe_of_lt {α : Type u} {S : FiniteProbSpace α}
    {E : α → Prop} [DecidablePred E] {p q : RatBound}
    (hLe : probLe S E p) (hLt : RatBound.lt p q) :
    probLt S E q := by
  unfold probLe probLt RatBound.lt at *
  have h1 : S.eventWeight E * p.den * q.den ≤ p.num * S.totalWeight * q.den :=
    Nat.mul_le_mul_right q.den hLe
  have h2 : p.num * q.den * S.totalWeight < q.num * p.den * S.totalWeight :=
    Nat.mul_lt_mul_of_pos_right hLt S.totalWeight_pos
  have hstrict : (S.eventWeight E * q.den) * p.den < (q.num * S.totalWeight) * p.den := by
    calc
      (S.eventWeight E * q.den) * p.den
          = S.eventWeight E * p.den * q.den := by rw [Nat.mul_right_comm]
      _ ≤ p.num * S.totalWeight * q.den := h1
      _ = p.num * q.den * S.totalWeight := by rw [Nat.mul_right_comm]
      _ < q.num * p.den * S.totalWeight := h2
      _ = (q.num * S.totalWeight) * p.den := by rw [Nat.mul_right_comm]
  exact Nat.lt_of_mul_lt_mul_right hstrict

/-- Weighted binary union bound for rational caps (no independence assumption). -/
theorem probLe_union {α : Type u} (S : FiniteProbSpace α)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B]
    (p q : RatBound)
    (hA : probLe S A p) (hB : probLe S B q) :
    probLe S (union₂ A B) (RatBound.add p q) := by
  unfold probLe RatBound.add at *
  dsimp only
  have hU : S.eventWeight (union₂ A B) ≤ S.eventWeight A + S.eventWeight B :=
    eventWeight_union_le S A B
  have hA' : S.eventWeight A * p.den * q.den ≤ p.num * S.totalWeight * q.den :=
    Nat.mul_le_mul_right q.den hA
  have hB' : S.eventWeight B * q.den * p.den ≤ q.num * S.totalWeight * p.den :=
    Nat.mul_le_mul_right p.den hB
  calc
    S.eventWeight (union₂ A B) * (p.den * q.den)
        ≤ (S.eventWeight A + S.eventWeight B) * (p.den * q.den) :=
          Nat.mul_le_mul_right (p.den * q.den) hU
    _ = S.eventWeight A * (p.den * q.den) + S.eventWeight B * (p.den * q.den) :=
          Nat.add_mul _ _ _
    _ = S.eventWeight A * p.den * q.den + S.eventWeight B * q.den * p.den := by
          have hAeq : S.eventWeight A * (p.den * q.den) = S.eventWeight A * p.den * q.den := by ac_rfl
          have hBeq : S.eventWeight B * (p.den * q.den) = S.eventWeight B * q.den * p.den := by ac_rfl
          rw [hAeq, hBeq]
    _ ≤ p.num * S.totalWeight * q.den + q.num * S.totalWeight * p.den :=
          Nat.add_le_add hA' hB'
    _ = p.num * q.den * S.totalWeight + q.num * p.den * S.totalWeight := by
          rw [Nat.mul_right_comm p.num S.totalWeight q.den,
              Nat.mul_right_comm q.num S.totalWeight p.den]
    _ = (p.num * q.den + q.num * p.den) * S.totalWeight := by
          rw [← Nat.add_mul]

/-- General finite weighted union bound for an arbitrary family of `n` events and rational caps
    (no independence or disjointness assumption). -/
theorem probLe_unionFin {α : Type u} (S : FiniteProbSpace α) :
    ∀ {n : Nat} (E : Fin n → α → Prop) [∀ i, DecidablePred (E i)]
      (caps : Fin n → RatBound),
      (∀ i : Fin n, probLe S (E i) (caps i)) →
      probLe S (unionFin E) (sumRatFin caps)
  | 0, E, _, caps, _ => by
    unfold probLe sumRatFin RatBound.zero
    have hZero : S.eventWeight (unionFin E) = 0 := by
      rw [eventWeight_congr S (unionFin E) (fun _ => False) (fun _ _ => by
        constructor
        · rintro ⟨i, _⟩; exact Fin.elim0 i
        · intro hf; exact False.elim hf)]
      exact eventWeight_false S
    rw [hZero]
    simp
  | n + 1, E, _, caps, hCaps => by
    let Einit : Fin n → α → Prop := fun i => E i.castSucc
    let capsInit : Fin n → RatBound := fun i => caps i.castSucc
    have ih : probLe S (unionFin Einit) (sumRatFin capsInit) :=
      probLe_unionFin S Einit capsInit (fun i => hCaps i.castSucc)
    have hComb : probLe S (union₂ (unionFin Einit) (E (Fin.last n)))
        (RatBound.add (sumRatFin capsInit) (caps (Fin.last n))) :=
      probLe_union S (unionFin Einit) (E (Fin.last n)) (sumRatFin capsInit) (caps (Fin.last n))
        ih (hCaps (Fin.last n))
    rw [sumRatFin_succ]
    apply probLe_congr_event _ hComb
    intro ω _
    constructor
    · rintro (⟨j, hj⟩ | hLast)
      · exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last n, hLast⟩
    · rintro ⟨i, hi⟩
      exact Fin.lastCases (motive := fun j => E j ω → union₂ (unionFin Einit) (E (Fin.last n)) ω)
        (fun h => Or.inr h)
        (fun j h => Or.inl ⟨j, h⟩) i hi

/-- Strict finite weighted union bound: if each event `E i` obeys cap `caps i` and the exact
    sum of caps is strictly below `target`, then the weighted union is strictly below `target`.
    Requires no independence or disjointness assumption. -/
theorem probLt_unionFin {α : Type u} (S : FiniteProbSpace α)
    {n : Nat} (E : Fin n → α → Prop) [∀ i, DecidablePred (E i)]
    (caps : Fin n → RatBound) (target : RatBound)
    (hCaps : ∀ i : Fin n, probLe S (E i) (caps i))
    (hSumLt : RatBound.lt (sumRatFin caps) target) :
    probLt S (unionFin E) target :=
  probLt_of_probLe_of_lt (probLe_unionFin S E caps hCaps) hSumLt

/-- Bridge from `probLt` on `FiniteProbSpace.ofIntWeights` back to exact `Int` inequalities. -/
theorem probLt_ofIntWeights {α : Type u}
    (outcomes : List α) (nodup : outcomes.Nodup) (weight : α → Int)
    (nonneg : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (totalPos : 0 < listIntWeightSum weight outcomes)
    (E : α → Prop) [DecidablePred E] (q : RatBound)
    (h : probLt (FiniteProbSpace.ofIntWeights outcomes nodup weight nonneg totalPos) E q) :
    listIntEventWeight weight E outcomes * (q.den : Int) <
      (q.num : Int) * listIntWeightSum weight outcomes := by
  rw [← FiniteProbSpace.ofIntWeights_eventWeight outcomes nodup weight nonneg totalPos E,
      ← FiniteProbSpace.ofIntWeights_totalWeight outcomes nodup weight nonneg totalPos]
  rw [← Int.natCast_mul, ← Int.natCast_mul]
  exact Int.ofNat_lt.mpr h

end Lifetime
