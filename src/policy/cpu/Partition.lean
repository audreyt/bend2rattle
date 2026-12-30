-- Client of the actual output of b2r lean, not a second scheduler.
import B2R

namespace CPU
open B2R

private theorem divide (x d : Nat) (hd : 0 < d) : Nat_div x d = x / d := by
  simp [Nat_div, Nat_div_go, Nat.ne_of_gt hd]

/-- Each nonempty batch uses at least one lane, within the caller's budget.
    Parallel work needs enough rows to give *every* lane its minimum. -/
theorem budget (rows cap grain : Nat) (hr : 0 < rows) (hc : 0 < cap) (hg : 0 < grain) :
    0 < lanes rows cap grain ∧ lanes rows cap grain ≤ cap ∧ lanes rows cap grain ≤ rows ∧
    (1 < lanes rows cap grain → grain ≤ rows / lanes rows cap grain) := by
  cases rows with
  | zero => contradiction
  | succ r =>
    simp only [lanes, divide _ grain hg]
    have bound := Nat.div_le_self (r + 1) grain
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro h
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm]
    apply (Nat.le_div_iff_mul_le hg).mp
    omega

/-- Adjacent boundaries are strictly increasing, start at 0 and end at
    rows. The half-open intervals therefore cover the input exactly once. -/
theorem partition (rows n : Nat) (hn : 0 < n) (h : n ≤ rows) :
    cut rows n 0 = 0 ∧ cut rows n n = rows ∧
    ∀ i, cut rows n i < cut rows n (i + 1) := by
  simp only [cut, divide _ n hn, Nat.mul_zero, Nat.zero_div, Nat.mul_div_cancel rows hn,
    true_and]
  intro i
  rw [Nat.mul_succ]
  have more := Nat.div_le_div_right (c := n) (Nat.add_le_add_left h (rows * i))
  rw [Nat.add_div_right _ hn] at more
  exact more

/-- Every slice has floor(rows/n) or ceil(rows/n) rows (the upper bound
    allows one extra even in the divisible case). -/
theorem balanced (rows n i : Nat) (hn : 0 < n) :
    cut rows n i + rows / n ≤ cut rows n (i + 1) ∧
    cut rows n (i + 1) ≤ cut rows n i + rows / n + 1 := by
  simp only [cut, divide _ n hn, Nat.mul_succ]
  have px := Nat.div_add_mod (rows * i) n
  have py := Nat.div_add_mod rows n
  have mx := Nat.mod_lt (rows * i) hn
  have my := Nat.mod_lt rows hn
  constructor
  · apply (Nat.le_div_iff_mul_le hn).mpr
    rw [Nat.mul_comm, Nat.mul_add]
    omega
  · apply Nat.le_of_not_gt
    intro ht
    have hh := (Nat.le_div_iff_mul_le hn).mp (Nat.succ_le_of_lt ht)
    rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_succ, Nat.mul_add] at hh
    omega

theorem fits (rows i : Nat) (hr : rows < 2^40) (hi : i ≤ 256) : rows * i < 2^48 := by
  have := Nat.mul_le_mul_left rows hi
  omega

#print axioms budget

/-- Even when the host overreports its CPU entitlement, the automatic cap
    never exceeds the caller, the host, eight, or one per full quota share
    (one local lane if the quota is a fraction of a CPU). -/
theorem automatic (available limit quota period : Nat)
    (ha : 0 < available) (hl : 0 < limit) (hp : 0 < period) :
    let n := auto_workers available limit quota period
    1 ≤ n ∧ n ≤ 8 ∧ n ≤ available ∧ n ≤ limit ∧ n ≤ max 1 (quota / period) := by
  simp only [auto_workers, divide _ period hp]
  omega

#print axioms automatic
#print axioms partition
#print axioms balanced
#print axioms fits
end CPU
