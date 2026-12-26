import B2R
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open B2R

theorem transfers_preserve_batch_total
    (s : Finset Nat) (amount payer payee : Nat → Nat) :
    (∑ i ∈ s, kernel_sum (kernel_transfer (amount i) (payer i) (payee i))) =
      ∑ i ∈ s, (payer i + payee i) := by
  apply Finset.sum_congr rfl
  intro i _
  exact law_transfer_keeps_total (amount i) (payer i) (payee i)

#print axioms transfers_preserve_batch_total

private theorem sum_join (l r : PairNatNat) :
    kernel_sum (join_balances l r) = kernel_sum l + kernel_sum r := by
  cases l
  cases r
  simp only [join_balances, kernel_sum]
  omega

-- The subtree rooted at i covers a consecutive block of 2^depth leaves.
theorem tree_total (depth i amount : Nat) :
    kernel_sum (tree depth i amount) =
      ∑ j ∈ Finset.range (2 ^ depth), (2 ^ depth * i + j + 1) := by
  induction depth generalizing i with
  | zero => simp [tree, law_transfer_keeps_total]
  | succ d ih =>
    rw [tree, sum_join, ih, ih, Nat.pow_succ, Nat.mul_two, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      simp only [Nat.add_mul, ← Nat.mul_assoc, Nat.mul_two]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_two]
      omega

-- This is the pure meaning of the Bend call tree!(depth, 0n, amount).
theorem batch_total (depth amount : Nat) :
    kernel_sum (batch depth amount) =
      ∑ i ∈ Finset.range (2 ^ depth), (i + 1) := by
  simpa [batch] using tree_total depth 0 amount

#print axioms batch_total
