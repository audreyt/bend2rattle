import B2R
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open B2R

theorem transfers_preserve_batch_total
    (s : Finset Nat) (amount payer payee : Nat → Nat) :
    (∑ i ∈ s, B2R.sum (transfer (amount i) (payer i) (payee i))) =
      ∑ i ∈ s, (payer i + payee i) := by
  apply Finset.sum_congr rfl
  intro i _
  exact law_transfer_keeps_total (amount i) (payer i) (payee i)

#print axioms transfers_preserve_batch_total
