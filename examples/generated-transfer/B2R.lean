import Std

namespace B2R

inductive PairNatNat where
  | TupleNatNat : Nat → Nat → PairNatNat

def transfer (amount : Nat) (payer : Nat) (payee : Nat) : PairNatNat :=
  (if (Nat.ble amount payer) then (PairNatNat.TupleNatNat (payer - amount) (payee + amount)) else (PairNatNat.TupleNatNat payer payee))

def sum (accounts : PairNatNat) : Nat :=
  (match accounts with | PairNatNat.TupleNatNat b2r_local0 b2r_local1 => (b2r_local0 + b2r_local1))

theorem law_transfer_keeps_total (amount : Nat) (payer : Nat) (payee : Nat) :
    (((sum (transfer amount payer payee)) : Nat) = (payer + payee)) := by
  try simp [transfer, sum]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

end B2R

#print axioms B2R.law_transfer_keeps_total
