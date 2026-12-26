import Std

namespace B2R

inductive PairNatNat where
  | TupleNatNat : Nat → Nat → PairNatNat

def join_balances (v : PairNatNat) (v_1 : PairNatNat) : PairNatNat :=
  (match v with | PairNatNat.TupleNatNat b2r_local0 b2r_local1 => (match v_1 with | PairNatNat.TupleNatNat b2r_local2 b2r_local3 => (PairNatNat.TupleNatNat (b2r_local0 + b2r_local2) (b2r_local1 + b2r_local3))))

def kernel_transfer (amount : Nat) (payer : Nat) (payee : Nat) : PairNatNat :=
  (if (Nat.ble amount payer) then (PairNatNat.TupleNatNat (payer - amount) (payee + amount)) else (PairNatNat.TupleNatNat payer payee))

def tree (depth : Nat) (i : Nat) (amount : Nat) : PairNatNat :=
  (match depth with | 0 => (kernel_transfer amount i (1 : Nat)) | Nat.succ b2r_local4 => (let b2r_local5 := (tree b2r_local4 ((2 : Nat) * i) amount); let b2r_local6 := (tree b2r_local4 (((2 : Nat) * i) + (1 : Nat)) amount); (join_balances b2r_local5 b2r_local6)))

def batch (depth : Nat) (amount : Nat) : PairNatNat :=
  (tree depth (0 : Nat) amount)

def kernel_sum (accounts : PairNatNat) : Nat :=
  (match accounts with | PairNatNat.TupleNatNat b2r_local10 b2r_local11 => (b2r_local10 + b2r_local11))

theorem law_transfer_keeps_total (amount : Nat) (payer : Nat) (payee : Nat) :
    (((kernel_sum (kernel_transfer amount payer payee)) : Nat) = (payer + payee)) := by
  try simp [kernel_transfer, kernel_sum]
  repeat (any_goals split)
  all_goals try simp
  all_goals first | rfl | assumption | decide | omega | ac_rfl | (simp_all; done) | (simp_all; omega)

end B2R

#print axioms B2R.law_transfer_keeps_total
