import Base
import ./kernel.bend as K

law total_ge_right:
  for +a: Nat
  for flag: Bool
  for +b: Nat
  {Nat.is_le(b, K.total(K.pack(a, flag, b))) == True{} : Bool}

law total_or_hyp:
  for +a: Nat
  for +b: Nat
  for h: {a == 0n : Nat} | {b == 0n : Nat}
  {Nat.mul(a, b) == 0n : Nat}
