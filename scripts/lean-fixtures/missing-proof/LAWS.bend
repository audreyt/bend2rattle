import Base
import ./kernel.bend as K

law add_one_zero:
  {K.add_one(0n) == 1n : Nat}

law flip_twice:
  for b: Bool
  {K.flip(K.flip(b)) == b : Bool}
