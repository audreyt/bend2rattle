import Base
import ./kernel.bend as K

law add_one_is_id:
  for +n: Nat
  {K.add_one(n) == n : Nat}
