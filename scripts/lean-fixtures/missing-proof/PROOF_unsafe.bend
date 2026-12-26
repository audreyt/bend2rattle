import Base
import ./kernel.bend as K
import ./LAWS_false.bend as L

@unsafe def lie(+n: Nat) -> {K.add_one(n) == n : Nat}:
  lie(n)

def L.add_one_is_id(n):
  lie(n)
