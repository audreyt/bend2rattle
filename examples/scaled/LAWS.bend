import Base
import ./kernel.bend as K

law reconstruct:
  for +n: Nat
  {Nat.add(Nat.mul(K.major(n), 100n), K.minor(n)) == n : Nat}
