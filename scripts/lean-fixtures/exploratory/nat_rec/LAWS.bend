import Base
import ./kernel.bend as K

law double_is_add_self:
  for +n: Nat
  {K.double(n) == Nat.add(n, n) : Nat}
