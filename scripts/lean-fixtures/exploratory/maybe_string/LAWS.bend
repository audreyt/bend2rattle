import Base
import ./kernel.bend as K

law unwrap_some:
  for +v: Nat
  for +d: Nat
  {K.unwrap_or(Some{v}, d) == v : Nat}

law unwrap_none:
  for +d: Nat
  {K.unwrap_or(None{}, d) == d : Nat}
