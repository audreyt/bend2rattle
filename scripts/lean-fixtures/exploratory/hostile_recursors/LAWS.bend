import Base
import ./kernel.bend as K

law extract_rec:
  for +a: Nat
  for +b: Nat
  {K.extract(K.rec{a, b}) == Nat.add(a, b) : Nat}

law extract_sizeof:
  for +c: Nat
  {K.extract(K.sizeOf{c}) == c : Nat}
