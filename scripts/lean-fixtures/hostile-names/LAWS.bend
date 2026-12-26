import Base
import ./kernel.bend as K

law sorry:
  for +by: Nat
  for +have: Nat
  for +show: Nat
  {K.theorem(K.Sorry{by, True{}}, K.Std{have, show}) == Nat.add(by, have) : Nat}

law axiom:
  for +end: Nat
  for +have: Nat
  for +show: Nat
  {K.theorem(K.Axiom{end, True{}}, K.Std{have, show}) == end : Nat}

law end:
  for +fun: Nat
  for +let: Nat
  for +simp: Nat
  for +omega: Nat
  {K.opaque(K.Sort{fun, let}, simp, omega) == Nat.add(Nat.add(fun, let), Nat.add(simp, omega)) : Nat}

law namespace:
  for +a: Nat
  for +b: Nat
  for h: {a == b : Nat}
  {K.A.b(a) == K.A.b(b) : Nat}

law partial:
  for +n: Nat
  {K.A.b(n) == Nat.add(n, 1n) : Nat}

law unsafe:
  for +n: Nat
  {K.A_b(n) == Nat.add(n, 2n) : Nat}
