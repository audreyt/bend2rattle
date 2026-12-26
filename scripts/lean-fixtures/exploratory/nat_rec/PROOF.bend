import Base
import ./kernel.bend as K
import ./LAWS.bend as L

law sym_nat:
  for +x: Nat
  for +y: Nat
  for e: {x == y : Nat}
  {y == x : Nat}

def sym_nat(x, y, e):
  %e : {_ == x : Nat}
  {==}

law add_succ:
  for +n: Nat
  for +m: Nat
  {Nat.add(n, 1n+m) == 1n+Nat.add(n, m) : Nat}

def add_succ(n, m):
  match n:
    case 0n:
      {==}
    case 1n+p:
      %add_succ(p, m) : {1n+Nat.add(p, 1n+m) == 1n+_ : Nat}
      {==}

def L.double_is_add_self(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      %sym_nat(K.double(p), Nat.add(p, p), L.double_is_add_self(p)) : {2n+_ == 1n+Nat.add(p, 1n+p) : Nat}
      %sym_nat(Nat.add(p, 1n+p), 1n+Nat.add(p, p), add_succ(p, p)) : {2n+Nat.add(p, p) == 1n+_ : Nat}
      {==}
