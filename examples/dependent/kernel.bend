import Base

# The index is a family parameter, not a length cached beside the payload.
type Vector<-n: Nat> is Data:
  Pack{items: List<&2, Nat>, size: {List.length(&2, Nat, items) == n : Nat}}

def Below(i: Nat, n: Nat) -> Data:
  {Nat.is_lt(i, n) == True{} : Bool}

type Fin<-n: Nat> is Data:
  Index{value: Nat, valid: Below(value, n)}

def seek(xs: List<&2, Nat>, i: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      match i:
        case 0n:
          h
        case 1n+p:
          seek(t, p)

def lookup(n: Nat, xs: Vector<n>, i: Fin<n>) -> Nat:
  match xs i:
    case Pack{items, _} Index{j, _}:
      seek(items, j)

def via(f: @n: Nat -> Vector<n> -> Fin<n> -> Nat, n: Nat, xs: Vector<n>, i: Fin<n>) -> Nat:
  f(n, xs, i)

def offset(k: Nat, n: Nat, xs: Vector<n>, i: Fin<n>) -> Nat:
  Nat.add(k, via(lookup, n, xs, i))

def implicit(-n: Nat, xs: Vector<n>, i: Fin<n>) -> Nat:
  match xs i:
    case Pack{items, _} Index{j, _}:
      seek(items, j)

def prepend(n: Nat, h: Nat, xs: Vector<n>) -> Vector<1n+n>:
  match xs:
    case Pack{items, size}:
      %size : Vector<1n+_>
      Pack{h <> items, {==}}

def transport(n: Nat, m: Nat, same: {n == m : Nat}, xs: Vector<n>) -> Vector<m>:
  %same : Vector<_>
  xs

def certify(n: Nat, i: Nat, e: Below(i, n)) -> Fin<n>:
  Index{i, e}

def bump(+i: Nat) -> &j: Nat -> {j == 1n+i : Nat}:
  (1n+i, {==})

def witness(+n: Nat, i: Fin<n>) -> &m: Nat -> Fin<m>:
  (n, i)

def unpack(p: &m: Nat -> Fin<m>) -> Nat:
  match p:
    case Tuple{m, Index{i, _}}:
      Nat.sub(m, i)

def refined(n: Nat, p: &i: Nat -> Below(i, n)) -> Nat:
  match p:
    case Tuple{i, _}:
      Nat.sub(n, i)

def ident(a, -A: Kind(a), x: A) -> A:
  x

def through(a, -F: @-m: Nat -> Kind(a), f: @m: Nat -> F(m) -> F(m), n: Nat, x: F(n)) -> F(n):
  f(n, x)

def keep(n: Nat, x: Fin<n>) -> Fin<n>:
  through(&2, m => Fin<m>, m => j => ident(&2, Fin<m>, j), n, x)

def truth(x: Bool) -> Bool:
  ident(&1, Bool, x)

def erase(-tag: Nat, +x: Nat) -> Nat:
  Nat.add(x, x)

def same(n: Nat, m: Nat, e: {n == m : Nat}) -> {m == n : Nat}:
  %e : {_ == n : Nat}
  {==}
