import Base
import ./kernel.bend as K
import ./LAWS.bend as L

law add_zero:
  for +n: Nat
  {Nat.add(n, 0n) == n : Nat}

def add_zero(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      %add_zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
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

def only_false(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def clash(e: {False{} == True{} : Bool}) -> Empty:
  %e : only_false(_)
  Unit{}

# With enough money, what leaves one account arrives in the other.
law enough:
  for +m: Nat
  for +f: Nat
  for +t: Nat
  for e: {Nat.is_le(m, f) == True{} : Bool}
  {Nat.add(Nat.sub(f, m), Nat.add(t, m)) == Nat.add(f, t) : Nat}

def enough(m, f, t, e):
  match m f:
    case 0n 0n:
      add_zero(t)
    case 0n 1n+g:
      %add_zero(t) : {1n+Nat.add(g, Nat.add(t, 0n)) == 1n+Nat.add(g, _) : Nat}
      {==}
    case 1n+n 0n:
      Empty.absurd({Nat.add(0n, Nat.add(t, 1n+n)) == t : Nat}, clash(e))
    case 1n+n 1n+g:
      %enough(n, g, t, e) : {Nat.add(Nat.sub(g, n), Nat.add(t, 1n+n)) == 1n+_ : Nat}
      %add_succ(Nat.sub(g, n), Nat.add(t, n)) : {Nat.add(Nat.sub(g, n), Nat.add(t, 1n+n)) == _ : Nat}
      %add_succ(t, n) : {Nat.add(Nat.sub(g, n), Nat.add(t, 1n+n)) == Nat.add(Nat.sub(g, n), _) : Nat}
      {==}

law either_way:
  for b: Bool
  for +m: Nat
  for +f: Nat
  for +t: Nat
  for e: {Nat.is_le(m, f) == b : Bool}
  {K.sum(Bool.pick(Nat & Nat, b, (Nat.sub(f, m), Nat.add(t, m)), (f, t))) == Nat.add(f, t) : Nat}

def either_way(b, m, f, t, e):
  match b:
    case True{}:
      enough(m, f, t, e)
    case False{}:
      {==}

def L.transfer_keeps_total(amount, payer, payee):
  either_way(Nat.is_le(amount, payer), amount, payer, payee, {==})
