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

law sym_mode:
  for a: K.Mode
  for b: K.Mode
  for e: {a == b : K.Mode}
  {b == a : K.Mode}

def sym_mode(a, b, e):
  %e : {_ == a : K.Mode}
  {==}

def L.sub_add_under_budget(cost, budget, ok):
  match cost budget:
    case 0n 0n:
      {==}
    case 0n 1n+b:
      add_zero(1n+b)
    case 1n+c 0n:
      Empty.absurd({Nat.add(0n, 1n+c) == 0n : Nat}, clash(ok))
    case 1n+c 1n+b:
      %L.sub_add_under_budget(c, b, ok) : {Nat.add(Nat.sub(b, c), 1n+c) == 1n+_ : Nat}
      %add_succ(Nat.sub(b, c), c) : {Nat.add(Nat.sub(b, c), 1n+c) == _ : Nat}
      {==}

law strict_pick:
  for b: Bool
  for +cost: Nat
  for +budget: Nat
  for +eq_b: {Nat.is_le(cost, budget) == b : Bool}
  for ok: {b == True{} : Bool}
  {Nat.add(K.remaining(Bool.pick(Nat & Bool, b, (Nat.sub(budget, cost), True{}), (budget, False{}))), cost) == budget : Nat}

def strict_pick(b, cost, budget, eq_b, ok):
  match b:
    case True{}:
      %ok : {Nat.add(Nat.sub(budget, cost), cost) == budget : Nat}
      L.sub_add_under_budget(cost, budget, eq_b)
    case False{}:
      Empty.absurd({Nat.add(budget, cost) == budget : Nat}, clash(ok))

def L.strict_under_budget_restores_total(cost, budget, ok):
  strict_pick(Nat.is_le(cost, budget), cost, budget, {==}, ok)

def L.relaxed_mode_keeps_budget(m, cost, budget, is_relaxed):
  %sym_mode(m, K.Relaxed{}, is_relaxed) : {K.remaining(K.charge(K.Spend{_, cost, budget})) == budget : Nat}
  {==}
