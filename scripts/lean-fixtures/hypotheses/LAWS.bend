import Base
import ./kernel.bend as K

# Only holds with the `ok` hypothesis (counterexample without it: cost = 1n, budget = 0n).
law sub_add_under_budget:
  for +cost: Nat
  for +budget: Nat
  for ok: {Nat.is_le(cost, budget) == True{} : Bool}
  {Nat.add(Nat.sub(budget, cost), cost) == budget : Nat}

# Exercises ADT, match, pair, Bool, helper applications, and a Bool equation hypothesis.
law strict_under_budget_restores_total:
  for +cost: Nat
  for +budget: Nat
  for ok: {Nat.is_le(cost, budget) == True{} : Bool}
  {Nat.add(K.remaining(K.charge(K.Spend{K.Strict{}, cost, budget})), cost) == budget : Nat}

# Exercises an ADT equation hypothesis (false without `is_relaxed` at Strict{}, cost = 1n, budget = 2n).
law relaxed_mode_keeps_budget:
  for m: K.Mode
  for +cost: Nat
  for +budget: Nat
  for is_relaxed: {m == K.Relaxed{} : K.Mode}
  {K.remaining(K.charge(K.Spend{m, cost, budget})) == budget : Nat}
