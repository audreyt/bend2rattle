import Base
import ./kernel.bend as K

# Deliberately omits the `Nat.is_le(cost, budget) == True{}` hypothesis.
# False at cost = 1n, budget = 0n (Nat.add(Nat.sub(0n, 1n), 1n) == 1n != 0n).
law sub_add_missing_hypothesis:
  for +cost: Nat
  for +budget: Nat
  {Nat.add(Nat.sub(budget, cost), cost) == budget : Nat}
