import Base
import ./kernel.bend as K

# Leaf i starts with balances (i, 1). Only leaves with i >= amount pay.
def join_balances(left: Nat & Nat, right: Nat & Nat) -> Nat & Nat:
  (a, b) = left
  (c, d) = right
  (Nat.add(a, c), Nat.add(b, d))

def tree(+depth: Nat, +i: Nat, +amount: Nat) -> Nat & Nat:
  match depth:
    case 0n:
      K.transfer(amount, i, 1n)
    case 1n+p:
      l r = tree(p, Nat.mul(2n, i), amount) tree(p, 1n+Nat.mul(2n, i), amount)
      join_balances(l, r)

# Request the GPU once, not once per leaf.
def batch(depth: Nat, amount: Nat) -> Nat & Nat:
  tree!(depth, 0n, amount)
