import Base

# Pure quotes, not a custody contract. Assets in milli-ETH; shares in lots.
# assets and supply are BEFORE the deposit. Zero means no admission.
def mint(+deposit: Nat, +assets: Nat, +supply: Nat) -> Nat:
  bootstrap = Bool.and(Nat.is_eq(assets, 0n), Nat.is_eq(supply, 0n))
  priced = Nat.div(Nat.mul(deposit, supply), Nat.max(1n, assets))
  existing = Bool.pick(Nat, Nat.is_eq(assets, 0n), 0n, priced)
  Bool.pick(Nat, bootstrap, deposit, existing)

# No credit for excess shares. Round down; the residual stays in the pool.
def redeem(+burn: Nat, +assets: Nat, +supply: Nat) -> Nat:
  payout = Nat.div(Nat.mul(burn, assets), Nat.max(1n, supply))
  Nat.min(assets, Bool.pick(Nat, Nat.is_le(burn, supply), payout, 0n))

def remaining(burn: Nat, +assets: Nat, supply: Nat) -> Nat:
  Nat.sub(assets, redeem(burn, assets, supply))
