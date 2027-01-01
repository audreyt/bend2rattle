import Base
import ./kernel.bend as K
import ./LAWS.bend as L

def L.seed(deposit):
  {==}

def L.prior_rewards():
  {==}

def L.insolvent():
  {==}

def L.overburn():
  {==}

def L.payout():
  {==}

def L.remainder():
  {==}

# Separately checked in BendTT. This holds even if pricing changes, since the
# actual payout is capped at assets and remaining uses that same payout.
law split:
  for +a: Nat
  for +q: Nat
  {Nat.add(Nat.min(a, q), Nat.sub(a, Nat.min(a, q))) == a : Nat}

def split(a, q):
  match a q:
    case 0n _:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+r:
      %split(p, r) : {1n+Nat.add(Nat.min(p, r), Nat.sub(p, Nat.min(p, r))) == 1n+_ : Nat}
      {==}

law redeem_conserves:
  for +burn: Nat
  for +assets: Nat
  for +supply: Nat
  {Nat.add(K.redeem(burn, assets, supply), K.remaining(burn, assets, supply)) == assets : Nat}

def redeem_conserves(burn, assets, supply):
  split(assets, Bool.pick(Nat, Nat.is_le(burn, supply), Nat.div(Nat.mul(burn, assets), Nat.max(1n, supply)), 0n))
