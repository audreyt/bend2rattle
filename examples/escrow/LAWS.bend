import Base
import ./kernel.bend as K

# No step makes money or loses any.
law keeps_money:
  for +buyer: Bool
  for +seller: Bool
  for +now: Nat
  for +value: Nat
  for +action: Nat
  for +until: Nat
  for +held: Nat
  for +deadline: Nat
  {K.total(K.step(buyer, seller, now, value, action, until, held, deadline)) == Nat.add(held, value) : Nat}

# Before the deadline a stranger can do nothing.
law stranger_waits:
  for +now: Nat
  for +more: Nat
  for +value: Nat
  for +action: Nat
  for +until: Nat
  for +held: Nat
  {K.allowed(K.step(False{}, False{}, now, value, action, until, held, Nat.add(now, 1n+more))) == False{} : Bool}

# From the deadline on a stranger can send it back, all of it, to the buyer.
# So a lost key cannot lock the money in for ever.
law never_stuck:
  for +late: Nat
  for +until: Nat
  for +money: Nat
  for +deadline: Nat
  {K.step(False{}, False{}, Nat.add(deadline, late), 0n, 3n, until, 1n+money, deadline) == K.Step{True{}, 1n+money, 0n, 0n, 0n} : K.Step}

# The seller cannot take the money, only return it.
law seller_cannot_release:
  for +now: Nat
  for +value: Nat
  for +until: Nat
  for +held: Nat
  for +deadline: Nat
  {K.allowed(K.step(False{}, True{}, now, value, 2n, until, held, deadline)) == False{} : Bool}

law seller_returns_early:
  for +until: Nat
  for +money: Nat
  {K.step(False{}, True{}, 5n, 0n, 3n, until, 1n+money, 9n) == K.Step{True{}, 1n+money, 0n, 0n, 0n} : K.Step}

law buyer_releases:
  for +now: Nat
  for +until: Nat
  for +money: Nat
  for +deadline: Nat
  {K.step(True{}, False{}, now, 0n, 2n, until, 1n+money, deadline) == K.Step{True{}, 0n, 1n+money, 0n, 0n} : K.Step}

# A second payment would change the deadline of the first.
law one_at_a_time:
  for +buyer: Bool
  for +seller: Bool
  for +now: Nat
  for +value: Nat
  for +until: Nat
  for +money: Nat
  for +deadline: Nat
  {K.allowed(K.step(buyer, seller, now, value, 1n, until, 1n+money, deadline)) == False{} : Bool}

law lock_example:
  {K.step(True{}, False{}, 5n, 7n, 1n, 9n, 0n, 0n) == K.Step{True{}, 0n, 0n, 7n, 9n} : K.Step}
