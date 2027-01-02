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

law settle_keeps:
  for +lock: Bool
  for +release: Bool
  for +back: Bool
  for +pot: Nat
  for +until: Nat
  for +deadline: Nat
  {K.total(K.settle(lock, release, back, pot, until, deadline)) == pot : Nat}

def settle_keeps(lock, release, back, pot, until, deadline):
  match lock release back:
    case True{} _ _:
      {==}
    case False{} True{} _:
      add_zero(pot)
    case False{} False{} True{}:
      add_zero(pot)
    case False{} False{} False{}:
      {==}

def L.keeps_money(buyer, seller, now, value, action, until, held, deadline):
  settle_keeps(
    Bool.and(K.may_lock(buyer, now, value, until, held), Nat.is_eq(action, 1n)),
    Bool.and(K.may_release(buyer, value, held), Nat.is_eq(action, 2n)),
    Bool.and(K.may_return(seller, now, value, held, deadline), Nat.is_eq(action, 3n)),
    Nat.add(held, value), until, deadline)

# These three say "True == test" or "False == test", so that a rewrite puts
# the answer where the test was.
law early:
  for +now: Nat
  for +more: Nat
  {False{} == Nat.is_ge(now, Nat.add(now, 1n+more)) : Bool}

def early(now, more):
  match now:
    case 0n:
      {==}
    case 1n+p:
      early(p, more)

law late:
  for +deadline: Nat
  for +more: Nat
  {True{} == Nat.is_ge(Nat.add(deadline, more), deadline) : Bool}

def late(deadline, more):
  match deadline more:
    case 0n 0n:
      {==}
    case 0n 1n+m:
      {==}
    case 1n+p m:
      late(p, m)

law and_false:
  for +b: Bool
  {False{} == Bool.and(b, False{}) : Bool}

def and_false(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def L.stranger_waits(now, more, value, action, until, held):
  %early(now, more) : {K.allowed(K.settle(False{}, False{}, Bool.and(Bool.and(_, Bool.and(Nat.is_gt(held, 0n), Nat.is_eq(value, 0n))), Nat.is_eq(action, 3n)), Nat.add(held, value), until, Nat.add(now, 1n+more))) == False{} : Bool}
  {==}

def L.never_stuck(more, until, money, deadline):
  %late(deadline, more) : {K.settle(False{}, False{}, Bool.and(Bool.and(_, True{}), True{}), 1n+Nat.add(money, 0n), until, deadline) == K.Step{True{}, 1n+money, 0n, 0n, 0n} : K.Step}
  %add_zero(money) : {K.Step{True{}, 1n+Nat.add(money, 0n), 0n, 0n, 0n} == K.Step{True{}, 1n+_, 0n, 0n, 0n} : K.Step}
  {==}

def L.seller_cannot_release(now, value, until, held, deadline):
  %and_false(Bool.and(Nat.is_gt(held, 0n), Nat.is_eq(value, 0n))) : {K.allowed(K.settle(False{}, False{}, _, Nat.add(held, value), until, deadline)) == False{} : Bool}
  {==}

def L.seller_returns_early(until, money):
  %add_zero(money) : {K.Step{True{}, 1n+Nat.add(money, 0n), 0n, 0n, 0n} == K.Step{True{}, 1n+_, 0n, 0n, 0n} : K.Step}
  {==}

def L.buyer_releases(now, until, money, deadline):
  %add_zero(money) : {K.Step{True{}, 0n, 1n+Nat.add(money, 0n), 0n, 0n} == K.Step{True{}, 0n, 1n+_, 0n, 0n} : K.Step}
  {==}

def L.one_at_a_time(buyer, seller, now, value, until, money, deadline):
  %and_false(buyer) : {K.allowed(K.settle(Bool.and(_, True{}), Bool.and(K.may_release(buyer, value, 1n+money), False{}), Bool.and(K.may_return(seller, now, value, 1n+money, deadline), False{}), Nat.add(1n+money, value), until, deadline)) == False{} : Bool}
  %and_false(K.may_release(buyer, value, 1n+money)) : {K.allowed(K.settle(False{}, _, Bool.and(K.may_return(seller, now, value, 1n+money, deadline), False{}), Nat.add(1n+money, value), until, deadline)) == False{} : Bool}
  %and_false(K.may_return(seller, now, value, 1n+money, deadline)) : {K.allowed(K.settle(False{}, False{}, _, Nat.add(1n+money, value), until, deadline)) == False{} : Bool}
  {==}

def L.lock_example():
  {==}
