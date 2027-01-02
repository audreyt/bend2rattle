import Base

# A buyer locks a payment for a seller. The buyer may release it. The seller
# may return it at any time, and from the deadline on anybody may return it.
# `held` and `deadline` are kept between calls. Money only ever goes to the
# two people who were named when the contract was created.
type Step is Data:
  Step{ok: Bool, to_buyer: Nat, to_seller: Nat, held: Nat, deadline: Nat}

def may_lock(buyer: Bool, now: Nat, value: Nat, until: Nat, held: Nat) -> Bool:
  Bool.and(buyer, Bool.and(Nat.is_eq(held, 0n), Bool.and(Nat.is_gt(value, 0n), Nat.is_gt(until, now))))

def may_release(buyer: Bool, value: Nat, held: Nat) -> Bool:
  Bool.and(buyer, Bool.and(Nat.is_gt(held, 0n), Nat.is_eq(value, 0n)))

def may_return(seller: Bool, now: Nat, value: Nat, held: Nat, deadline: Nat) -> Bool:
  Bool.and(Bool.or(seller, Nat.is_ge(now, deadline)), Bool.and(Nat.is_gt(held, 0n), Nat.is_eq(value, 0n)))

# The pot is what was held plus what came with this call. It moves as a whole.
def settle(lock: Bool, release: Bool, back: Bool, pot: Nat, until: Nat, deadline: Nat) -> Step:
  match lock release back:
    case True{} _ _:
      Step{True{}, 0n, 0n, pot, until}
    case False{} True{} _:
      Step{True{}, 0n, pot, 0n, 0n}
    case False{} False{} True{}:
      Step{True{}, pot, 0n, 0n, 0n}
    case False{} False{} False{}:
      Step{False{}, 0n, 0n, pot, deadline}

# Actions: 1 lock, 2 release, 3 return. Amounts are in wei, times in seconds.
def step(+buyer: Bool, seller: Bool, +now: Nat, +value: Nat, +action: Nat, +until: Nat, +held: Nat, +deadline: Nat) -> Step:
  settle(
    Bool.and(may_lock(buyer, now, value, until, held), Nat.is_eq(action, 1n)),
    Bool.and(may_release(buyer, value, held), Nat.is_eq(action, 2n)),
    Bool.and(may_return(seller, now, value, held, deadline), Nat.is_eq(action, 3n)),
    Nat.add(held, value), until, deadline)

def allowed(s: Step) -> Bool:
  match s:
    case Step{ok, _, _, _, _}:
      ok

def total(s: Step) -> Nat:
  match s:
    case Step{_, to_buyer, to_seller, held, _}:
      Nat.add(to_buyer, Nat.add(to_seller, held))
