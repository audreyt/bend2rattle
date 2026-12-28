import Base

# For any one input, track its position relative to the cursor. A claim
# moves past the head, leaving the rest one position closer. Completion
# addresses the immutable input slot, not a completion counter.
def ticket(index: Nat, remaining: Nat) -> Nat:
  match index remaining:
    case 0n 0n:
      0n
    case 0n 1n+_:
      1n
    case 1n+_ 0n:
      0n
    case 1n+prior 1n+tail:
      ticket(prior, tail)

def finish(mine: Bool, value: Nat, old: Nat) -> Nat:
  Bool.pick(Nat, mine, value, old)

# Each hash equality is another conjunct. False sticks through every
# remaining comparison. A release never consults the local cache.
def accept(same: Bool, prior: Bool) -> Bool:
  Bool.pick(Bool, same, prior, False{})

def reuse(release: Bool, all_equal: Bool) -> Bool:
  Bool.pick(Bool, release, False{}, all_equal)
