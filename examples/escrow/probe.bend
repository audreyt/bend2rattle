import Base
import ./kernel.bend as K

# One part of the answer as a number: 0 allowed, 1 to the buyer, 2 to the
# seller, 3 held, 4 deadline.
def part(s: K.Step, n: Nat) -> Nat:
  match s:
    case K.Step{ok, to_buyer, to_seller, held, deadline}:
      match n:
        case 0n:
          Bool.pick(Nat, ok, 1n, 0n)
        case 1n:
          to_buyer
        case 2n:
          to_seller
        case 3n:
          held
        case _:
          deadline

def probe(n: Nat, buyer: Bool, seller: Bool, now: Nat, value: Nat, action: Nat, until: Nat, held: Nat, deadline: Nat) -> Nat:
  part(K.step(buyer, seller, now, value, action, until, held, deadline), n)
