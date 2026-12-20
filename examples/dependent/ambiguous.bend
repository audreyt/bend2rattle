import Base

type Fin<-n: Nat> is Data:
  Index{value: Nat, valid: {Nat.is_lt(value, n) == True{} : Bool}}

# There is no data from which a caller's intended bound can be recovered.
def ambiguous(-n: Nat, i: Fin<n>) -> Nat:
  match i:
    case Index{x, _}:
      x
