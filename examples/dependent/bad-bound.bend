import Base

type Fin<-n: Nat> is Data:
  Index{value: Nat, valid: {Nat.is_lt(value, n) == True{} : Bool}}

def invalid() -> Fin<3n>:
  Index{3n, {==}}
