import Base

def requires_wrong(x: Bool) -> Bool:
  x

def ensures_wrong(x: Bool, y: Nat) -> Bool:
  Bool.and(x, Nat.is_lt(y, 1n))

def external_wrong(f: Bool -> Bool, x: Bool) -> Bool:
  f(x)
