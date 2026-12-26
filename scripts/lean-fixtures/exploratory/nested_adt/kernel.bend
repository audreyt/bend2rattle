import Base

def pack(a: Nat, flag: Bool, b: Nat) -> (Nat & Bool) & Nat:
  ((a, flag), b)

def total(x: (Nat & Bool) & Nat) -> Nat:
  (inner, +b) = x
  (+a, flag) = inner
  Bool.pick(Nat, flag, Nat.add(a, b), Nat.max(a, b))
