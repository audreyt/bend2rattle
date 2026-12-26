import Base

# Nonnegative amounts, in hundredths of a unit. Never round a float.
def major(cents: Nat) -> Nat:
  Nat.div(cents, 100n)

def minor(cents: Nat) -> Nat:
  Nat.mod(cents, 100n)
