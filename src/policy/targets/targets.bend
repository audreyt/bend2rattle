import Base

# Each presence bit accounts for a distinct token. Matching the total also
# rules out every unknown or repeated token, regardless of argument order.
def targets(native: Bool, wasm: Bool, rust: Bool, python: Bool, count: Nat) -> Nat:
  match native wasm rust python:
    case True{} True{} True{} False{}:
      Bool.pick(Nat, Nat.is_eq(count, 3n), 3n, 0n)
    case True{} True{} True{} True{}:
      Bool.pick(Nat, Nat.is_eq(count, 4n), 4n, 0n)
    case _ _ _ _:
      0n
