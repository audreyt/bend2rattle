import Base

# Runtime only. Zero rejects. Otherwise advance this many bytes, including PUSH data.
def width(+op: Nat) -> Nat:
  arithmetic = Bool.and(Nat.is_le(1n, op), Nat.is_le(op, 4n))
  compare = Bool.and(Nat.is_le(16n, op), Nat.is_le(op, 17n))
  logic = Bool.and(Nat.is_le(20n, op), Nat.is_le(op, 23n))
  input = Bool.and(Nat.is_le(52n, op), Nat.is_le(op, 54n))
  memory = Bool.and(Nat.is_le(81n, op), Nat.is_le(op, 82n))
  branch = Bool.and(Nat.is_le(86n, op), Nat.is_le(op, 87n))
  jump = Bool.or(branch, Nat.is_eq(op, 91n))
  end = Bool.or(Nat.is_eq(op, 243n), Nat.is_eq(op, 253n))
  math = Bool.or(arithmetic, Bool.or(compare, Bool.or(logic, Nat.is_eq(op, 6n))))
  plain = Bool.or(math, Bool.or(input, Bool.or(memory, Bool.or(jump, end))))
  push = Bool.and(Nat.is_le(96n, op), Nat.is_le(op, 101n))
  Bool.pick(Nat, push, Nat.sub(op, 94n), Bool.pick(Nat, plain, 1n, 0n))
