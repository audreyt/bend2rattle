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

# A contract that keeps state may also read its caller, the time and the chain,
# use storage, and pay with CALL. It needs wider constants for amounts in wei.
def state_width(+op: Nat) -> Nat:
  context = Bool.or(Nat.is_eq(op, 51n), Bool.or(Nat.is_eq(op, 66n), Nat.is_eq(op, 70n)))
  store = Bool.or(Nat.is_eq(op, 84n), Nat.is_eq(op, 85n))
  pay = Bool.or(Nat.is_eq(op, 90n), Nat.is_eq(op, 241n))
  wide = Bool.and(Nat.is_le(102n, op), Nat.is_le(op, 110n))
  Bool.pick(Nat, wide, Nat.sub(op, 94n), Bool.pick(Nat, Bool.or(context, Bool.or(store, pay)), 1n, width(op)))

# Its storage: word 0 is the lock, 1 to people are the addresses that were
# given at creation, and the fields follow.
def payee(+slot: Nat, people: Nat) -> Bool:
  Bool.and(Nat.is_gt(slot, 0n), Nat.is_le(slot, people))

def writable(+slot: Nat, +people: Nat, fields: Nat) -> Bool:
  Bool.or(Nat.is_eq(slot, 0n), Bool.and(Nat.is_lt(people, slot), Nat.is_le(slot, Nat.add(people, fields))))
