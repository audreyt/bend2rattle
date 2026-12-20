import Base

def apply_bit(f: Bool -> Bool, x: Bool) -> Bool:
  f(x)

def choose(flag: Bool, left: Bool, right: Bool) -> Bool -> Bool:
  Bool.pick(Bool -> Bool, flag, x => Bool.and(left, x), Bool.or(right))

def branch(flag: Bool) -> Bool -> Bool:
  match flag:
    case False{}:
      Bool.not
    case True{}:
      x => x

def routed(flag: Bool, left: Bool, right: Bool, x: Bool) -> Bool:
  selected = choose(flag, left, right)
  apply_bit(selected, x)

def ordered(low: Nat, high: Nat) -> Bool -> Bool:
  enabled => Bool.and(enabled, Nat.is_lt(low, high))

def compare(f: Nat -> Bool, x: Nat) -> Bool:
  f(x)

def freeze(f: Nat -> Bool, x: Nat) -> Bool -> Bool:
  enabled => Bool.and(enabled, f(x))

def below(limit: Nat) -> Nat -> Bool:
  x => Nat.is_lt(x, limit)

def guarded(enabled: Bool) -> Nat -> Nat -> Bool:
  low => high => Bool.and(enabled, Nat.is_lt(low, high))

def bind_low(factory: Nat -> Nat -> Bool, low: Nat) -> Nat -> Bool:
  factory(low)

def requires_classify(x: Nat) -> Bool:
  Nat.is_le(x, 100n)

def ensures_classify(x: Nat, +answer: Bool) -> Bool:
  Bool.pick(Bool, Nat.is_lt(x, 7n), answer, Bool.not(answer))

def external_classify(f: Nat -> Bool, x: Nat) -> Bool:
  f(x)

def requires_clip(x: Bool) -> Bool:
  x

def ensures_clip(x: Bool, y: Nat) -> Bool:
  Bool.and(x, Nat.is_le(y, 10n))

def external_clip(f: Bool -> Nat, x: Bool) -> Nat:
  f(Bool.not(x))
