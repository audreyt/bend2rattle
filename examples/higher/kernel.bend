import Base

def apply_once(f: Bool -> Bool, x: Bool) -> Bool:
  f(x)

def compose(f: Bool -> Bool, g: Bool -> Bool) -> Bool -> Bool:
  x => f(g(x))

def via(h: (Bool -> Bool) -> Bool -> Bool, f: Bool -> Bool, x: Bool) -> Bool:
  h(f, x)

def conditioned(flag: Bool) -> Bool -> Bool:
  x => Bool.and(flag, x)

def nested(x: Bool, y: Bool) -> Bool:
  op = compose(Bool.not, conditioned(x))
  via(apply_once, op, y)

def partial(x: Bool, y: Bool) -> Bool:
  apply_once(Bool.or(x), y)

def select(flag: Bool, x: Bool) -> Bool:
  apply_once(Bool.pick(Bool -> Bool, flag, Bool.not, y => y), x)

def shadow(x: Bool, y: Bool) -> Bool:
  apply_once(z => Bool.or(x, z), y)

def branch(flag: Bool) -> Bool -> Bool:
  match flag:
    case True{}:
      Bool.not
    case False{}:
      x => x

def choose(flag: Bool, x: Bool) -> Bool:
  apply_once(branch(flag), x)

def adder(k: Nat) -> Nat -> Nat:
  x => Nat.add(k, x)

def apply_number(f: Nat -> Nat, x: Nat) -> Nat:
  f(x)

def plus(k: Nat, x: Nat) -> Nat:
  apply_number(adder(k), x)
