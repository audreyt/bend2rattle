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

def generic(-A: Type, -B: Type, f: A -> B, x: A) -> B:
  f(x)

def poly(x: Bool) -> Bool:
  generic(Bool, Bool, Bool.not, x)

def poly_number(x: Nat) -> Bool:
  generic(Nat, Bool, Nat.is_lt(2n), x)

def implies(x: Bool, y: Bool) -> Bool:
  Bool.or(Bool.not(x), y)

def inverted(xs: List<Bool>) -> List<Bool>:
  List.map(~Bool, ~Bool, ~Bool.not, xs)

def flags(xs: List<Nat>) -> List<Bool>:
  List.map(~Nat, ~Bool, ~(x => Nat.is_lt(2n, x)), xs)

def kept(xs: List<&2, Nat>) -> List<&2, Nat>:
  List.filter(~Nat, ~(x => Nat.is_lt(2n, x)), xs)

def left(xs: List<Bool>, seed: Bool) -> Bool:
  List.foldl(~&1, ~Bool, ~Bool, ~implies, xs, seed)

def right(xs: List<Bool>, seed: Bool) -> Bool:
  List.foldr(~&1, ~Bool, ~Bool, ~implies, xs, seed)

def any_zero(xs: List<Nat>) -> Bool:
  List.any(~&1, ~Nat, ~Nat.is_eq(0n), xs)

def all_small(xs: List<Nat>) -> Bool:
  List.all(~&1, ~Nat, ~(x => Nat.is_lt(x, 4n)), xs)

def twice(~A: Type, ~f: A -> A, x: A) -> A:
  f(f(x))

def roundtrip(x: Bool) -> Bool:
  twice(~Bool, ~Bool.not, x)

def project(x: Nat, rest: List<Bool>) -> List<Bool>:
  Nat.is_lt(x, 5n) <> rest

def pipeline(xs: List<&2, Nat>) -> List<Bool>:
  List.foldr(~&2, ~Nat, ~List<Bool>, ~project, kept(xs), [])
