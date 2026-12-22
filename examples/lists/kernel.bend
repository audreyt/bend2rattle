import Base

# Lists and trees, written out as you would for a first program.

def join(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      ys
    case x <> rest:
      x <> join(rest, ys)

def count(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case x <> rest:
      1n+count(rest)

# Move everything from xs to the front of done, one at a time.
def reverse_onto(xs: List<&2, Nat>, done: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      done
    case x <> rest:
      reverse_onto(rest, x <> done)

def reverse(xs: List<&2, Nat>) -> List<&2, Nat>:
  reverse_onto(xs, Nil{})

def put(first: Bool, x: Nat, y: Nat, rest: List<&2, Nat>, later: List<&2, Nat>) -> List<&2, Nat>:
  match first:
    case True{}:
      x <> y <> rest
    case False{}:
      y <> later

# Put x in front of the first number that is not smaller.
def insert(+x: Nat, xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      x <> Nil{}
    case +y <> +rest:
      put(Nat.is_le(x, y), x, y, rest, insert(x, rest))

def in_order(x: Nat, rest: List<&2, Nat>, rest_sorted: Bool) -> Bool:
  match rest:
    case Nil{}:
      True{}
    case y <> more:
      Bool.and(Nat.is_le(x, y), rest_sorted)

def sorted(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case x <> +rest:
      in_order(x, rest, sorted(rest))

def sort(xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      insert(x, sort(rest))

def plus_one(yes: Bool, n: Nat) -> Nat:
  match yes:
    case True{}:
      1n+n
    case False{}:
      n

# How often n is in xs.
def times(+n: Nat, xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case x <> rest:
      plus_one(Nat.is_eq(n, x), times(n, rest))

type Tree is Data:
  Leaf{}
  Node{left: Tree, value: Nat, right: Tree}

def mirror(t: Tree) -> Tree:
  match t:
    case Leaf{}:
      Leaf{}
    case Node{left, value, right}:
      Node{mirror(right), value, mirror(left)}
