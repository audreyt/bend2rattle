import Base

def greet(s: String) -> String:
  "臺灣 " ++ s

type Entry is Data:
  Missing{}
  Value{number: Nat}

def first(xs: List<&2, Entry>, fallback: Nat) -> Nat:
  match xs:
    case Nil{}:
      fallback
    case Missing{} <> rest:
      first(rest, fallback)
    case Value{n} <> _:
      n

# Char stores a full U32. Replacing non-scalars is an output conversion only.
def initial(s: String) -> U32:
  match s:
    case SNil{}:
      0
    case SCon{c, _}:
      Char.to_u32(c)

def through_text(code: U32) -> U32:
  initial(SCon{Char.from_u32(code), SNil{}})

# At 2^24 the product would overflow a Bend Nat, but neither let is used.
def unused_chain(+n: Nat) -> Nat:
  +square = Nat.mul(n, n)
  +next = Nat.add(square, 1n)
  9n
