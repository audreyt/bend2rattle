import Base

type Op is Data:
  Add{}
  Sub{}

type Node is Data:
  NLeaf{ value: Nat }
  NBin{ op: Op, left: Nat, right: Nat }

def sum(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case h <> t:
      Nat.add(h, sum(t))

def shout(name: String) -> String:
  String.append("hello ", name)

def show(n: Nat) -> String:
  Nat.show(n)

def first(xs: List<&2, Nat>) -> Maybe<&2, Nat>:
  List.head(&2, Nat, xs)

def build(n: Nat) -> List<&2, Nat>:
  n <> Nil{}

def getnth(xs: List<&2, Nat>, i: Nat) -> Maybe<&2, Nat>:
  List.get(&2, Nat, xs, i)

def join(a: List<&2, String>, b: List<&2, String>) -> List<&2, String>:
  List.append(&2, String, a, b)

def countdown(+n: Nat) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      n <> countdown(p)
