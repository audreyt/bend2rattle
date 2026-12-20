import Base

type Vector<-n: Nat> is Data:
  Pack{items: List<&2, Nat>, size: {List.length(&2, Nat, items) == n : Nat}}

def invalid() -> Vector<3n>:
  Pack{[4n, 8n], {==}}
