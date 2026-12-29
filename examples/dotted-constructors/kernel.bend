import Base

type Status is Data:
  Http.Hit{size: Nat}
  Cache.Hit{}

def size(s: Status) -> Nat:
  match s:
    case Http.Hit{n}: 1n+n
    case Cache.Hit{}: 0n

def probe(hit: Bool, n: Nat) -> Nat:
  match hit:
    case True{}: size(Http.Hit{n})
    case False{}: size(Cache.Hit{})
