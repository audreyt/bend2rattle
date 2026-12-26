import Base

type Request is Data:
  Request{size: Nat, urgent: Bool}

type State is Data:
  State{cursor: Nat, limit: Nat}

type Reply is Data:
  Reply{ticket: Nat, after: State}

type History is Data:
  History{rows: List<&2, Reply>, last: State}

def bonus(urgent: Bool, +n: Nat) -> Nat:
  Bool.pick(Nat, urgent, 1n+n, n)

def step(request: Request, start: State) -> Reply:
  match request start:
    case Request{+size, urgent} State{+cursor, +limit}:
      raw = Nat.add(Nat.mul(size, size), cursor)
      +ticket = bonus(urgent, Nat.mod(raw, 1n+limit))
      Reply{ticket, State{ticket, limit}}

def outcomeAfter(reply: Reply) -> State:
  match reply:
    case Reply{_, s}:
      s

def prepend(reply: Reply, h: History) -> History:
  match h:
    case History{rs, s}:
      History{reply <> rs, s}

def walk(xs: List<&2, Request>, start: State) -> History:
  match xs:
    case Nil{}:
      History{Nil{}, start}
    case x <> rest:
      +reply = step(x, start)
      later = walk(rest, outcomeAfter(reply))
      prepend(reply, later)

def rows(h: History) -> List<&2, Reply>:
  match h:
    case History{rs, _}:
      rs

def last(h: History) -> State:
  match h:
    case History{_, s}:
      s

def join(a: History, b: History) -> History:
  match a b:
    case History{xs, _} History{ys, s}:
      History{List.append(&2, Reply, xs, ys), s}
