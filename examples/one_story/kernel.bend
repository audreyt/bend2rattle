import Base

# One already occupied story slot, one key, newest patch first.
type Trace is Data:
  Start{}
  Update{revision: Nat, prior: Trace}
  Other{prior: Trace}

def slots(t: Trace, +append: Bool) -> Nat:
  match t:
    case Start{}:
      1n
    case Update{_, prior}:
      n = slots(prior, append)
      Bool.pick(Nat, append, 1n+n, 1n)
    case Other{prior}:
      slots(prior, append)

def latest(t: Trace) -> Nat:
  match t:
    case Start{}:
      0n
    case Update{revision, _}:
      revision
    case Other{prior}:
      latest(prior)
