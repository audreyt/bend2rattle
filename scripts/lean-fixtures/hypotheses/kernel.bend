import Base

type Mode is Data:
  Strict{}
  Relaxed{}

type Request is Data:
  Spend{mode: Mode, cost: Nat, budget: Nat}

def charge(req: Request) -> Nat & Bool:
  match req:
    case Spend{mode, +cost, +budget}:
      match mode:
        case Strict{}:
          Bool.pick(Nat & Bool, Nat.is_le(cost, budget),
            (Nat.sub(budget, cost), True{}),
            (budget, False{}))
        case Relaxed{}:
          (budget, True{})

def remaining(res: Nat & Bool) -> Nat:
  (left, ok) = res
  left

def accepted(res: Nat & Bool) -> Bool:
  (left, ok) = res
  ok
