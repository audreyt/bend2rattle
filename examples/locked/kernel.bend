import Base

# One key with an existing slot. A revision number denotes a cumulative
# evidence prefix, not the text itself. Status is supplied by the desk.
type Action is Data:
  Merge{}
  Queue{}
  Ignore{}

def plan(newer: Bool, allowed: Bool, reviewed: Bool) -> Action:
  match newer:
    case False{}:
      Ignore{}
    case True{}:
      match allowed:
        case False{}:
          Queue{}
        case True{}:
          match reviewed:
            case True{}:
              Merge{}
            case False{}:
              Queue{}

def visible(a: Action, old: Nat, incoming: Nat) -> Nat:
  match a:
    case Merge{}:
      incoming
    case Queue{}:
      old
    case Ignore{}:
      old

def pending(a: Action, already: Bool) -> Bool:
  match a:
    case Merge{}:
      False{}
    case Queue{}:
      True{}
    case Ignore{}:
      already

type EditStep is Data:
  Unrelated{}
  More{revision: Nat}

def locked(xs: List<&2, EditStep>, queued: Bool) -> Bool:
  match xs:
    case Nil{}:
      queued
    case Con{Unrelated{}, tail}:
      locked(tail, pending(plan(False{}, False{}, False{}), queued))
    case Con{More{_}, tail}:
      locked(tail, pending(plan(True{}, False{}, True{}), queued))
