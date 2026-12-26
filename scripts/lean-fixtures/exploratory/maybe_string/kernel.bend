import Base

def unwrap_or(m: Maybe<&2, Nat>, fallback: Nat) -> Nat:
  match m:
    case None{}:
      fallback
    case Some{v}:
      v

def same_tag(a: String, b: String) -> Bool:
  String.eq(a, b)
