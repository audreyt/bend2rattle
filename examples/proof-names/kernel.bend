import Base

def longest(s: String, run: Bool) -> Bool:
  match s:
    case SNil{}:
      run
    case SCon{h, t}:
      longest(t, Bool.not(run))
