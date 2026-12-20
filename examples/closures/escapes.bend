import Base

def external_escape(f: Bool -> Bool, x: Bool) -> Bool:
  Bool.not(f(x))
