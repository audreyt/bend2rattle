import Base

def capture(f: Bool -> Bool) -> Bool -> Bool:
  x => Bool.not(f(x))
