import Base
import ./colors.bend as C

law mixed:
  for +s: String
  for +n: U32
  for +a: {C.cold(s) == False{} : Bool}
  {n == n : U32}
