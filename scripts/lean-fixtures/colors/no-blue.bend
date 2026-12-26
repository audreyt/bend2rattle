import Base
import ./colors.bend as C

law unknown:
  for +s: String
  for +a: {String.eq(s, "red") == False{} : Bool}
  {C.hue(s) == C.Other{} : C.Hue}
