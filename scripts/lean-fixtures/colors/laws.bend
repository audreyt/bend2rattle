import Base
import ./colors.bend as C

law known:
  {C.hue("red") == C.Red{} : C.Hue}

law exact:
  {C.cold("Blue") == False{} : Bool}

law unknown:
  for +s: String
  for +a: {String.eq(s, "red") == False{} : Bool}
  for +b: {String.eq(s, "blue") == False{} : Bool}
  {C.hue(s) == C.Other{} : C.Hue}
