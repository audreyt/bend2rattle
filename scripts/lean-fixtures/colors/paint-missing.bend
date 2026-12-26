import Base
import ./paint.bend as P

law muted:
  for +s: String
  for +a: {String.eq(s,"red") == False{} : Bool}
  {P.vivid(P.hue(s)) == False{} : Bool}
