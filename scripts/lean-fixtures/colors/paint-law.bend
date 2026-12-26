import Base
import ./paint.bend as P

law muted:
  for +s: String
  for +a: {String.eq(s,"red") == False{} : Bool}
  for +b: {String.eq(s,"blue") == False{} : Bool}
  {P.vivid(P.hue(s)) == False{} : Bool}
