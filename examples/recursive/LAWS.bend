import Base
import ./kernel.bend as K

law lowers:
  for g: K.Gate
  for +x: K.Code
  for +y: K.Code
  {K.execute(K.lower(g, x, y)) == K.source(g, K.execute(x), K.execute(y)) : Bool}

law tree_preservation:
  for +e: K.Expr
  {K.execute(K.compile(e)) == K.eval(e) : Bool}
