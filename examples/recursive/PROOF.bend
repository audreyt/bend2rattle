import Base
import ./kernel.bend as K
import ./LAWS.bend as L

def L.lowers(g, x, y):
  match g:
    case K.Both{}:
      {==}
    case K.EitherBit{}:
      {==}
    case K.Invert{}:
      {==}

def L.tree_preservation(e):
  match e:
    case K.Bit{x}:
      {==}
    case K.Apply{g, l, r}:
      %L.tree_preservation(l) : {K.execute(K.compile(K.Apply{g, l, r})) == K.source(g, _, K.eval(r)) : Bool}
      %L.tree_preservation(r) : {K.execute(K.compile(K.Apply{g, l, r})) == K.source(g, K.execute(K.compile(l)), _) : Bool}
      L.lowers(g, K.compile(l), K.compile(r))
