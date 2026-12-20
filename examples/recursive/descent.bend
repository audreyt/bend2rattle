import Base

type Tree is Data:
  Leaf{}
  Fork{ l: Tree, r: Tree }

# The second argument shrinks. The first one stays unchanged.
def descend(+x: Tree, y: Tree) -> Bool:
  match x:
    case Leaf{}:
      match y:
        case Leaf{}:
          False{}
        case Fork{l, r}:
          descend(x, l)
    case Fork{a, b}:
      True{}
