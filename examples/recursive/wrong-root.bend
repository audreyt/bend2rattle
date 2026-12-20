import Base

type Tree is Data:
  Leaf{}
  Fork{ l: Tree, r: Tree }

def descend(x: Tree, y: Tree) -> Bool:
  match y:
    case Leaf{}:
      False{}
    case Fork{l, r}:
      descend(x, l)
