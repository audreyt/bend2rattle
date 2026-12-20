import Base

type Tree is Data:
  Leaf{}
  Fork{ l: Tree, r: Tree }

def first(xs: List<&2, Tree>) -> Maybe<&2, Tree>:
  List.head(&2, Tree, xs)
