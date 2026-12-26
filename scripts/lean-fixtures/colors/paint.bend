import Base

type Paint is Data:
  Red{}
  Blue{}
  Gray{}
  NoneOfThese{}

def hue(+s: String) -> Paint:
  Bool.pick(Paint, String.eq(s,"red"), Red{},
    Bool.pick(Paint, String.eq(s,"blue"), Blue{},
      Bool.pick(Paint, String.eq(s,"gray"), Gray{}, NoneOfThese{})))

def vivid(p: Paint) -> Bool:
  match p:
    case Red{}: True{}
    case Blue{}: True{}
    case Gray{}: False{}
    case NoneOfThese{}: False{}
