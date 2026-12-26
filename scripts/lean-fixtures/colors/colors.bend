import Base

type Hue is Data:
  Red{}
  Blue{}
  Other{}

def hue(+s: String) -> Hue:
  Bool.pick(Hue, String.eq(s, "red"), Red{}, Bool.pick(Hue, String.eq(s, "blue"), Blue{}, Other{}))

def cold(+s: String) -> Bool:
  Bool.pick(Bool, String.eq(s, "red"), False{}, Bool.pick(Bool, String.eq(s, "blue"), True{}, False{}))
