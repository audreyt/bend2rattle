import Base

type Style is Data:
  Angle{}
  Corner{}

def around(left: String, right: String) -> String -> String:
  text => left ++ text ++ right

def transform(f: String -> String, g: String -> String, text: String) -> String:
  f(g(text))

def decorate(style: Style, text: String) -> String:
  match style:
    case Angle{}:
      transform(around("<", ">"), around("[", "]"), text)
    case Corner{}:
      transform(around("「", "」"), around("『", "』"), text)

def label(flag: Bool, text: String) -> String:
  decorate(Bool.pick(Style, flag, Angle{}, Corner{}), text)
