import Base

def decorate(a: String, b: String) -> String:
  String.append(a, String.append(" : ", b))

def choose(flag: Bool, yes: String, no: String) -> String:
  match flag:
    case False{}:
      no
    case True{}:
      yes

def join_text(xs: List<String>) -> String:
  match xs:
    case Nil{}:
      ""
    case h <> t:
      String.append(h, join_text(t))

def line(chars: List<String>, state: String, code: Bool) -> String:
  choose(code, decorate("case, def(+): \"臺灣\"", join_text(chars)), state)

def signature(chars: List<String>) -> String:
  join_text(chars)
