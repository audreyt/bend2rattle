import Base

def begins(s: String, p: String) -> Bool:
  String.starts_with(s, p)

def marked(s: String) -> Bool:
  String.starts_with(s, "水🦀\n\0")

def fits(p: String) -> Bool:
  String.starts_with("ab\0cd", p)

def literal() -> Bool:
  String.starts_with("a\\u0000", "a\0")

def proper(+s: String, +p: String) -> Bool:
  Bool.pick(Bool, begins(p, s), False{}, String.starts_with(s, p))
