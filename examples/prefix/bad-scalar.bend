import Base

def bad(s: String) -> Bool:
  String.starts_with(s, "\u{d800}")
