import Base
import ./backend.bend as B

law preserves:
  for g: B.Gate
  for x: Bool
  for y: Bool
  {B.compiled(g, x, y) == B.source(g, x, y) : Bool}

law and_text:
  for x: String
  for y: String
  {B.gate(B.Both{}, x, y) == "(" ++ x ++ " && " ++ y ++ ")" : String}

law or_text:
  for x: String
  for y: String
  {B.gate(B.EitherBit{}, x, y) == "(" ++ x ++ " || " ++ y ++ ")" : String}

law not_text:
  for x: String
  for y: String
  {B.gate(B.Invert{}, x, y) == "(!" ++ x ++ ")" : String}
