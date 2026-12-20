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

law emit_and:
  for x: String
  for y: String
  for z: String
  for pad: String
  {B.emit(B.LogicAnd{}, x, y, z, pad) == B.gate(B.Both{}, x, y) : String}

law emit_or:
  for x: String
  for y: String
  for z: String
  for pad: String
  {B.emit(B.LogicOr{}, x, y, z, pad) == B.gate(B.EitherBit{}, x, y) : String}

law emit_not:
  for x: String
  for y: String
  for z: String
  for pad: String
  {B.emit(B.LogicNot{}, x, y, z, pad) == B.gate(B.Invert{}, x, "") : String}

law emit_ensures:
  for name: String
  for proposition: String
  for z: String
  for pad: String
  {B.emit(B.Ensures{}, name, proposition, z, pad) == "    ensures " ++ name ++ " { " ++ proposition ++ " }" : String}
