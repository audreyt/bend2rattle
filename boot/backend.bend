import Base

type Gate is Data:
  Both{}
  EitherBit{}
  Invert{}

type Inst is Data:
  Negate{}
  Disjoin{}
  Conjoin{}

def lower(g: Gate) -> Inst:
  match g:
    case Both{}:
      Conjoin{}
    case EitherBit{}:
      Disjoin{}
    case Invert{}:
      Negate{}

def source(g: Gate, x: Bool, y: Bool) -> Bool:
  match g:
    case Both{}:
      Bool.and(x, y)
    case EitherBit{}:
      Bool.or(x, y)
    case Invert{}:
      Bool.not(x)

def target(i: Inst, x: Bool, y: Bool) -> Bool:
  match i:
    case Negate{}:
      Bool.pick(Bool, x, False{}, True{})
    case Disjoin{}:
      Bool.pick(Bool, x, True{}, y)
    case Conjoin{}:
      Bool.pick(Bool, x, y, False{})

# The evaluator and the renderer share the same higher-order translation.
# Both the input and output types disappear during specialization.
def translate(-A: Type, -B: Type, select: Gate -> Inst, action: Inst -> A -> A -> B, g: Gate, x: A, y: A) -> B:
  action(select(g), x, y)

def compiled(g: Gate, x: Bool, y: Bool) -> Bool:
  translate(Bool, Bool, lower, target, g, x, y)

def render(i: Inst, x: String, y: String) -> String:
  match i:
    case Negate{}:
      "(!" ++ x ++ ")"
    case Disjoin{}:
      "(" ++ x ++ " || " ++ y ++ ")"
    case Conjoin{}:
      "(" ++ x ++ " && " ++ y ++ ")"

def gate(g: Gate, x: String, y: String) -> String:
  translate(String, String, lower, render, g, x, y)

type Form is Data:
  Own{}
  Borrow{}
  AppendText{}
  LogicAnd{}
  LogicOr{}
  LogicNot{}
  Pick{}
  Qualified{}
  Args{}
  Invoke{}
  Arm{}
  Cases{}
  Inspect{}
  Param{}
  RefText{}
  RefValue{}
  Space{}
  Signature{}
  Contract{}
  Definition{}
  Variant{}
  Ghost{}
  EnumDecl{}
  ModelDecl{}
  Prelude{}
  Section{}
  SPrelude{}
  SLit{}
  SType{}
  SVariant{}
  SArrow{}
  SDecl{}
  SEq{}
  SLits{}
  SApply{}
  SAnd{}
  SOr{}
  SNot{}
  SAppend{}
  SCond{}
  SArm{}
  SArms{}
  SMatch{}
  SpecName{}
  Current{}
  EqualTo{}
  Ensures{}

def emit(form: Form, +a: String, +b: String, +c: String, +pad: String) -> String:
  match form:
    case Own{}:
      "String::from(" ++ a ++ ")"
    case Borrow{}:
      "(" ++ a ++ ").as_str()"
    case AppendText{}:
      "{\n" ++ pad ++ "    let mut s = " ++ a ++ ".clone();\n" ++ pad ++ "    s.push_str(" ++ b ++ ".as_str());\n" ++ pad ++ "    s\n" ++ pad ++ "}"
    case LogicAnd{}:
      gate(Both{}, a, b)
    case LogicOr{}:
      gate(EitherBit{}, a, b)
    case LogicNot{}:
      gate(Invert{}, a, "")
    case Pick{}:
      "if " ++ a ++ " {\n" ++ pad ++ "    " ++ b ++ "\n" ++ pad ++ "} else {\n" ++ pad ++ "    " ++ c ++ "\n" ++ pad ++ "}"
    case Qualified{}:
      a ++ "::" ++ b
    case Args{}:
      a ++ ", " ++ b
    case Invoke{}:
      a ++ "(" ++ b ++ ")"
    case Arm{}:
      pad ++ "    " ++ a ++ " => " ++ b ++ ","
    case Cases{}:
      a ++ "\n" ++ b
    case Inspect{}:
      "match " ++ a ++ " {\n" ++ b ++ "\n" ++ pad ++ "}"
    case Param{}:
      a ++ ": " ++ b
    case RefText{}:
      "(" ++ a ++ ".now)"
    case RefValue{}:
      "(" ++ a ++ ")"
    case Space{}:
      a ++ " " ++ b
    case Signature{}:
      "#[total]\npub fn " ++ a ++ "(" ++ b ++ ") -> " ++ c
    case Contract{}:
      "    ensures def_eq { result ≡ specs." ++ a ++ " " ++ b ++ " }"
    case Definition{}:
      a ++ "\n" ++ b ++ "\n{\n    " ++ c ++ "\n}\n"
    case Variant{}:
      "    " ++ a ++ ","
    case Ghost{}:
      "    ghost " ++ a ++ " = { specs." ++ a ++ " };"
    case EnumDecl{}:
      "#[derive(Clone, Copy)]\npub enum " ++ a ++ " {\n" ++ b ++ "\n}\n"
    case ModelDecl{}:
      "impl Model for " ++ a ++ " {\n    ghost Value = { specs." ++ a ++ " };\n" ++ b ++ "\n}\n"
    case Prelude{}:
      "use core::marker::Model;\n"
    case Section{}:
      a ++ "\n" ++ b
    case SPrelude{}:
      "from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌\nfrom Rattle.core.specs.Traits.Cmp use text_eq\nfrom std.List use ◌++◌\n\nabbrev pub str_eq : List ℕ → List ℕ → Bool\nstr_eq a b = text_eq a b\n\nabbrev pub str_is_empty : List ℕ → Bool\nstr_is_empty [] = true\nstr_is_empty (_ ∷ _) = false\n"
    case SLit{}:
      "abbrev pub " ++ a ++ " : List ℕ\n" ++ a ++ " = [ " ++ b ++ " ]"
    case SType{}:
      "pub data " ++ a ++ " : Type 0 where\n" ++ b ++ "\n"
    case SVariant{}:
      "  " ++ a ++ " : " ++ b
    case SArrow{}:
      a ++ " → " ++ b
    case SDecl{}:
      "abbrev pub " ++ a ++ " : " ++ b ++ "\n" ++ a ++ " " ++ c ++ "\n"
    case SEq{}:
      a ++ " = " ++ b
    case SLits{}:
      a ++ "\n"
    case SApply{}:
      "(" ++ a ++ " " ++ b ++ ")"
    case SAnd{}:
      "((" ++ a ++ ") && (" ++ b ++ "))"
    case SOr{}:
      "((" ++ a ++ ") || (" ++ b ++ "))"
    case SNot{}:
      "(not (" ++ a ++ "))"
    case SAppend{}:
      "((" ++ a ++ ") ++ (" ++ b ++ "))"
    case SCond{}:
      "(cond (" ++ a ++ ") (" ++ b ++ ") (" ++ c ++ "))"
    case SArm{}:
      a ++ " ↦ " ++ b
    case SArms{}:
      a ++ " | " ++ b
    case SMatch{}:
      "(elim (" ++ a ++ ") [ " ++ b ++ " ])"
    case SpecName{}:
      "specs." ++ a
    case Current{}:
      a ++ ".now"
    case EqualTo{}:
      "(" ++ a ++ " ≡ " ++ b ++ ")"
    case Ensures{}:
      "    ensures " ++ a ++ " { " ++ b ++ " }"
