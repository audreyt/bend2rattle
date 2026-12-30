import Base
import ./kernel.bend as K

def exact() -> Bool:
  String.eq(K.greet("🐍"), "臺灣 🐍")

def distinct() -> Bool:
  String.eq(K.greet(""), "臺灣 🐍")

def lookup(found: Bool, n: Nat, fallback: Nat) -> Nat:
  match found:
    case True{}:
      K.first([K.Missing{}, K.Value{n}, K.Value{42n}], fallback)
    case False{}:
      K.first([K.Missing{}], fallback)

def code_roundtrip(code: U32) -> U32:
  K.through_text(code)

def dead_chain(n: Nat) -> Nat:
  K.unused_chain(n)
