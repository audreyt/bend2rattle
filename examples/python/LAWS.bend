import Base
import ./kernel.bend as K

law keep_unicode:
  {K.greet("🐍") == "臺灣 🐍" : String}

law use_fallback:
  for fallback: Nat
  {K.first(Nil{}, fallback) == fallback : Nat}

law keep_first:
  for value: Nat
  for rest: List<&2, K.Entry>
  for fallback: Nat
  {K.first(K.Value{value} <> rest, fallback) == value : Nat}

law skip_missing:
  for rest: List<&2, K.Entry>
  for fallback: Nat
  {K.first(K.Missing{} <> rest, fallback) == K.first(rest, fallback) : Nat}

law preserve_code_inside_text:
  for code: U32
  {K.through_text(code) == code : U32}

law ignore_unused_chain:
  for n: Nat
  {K.unused_chain(n) == 9n : Nat}
