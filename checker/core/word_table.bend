import Base
import ./bin.bend as B
import ./u32_lemmas.bend as UL

# Spliced after the binary lemmas in CoreSpec.bend. Word.cmp needs the
# high bits first; a literal pattern leaves those bits free on a miss.
def wt_same(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match a b:
        case WCon{h, at} WCon{g, bt}:
          Bool.and(Cmp.is_eq(Bool.cmp(h, g)), wt_same(p, at, bt))

law wt_step:
  for h: Bool
  for g: Bool
  for t: Cmp
  {Cmp.is_eq(Word.cmp.fin(h, g, t)) == Bool.and(Cmp.is_eq(Bool.cmp(h, g)), Cmp.is_eq(t)) : Bool}
def wt_step(h, g, t):
  match h g t:
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: {==}
    case False{} True{} GT{}: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

law wt_compare:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {Cmp.is_eq(Word.cmp(n, a, b)) == wt_same(n, a, b) : Bool}
def wt_compare(n, a, b):
  match n:
    case 0n: {==}
    case 1n+p:
      match a b:
        case WCon{+h, +at} WCon{+g, +bt}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(h, g, Word.cmp(p, at, bt))),
            Bool.and(Cmp.is_eq(Bool.cmp(h, g)), Cmp.is_eq(Word.cmp(p, at, bt))),
            Bool.and(Cmp.is_eq(Bool.cmp(h, g)), wt_same(p, at, bt)),
            wt_step(h, g, Word.cmp(p, at, bt)),
            Equal.cong(Bool, Bool, t => Bool.and(Cmp.is_eq(Bool.cmp(h, g)), t),
              Cmp.is_eq(Word.cmp(p, at, bt)), wt_same(p, at, bt), wt_compare(p, at, bt)))

def wt_hit(x: U32, k: U32) -> Bool:
  match x k:
    case U32{a} U32{b}: wt_same(32n, a, b)

law wt_key:
  for +x: U32
  for +k: U32
  {wt_hit(x, k) == B.bin_is_eq(B.u32_to_bin(x), B.u32_to_bin(k)) : Bool}
def wt_key(x, k):
  match x k:
    case U32{+a} U32{+b}:
      Equal.trans(Bool, wt_same(32n, a, b), U32.is_eq(U32{a}, U32{b}),
        B.bin_is_eq(B.u32_to_bin(U32{a}), B.u32_to_bin(U32{b})),
        Equal.sym(Bool, Cmp.is_eq(Word.cmp(32n, a, b)), wt_same(32n, a, b), wt_compare(32n, a, b)),
        UL.u32_is_eq_bin(U32{a}, U32{b}))

type WordRow is Data:
  WordRow{key: U32, value: Nat}

# All result literals are Num, so p_cond chooses in Nat before val_to_bin.
def wt_bin(rows: List<&2, WordRow>, +x: U32, z: Nat) -> Nat:
  match rows:
    case Nil{}: z
    case WordRow{k, v} <> rest:
      Bool.pick(Nat, B.bin_is_eq(B.u32_to_bin(x), B.u32_to_bin(k)), v, wt_bin(rest, x, z))

def wt_bits(rows: List<&2, WordRow>, +x: U32, z: Nat) -> Nat:
  match rows:
    case Nil{}: z
    case WordRow{k, v} <> rest:
      Bool.pick(Nat, wt_hit(x, k), v, wt_bits(rest, x, z))

law wt_agree:
  for +rows: List<&2, WordRow>
  for +x: U32
  for +z: Nat
  {wt_bits(rows, x, z) == wt_bin(rows, x, z) : Nat}
def wt_agree(rows, x, z):
  match rows:
    case Nil{}: {==}
    case WordRow{+k, +v} <> +rest:
      %wt_key(x, k) : {wt_bits(WordRow{k, v} <> rest, x, z) == Bool.pick(Nat, _, v, wt_bin(rest, x, z)) : Nat}
      Equal.cong(Nat, Nat, t => Bool.pick(Nat, wt_hit(x, k), v, t),
        wt_bits(rest, x, z), wt_bin(rest, x, z), wt_agree(rest, x, z))
