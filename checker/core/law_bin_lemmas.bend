# Spliced after law_numeral_lemmas. Compare all the bits, not the result
# of narrowing the decimal to a word. This also excludes x + 2^32.
law law_word_exact:
  for +s: String
  for +x: U32
  for bits: {B.dec_to_bin(s) == B.u32_to_bin(x) : B.Bin}
  {digits(s, 0n) == U32.to_nat(x) : Nat}
def law_word_exact(s, x, bits):
  law_decimal_value(s, U32.to_nat(x),
    Equal.trans(Nat, B.bin_to_nat(B.dec_to_bin(s)), B.bin_to_nat(B.u32_to_bin(x)), U32.to_nat(x),
      Equal.cong(B.Bin, Nat, b => B.bin_to_nat(b), B.dec_to_bin(s), B.u32_to_bin(x), bits),
      BS.u32(x)))

def law_word_entry(+s: String, +x: U32, bits: {B.dec_to_bin(s) == B.u32_to_bin(x) : B.Bin}) -> LawWord:
  LawWord{s, x, law_word_exact(s, x, bits)}

# The only order primitive on word slots is native ltb on the encodings.
law law_word_lt:
  for +x: U32
  for +y: U32
  {U32.is_lt(x, y) == Nat.is_lt(U32.to_nat(x), U32.to_nat(y)) : Bool}
def law_word_lt(x, y):
  match x y:
    case U32{+a} U32{+b}:
      %BS.u32(U32{a}) : {U32.is_lt(U32{a}, U32{b}) == Nat.is_lt(_, U32.to_nat(U32{b})) : Bool}
      %BS.u32(U32{b}) : {U32.is_lt(U32{a}, U32{b}) == Nat.is_lt(B.bin_to_nat(B.u32_to_bin(U32{a})), _) : Bool}
      Equal.trans(Bool, U32.is_lt(U32{a}, U32{b}), B.bin_is_lt(B.word_to_bin(32n, a), B.word_to_bin(32n, b)),
        Nat.is_lt(B.bin_to_nat(B.word_to_bin(32n, a)), B.bin_to_nat(B.word_to_bin(32n, b))),
        Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(32n, a, b),
          B.bin_cmp(B.word_to_bin(32n, a), B.word_to_bin(32n, b)), WL.word_cmp_bin(32n, a, b)),
        BS.lt(B.word_to_bin(32n, a), B.word_to_bin(32n, b)))

def law_bound(n: Nat) -> Type:
  {B.bin_is_le(B.nat_to_bin(n), B.dec_to_bin("4294967295")) == True{} : Bool}

law word_limit:
  for +x: U32
  law_bound(U32.to_nat(x))
def word_limit(x):
  match x:
    case U32{+w}:
      %WL.word_to_bin_eq_nat_to_bin(32n, w) : {B.bin_is_le(_, B.dec_to_bin("4294967295")) == True{} : Bool}
      LL.lim_u32_le_max(U32{w})

law word_decode_encode:
  for +x: U32
  {B.u32_from_bin(B.nat_to_bin(U32.to_nat(x))) == x : U32}
def word_decode_encode(x):
  match x:
    case U32{+w}:
      %WL.word_to_bin_eq_nat_to_bin(32n, w) : {B.u32_from_bin(_) == U32{w} : U32}
      %WL.word_from_to_bin(32n, w) : {B.u32_from_bin(B.word_to_bin(32n, w)) == U32{_} : U32}
      {==}

# Reverse direction: division has quotient zero only under the guard.
law law_remainder:
  for +b: B.Bin
  for +m: B.Bin
  for +d: B.Bin
  for step: {B.bin_add(B.bin_one(), m) == d : B.Bin}
  for nz: {B.bin_is_zero(d) == False{} : Bool}
  for can: {B.bin_is_canon(b) == True{} : Bool}
  for h: {B.bin_is_le(b, m) == True{} : Bool}
  {b == B.bin_mod(b, d) : B.Bin}
def law_remainder(b, m, d, step, nz, can, h):
  le = Equal.trans(Bool, Nat.is_le(B.bin_to_nat(b), B.bin_to_nat(m)), B.bin_is_le(b, m), True{},
    Equal.sym(Bool, B.bin_is_le(b, m), Nat.is_le(B.bin_to_nat(b), B.bin_to_nat(m)), BS.le(b, m)), h)
  next = Equal.trans(Nat, B.bin_to_nat(d), B.bin_to_nat(B.bin_add(B.bin_one(), m)), 1n+B.bin_to_nat(m),
    Equal.cong(B.Bin, Nat, z => B.bin_to_nat(z), d, B.bin_add(B.bin_one(), m),
      Equal.sym(B.Bin, B.bin_add(B.bin_one(), m), d, step)), BS.add(B.bin_one(), m))
  lt = Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(b), B.bin_to_nat(d)), Nat.is_lt(B.bin_to_nat(b), 1n+B.bin_to_nat(m)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(B.bin_to_nat(b), z), B.bin_to_nat(d), 1n+B.bin_to_nat(m), next),
    BL.nat_lt_succ_of_le(B.bin_to_nat(b), B.bin_to_nat(m), le))
  eq = Equal.cong(Nat, Nat, z => Nat.add(z, B.bin_to_nat(b)), Nat.mul(B.bin_to_nat(d), 0n), 0n, BL.nat_mul_zero_r(B.bin_to_nat(d)))
  WL.bin_mod_by_spec_nonzero(b, d, B.BNil{}, b, nz, can, BL.DivOk{eq, lt})

law word_decode_exact:
  for +n: Nat
  for h: law_bound(n)
  {U32.to_nat(B.u32_from_bin(B.nat_to_bin(n))) == n : Nat}
def word_decode_exact(n, h):
  +b = B.nat_to_bin(n)
  rem = law_remainder(b, B.dec_to_bin("4294967295"), B.bin_pow2(32n), {==}, {==}, BL.nat_to_bin_canon(n), h)
  %BS.from_nat(n) : {U32.to_nat(B.u32_from_bin(B.nat_to_bin(n))) == _ : Nat}
  %BS.u32(B.u32_from_bin(b)) : {_ == B.bin_to_nat(B.nat_to_bin(n)) : Nat}
  Equal.cong(B.Bin, Nat, z => B.bin_to_nat(z), B.u32_to_bin(B.u32_from_bin(b)), b,
    Equal.trans(B.Bin, B.u32_to_bin(B.u32_from_bin(b)), B.bin_mod(b, B.bin_pow2(32n)), b,
      BS.u32_back(b), Equal.sym(B.Bin, b, B.bin_mod(b, B.bin_pow2(32n)), rem)))

law char_decode_exact:
  for +n: Nat
  for h: law_bound(n)
  {U32.to_nat(Char.to_u32(B.char_from_bin(B.nat_to_bin(n)))) == n : Nat}
def char_decode_exact(n, h):
  word_decode_exact(n, h)

# Transport the entire remaining telescope, including user premises.
law on_word:
  for +x: U32
  for -P: @-w: U32 -> Type
  for all: @n: Nat -> @-h: law_bound(n) -> P(B.u32_from_bin(B.nat_to_bin(n)))
  P(x)
def on_word(x, P, all):
  %word_decode_encode(x) : P(_)
  all(U32.to_nat(x), word_limit(x))

law on_char:
  for c: Char
  for -P: @-v: Char -> Type
  for all: @n: Nat -> @-h: law_bound(n) -> P(B.char_from_bin(B.nat_to_bin(n)))
  P(c)
def on_char(c, P, all):
  match c:
    case Chr{x}: on_word(x, w => P(Chr{w}), all)
