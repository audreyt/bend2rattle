import Base
import ./bin.bend as B
import ./bin_lemmas.bend as BL
import ./word_lemmas.bend as WL
import ./u32_lemmas.bend as UL

# What the operations of bin.bend mean. A binary number stands for the Nat that `bin_to_nat`
# reads from it, with the lowest bit first. The first two laws say how. Whoever trusts the
# laws of this file does not have to read bin.bend. Bend proves each of them from the lemmas.

def number(bit: Bool, +n: Nat) -> Nat:
  Bool.pick(Nat, bit, 1n+Nat.double(n), Nat.double(n))
def digits(s: String, n: Nat) -> Nat:
  match s:
    case SNil{}: n
    case SCon{Chr{c}, r}: digits(r, Nat.add(Nat.mul(n, 10n), Nat.sub(U32.to_nat(c), 48n)))

# --- Reading and writing ---

law no_bits:
  {B.bin_to_nat(B.BNil{}) == 0n : Nat}
def no_bits():
  {==}

law lowest_bit:
  for bit: Bool
  for t: B.Bin
  {B.bin_to_nat(B.BCon{bit, t}) == number(bit, B.bin_to_nat(t)) : Nat}
def lowest_bit(bit, t):
  match bit:
    case True{}: {==}
    case False{}: {==}

law from_nat:
  for +n: Nat
  {B.bin_to_nat(B.nat_to_bin(n)) == n : Nat}
def from_nat(n):
  BL.bin_to_nat_nat_to_bin(n)

law small:
  {[B.bin_to_nat(B.bin_zero()), B.bin_to_nat(B.bin_one()), B.bin_to_nat(B.bin_two())] == [0n, 1n, 2n] : List<&2, Nat>}
def small():
  {==}

law doubled:
  for b: B.Bin
  {B.bin_to_nat(B.bin_shl1(b)) == Nat.double(B.bin_to_nat(b)) : Nat}
def doubled(b):
  BL.bin_to_nat_cons(False{}, b)

# --- Arithmetic ---

law add:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_add(a, b)) == Nat.add(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def add(a, b):
  BL.bin_to_nat_add(a, b)

law sub:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_sub(a, b)) == Nat.sub(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def sub(a, b):
  BL.bin_to_nat_sub(a, b)

law mul:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_mul(a, b)) == Nat.mul(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def mul(a, b):
  BL.bin_to_nat_mul(a, b)

law div:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_div(a, b)) == Nat.div(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def div(a, b):
  BL.bin_to_nat_div(a, b)

law mod:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_mod(a, b)) == Nat.mod(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def mod(a, b):
  BL.bin_to_nat_mod(a, b)

law pow:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_pow(a, b)) == Nat.pow(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def pow(a, b):
  BL.bin_to_nat_pow(a, b)

law pow_nat:
  for +a: B.Bin
  for +n: Nat
  {B.bin_to_nat(B.bin_pow_nat(a, n)) == Nat.pow(B.bin_to_nat(a), n) : Nat}
def pow_nat(a, n):
  BL.bin_to_nat_pow_nat(a, n)

law pow2:
  for +n: Nat
  {B.bin_to_nat(B.bin_pow2(n)) == Nat.pow(2n, n) : Nat}
def pow2(n):
  BL.bin_to_nat_pow2(n)

# --- Comparison ---

law lt:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_is_lt(a, b) == Nat.is_lt(B.bin_to_nat(a), B.bin_to_nat(b)) : Bool}
def lt(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), B.bin_cmp(a, b), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)), BL.bin_cmp_to_nat(a, b))

law le:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_is_le(a, b) == Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(b)) : Bool}
def le(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_le(c), B.bin_cmp(a, b), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)), BL.bin_cmp_to_nat(a, b))

law eq:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_is_eq(a, b) == Nat.is_eq(B.bin_to_nat(a), B.bin_to_nat(b)) : Bool}
def eq(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), B.bin_cmp(a, b), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)), BL.bin_cmp_to_nat(a, b))

law min:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_min(a, b)) == Nat.min(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def min(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_min(a, b)), Bool.pick(Nat, B.bin_is_le(a, b), B.bin_to_nat(a), B.bin_to_nat(b)), Nat.min(B.bin_to_nat(a), B.bin_to_nat(b)),
    BL.bool_pick_cong(B.Bin, Nat, z => B.bin_to_nat(z), B.bin_is_le(a, b), a, b),
    Equal.trans(Nat, Bool.pick(Nat, B.bin_is_le(a, b), B.bin_to_nat(a), B.bin_to_nat(b)), Bool.pick(Nat, Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_to_nat(a), B.bin_to_nat(b)), Nat.min(B.bin_to_nat(a), B.bin_to_nat(b)),
      Equal.cong(Bool, Nat, c => Bool.pick(Nat, c, B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_is_le(a, b), Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(b)), le(a, b)),
      Equal.sym(Nat, Nat.min(B.bin_to_nat(a), B.bin_to_nat(b)), Bool.pick(Nat, Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_to_nat(a), B.bin_to_nat(b)), BL.nat_min_pick(B.bin_to_nat(a), B.bin_to_nat(b)))))

law max:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_max(a, b)) == Nat.max(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def max(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_max(a, b)), Bool.pick(Nat, B.bin_is_le(a, b), B.bin_to_nat(b), B.bin_to_nat(a)), Nat.max(B.bin_to_nat(a), B.bin_to_nat(b)),
    BL.bool_pick_cong(B.Bin, Nat, z => B.bin_to_nat(z), B.bin_is_le(a, b), b, a),
    Equal.trans(Nat, Bool.pick(Nat, B.bin_is_le(a, b), B.bin_to_nat(b), B.bin_to_nat(a)), Bool.pick(Nat, Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_to_nat(b), B.bin_to_nat(a)), Nat.max(B.bin_to_nat(a), B.bin_to_nat(b)),
      Equal.cong(Bool, Nat, c => Bool.pick(Nat, c, B.bin_to_nat(b), B.bin_to_nat(a)), B.bin_is_le(a, b), Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(b)), le(a, b)),
      Equal.sym(Nat, Nat.max(B.bin_to_nat(a), B.bin_to_nat(b)), Bool.pick(Nat, Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_to_nat(b), B.bin_to_nat(a)), BL.nat_max_pick(B.bin_to_nat(a), B.bin_to_nat(b)))))

law fits_u64:
  for b: B.Bin
  for n: Nat
  {[B.fits_u64_bin(b), B.fits_u64(n)] == [B.bin_is_lt(b, B.bin_pow2(64n)), B.bin_is_lt(B.nat_to_bin(n), B.bin_pow2(64n))] : List<&2, Bool>}
def fits_u64(b, n):
  {==}

# --- Bit by bit ---

law and_bits:
  for x: Bool
  for s: B.Bin
  for y: Bool
  for t: B.Bin
  {B.bin_to_nat(B.bin_and(B.BCon{x, s}, B.BCon{y, t})) == number(Bool.and(x, y), B.bin_to_nat(B.bin_and(s, t))) : Nat}
def and_bits(x, s, y, t):
  BL.bin_to_nat_cons(Bool.and(x, y), B.bin_and(s, t))

law and_no_more:
  for a: B.Bin
  {[B.bin_and(a, B.BNil{}), B.bin_and(B.BNil{}, a)] == [B.BNil{}, B.BNil{}] : List<&2, B.Bin>}
def and_no_more(a):
  match a:
    case B.BNil{}: {==}
    case B.BCon{_, _}: {==}

law or_bits:
  for x: Bool
  for s: B.Bin
  for y: Bool
  for t: B.Bin
  {B.bin_to_nat(B.bin_or(B.BCon{x, s}, B.BCon{y, t})) == number(Bool.or(x, y), B.bin_to_nat(B.bin_or(s, t))) : Nat}
def or_bits(x, s, y, t):
  BL.bin_to_nat_cons(Bool.or(x, y), B.bin_or(s, t))

law or_no_more:
  for a: B.Bin
  {[B.bin_or(a, B.BNil{}), B.bin_or(B.BNil{}, a)] == [a, a] : List<&2, B.Bin>}
def or_no_more(a):
  match a:
    case B.BNil{}: {==}
    case B.BCon{_, _}: {==}

law xor_bits:
  for x: Bool
  for s: B.Bin
  for y: Bool
  for t: B.Bin
  {B.bin_to_nat(B.bin_xor(B.BCon{x, s}, B.BCon{y, t})) == number(Bool.xor(x, y), B.bin_to_nat(B.bin_xor(s, t))) : Nat}
def xor_bits(x, s, y, t):
  BL.bin_to_nat_cons(Bool.xor(x, y), B.bin_xor(s, t))

law xor_no_more:
  for a: B.Bin
  {[B.bin_xor(a, B.BNil{}), B.bin_xor(B.BNil{}, a)] == [a, a] : List<&2, B.Bin>}
def xor_no_more(a):
  match a:
    case B.BNil{}: {==}
    case B.BCon{_, _}: {==}

# --- Words, U32 and Char: the same number, and only the low bits on the way back ---

law word:
  for +n: Nat
  for +w: Word(n)
  {B.bin_to_nat(B.word_to_bin(n, w)) == Word.to_nat(n, w) : Nat}
def word(n, w):
  Equal.sym(Nat, Word.to_nat(n, w), B.bin_to_nat(B.word_to_bin(n, w)), WL.word_to_nat_eq_bin_to_nat(n, w))

law word_back:
  for +n: Nat
  for +b: B.Bin
  {B.word_to_bin(n, B.word_from_bin(n, b)) == B.bin_mod(b, B.bin_pow2(n)) : B.Bin}
def word_back(n, b):
  WL.bin_mod_pow2(n, b)

law u32:
  for x: U32
  {B.bin_to_nat(B.u32_to_bin(x)) == U32.to_nat(x) : Nat}
def u32(x):
  match x:
    case U32{+w}: Equal.sym(Nat, U32.to_nat(U32{w}), B.bin_to_nat(B.u32_to_bin(U32{w})), UL.u32_to_nat_bin(U32{w}))

law u32_back:
  for +b: B.Bin
  {B.u32_to_bin(B.u32_from_bin(b)) == B.bin_mod(b, B.bin_pow2(32n)) : B.Bin}
def u32_back(b):
  WL.bin_mod_pow2(32n, b)

law char:
  for u: U32
  {B.char_to_bin(Chr{u}) == B.u32_to_bin(u) : B.Bin}
def char(u):
  {==}

law char_back:
  for b: B.Bin
  {B.char_from_bin(b) == Chr{B.u32_from_bin(b)} : Char}
def char_back(b):
  {==}

# --- Decimal numbers ---

law decimal_from:
  for s: String
  for +b: B.Bin
  {B.bin_to_nat(B.dec_to_bin_go(s, b)) == digits(s, B.bin_to_nat(b)) : Nat}
def decimal_from(s, b):
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +r}:
      +d = B.bin_sub(B.u32_to_bin(c), B.u32_to_bin(48))
      +next = B.bin_add(B.bin_mul10(b), d)
      Equal.trans(Nat, B.bin_to_nat(B.dec_to_bin_go(r, next)), digits(r, B.bin_to_nat(next)), digits(r, Nat.add(Nat.mul(B.bin_to_nat(b), 10n), Nat.sub(U32.to_nat(c), 48n))),
        decimal_from(r, next),
        Equal.cong(Nat, Nat, z => digits(r, z), B.bin_to_nat(next), Nat.add(Nat.mul(B.bin_to_nat(b), 10n), Nat.sub(U32.to_nat(c), 48n)), UL.bin_one_more_digit(b, c)))

law decimal:
  for s: String
  {B.bin_to_nat(B.dec_to_bin(s)) == digits(s, 0n) : Nat}
def decimal(s):
  decimal_from(s, B.BNil{})
