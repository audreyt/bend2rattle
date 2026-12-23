import Base

# Canonical little-endian binary naturals (LSB first, no trailing False{}).
# Avoids unary Nat expansion on constants such as 2^32 and 2^64.
type Bin is Data:
  BNil{}
  BCon{bit: Bool, tail: Bin}

def bin_zero() -> Bin:
  BNil{}

def bin_one() -> Bin:
  BCon{True{}, BNil{}}

def bin_two() -> Bin:
  BCon{False{}, BCon{True{}, BNil{}}}

# Smart constructor preserving canonical form (no trailing False{}).
def bin_cons(bit: Bool, t: Bin) -> Bin:
  match bit t:
    case False{} BNil{}: BNil{}
    case False{} BCon{h, r}: BCon{False{}, BCon{h, r}}
    case True{} r: BCon{True{}, r}

def bin_canon(b: Bin) -> Bin:
  match b:
    case BNil{}: BNil{}
    case BCon{h, t}: bin_cons(h, bin_canon(t))

def bin_is_canon(b: Bin) -> Bool:
  match b:
    case BNil{}: True{}
    case BCon{False{}, BNil{}}: False{}
    case BCon{_, t}: bin_is_canon(t)

def bin_is_zero(b: Bin) -> Bool:
  match b:
    case BNil{}: True{}
    case BCon{False{}, t}: bin_is_zero(t)
    case BCon{True{}, _}: False{}

# Shifts by one bit and by n bits.
def bin_shl1(b: Bin) -> Bin:
  bin_cons(False{}, b)

def bin_shr1(b: Bin) -> Bin:
  match b:
    case BNil{}: BNil{}
    case BCon{_, t}: t

def bin_shl(b: Bin, n: Nat) -> Bin:
  match n:
    case 0n: b
    case 1n+p: bin_shl1(bin_shl(b, p))

def bin_shr(b: Bin, n: Nat) -> Bin:
  match n:
    case 0n: b
    case 1n+p: bin_shr1(bin_shr(b, p))

# Successor and addition.
def bin_inc(b: Bin) -> Bin:
  match b:
    case BNil{}: BCon{True{}, BNil{}}
    case BCon{False{}, t}: BCon{True{}, t}
    case BCon{True{}, t}: BCon{False{}, bin_inc(t)}

def bin_pair_con(sk: Bool & Bool, f: Bool -> Bin) -> Bin:
  (s, k) = sk
  bin_cons(s, f(k))

def bin_adc(a: Bin, b: Bin, c: Bool) -> Bin:
  match a b c:
    case BNil{} BNil{} False{}: BNil{}
    case BNil{} BNil{} True{}: BCon{True{}, BNil{}}
    case BNil{} BCon{bb, bt} False{}: bin_cons(bb, bt)
    case BNil{} BCon{bb, bt} True{}: bin_inc(BCon{bb, bt})
    case BCon{ab, at} BNil{} False{}: bin_cons(ab, at)
    case BCon{ab, at} BNil{} True{}: bin_inc(BCon{ab, at})
    case BCon{ab, at} BCon{bb, bt} carry:
      bin_pair_con(Bool.full_add(ab, bb, carry), k => bin_adc(at, bt, k))

def bin_add(a: Bin, b: Bin) -> Bin:
  bin_adc(a, b, False{})

# Comparison, equality, order, min, max (invariant under trailing False{}).
def bin_cmp(a: Bin, b: Bin) -> Cmp:
  match a b:
    case BNil{} BNil{}: EQ{}
    case BNil{} BCon{bb, bt}: Bool.pick(Cmp, bin_is_zero(BCon{bb, bt}), EQ{}, LT{})
    case BCon{ab, at} BNil{}: Bool.pick(Cmp, bin_is_zero(BCon{ab, at}), EQ{}, GT{})
    case BCon{ab, at} BCon{bb, bt}: Word.cmp.fin(ab, bb, bin_cmp(at, bt))

def bin_is_eq(a: Bin, b: Bin) -> Bool:
  Cmp.is_eq(bin_cmp(a, b))

def bin_is_lt(a: Bin, b: Bin) -> Bool:
  Cmp.is_lt(bin_cmp(a, b))

def bin_is_le(a: Bin, b: Bin) -> Bool:
  Cmp.is_le(bin_cmp(a, b))

def bin_is_gt(a: Bin, b: Bin) -> Bool:
  Cmp.is_gt(bin_cmp(a, b))

def bin_is_ge(a: Bin, b: Bin) -> Bool:
  Cmp.is_ge(bin_cmp(a, b))

def bin_min(+a: Bin, +b: Bin) -> Bin:
  Bool.pick(Bin, bin_is_le(a, b), a, b)

def bin_max(+a: Bin, +b: Bin) -> Bin:
  Bool.pick(Bin, bin_is_le(a, b), b, a)

# Truncated subtraction (c = True{} means no borrow).
def bin_sbb(a: Bin, b: Bin, c: Bool) -> Bin:
  match a b c:
    case BNil{} _ _: BNil{}
    case BCon{ab, at} BNil{} True{}: bin_cons(ab, at)
    case BCon{ab, at} BNil{} False{}:
      bin_pair_con(Bool.full_add(ab, True{}, False{}), k => bin_sbb(at, BNil{}, k))
    case BCon{ab, at} BCon{bb, bt} carry:
      bin_pair_con(Bool.full_add(ab, Bool.not(bb), carry), k => bin_sbb(at, bt, k))

def bin_sub(+a: Bin, +b: Bin) -> Bin:
  Bool.pick(Bin, bin_is_lt(a, b), BNil{}, bin_sbb(a, b, True{}))

# Multiplication, powers of two, bitmasks, and exponentiation.
def bin_mul(a: Bin, +b: Bin) -> Bin:
  match a:
    case BNil{}: BNil{}
    case BCon{False{}, at}: bin_cons(False{}, bin_mul(at, b))
    case BCon{True{}, at}: bin_add(b, bin_cons(False{}, bin_mul(at, b)))

def bin_pow2(n: Nat) -> Bin:
  match n:
    case 0n: BCon{True{}, BNil{}}
    case 1n+p: BCon{False{}, bin_pow2(p)}

def bin_ones(n: Nat) -> Bin:
  match n:
    case 0n: BNil{}
    case 1n+p: BCon{True{}, bin_ones(p)}

def bin_pow_nat(+a: Bin, n: Nat) -> Bin:
  match n:
    case 0n: BCon{True{}, BNil{}}
    case 1n+p: bin_mul(a, bin_pow_nat(a, p))

def bin_pow(+a: Bin, e: Bin) -> Bin:
  match e:
    case BNil{}: BCon{True{}, BNil{}}
    case BCon{False{}, et}:
      +p = bin_pow(a, et)
      bin_mul(p, p)
    case BCon{True{}, et}:
      +p = bin_pow(a, et)
      bin_mul(a, bin_mul(p, p))

# Euclidean division and remainder.
def bin_divmod_step(a0: Bool, +b: Bin, qr: Bin & Bin) -> Bin & Bin:
  (+q, r) = qr
  +s = bin_cons(a0, r)
  Bool.pick(Bin & Bin, bin_is_ge(s, b),
    (BCon{True{}, q}, bin_sub(s, b)),
    (bin_cons(False{}, q), s))

def bin_divmod_go(a: Bin, +b: Bin) -> Bin & Bin:
  match a:
    case BNil{}: (BNil{}, BNil{})
    case BCon{a0, hi}: bin_divmod_step(a0, b, bin_divmod_go(hi, b))

def bin_divmod(+a: Bin, +b: Bin) -> Bin & Bin:
  Bool.pick(Bin & Bin, bin_is_zero(b), (BNil{}, a), bin_divmod_go(a, b))

def bin_div(+a: Bin, +b: Bin) -> Bin:
  Pair.fst(Bin, Bin, bin_divmod(a, b))

def bin_mod(+a: Bin, +b: Bin) -> Bin:
  Pair.snd(Bin, Bin, bin_divmod(a, b))

# Bitwise operations.
def bin_and(a: Bin, b: Bin) -> Bin:
  match a b:
    case BCon{ab, at} BCon{bb, bt}: bin_cons(Bool.and(ab, bb), bin_and(at, bt))
    case _ _: BNil{}

def bin_or(a: Bin, b: Bin) -> Bin:
  match a b:
    case BNil{} r: r
    case l BNil{}: l
    case BCon{ab, at} BCon{bb, bt}: bin_cons(Bool.or(ab, bb), bin_or(at, bt))

def bin_xor(a: Bin, b: Bin) -> Bin:
  match a b:
    case BNil{} r: r
    case l BNil{}: l
    case BCon{ab, at} BCon{bb, bt}: bin_cons(Bool.xor(ab, bb), bin_xor(at, bt))

# Conversions between Nat, Word(n), U32, Char, decimal String, and Bin.
def bin_to_nat(b: Bin) -> Nat:
  match b:
    case BNil{}: 0n
    case BCon{False{}, t}: Nat.double(bin_to_nat(t))
    case BCon{True{}, t}: 1n+Nat.double(bin_to_nat(t))

def nat_to_bin(n: Nat) -> Bin:
  match n:
    case 0n: BNil{}
    case 1n+p: bin_inc(nat_to_bin(p))

def word_to_bin(n: Nat, w: Word(n)) -> Bin:
  match n:
    case 0n: BNil{}
    case 1n+p:
      match w:
        case WCon{b, t}: bin_cons(b, word_to_bin(p, t))

def word_from_bin(n: Nat, b: Bin) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p:
      match b:
        case BNil{}: WCon{False{}, word_from_bin(p, BNil{})}
        case BCon{h, t}: WCon{h, word_from_bin(p, t)}

def u32_to_bin(x: U32) -> Bin:
  match x:
    case U32{w}: word_to_bin(32n, w)

def u32_from_bin(b: Bin) -> U32:
  U32{word_from_bin(32n, b)}

def char_to_bin(c: Char) -> Bin:
  match c:
    case Chr{u}: u32_to_bin(u)

def char_from_bin(b: Bin) -> Char:
  Chr{u32_from_bin(b)}

def bin_mul10(+b: Bin) -> Bin:
  +b2 = bin_shl1(b)
  bin_add(b2, bin_shl1(bin_shl1(b2)))

def dec_to_bin_go(s: String, acc: Bin) -> Bin:
  match s:
    case SNil{}: acc
    case SCon{Chr{c}, r}:
      dec_to_bin_go(r, bin_add(bin_mul10(acc), bin_sub(u32_to_bin(c), u32_to_bin(48))))

def dec_to_bin(s: String) -> Bin:
  dec_to_bin_go(s, BNil{})

# Exact 64-bit unsigned fit predicates (n < 2^64).
def fits_u64_bin(b: Bin) -> Bool:
  bin_is_lt(b, bin_pow2(64n))

def fits_u64(n: Nat) -> Bool:
  fits_u64_bin(nat_to_bin(n))
