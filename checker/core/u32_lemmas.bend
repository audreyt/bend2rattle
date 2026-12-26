import Base
import ./bin.bend as B
import ./bin_lemmas.bend as BL
import ./word_lemmas.bend as WL

# Untrusted, Bend-checked zero-axiom bridges between all 22 U32 operations
# (plus Char bridges) and canonical Bin without ever expanding unary 2^32.

# ============================================================
# 1. Basic U32 <-> Bin / Nat bridges and bounds
# ============================================================

law u32_to_bin_canon:
  for x: U32
  {B.bin_is_canon(B.u32_to_bin(x)) == True{} : Bool}
def u32_to_bin_canon(x):
  match x:
    case U32{w}: WL.word_to_bin_canon(32n, w)

law u32_from_to_bin:
  for x: U32
  {B.u32_from_bin(B.u32_to_bin(x)) == x : U32}
def u32_from_to_bin(x):
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, B.word_from_bin(32n, B.word_to_bin(32n, w)), w, WL.word_from_to_bin(32n, w))

law u32_to_bin_lt_pow2:
  for x: U32
  {B.bin_is_lt(B.u32_to_bin(x), B.bin_pow2(32n)) == True{} : Bool}
def u32_to_bin_lt_pow2(x):
  match x:
    case U32{w}: WL.word_lt_pow2(32n, w)

law bin_le_of_lt:
  for +a: B.Bin
  for +b: B.Bin
  for hlt: {B.bin_is_lt(a, b) == True{} : Bool}
  {B.bin_is_le(a, b) == True{} : Bool}
def bin_le_of_lt(a, b, hlt):
  hlt_n = Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_is_lt(a, b), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_cmp(a, b),
      Equal.sym(Cmp, B.bin_cmp(a, b), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)), BL.bin_cmp_to_nat(a, b))), hlt)
  Equal.trans(Bool, B.bin_is_le(a, b), Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(b)), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), B.bin_cmp(a, b), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)), BL.bin_cmp_to_nat(a, b)),
    BL.nat_le_of_lt(B.bin_to_nat(a), B.bin_to_nat(b), hlt_n))

law u32_fits_u64:
  for +x: U32
  {B.fits_u64_bin(B.u32_to_bin(x)) == True{} : Bool}
def u32_fits_u64(x):
  BL.bin_lt_mono_le(B.u32_to_bin(x), B.bin_pow2(32n), B.bin_pow2(64n),
    bin_le_of_lt(B.u32_to_bin(x), B.bin_pow2(32n), u32_to_bin_lt_pow2(x)), {==})

law u32_to_nat_bin:
  for x: U32
  {U32.to_nat(x) == B.bin_to_nat(B.u32_to_bin(x)) : Nat}
def u32_to_nat_bin(x):
  match x:
    case U32{w}: WL.word_to_nat_eq_bin_to_nat(32n, w)

law u32_to_bin_nat:
  for x: U32
  {B.u32_to_bin(x) == B.nat_to_bin(U32.to_nat(x)) : B.Bin}
def u32_to_bin_nat(x):
  match x:
    case U32{w}: WL.word_to_bin_eq_nat_to_bin(32n, w)

law u32_from_nat_word:
  for +n: Nat
  {U32.from_nat(n) == B.u32_from_bin(B.nat_to_bin(n)) : U32}
def u32_from_nat_word(n):
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.trans(U32, U32.inc(U32.from_nat(p)), U32.inc(B.u32_from_bin(B.nat_to_bin(p))),
        B.u32_from_bin(B.bin_inc(B.nat_to_bin(p))),
        Equal.cong(U32, U32, x => U32.inc(x), U32.from_nat(p), B.u32_from_bin(B.nat_to_bin(p)), u32_from_nat_word(p)),
        Equal.cong(Word(32n), U32, w => U32{w}, Word.inc(32n, B.word_from_bin(32n, B.nat_to_bin(p))),
          B.word_from_bin(32n, B.bin_inc(B.nat_to_bin(p))), WL.word_from_bin_inc(32n, B.nat_to_bin(p))))

law u32_from_nat_bin:
  for +n: Nat
  {B.u32_to_bin(U32.from_nat(n)) == B.bin_mod(B.nat_to_bin(n), B.bin_pow2(32n)) : B.Bin}
def u32_from_nat_bin(n):
  Equal.trans(B.Bin, B.u32_to_bin(U32.from_nat(n)), WL.bin_low(32n, B.nat_to_bin(n)), B.bin_mod(B.nat_to_bin(n), B.bin_pow2(32n)),
    Equal.cong(U32, B.Bin, x => B.u32_to_bin(x), U32.from_nat(n), B.u32_from_bin(B.nat_to_bin(n)), u32_from_nat_word(n)),
    WL.bin_mod_pow2(32n, B.nat_to_bin(n)))

# ============================================================
# 2. Comparisons and zero
# ============================================================

law u32_cmp_bin:
  for a: U32
  for b: U32
  {U32.cmp(a, b) == B.bin_cmp(B.u32_to_bin(a), B.u32_to_bin(b)) : Cmp}
def u32_cmp_bin(a, b):
  match a b:
    case U32{aw} U32{bw}: WL.word_cmp_bin(32n, aw, bw)

law u32_cmp_cond_bin:
  for +a: U32
  for +b: U32
  {U32.cmp(a, b) == Bool.pick(Cmp, B.bin_is_lt(B.u32_to_bin(a), B.u32_to_bin(b)), LT{}, Bool.pick(Cmp, B.bin_is_eq(B.u32_to_bin(a), B.u32_to_bin(b)), EQ{}, GT{})) : Cmp}
def u32_cmp_cond_bin(a, b):
  Equal.trans(Cmp, U32.cmp(a, b), B.bin_cmp(B.u32_to_bin(a), B.u32_to_bin(b)),
    Bool.pick(Cmp, B.bin_is_lt(B.u32_to_bin(a), B.u32_to_bin(b)), LT{}, Bool.pick(Cmp, B.bin_is_eq(B.u32_to_bin(a), B.u32_to_bin(b)), EQ{}, GT{})),
    u32_cmp_bin(a, b), BL.cmp_from_lt_eq(B.bin_cmp(B.u32_to_bin(a), B.u32_to_bin(b))))

law u32_is_eq_bin:
  for +a: U32
  for +b: U32
  {U32.is_eq(a, b) == B.bin_is_eq(B.u32_to_bin(a), B.u32_to_bin(b)) : Bool}
def u32_is_eq_bin(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), B.bin_cmp(B.u32_to_bin(a), B.u32_to_bin(b)), u32_cmp_bin(a, b))

law u32_is_lt_bin:
  for +a: U32
  for +b: U32
  {U32.is_lt(a, b) == B.bin_is_lt(B.u32_to_bin(a), B.u32_to_bin(b)) : Bool}
def u32_is_lt_bin(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(a, b), B.bin_cmp(B.u32_to_bin(a), B.u32_to_bin(b)), u32_cmp_bin(a, b))

law u32_is_le_bin:
  for +a: U32
  for +b: U32
  {U32.is_le(a, b) == B.bin_is_le(B.u32_to_bin(a), B.u32_to_bin(b)) : Bool}
def u32_is_le_bin(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(a, b), B.bin_cmp(B.u32_to_bin(a), B.u32_to_bin(b)), u32_cmp_bin(a, b))

law u32_is_gt_bin:
  for +a: U32
  for +b: U32
  {U32.is_gt(a, b) == B.bin_is_gt(B.u32_to_bin(a), B.u32_to_bin(b)) : Bool}
def u32_is_gt_bin(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), U32.cmp(a, b), B.bin_cmp(B.u32_to_bin(a), B.u32_to_bin(b)), u32_cmp_bin(a, b))

law u32_is_gt_lt_bin:
  for +a: U32
  for +b: U32
  {U32.is_gt(a, b) == B.bin_is_lt(B.u32_to_bin(b), B.u32_to_bin(a)) : Bool}
def u32_is_gt_lt_bin(a, b):
  Equal.trans(Bool, U32.is_gt(a, b), B.bin_is_gt(B.u32_to_bin(a), B.u32_to_bin(b)), B.bin_is_lt(B.u32_to_bin(b), B.u32_to_bin(a)),
    u32_is_gt_bin(a, b), BL.bin_is_gt_lt(B.u32_to_bin(a), B.u32_to_bin(b)))

law u32_is_ge_bin:
  for +a: U32
  for +b: U32
  {U32.is_ge(a, b) == B.bin_is_ge(B.u32_to_bin(a), B.u32_to_bin(b)) : Bool}
def u32_is_ge_bin(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(a, b), B.bin_cmp(B.u32_to_bin(a), B.u32_to_bin(b)), u32_cmp_bin(a, b))

law u32_is_ge_le_bin:
  for +a: U32
  for +b: U32
  {U32.is_ge(a, b) == B.bin_is_le(B.u32_to_bin(b), B.u32_to_bin(a)) : Bool}
def u32_is_ge_le_bin(a, b):
  Equal.trans(Bool, U32.is_ge(a, b), B.bin_is_ge(B.u32_to_bin(a), B.u32_to_bin(b)), B.bin_is_le(B.u32_to_bin(b), B.u32_to_bin(a)),
    u32_is_ge_bin(a, b), BL.bin_is_ge_le(B.u32_to_bin(a), B.u32_to_bin(b)))

law u32_is_zero_bin:
  for +a: U32
  {U32.is_zero(a) == B.bin_is_eq(B.u32_to_bin(a), B.bin_zero()) : Bool}
def u32_is_zero_bin(a):
  u32_is_eq_bin(a, 0)

law bin_is_eq_nil_iff_zero:
  for b: B.Bin
  {B.bin_is_eq(b, B.BNil{}) == B.bin_is_zero(b) : Bool}
def bin_is_eq_nil_iff_zero(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{h, t}:
      BL.bool_split(z => {Cmp.is_eq(Bool.pick(Cmp, z, EQ{}, GT{})) == z : Bool}, B.bin_is_zero(B.BCon{h, t}), {==}, {==})

law u32_is_zero_eq_bin_is_zero:
  for +a: U32
  {U32.is_zero(a) == B.bin_is_zero(B.u32_to_bin(a)) : Bool}
def u32_is_zero_eq_bin_is_zero(a):
  Equal.trans(Bool, U32.is_zero(a), B.bin_is_eq(B.u32_to_bin(a), B.BNil{}), B.bin_is_zero(B.u32_to_bin(a)),
    u32_is_zero_bin(a), bin_is_eq_nil_iff_zero(B.u32_to_bin(a)))

# ============================================================
# 3. Bitwise and wrapping arithmetic operations
# ============================================================

law u32_not_bin:
  for a: U32
  {B.u32_to_bin(U32.not(a)) == B.bin_sub(B.bin_ones(32n), B.u32_to_bin(a)) : B.Bin}
def u32_not_bin(a):
  match a:
    case U32{aw}: WL.word_not_bin(32n, aw)

law u32_not_dec_bin:
  for a: U32
  {B.u32_to_bin(U32.not(a)) == B.bin_sub(B.dec_to_bin("4294967295"), B.u32_to_bin(a)) : B.Bin}
def u32_not_dec_bin(a):
  u32_not_bin(a)

law u32_and_bin:
  for a: U32
  for b: U32
  {B.u32_to_bin(U32.and(a, b)) == B.bin_and(B.u32_to_bin(a), B.u32_to_bin(b)) : B.Bin}
def u32_and_bin(a, b):
  match a b:
    case U32{aw} U32{bw}: WL.word_and_bin(32n, aw, bw)

law u32_or_bin:
  for a: U32
  for b: U32
  {B.u32_to_bin(U32.or(a, b)) == B.bin_or(B.u32_to_bin(a), B.u32_to_bin(b)) : B.Bin}
def u32_or_bin(a, b):
  match a b:
    case U32{aw} U32{bw}: WL.word_or_bin(32n, aw, bw)

law u32_xor_bin:
  for a: U32
  for b: U32
  {B.u32_to_bin(U32.xor(a, b)) == B.bin_xor(B.u32_to_bin(a), B.u32_to_bin(b)) : B.Bin}
def u32_xor_bin(a, b):
  match a b:
    case U32{aw} U32{bw}: WL.word_xor_bin(32n, aw, bw)

law u32_inc_bin:
  for a: U32
  {B.u32_to_bin(U32.inc(a)) == B.bin_mod(B.bin_add(B.u32_to_bin(a), B.bin_one()), B.bin_pow2(32n)) : B.Bin}
def u32_inc_bin(a):
  match a:
    case U32{aw}: WL.word_inc_bin(32n, aw)

law u32_add_bin:
  for a: U32
  for b: U32
  {B.u32_to_bin(U32.add(a, b)) == B.bin_mod(B.bin_add(B.u32_to_bin(a), B.u32_to_bin(b)), B.bin_pow2(32n)) : B.Bin}
def u32_add_bin(a, b):
  match a b:
    case U32{aw} U32{bw}: WL.word_add_bin(32n, aw, bw)

law u32_sub_bin:
  for a: U32
  for b: U32
  {B.u32_to_bin(U32.sub(a, b)) == B.bin_mod(B.bin_sub(B.bin_add(B.u32_to_bin(a), B.bin_pow2(32n)), B.u32_to_bin(b)), B.bin_pow2(32n)) : B.Bin}
def u32_sub_bin(a, b):
  match a b:
    case U32{aw} U32{bw}: WL.word_sub_bin(32n, aw, bw)

law u32_mul_bin:
  for a: U32
  for b: U32
  {B.u32_to_bin(U32.mul(a, b)) == B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.u32_to_bin(b)), B.bin_pow2(32n)) : B.Bin}
def u32_mul_bin(a, b):
  match a b:
    case U32{aw} U32{bw}: WL.word_mul_bin(32n, aw, bw)

# ============================================================
# 4. Shifts (U32.shl, U32.shr, U32.shln, U32.shrn)
# ============================================================

law u32_shl_bin:
  for a: U32
  {B.u32_to_bin(U32.shl(a)) == B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_two()), B.bin_pow2(32n)) : B.Bin}
def u32_shl_bin(a):
  match a:
    case U32{aw}: WL.word_shl_bin(32n, aw)

law u32_shr_bin:
  for a: U32
  {B.u32_to_bin(U32.shr(a)) == B.bin_div(B.u32_to_bin(a), B.bin_two()) : B.Bin}
def u32_shr_bin(a):
  match a:
    case U32{aw}: WL.word_shr_bin(32n, aw)

law bin_mul_one_r:
  for +a: B.Bin
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  {B.bin_mul(a, B.bin_one()) == a : B.Bin}
def bin_mul_one_r(a, ha):
  BL.bin_eq_of_to_nat(B.bin_mul(a, B.bin_one()), a, BL.bin_mul_canon(a, B.bin_one(), {==}), ha,
    Equal.trans(Nat, B.bin_to_nat(B.bin_mul(a, B.bin_one())), Nat.mul(B.bin_to_nat(a), 1n), B.bin_to_nat(a),
      BL.bin_to_nat_mul(a, B.bin_one()), BL.nat_mul_one_r(B.bin_to_nat(a))))

law bin_mul_shl1_r:
  for +a: B.Bin
  for +b: B.Bin
  for +hb: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_shl1(B.bin_mul(a, b)) == B.bin_mul(a, B.bin_shl1(b)) : B.Bin}
def bin_mul_shl1_r(a, b, hb):
  BL.bin_eq_of_to_nat(B.bin_shl1(B.bin_mul(a, b)), B.bin_mul(a, B.bin_shl1(b)),
    BL.bin_shl1_canon(B.bin_mul(a, b), BL.bin_mul_canon(a, b, hb)),
    BL.bin_mul_canon(a, B.bin_shl1(b), BL.bin_shl1_canon(b, hb)),
    Equal.trans(Nat, B.bin_to_nat(B.bin_shl1(B.bin_mul(a, b))), Nat.double(Nat.mul(B.bin_to_nat(a), B.bin_to_nat(b))),
      B.bin_to_nat(B.bin_mul(a, B.bin_shl1(b))),
      Equal.trans(Nat, B.bin_to_nat(B.bin_shl1(B.bin_mul(a, b))), Nat.double(B.bin_to_nat(B.bin_mul(a, b))), Nat.double(Nat.mul(B.bin_to_nat(a), B.bin_to_nat(b))),
        BL.bin_to_nat_cons(False{}, B.bin_mul(a, b)),
        Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(B.bin_mul(a, b)), Nat.mul(B.bin_to_nat(a), B.bin_to_nat(b)), BL.bin_to_nat_mul(a, b))),
      Equal.trans(Nat, Nat.double(Nat.mul(B.bin_to_nat(a), B.bin_to_nat(b))), Nat.mul(B.bin_to_nat(a), Nat.double(B.bin_to_nat(b))),
        B.bin_to_nat(B.bin_mul(a, B.bin_shl1(b))),
        Equal.sym(Nat, Nat.mul(B.bin_to_nat(a), Nat.double(B.bin_to_nat(b))), Nat.double(Nat.mul(B.bin_to_nat(a), B.bin_to_nat(b))),
          BL.nat_mul_double_r(B.bin_to_nat(a), B.bin_to_nat(b))),
        Equal.trans(Nat, Nat.mul(B.bin_to_nat(a), Nat.double(B.bin_to_nat(b))), Nat.mul(B.bin_to_nat(a), B.bin_to_nat(B.bin_shl1(b))),
          B.bin_to_nat(B.bin_mul(a, B.bin_shl1(b))),
          Equal.cong(Nat, Nat, x => Nat.mul(B.bin_to_nat(a), x), Nat.double(B.bin_to_nat(b)), B.bin_to_nat(B.bin_shl1(b)),
            Equal.sym(Nat, B.bin_to_nat(B.bin_shl1(b)), Nat.double(B.bin_to_nat(b)), BL.bin_to_nat_cons(False{}, b))),
          Equal.sym(Nat, B.bin_to_nat(B.bin_mul(a, B.bin_shl1(b))), Nat.mul(B.bin_to_nat(a), B.bin_to_nat(B.bin_shl1(b))), BL.bin_to_nat_mul(a, B.bin_shl1(b)))))))

law u32_shl_low:
  for a: U32
  {B.u32_to_bin(U32.shl(a)) == WL.bin_low(32n, B.bin_shl1(B.u32_to_bin(a))) : B.Bin}
def u32_shl_low(a):
  match a:
    case U32{aw}: WL.word_shl_low(32n, aw)

law u32_low_id:
  for a: U32
  {WL.bin_low(32n, B.u32_to_bin(a)) == B.u32_to_bin(a) : B.Bin}
def u32_low_id(a):
  match a:
    case U32{aw}: WL.bin_low_word(32n, aw)

law u32_shln_low:
  for +a: U32
  for +k: Nat
  {B.u32_to_bin(U32.shln(a, k)) == WL.bin_low(32n, B.bin_mul(B.u32_to_bin(a), B.bin_pow2(k))) : B.Bin}
def u32_shln_low(a, k):
  match k:
    case 0n:
      Equal.trans(B.Bin, B.u32_to_bin(a), WL.bin_low(32n, B.u32_to_bin(a)), WL.bin_low(32n, B.bin_mul(B.u32_to_bin(a), B.bin_one())),
        Equal.sym(B.Bin, WL.bin_low(32n, B.u32_to_bin(a)), B.u32_to_bin(a), u32_low_id(a)),
        Equal.cong(B.Bin, B.Bin, x => WL.bin_low(32n, x), B.u32_to_bin(a), B.bin_mul(B.u32_to_bin(a), B.bin_one()),
          Equal.sym(B.Bin, B.bin_mul(B.u32_to_bin(a), B.bin_one()), B.u32_to_bin(a), bin_mul_one_r(B.u32_to_bin(a), u32_to_bin_canon(a)))))
    case 1n+p:
      +x = B.bin_mul(B.u32_to_bin(a), B.bin_pow2(p))
      +hx = BL.bin_mul_canon(B.u32_to_bin(a), B.bin_pow2(p), BL.bin_pow2_canon(p))
      ih = u32_shln_low(a, p)
      e1 = u32_shl_low(U32.shln(a, p))
      e2 = Equal.cong(B.Bin, B.Bin, v => WL.bin_low(32n, B.bin_shl1(v)), B.u32_to_bin(U32.shln(a, p)), WL.bin_low(32n, x), ih)
      e3 = Equal.trans(B.Bin, WL.bin_low(32n, B.bin_shl1(WL.bin_low(32n, x))), WL.bin_low(32n, B.bin_mul(WL.bin_low(32n, x), B.bin_two())), WL.bin_low(32n, B.bin_shl1(x)),
        Equal.cong(B.Bin, B.Bin, v => WL.bin_low(32n, v), B.bin_shl1(WL.bin_low(32n, x)), B.bin_mul(WL.bin_low(32n, x), B.bin_two()),
          WL.bin_shl1_eq_mul_two(WL.bin_low(32n, x), WL.bin_low_canon(32n, x))),
        Equal.trans(B.Bin, WL.bin_low(32n, B.bin_mul(WL.bin_low(32n, x), B.bin_two())), WL.bin_low(32n, B.bin_mul(x, B.bin_two())), WL.bin_low(32n, B.bin_shl1(x)),
          WL.bin_low_mul_l(32n, x, B.bin_two(), hx, {==}),
          Equal.cong(B.Bin, B.Bin, v => WL.bin_low(32n, v), B.bin_mul(x, B.bin_two()), B.bin_shl1(x), Equal.sym(B.Bin, B.bin_shl1(x), B.bin_mul(x, B.bin_two()), WL.bin_shl1_eq_mul_two(x, hx)))))
      e4 = Equal.trans(B.Bin, WL.bin_low(32n, B.bin_shl1(x)), WL.bin_low(32n, B.bin_mul(B.u32_to_bin(a), B.bin_shl1(B.bin_pow2(p)))),
        WL.bin_low(32n, B.bin_mul(B.u32_to_bin(a), B.bin_pow2(1n+p))),
        Equal.cong(B.Bin, B.Bin, v => WL.bin_low(32n, v), B.bin_shl1(x), B.bin_mul(B.u32_to_bin(a), B.bin_shl1(B.bin_pow2(p))),
          bin_mul_shl1_r(B.u32_to_bin(a), B.bin_pow2(p), BL.bin_pow2_canon(p))),
        Equal.cong(B.Bin, B.Bin, v => WL.bin_low(32n, B.bin_mul(B.u32_to_bin(a), v)), B.bin_shl1(B.bin_pow2(p)), B.bin_pow2(1n+p), WL.bin_pow2_shl1(p)))
      Equal.trans(B.Bin, B.u32_to_bin(U32.shl(U32.shln(a, p))), WL.bin_low(32n, B.bin_shl1(B.u32_to_bin(U32.shln(a, p)))),
        WL.bin_low(32n, B.bin_mul(B.u32_to_bin(a), B.bin_pow2(1n+p))),
        e1, Equal.trans(B.Bin, WL.bin_low(32n, B.bin_shl1(B.u32_to_bin(U32.shln(a, p)))), WL.bin_low(32n, B.bin_shl1(WL.bin_low(32n, x))),
          WL.bin_low(32n, B.bin_mul(B.u32_to_bin(a), B.bin_pow2(1n+p))),
          e2, Equal.trans(B.Bin, WL.bin_low(32n, B.bin_shl1(WL.bin_low(32n, x))), WL.bin_low(32n, B.bin_shl1(x)),
            WL.bin_low(32n, B.bin_mul(B.u32_to_bin(a), B.bin_pow2(1n+p))), e3, e4)))

law bin_low_mul_pow2_ge:
  for +n: Nat
  for +k: Nat
  for +a: B.Bin
  for h: {Nat.is_lt(k, n) == False{} : Bool}
  {WL.bin_low(n, B.bin_mul(a, B.bin_pow2(k))) == B.BNil{} : B.Bin}
def bin_low_mul_pow2_ge(n, k, a, h):
  match n k:
    case 0n _: {==}
    case 1n+np 0n:
      Empty.absurd({WL.bin_low(1n+np, B.bin_mul(a, B.bin_one())) == B.BNil{} : B.Bin}, BL.bool_true_ne_false(h))
    case 1n+np 1n+kp:
      Equal.trans(B.Bin, WL.bin_low(1n+np, B.bin_mul(a, B.bin_pow2(1n+kp))), WL.bin_low(1n+np, B.bin_shl1(B.bin_mul(a, B.bin_pow2(kp)))), B.BNil{},
        Equal.trans(B.Bin, WL.bin_low(1n+np, B.bin_mul(a, B.bin_pow2(1n+kp))), WL.bin_low(1n+np, B.bin_mul(a, B.bin_shl1(B.bin_pow2(kp)))),
          WL.bin_low(1n+np, B.bin_shl1(B.bin_mul(a, B.bin_pow2(kp)))),
          Equal.cong(B.Bin, B.Bin, v => WL.bin_low(1n+np, B.bin_mul(a, v)), B.bin_pow2(1n+kp), B.bin_shl1(B.bin_pow2(kp)),
            Equal.sym(B.Bin, B.bin_shl1(B.bin_pow2(kp)), B.bin_pow2(1n+kp), WL.bin_pow2_shl1(kp))),
          Equal.cong(B.Bin, B.Bin, v => WL.bin_low(1n+np, v), B.bin_mul(a, B.bin_shl1(B.bin_pow2(kp))), B.bin_shl1(B.bin_mul(a, B.bin_pow2(kp))),
            Equal.sym(B.Bin, B.bin_shl1(B.bin_mul(a, B.bin_pow2(kp))), B.bin_mul(a, B.bin_shl1(B.bin_pow2(kp))), bin_mul_shl1_r(a, B.bin_pow2(kp), BL.bin_pow2_canon(kp))))),
        Equal.trans(B.Bin, WL.bin_low(1n+np, B.bin_shl1(B.bin_mul(a, B.bin_pow2(kp)))), B.bin_cons(False{}, WL.bin_low(np, B.bin_mul(a, B.bin_pow2(kp)))), B.BNil{},
          WL.bin_low_cons(np, False{}, B.bin_mul(a, B.bin_pow2(kp))),
          Equal.cong(B.Bin, B.Bin, x => B.bin_cons(False{}, x), WL.bin_low(np, B.bin_mul(a, B.bin_pow2(kp))), B.BNil{}, bin_low_mul_pow2_ge(np, kp, a, h))))

law u32_shln_bin_nat:
  for +a: U32
  for +k: Nat
  {B.u32_to_bin(U32.shln(a, k)) == Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_pow2(32n)), B.bin_zero()) : B.Bin}
def u32_shln_bin_nat(a, k):
  BL.bool_split_eq(Nat.is_lt(k, 32n),
    c => {B.u32_to_bin(U32.shln(a, k)) == Bool.pick(B.Bin, c, B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_pow2(32n)), B.bin_zero()) : B.Bin},
    _ => Equal.trans(B.Bin, B.u32_to_bin(U32.shln(a, k)), B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow2(k)), B.bin_pow2(32n)),
      B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_pow2(32n)),
      Equal.trans(B.Bin, B.u32_to_bin(U32.shln(a, k)), WL.bin_low(32n, B.bin_mul(B.u32_to_bin(a), B.bin_pow2(k))),
        B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow2(k)), B.bin_pow2(32n)), u32_shln_low(a, k), WL.bin_mod_pow2(32n, B.bin_mul(B.u32_to_bin(a), B.bin_pow2(k)))),
      Equal.cong(B.Bin, B.Bin, v => B.bin_mod(B.bin_mul(B.u32_to_bin(a), v), B.bin_pow2(32n)), B.bin_pow2(k), B.bin_pow_nat(B.bin_two(), k), BL.bin_pow2_eq_pow_nat(k))),
    hf => Equal.trans(B.Bin, B.u32_to_bin(U32.shln(a, k)), WL.bin_low(32n, B.bin_mul(B.u32_to_bin(a), B.bin_pow2(k))), B.BNil{},
      u32_shln_low(a, k), bin_low_mul_pow2_ge(32n, k, B.u32_to_bin(a), hf)))

law u32_shln_bin:
  for +a: U32
  for +k: Nat
  {B.u32_to_bin(U32.shln(a, k)) == Bool.pick(B.Bin, B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow(B.bin_two(), B.nat_to_bin(k))), B.bin_pow2(32n)), B.bin_zero()) : B.Bin}
def u32_shln_bin(a, k):
  e_pow = Equal.trans(B.Bin, B.bin_pow_nat(B.bin_two(), k), B.bin_pow2(k), B.bin_pow(B.bin_two(), B.nat_to_bin(k)),
    Equal.sym(B.Bin, B.bin_pow2(k), B.bin_pow_nat(B.bin_two(), k), BL.bin_pow2_eq_pow_nat(k)), BL.bin_pow2_eq_pow(k))
  Equal.trans(B.Bin, B.u32_to_bin(U32.shln(a, k)),
    Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_pow2(32n)), B.bin_zero()),
    Bool.pick(B.Bin, B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow(B.bin_two(), B.nat_to_bin(k))), B.bin_pow2(32n)), B.bin_zero()),
    u32_shln_bin_nat(a, k),
    Equal.trans(B.Bin,
      Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_pow2(32n)), B.bin_zero()),
      Bool.pick(B.Bin, B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_pow2(32n)), B.bin_zero()),
      Bool.pick(B.Bin, B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow(B.bin_two(), B.nat_to_bin(k))), B.bin_pow2(32n)), B.bin_zero()),
      Equal.cong(Bool, B.Bin, c => Bool.pick(B.Bin, c, B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_pow2(32n)), B.bin_zero()),
        Nat.is_lt(k, 32n), B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), Equal.sym(Bool, B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), Nat.is_lt(k, 32n), BL.bin_is_lt_nat(k, 32n))),
      Equal.cong(B.Bin, B.Bin, p => Bool.pick(B.Bin, B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), B.bin_mod(B.bin_mul(B.u32_to_bin(a), p), B.bin_pow2(32n)), B.bin_zero()),
        B.bin_pow_nat(B.bin_two(), k), B.bin_pow(B.bin_two(), B.nat_to_bin(k)), e_pow)))

law u32_shr_shr1:
  for a: U32
  {B.u32_to_bin(U32.shr(a)) == B.bin_shr1(B.u32_to_bin(a)) : B.Bin}
def u32_shr_shr1(a):
  match a:
    case U32{aw}: WL.word_shr_shr1(32n, aw)

law u32_shrn_shr:
  for +a: U32
  for +k: Nat
  {B.u32_to_bin(U32.shrn(a, k)) == B.bin_shr(B.u32_to_bin(a), k) : B.Bin}
def u32_shrn_shr(a, k):
  match k:
    case 0n: {==}
    case 1n+p:
      Equal.trans(B.Bin, B.u32_to_bin(U32.shr(U32.shrn(a, p))), B.bin_shr1(B.u32_to_bin(U32.shrn(a, p))), B.bin_shr1(B.bin_shr(B.u32_to_bin(a), p)),
        u32_shr_shr1(U32.shrn(a, p)),
        Equal.cong(B.Bin, B.Bin, x => B.bin_shr1(x), B.u32_to_bin(U32.shrn(a, p)), B.bin_shr(B.u32_to_bin(a), p), u32_shrn_shr(a, p)))

law bin_shr_nil:
  for k: Nat
  {B.bin_shr(B.BNil{}, k) == B.BNil{} : B.Bin}
def bin_shr_nil(k):
  match k:
    case 0n: {==}
    case 1n+p:
      Equal.cong(B.Bin, B.Bin, x => B.bin_shr1(x), B.bin_shr(B.BNil{}, p), B.BNil{}, bin_shr_nil(p))

law bin_shr_word_ge:
  for +n: Nat
  for +k: Nat
  for +w: Word(n)
  for h: {Nat.is_lt(k, n) == False{} : Bool}
  {B.bin_shr(B.word_to_bin(n, w), k) == B.BNil{} : B.Bin}
def bin_shr_word_ge(n, k, w, h):
  match n k:
    case 0n _:
      match w:
        case WNil{}: bin_shr_nil(k)
    case 1n+np 0n:
      Empty.absurd({B.word_to_bin(1n+np, w) == B.BNil{} : B.Bin}, BL.bool_true_ne_false(h))
    case 1n+np 1n+kp:
      match w:
        case WCon{b, t}:
          Equal.trans(B.Bin, B.bin_shr(B.bin_cons(b, B.word_to_bin(np, t)), 1n+kp),
            B.bin_shr(B.bin_shr1(B.bin_cons(b, B.word_to_bin(np, t))), kp), B.BNil{},
            Equal.sym(B.Bin, B.bin_shr(B.bin_shr1(B.bin_cons(b, B.word_to_bin(np, t))), kp), B.bin_shr(B.bin_cons(b, B.word_to_bin(np, t)), 1n+kp),
              WL.bin_shr_step_l(kp, B.bin_cons(b, B.word_to_bin(np, t)))),
            Equal.trans(B.Bin, B.bin_shr(B.bin_shr1(B.bin_cons(b, B.word_to_bin(np, t))), kp), B.bin_shr(B.word_to_bin(np, t), kp), B.BNil{},
              Equal.cong(B.Bin, B.Bin, x => B.bin_shr(x, kp), B.bin_shr1(B.bin_cons(b, B.word_to_bin(np, t))), B.word_to_bin(np, t), WL.bin_shr1_cons(b, B.word_to_bin(np, t))),
              bin_shr_word_ge(np, kp, t, h)))

law u32_shr_ge32:
  for a: U32
  for +k: Nat
  for h: {Nat.is_lt(k, 32n) == False{} : Bool}
  {B.bin_shr(B.u32_to_bin(a), k) == B.BNil{} : B.Bin}
def u32_shr_ge32(a, k, h):
  match a:
    case U32{aw}: bin_shr_word_ge(32n, k, aw, h)

law u32_shrn_bin_nat:
  for +a: U32
  for +k: Nat
  {B.u32_to_bin(U32.shrn(a, k)) == Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_div(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_zero()) : B.Bin}
def u32_shrn_bin_nat(a, k):
  BL.bool_split_eq(Nat.is_lt(k, 32n),
    c => {B.u32_to_bin(U32.shrn(a, k)) == Bool.pick(B.Bin, c, B.bin_div(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_zero()) : B.Bin},
    _ => Equal.trans(B.Bin, B.u32_to_bin(U32.shrn(a, k)), B.bin_div(B.u32_to_bin(a), B.bin_pow2(k)), B.bin_div(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)),
      Equal.trans(B.Bin, B.u32_to_bin(U32.shrn(a, k)), B.bin_shr(B.u32_to_bin(a), k), B.bin_div(B.u32_to_bin(a), B.bin_pow2(k)),
        u32_shrn_shr(a, k), WL.bin_div_pow2(k, B.u32_to_bin(a), u32_to_bin_canon(a))),
      Equal.cong(B.Bin, B.Bin, v => B.bin_div(B.u32_to_bin(a), v), B.bin_pow2(k), B.bin_pow_nat(B.bin_two(), k), BL.bin_pow2_eq_pow_nat(k))),
    hf => Equal.trans(B.Bin, B.u32_to_bin(U32.shrn(a, k)), B.bin_shr(B.u32_to_bin(a), k), B.BNil{},
      u32_shrn_shr(a, k), u32_shr_ge32(a, k, hf)))

law u32_shrn_bin:
  for +a: U32
  for +k: Nat
  {B.u32_to_bin(U32.shrn(a, k)) == Bool.pick(B.Bin, B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), B.bin_div(B.u32_to_bin(a), B.bin_pow(B.bin_two(), B.nat_to_bin(k))), B.bin_zero()) : B.Bin}
def u32_shrn_bin(a, k):
  e_pow = Equal.trans(B.Bin, B.bin_pow_nat(B.bin_two(), k), B.bin_pow2(k), B.bin_pow(B.bin_two(), B.nat_to_bin(k)),
    Equal.sym(B.Bin, B.bin_pow2(k), B.bin_pow_nat(B.bin_two(), k), BL.bin_pow2_eq_pow_nat(k)), BL.bin_pow2_eq_pow(k))
  Equal.trans(B.Bin, B.u32_to_bin(U32.shrn(a, k)),
    Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_div(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_zero()),
    Bool.pick(B.Bin, B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), B.bin_div(B.u32_to_bin(a), B.bin_pow(B.bin_two(), B.nat_to_bin(k))), B.bin_zero()),
    u32_shrn_bin_nat(a, k),
    Equal.trans(B.Bin,
      Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_div(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_zero()),
      Bool.pick(B.Bin, B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), B.bin_div(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_zero()),
      Bool.pick(B.Bin, B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), B.bin_div(B.u32_to_bin(a), B.bin_pow(B.bin_two(), B.nat_to_bin(k))), B.bin_zero()),
      Equal.cong(Bool, B.Bin, c => Bool.pick(B.Bin, c, B.bin_div(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_zero()),
        Nat.is_lt(k, 32n), B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), Equal.sym(Bool, B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), Nat.is_lt(k, 32n), BL.bin_is_lt_nat(k, 32n))),
      Equal.cong(B.Bin, B.Bin, p => Bool.pick(B.Bin, B.bin_is_lt(B.nat_to_bin(k), B.nat_to_bin(32n)), B.bin_div(B.u32_to_bin(a), p), B.bin_zero()),
        B.bin_pow_nat(B.bin_two(), k), B.bin_pow(B.bin_two(), B.nat_to_bin(k)), e_pow)))

# ============================================================
# 5. U32.div and U32.mod (without evaluating unary 2^32)
# ============================================================

law bin_mod_pow2_small:
  for +n: Nat
  for +x: B.Bin
  for +hx: {B.bin_is_canon(x) == True{} : Bool}
  for hlt: {Nat.is_lt(B.bin_to_nat(x), B.bin_to_nat(B.bin_pow2(n))) == True{} : Bool}
  {x == B.bin_mod(x, B.bin_pow2(n)) : B.Bin}
def bin_mod_pow2_small(n, x, hx, hlt):
  e0 = Equal.cong(Nat, Nat, k => Nat.add(k, B.bin_to_nat(x)), Nat.mul(B.bin_to_nat(B.bin_pow2(n)), 0n), 0n,
    BL.nat_mul_zero_r(B.bin_to_nat(B.bin_pow2(n))))
  WL.bin_mod_by_spec_nonzero(x, B.bin_pow2(n), B.BNil{}, x, WL.bin_pow2_nonzero(n), hx, BL.DivOk{e0, hlt})

law bin_mod_add_pow2:
  for +n: Nat
  for +x: B.Bin
  {B.bin_mod(B.bin_add(x, B.bin_pow2(n)), B.bin_pow2(n)) == B.bin_mod(x, B.bin_pow2(n)) : B.Bin}
def bin_mod_add_pow2(n, x):
  +P = B.bin_to_nat(B.bin_pow2(n))
  +qx = B.bin_shr(x, n)
  +rx = WL.bin_low(n, x)
  +hx = WL.bin_low_shr_ok(n, x)
  heqx = BL.DivOk.eq(B.bin_to_nat(x), P, (qx, rx), hx)
  hltx = BL.DivOk.lt(B.bin_to_nat(x), P, (qx, rx), hx)
  +q1 = B.bin_inc(qx)
  e_eq = Equal.trans(Nat, Nat.add(Nat.mul(P, B.bin_to_nat(q1)), B.bin_to_nat(rx)),
    Nat.add(Nat.mul(P, 1n+B.bin_to_nat(qx)), B.bin_to_nat(rx)), B.bin_to_nat(B.bin_add(x, B.bin_pow2(n))),
    Equal.cong(Nat, Nat, k => Nat.add(Nat.mul(P, k), B.bin_to_nat(rx)), B.bin_to_nat(q1), 1n+B.bin_to_nat(qx), BL.bin_to_nat_inc(qx)),
    Equal.trans(Nat, Nat.add(Nat.mul(P, 1n+B.bin_to_nat(qx)), B.bin_to_nat(rx)), Nat.add(P, B.bin_to_nat(x)), B.bin_to_nat(B.bin_add(x, B.bin_pow2(n))),
      Equal.trans(Nat, Nat.add(Nat.mul(P, 1n+B.bin_to_nat(qx)), B.bin_to_nat(rx)),
        Nat.add(P, Nat.add(Nat.mul(P, B.bin_to_nat(qx)), B.bin_to_nat(rx))), Nat.add(P, B.bin_to_nat(x)),
        Equal.trans(Nat, Nat.add(Nat.mul(P, 1n+B.bin_to_nat(qx)), B.bin_to_nat(rx)),
          Nat.add(Nat.add(P, Nat.mul(P, B.bin_to_nat(qx))), B.bin_to_nat(rx)),
          Nat.add(P, Nat.add(Nat.mul(P, B.bin_to_nat(qx)), B.bin_to_nat(rx))),
          Equal.cong(Nat, Nat, k => Nat.add(k, B.bin_to_nat(rx)), Nat.mul(P, 1n+B.bin_to_nat(qx)), Nat.add(P, Nat.mul(P, B.bin_to_nat(qx))), BL.nat_mul_succ_r(P, B.bin_to_nat(qx))),
          BL.nat_add_assoc(P, Nat.mul(P, B.bin_to_nat(qx)), B.bin_to_nat(rx))),
        Equal.cong(Nat, Nat, k => Nat.add(P, k), Nat.add(Nat.mul(P, B.bin_to_nat(qx)), B.bin_to_nat(rx)), B.bin_to_nat(x), heqx)),
      Equal.trans(Nat, Nat.add(P, B.bin_to_nat(x)), Nat.add(B.bin_to_nat(x), P), B.bin_to_nat(B.bin_add(x, B.bin_pow2(n))),
        BL.nat_add_comm(P, B.bin_to_nat(x)), Equal.sym(Nat, B.bin_to_nat(B.bin_add(x, B.bin_pow2(n))), Nat.add(B.bin_to_nat(x), P), BL.bin_to_nat_add(x, B.bin_pow2(n))))))
  Equal.trans(B.Bin, B.bin_mod(B.bin_add(x, B.bin_pow2(n)), B.bin_pow2(n)), rx, B.bin_mod(x, B.bin_pow2(n)),
    Equal.sym(B.Bin, rx, B.bin_mod(B.bin_add(x, B.bin_pow2(n)), B.bin_pow2(n)),
      WL.bin_mod_by_spec_nonzero(B.bin_add(x, B.bin_pow2(n)), B.bin_pow2(n), q1, rx, WL.bin_pow2_nonzero(n), WL.bin_low_canon(n, x), BL.DivOk{e_eq, hltx})),
    WL.bin_mod_pow2(n, x))

law bin_ge_add_pow2_gen:
  for +k: Nat
  for +bb: B.Bin
  for +sb: B.Bin
  for hlt: {B.bin_is_lt(bb, B.bin_pow2(k)) == True{} : Bool}
  {B.bin_is_ge(B.bin_add(B.bin_pow2(k), sb), bb) == True{} : Bool}
def bin_ge_add_pow2_gen(k, bb, sb, hlt):
  +bn = B.bin_to_nat(bb); +sn = B.bin_to_nat(sb); +P = B.bin_to_nat(B.bin_pow2(k))
  hlt_n = Equal.trans(Bool, Nat.is_lt(bn, P), B.bin_is_lt(bb, B.bin_pow2(k)), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(bn, P), B.bin_cmp(bb, B.bin_pow2(k)),
      Equal.sym(Cmp, B.bin_cmp(bb, B.bin_pow2(k)), Nat.cmp(bn, P), BL.bin_cmp_to_nat(bb, B.bin_pow2(k)))), hlt)
  hle_n = Equal.trans(Bool, Nat.is_le(bn, B.bin_to_nat(B.bin_add(B.bin_pow2(k), sb))), Nat.is_le(bn, Nat.add(P, sn)), True{},
    Equal.cong(Nat, Bool, x => Nat.is_le(bn, x), B.bin_to_nat(B.bin_add(B.bin_pow2(k), sb)), Nat.add(P, sn), BL.bin_to_nat_add(B.bin_pow2(k), sb)),
    BL.nat_le_trans(bn, P, Nat.add(P, sn), BL.nat_le_of_lt(bn, P, hlt_n), BL.nat_le_add_r(P, sn)))
  Equal.trans(Bool, B.bin_is_ge(B.bin_add(B.bin_pow2(k), sb), bb), B.bin_is_le(bb, B.bin_add(B.bin_pow2(k), sb)), True{},
    BL.bin_is_ge_le(B.bin_add(B.bin_pow2(k), sb), bb),
    Equal.trans(Bool, B.bin_is_le(bb, B.bin_add(B.bin_pow2(k), sb)), Nat.is_le(bn, B.bin_to_nat(B.bin_add(B.bin_pow2(k), sb))), True{},
      Equal.cong(Cmp, Bool, c => Cmp.is_le(c), B.bin_cmp(bb, B.bin_add(B.bin_pow2(k), sb)), Nat.cmp(bn, B.bin_to_nat(B.bin_add(B.bin_pow2(k), sb))),
        BL.bin_cmp_to_nat(bb, B.bin_add(B.bin_pow2(k), sb))), hle_n))

law bin_sub_mod_t_gen:
  for +k: Nat
  for +a0: Bool
  for +rb: B.Bin
  for +sb: B.Bin
  for +bb: B.Bin
  for +hrb: {B.bin_is_canon(rb) == True{} : Bool}
  for +hsb: {B.bin_is_canon(sb) == True{} : Bool}
  for hbz: {B.bin_is_zero(bb) == False{} : Bool}
  for er2: {B.bin_cons(a0, rb) == B.bin_add(B.bin_pow2(k), sb) : B.Bin}
  for hlt: {B.bin_is_lt(rb, bb) == True{} : Bool}
  for hb_lt_P: {B.bin_is_lt(bb, B.bin_pow2(k)) == True{} : Bool}
  {B.bin_mod(B.bin_sub(B.bin_add(sb, B.bin_pow2(k)), bb), B.bin_pow2(k)) == B.bin_sub(B.bin_cons(a0, rb), bb) : B.Bin}
def bin_sub_mod_t_gen(k, a0, rb, sb, bb, hrb, hsb, hbz, er2, hlt, hb_lt_P):
  +r2 = B.bin_cons(a0, rb)
  +bn = B.bin_to_nat(bb); +r2n = B.bin_to_nat(r2); +P = B.bin_to_nat(B.bin_pow2(k))
  +er2_comm = Equal.trans(B.Bin, B.bin_add(sb, B.bin_pow2(k)), B.bin_add(B.bin_pow2(k), sb), r2,
    WL.bin_add_comm(sb, B.bin_pow2(k), hsb, BL.bin_pow2_canon(k)), Equal.sym(B.Bin, r2, B.bin_add(B.bin_pow2(k), sb), er2))
  +hlt_b = Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(rb), bn), B.bin_is_lt(rb, bb), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(B.bin_to_nat(rb), bn), B.bin_cmp(rb, bb),
      Equal.sym(Cmp, B.bin_cmp(rb, bb), Nat.cmp(B.bin_to_nat(rb), bn), BL.bin_cmp_to_nat(rb, bb))), hlt)
  +hb_lt_P_n = Equal.trans(Bool, Nat.is_lt(bn, P), B.bin_is_lt(bb, B.bin_pow2(k)), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(bn, P), B.bin_cmp(bb, B.bin_pow2(k)),
      Equal.sym(Cmp, B.bin_cmp(bb, B.bin_pow2(k)), Nat.cmp(bn, P), BL.bin_cmp_to_nat(bb, B.bin_pow2(k)))), hb_lt_P)
  +hr2_lt_2b = Equal.trans(Bool, Nat.is_lt(r2n, Nat.add(bn, bn)), Nat.is_lt(r2n, Nat.double(bn)), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(r2n, x), Nat.add(bn, bn), Nat.double(bn), Equal.sym(Nat, Nat.double(bn), Nat.add(bn, bn), BL.nat_double_eq_add(bn))),
    Equal.trans(Bool, Nat.is_lt(r2n, Nat.double(bn)), Nat.is_lt(Bool.pick(Nat, a0, 1n+Nat.double(B.bin_to_nat(rb)), Nat.double(B.bin_to_nat(rb))), Nat.double(bn)), True{},
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.double(bn)), r2n, Bool.pick(Nat, a0, 1n+Nat.double(B.bin_to_nat(rb)), Nat.double(B.bin_to_nat(rb))), BL.bin_to_nat_cons(a0, rb)),
      BL.nat_lt_double_bit(B.bin_to_nat(rb), bn, a0, hlt_b)))
  +hsub_lt_P = Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(B.bin_sub(r2, bb)), P), Nat.is_lt(Nat.sub(r2n, bn), P), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, P), B.bin_to_nat(B.bin_sub(r2, bb)), Nat.sub(r2n, bn), BL.bin_to_nat_sub(r2, bb)),
    BL.nat_lt_trans(Nat.sub(r2n, bn), bn, P, BL.nat_lt_sub_add(bn, bn, r2n, BL.bin_pos_of_nonzero(bb, hbz), hr2_lt_2b), hb_lt_P_n))
  Equal.trans(B.Bin, B.bin_mod(B.bin_sub(B.bin_add(sb, B.bin_pow2(k)), bb), B.bin_pow2(k)), B.bin_mod(B.bin_sub(r2, bb), B.bin_pow2(k)), B.bin_sub(r2, bb),
    Equal.cong(B.Bin, B.Bin, x => B.bin_mod(B.bin_sub(x, bb), B.bin_pow2(k)), B.bin_add(sb, B.bin_pow2(k)), r2, er2_comm),
    Equal.sym(B.Bin, B.bin_sub(r2, bb), B.bin_mod(B.bin_sub(r2, bb), B.bin_pow2(k)),
      bin_mod_pow2_small(k, B.bin_sub(r2, bb), BL.bin_sub_canon(r2, bb, BL.bin_cons_canon(a0, rb, hrb)), hsub_lt_P)))

law bin_sub_mod_f_gen:
  for +k: Nat
  for +sb: B.Bin
  for +bb: B.Bin
  for +hsb: {B.bin_is_canon(sb) == True{} : Bool}
  for hge: {B.bin_is_ge(sb, bb) == True{} : Bool}
  for hsb_lt_P: {B.bin_is_lt(sb, B.bin_pow2(k)) == True{} : Bool}
  {B.bin_mod(B.bin_sub(B.bin_add(sb, B.bin_pow2(k)), bb), B.bin_pow2(k)) == B.bin_sub(sb, bb) : B.Bin}
def bin_sub_mod_f_gen(k, sb, bb, hsb, hge, hsb_lt_P):
  +bn = B.bin_to_nat(bb); +sn = B.bin_to_nat(sb); +P = B.bin_to_nat(B.bin_pow2(k))
  +hle_n = Equal.trans(Bool, Nat.is_le(bn, sn), B.bin_is_ge(sb, bb), True{},
    Equal.sym(Bool, B.bin_is_ge(sb, bb), Nat.is_le(bn, sn),
      Equal.trans(Bool, B.bin_is_ge(sb, bb), B.bin_is_le(bb, sb), Nat.is_le(bn, sn), BL.bin_is_ge_le(sb, bb),
        Equal.cong(Cmp, Bool, c => Cmp.is_le(c), B.bin_cmp(bb, sb), Nat.cmp(bn, sn), BL.bin_cmp_to_nat(bb, sb)))), hge)
  +hsb_lt_P_n = Equal.trans(Bool, Nat.is_lt(sn, P), B.bin_is_lt(sb, B.bin_pow2(k)), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(sn, P), B.bin_cmp(sb, B.bin_pow2(k)),
      Equal.sym(Cmp, B.bin_cmp(sb, B.bin_pow2(k)), Nat.cmp(sn, P), BL.bin_cmp_to_nat(sb, B.bin_pow2(k)))), hsb_lt_P)
  +e_sub_add = BL.bin_eq_of_to_nat(B.bin_sub(B.bin_add(sb, B.bin_pow2(k)), bb), B.bin_add(B.bin_sub(sb, bb), B.bin_pow2(k)),
    BL.bin_sub_canon(B.bin_add(sb, B.bin_pow2(k)), bb, BL.bin_add_canon(sb, B.bin_pow2(k), hsb, BL.bin_pow2_canon(k))),
    BL.bin_add_canon(B.bin_sub(sb, bb), B.bin_pow2(k), BL.bin_sub_canon(sb, bb, hsb), BL.bin_pow2_canon(k)),
    Equal.trans(Nat, B.bin_to_nat(B.bin_sub(B.bin_add(sb, B.bin_pow2(k)), bb)), Nat.sub(Nat.add(sn, P), bn), B.bin_to_nat(B.bin_add(B.bin_sub(sb, bb), B.bin_pow2(k))),
      Equal.trans(Nat, B.bin_to_nat(B.bin_sub(B.bin_add(sb, B.bin_pow2(k)), bb)), Nat.sub(B.bin_to_nat(B.bin_add(sb, B.bin_pow2(k))), bn), Nat.sub(Nat.add(sn, P), bn),
        BL.bin_to_nat_sub(B.bin_add(sb, B.bin_pow2(k)), bb),
        Equal.cong(Nat, Nat, x => Nat.sub(x, bn), B.bin_to_nat(B.bin_add(sb, B.bin_pow2(k))), Nat.add(sn, P), BL.bin_to_nat_add(sb, B.bin_pow2(k)))),
      Equal.trans(Nat, Nat.sub(Nat.add(sn, P), bn), Nat.add(Nat.sub(sn, bn), P), B.bin_to_nat(B.bin_add(B.bin_sub(sb, bb), B.bin_pow2(k))),
        Equal.trans(Nat, Nat.sub(Nat.add(sn, P), bn), Nat.sub(Nat.add(P, sn), bn), Nat.add(Nat.sub(sn, bn), P),
          Equal.cong(Nat, Nat, x => Nat.sub(x, bn), Nat.add(sn, P), Nat.add(P, sn), BL.nat_add_comm(sn, P)),
          Equal.trans(Nat, Nat.sub(Nat.add(P, sn), bn), Nat.add(P, Nat.sub(sn, bn)), Nat.add(Nat.sub(sn, bn), P),
            Equal.sym(Nat, Nat.add(P, Nat.sub(sn, bn)), Nat.sub(Nat.add(P, sn), bn), BL.nat_add_sub_assoc(P, sn, bn, hle_n)),
            BL.nat_add_comm(P, Nat.sub(sn, bn)))),
        Equal.trans(Nat, Nat.add(Nat.sub(sn, bn), P), Nat.add(B.bin_to_nat(B.bin_sub(sb, bb)), P), B.bin_to_nat(B.bin_add(B.bin_sub(sb, bb), B.bin_pow2(k))),
          Equal.cong(Nat, Nat, x => Nat.add(x, P), Nat.sub(sn, bn), B.bin_to_nat(B.bin_sub(sb, bb)),
            Equal.sym(Nat, B.bin_to_nat(B.bin_sub(sb, bb)), Nat.sub(sn, bn), BL.bin_to_nat_sub(sb, bb))),
          Equal.sym(Nat, B.bin_to_nat(B.bin_add(B.bin_sub(sb, bb), B.bin_pow2(k))), Nat.add(B.bin_to_nat(B.bin_sub(sb, bb)), P), BL.bin_to_nat_add(B.bin_sub(sb, bb), B.bin_pow2(k)))))))
  +hsub_lt_P = Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(B.bin_sub(sb, bb)), P), Nat.is_lt(Nat.sub(sn, bn), P), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, P), B.bin_to_nat(B.bin_sub(sb, bb)), Nat.sub(sn, bn), BL.bin_to_nat_sub(sb, bb)),
    BL.nat_lt_of_le_lt(Nat.sub(sn, bn), sn, P, BL.nat_sub_le(sn, bn), hsb_lt_P_n))
  Equal.trans(B.Bin, B.bin_mod(B.bin_sub(B.bin_add(sb, B.bin_pow2(k)), bb), B.bin_pow2(k)),
    B.bin_mod(B.bin_add(B.bin_sub(sb, bb), B.bin_pow2(k)), B.bin_pow2(k)), B.bin_sub(sb, bb),
    Equal.cong(B.Bin, B.Bin, x => B.bin_mod(x, B.bin_pow2(k)), B.bin_sub(B.bin_add(sb, B.bin_pow2(k)), bb), B.bin_add(B.bin_sub(sb, bb), B.bin_pow2(k)), e_sub_add),
    Equal.trans(B.Bin, B.bin_mod(B.bin_add(B.bin_sub(sb, bb), B.bin_pow2(k)), B.bin_pow2(k)), B.bin_mod(B.bin_sub(sb, bb), B.bin_pow2(k)), B.bin_sub(sb, bb),
      bin_mod_add_pow2(k, B.bin_sub(sb, bb)),
      Equal.sym(B.Bin, B.bin_sub(sb, bb), B.bin_mod(B.bin_sub(sb, bb), B.bin_pow2(k)), bin_mod_pow2_small(k, B.bin_sub(sb, bb), BL.bin_sub_canon(sb, bb, hsb), hsub_lt_P))))

law u32_divmod_step_eq:
  for +p: Nat
  for +a0: Bool
  for +q: Word(p)
  for +r: U32
  for +b: U32
  for +hbz: {B.bin_is_zero(B.u32_to_bin(b)) == False{} : Bool}
  for +hlt: {B.bin_is_lt(B.u32_to_bin(r), B.u32_to_bin(b)) == True{} : Bool}
  for ts: Bool & Word(32n)
  for +hts: {B.bin_cons(a0, B.u32_to_bin(r)) == Bool.pick(B.Bin, Pair.fst(Bool, Word(32n), ts), B.bin_add(B.bin_pow2(32n), B.word_to_bin(32n, Pair.snd(Bool, Word(32n), ts))), B.word_to_bin(32n, Pair.snd(Bool, Word(32n), ts))) : B.Bin}
  {(B.word_to_bin(1n+p, Pair.fst(Word(1n+p), U32, U32.divmod.go.shl(p, q, b, ts))),
    B.u32_to_bin(Pair.snd(Word(1n+p), U32, U32.divmod.go.shl(p, q, b, ts)))) ==
   B.bin_divmod_step(a0, B.u32_to_bin(b), (B.word_to_bin(p, q), B.u32_to_bin(r))) : B.Bin & B.Bin}
def u32_divmod_step_eq(p, a0, q, r, b, hbz, hlt, ts, hts):
  match ts:
    case Tuple{True{}, +s}:
      +s2 = {U32{s} : U32}
      +qb = B.word_to_bin(p, q); +rb = B.u32_to_bin(r); +r2 = B.bin_cons(a0, rb); +bb = B.u32_to_bin(b); +sb = B.word_to_bin(32n, s)
      +hge_bin = Equal.trans(Bool, B.bin_is_ge(r2, bb), B.bin_is_ge(B.bin_add(B.bin_pow2(32n), sb), bb), True{},
        Equal.cong(B.Bin, Bool, x => B.bin_is_ge(x, bb), r2, B.bin_add(B.bin_pow2(32n), sb), hts),
        bin_ge_add_pow2_gen(32n, bb, sb, u32_to_bin_lt_pow2(b)))
      +erem = Equal.trans(B.Bin, B.u32_to_bin(U32.sub(s2, b)),
        B.bin_mod(B.bin_sub(B.bin_add(sb, B.bin_pow2(32n)), bb), B.bin_pow2(32n)), B.bin_sub(r2, bb),
        u32_sub_bin(s2, b),
        bin_sub_mod_t_gen(32n, a0, rb, sb, bb, u32_to_bin_canon(r), WL.word_to_bin_canon(32n, s), hbz, hts, hlt, u32_to_bin_lt_pow2(b)))
      %Equal.sym(Bool, B.bin_is_ge(r2, bb), True{}, hge_bin) :
        {(B.BCon{True{}, qb}, B.u32_to_bin(U32.sub(s2, b))) == Bool.pick(B.Bin & B.Bin, _, (B.BCon{True{}, qb}, B.bin_sub(r2, bb)), (B.bin_cons(False{}, qb), r2)) : B.Bin & B.Bin}
      Equal.cong(B.Bin, B.Bin & B.Bin, x => (B.BCon{True{}, qb}, x), B.u32_to_bin(U32.sub(s2, b)), B.bin_sub(r2, bb), erem)
    case Tuple{False{}, +s}:
      +s2 = {U32{s} : U32}
      +qb = B.word_to_bin(p, q); +rb = B.u32_to_bin(r); +r2 = B.bin_cons(a0, rb); +bb = B.u32_to_bin(b); +sb = B.word_to_bin(32n, s)
      +ege = Equal.trans(Bool, U32.is_ge(s2, b), B.bin_is_ge(sb, bb), B.bin_is_ge(r2, bb),
        u32_is_ge_bin(s2, b),
        Equal.cong(B.Bin, Bool, x => B.bin_is_ge(x, bb), sb, r2, Equal.sym(B.Bin, r2, sb, hts)))
      %ege : {(B.word_to_bin(1n+p, Pair.fst(Word(1n+p), U32, U32.divmod.go.fin(p, q, s2, b, U32.is_ge(s2, b)))),
               B.u32_to_bin(Pair.snd(Word(1n+p), U32, U32.divmod.go.fin(p, q, s2, b, U32.is_ge(s2, b))))) ==
              Bool.pick(B.Bin & B.Bin, _, (B.BCon{True{}, qb}, B.bin_sub(r2, bb)), (B.bin_cons(False{}, qb), r2)) : B.Bin & B.Bin}
      BL.bool_split_eq(U32.is_ge(s2, b),
        g => {(B.word_to_bin(1n+p, Pair.fst(Word(1n+p), U32, U32.divmod.go.fin(p, q, s2, b, g))),
               B.u32_to_bin(Pair.snd(Word(1n+p), U32, U32.divmod.go.fin(p, q, s2, b, g)))) ==
              Bool.pick(B.Bin & B.Bin, g, (B.BCon{True{}, qb}, B.bin_sub(r2, bb)), (B.bin_cons(False{}, qb), r2)) : B.Bin & B.Bin},
        ht =>
          +hge_bin = Equal.trans(Bool, B.bin_is_ge(sb, bb), U32.is_ge(s2, b), True{}, Equal.sym(Bool, U32.is_ge(s2, b), B.bin_is_ge(sb, bb), u32_is_ge_bin(s2, b)), ht)
          +erem = Equal.trans(B.Bin, B.u32_to_bin(U32.sub(s2, b)), B.bin_sub(sb, bb), B.bin_sub(r2, bb),
            Equal.trans(B.Bin, B.u32_to_bin(U32.sub(s2, b)), B.bin_mod(B.bin_sub(B.bin_add(sb, B.bin_pow2(32n)), bb), B.bin_pow2(32n)), B.bin_sub(sb, bb),
              u32_sub_bin(s2, b), bin_sub_mod_f_gen(32n, sb, bb, WL.word_to_bin_canon(32n, s), hge_bin, WL.word_lt_pow2(32n, s))),
            Equal.cong(B.Bin, B.Bin, x => B.bin_sub(x, bb), sb, r2, Equal.sym(B.Bin, r2, sb, hts)))
          Equal.cong(B.Bin, B.Bin & B.Bin, x => (B.BCon{True{}, qb}, x), B.u32_to_bin(U32.sub(s2, b)), B.bin_sub(r2, bb), erem),
        _ => Equal.cong(B.Bin, B.Bin & B.Bin, x => (B.bin_cons(False{}, qb), x), sb, r2, Equal.sym(B.Bin, r2, sb, hts)))

law u32_divmod_rec_ok:
  for +p: Nat
  for +a0: Bool
  for +hi: Word(p)
  for +b: U32
  for +hbz: {B.bin_is_zero(B.u32_to_bin(b)) == False{} : Bool}
  for qr: Word(p) & U32
  for +hok: BL.DivOk<Word.to_nat(p, hi), B.bin_to_nat(B.u32_to_bin(b)), (B.word_to_bin(p, Pair.fst(Word(p), U32, qr)), B.u32_to_bin(Pair.snd(Word(p), U32, qr)))>
  BL.DivOk<Word.to_nat(1n+p, WCon{a0, hi}), B.bin_to_nat(B.u32_to_bin(b)),
    (B.word_to_bin(1n+p, Pair.fst(Word(1n+p), U32, U32.divmod.go.rec(p, a0, b, qr))), B.u32_to_bin(Pair.snd(Word(1n+p), U32, U32.divmod.go.rec(p, a0, b, qr))))>
def u32_divmod_rec_ok(p, a0, hi, b, hbz, qr, hok):
  match a0 qr:
    case False{} Tuple{+q, U32{+rw}}:
      +hlt_n = BL.DivOk.lt(Word.to_nat(p, hi), B.bin_to_nat(B.u32_to_bin(b)), (B.word_to_bin(p, q), B.word_to_bin(32n, rw)), hok)
      +hlt = Equal.trans(Bool, B.bin_is_lt(B.word_to_bin(32n, rw), B.u32_to_bin(b)),
        Nat.is_lt(B.bin_to_nat(B.word_to_bin(32n, rw)), B.bin_to_nat(B.u32_to_bin(b))), True{},
        Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), B.bin_cmp(B.word_to_bin(32n, rw), B.u32_to_bin(b)),
          Nat.cmp(B.bin_to_nat(B.word_to_bin(32n, rw)), B.bin_to_nat(B.u32_to_bin(b))), BL.bin_cmp_to_nat(B.word_to_bin(32n, rw), B.u32_to_bin(b))), hlt_n)
      +estep = u32_divmod_step_eq(p, False{}, q, U32{rw}, b, hbz, hlt, Word.shl.out(32n, False{}, rw), WL.word_shl_out_bin(32n, False{}, rw))
      +hstep = BL.bin_divmod_step_ok(False{}, Word.to_nat(p, hi), B.u32_to_bin(b), B.word_to_bin(p, q), B.word_to_bin(32n, rw), hbz, hok)
      %Equal.sym(B.Bin & B.Bin,
        (B.word_to_bin(1n+p, Pair.fst(Word(1n+p), U32, U32.divmod.go.shl(p, q, b, Word.shl.out(32n, False{}, rw)))),
         B.u32_to_bin(Pair.snd(Word(1n+p), U32, U32.divmod.go.shl(p, q, b, Word.shl.out(32n, False{}, rw))))),
        B.bin_divmod_step(False{}, B.u32_to_bin(b), (B.word_to_bin(p, q), B.word_to_bin(32n, rw))),
        estep) : BL.DivOk<Nat.double(Word.to_nat(p, hi)), B.bin_to_nat(B.u32_to_bin(b)), _>
      hstep
    case True{} Tuple{+q, U32{+rw}}:
      +hlt_n = BL.DivOk.lt(Word.to_nat(p, hi), B.bin_to_nat(B.u32_to_bin(b)), (B.word_to_bin(p, q), B.word_to_bin(32n, rw)), hok)
      +hlt = Equal.trans(Bool, B.bin_is_lt(B.word_to_bin(32n, rw), B.u32_to_bin(b)),
        Nat.is_lt(B.bin_to_nat(B.word_to_bin(32n, rw)), B.bin_to_nat(B.u32_to_bin(b))), True{},
        Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), B.bin_cmp(B.word_to_bin(32n, rw), B.u32_to_bin(b)),
          Nat.cmp(B.bin_to_nat(B.word_to_bin(32n, rw)), B.bin_to_nat(B.u32_to_bin(b))), BL.bin_cmp_to_nat(B.word_to_bin(32n, rw), B.u32_to_bin(b))), hlt_n)
      +estep = u32_divmod_step_eq(p, True{}, q, U32{rw}, b, hbz, hlt, Word.shl.out(32n, True{}, rw), WL.word_shl_out_bin(32n, True{}, rw))
      +hstep = BL.bin_divmod_step_ok(True{}, Word.to_nat(p, hi), B.u32_to_bin(b), B.word_to_bin(p, q), B.word_to_bin(32n, rw), hbz, hok)
      %Equal.sym(B.Bin & B.Bin,
        (B.word_to_bin(1n+p, Pair.fst(Word(1n+p), U32, U32.divmod.go.shl(p, q, b, Word.shl.out(32n, True{}, rw)))),
         B.u32_to_bin(Pair.snd(Word(1n+p), U32, U32.divmod.go.shl(p, q, b, Word.shl.out(32n, True{}, rw))))),
        B.bin_divmod_step(True{}, B.u32_to_bin(b), (B.word_to_bin(p, q), B.word_to_bin(32n, rw))),
        estep) : BL.DivOk<1n+Nat.double(Word.to_nat(p, hi)), B.bin_to_nat(B.u32_to_bin(b)), _>
      hstep

law u32_divmod_go_ok:
  for +m: Nat
  for +a: Word(m)
  for +b: U32
  for +hbz: {B.bin_is_zero(B.u32_to_bin(b)) == False{} : Bool}
  BL.DivOk<Word.to_nat(m, a), B.bin_to_nat(B.u32_to_bin(b)),
    (B.word_to_bin(m, Pair.fst(Word(m), U32, U32.divmod.go(m, a, b))), B.u32_to_bin(Pair.snd(Word(m), U32, U32.divmod.go(m, a, b))))>
def u32_divmod_go_ok(m, a, b, hbz):
  match m:
    case 0n:
      match a:
        case WNil{}:
          e0 = Equal.cong(Nat, Nat, x => Nat.add(x, 0n), Nat.mul(B.bin_to_nat(B.u32_to_bin(b)), 0n), 0n, BL.nat_mul_zero_r(B.bin_to_nat(B.u32_to_bin(b))))
          BL.DivOk{e0, BL.bin_pos_of_nonzero(B.u32_to_bin(b), hbz)}
    case 1n+p:
      match a:
        case WCon{a0, hi}:
          u32_divmod_rec_ok(p, a0, hi, b, hbz, U32.divmod.go(p, hi, b), u32_divmod_go_ok(p, hi, b, hbz))

law u32_div_fin_bin:
  for qr: Word(32n) & U32
  {B.u32_to_bin(U32.div.fin(qr)) == B.word_to_bin(32n, Pair.fst(Word(32n), U32, qr)) : B.Bin}
def u32_div_fin_bin(qr):
  match qr:
    case Tuple{_, _}: {==}

law u32_mod_fin_bin:
  for qr: Word(32n) & U32
  {B.u32_to_bin(U32.mod.fin(qr)) == B.u32_to_bin(Pair.snd(Word(32n), U32, qr)) : B.Bin}
def u32_mod_fin_bin(qr):
  match qr:
    case Tuple{_, _}: {==}

law u32_div_bin:
  for +a: U32
  for +b: U32
  {B.u32_to_bin(U32.div(a, b)) == Bool.pick(B.Bin, B.bin_is_eq(B.u32_to_bin(b), B.bin_zero()), B.bin_zero(), B.bin_div(B.u32_to_bin(a), B.u32_to_bin(b))) : B.Bin}
def u32_div_bin(a, b):
  match a b:
    case U32{+aw} U32{+bw}:
      +b2 = {U32{bw} : U32}
      %u32_is_zero_bin(b2) : {B.u32_to_bin(U32.div.if(aw, b2, U32.is_zero(b2))) == Bool.pick(B.Bin, _, B.bin_zero(), B.bin_div(B.word_to_bin(32n, aw), B.u32_to_bin(b2))) : B.Bin}
      BL.bool_split_eq(U32.is_zero(b2),
        z => {B.u32_to_bin(U32.div.if(aw, b2, z)) == Bool.pick(B.Bin, z, B.bin_zero(), B.bin_div(B.word_to_bin(32n, aw), B.u32_to_bin(b2))) : B.Bin},
        _ => {==},
        hz =>
          +hbz = Equal.trans(Bool, B.bin_is_zero(B.u32_to_bin(b2)), U32.is_zero(b2), False{},
            Equal.sym(Bool, U32.is_zero(b2), B.bin_is_zero(B.u32_to_bin(b2)), u32_is_zero_eq_bin_is_zero(b2)), hz)
          +hok = u32_divmod_go_ok(32n, aw, b2, hbz)
          +qw = Pair.fst(Word(32n), U32, U32.divmod.go(32n, aw, b2))
          +q = B.word_to_bin(32n, qw)
          +r = B.u32_to_bin(Pair.snd(Word(32n), U32, U32.divmod.go(32n, aw, b2)))
          Equal.trans(B.Bin, B.u32_to_bin(U32.div.fin(U32.divmod.go(32n, aw, b2))), q, B.bin_div(B.word_to_bin(32n, aw), B.u32_to_bin(b2)),
            u32_div_fin_bin(U32.divmod.go(32n, aw, b2)),
            BL.bin_div_by_spec(B.word_to_bin(32n, aw), B.u32_to_bin(b2), q, r, hbz, WL.word_to_bin_canon(32n, qw),
              BL.DivOk{
                Equal.trans(Nat, Nat.add(Nat.mul(B.bin_to_nat(B.u32_to_bin(b2)), B.bin_to_nat(q)), B.bin_to_nat(r)),
                  Word.to_nat(32n, aw), B.bin_to_nat(B.word_to_bin(32n, aw)),
                  BL.DivOk.eq(Word.to_nat(32n, aw), B.bin_to_nat(B.u32_to_bin(b2)), (q, r), hok), WL.word_to_nat_eq_bin_to_nat(32n, aw)),
                BL.DivOk.lt(Word.to_nat(32n, aw), B.bin_to_nat(B.u32_to_bin(b2)), (q, r), hok)})))

law u32_div_bin_total:
  for +a: U32
  for +b: U32
  {B.u32_to_bin(U32.div(a, b)) == B.bin_div(B.u32_to_bin(a), B.u32_to_bin(b)) : B.Bin}
def u32_div_bin_total(a, b):
  Equal.trans(B.Bin, B.u32_to_bin(U32.div(a, b)),
    Bool.pick(B.Bin, B.bin_is_eq(B.u32_to_bin(b), B.bin_zero()), B.bin_zero(), B.bin_div(B.u32_to_bin(a), B.u32_to_bin(b))),
    B.bin_div(B.u32_to_bin(a), B.u32_to_bin(b)),
    u32_div_bin(a, b),
    Equal.trans(B.Bin,
      Bool.pick(B.Bin, B.bin_is_eq(B.u32_to_bin(b), B.bin_zero()), B.bin_zero(), B.bin_div(B.u32_to_bin(a), B.u32_to_bin(b))),
      Bool.pick(B.Bin, B.bin_is_zero(B.u32_to_bin(b)), B.bin_zero(), B.bin_div(B.u32_to_bin(a), B.u32_to_bin(b))),
      B.bin_div(B.u32_to_bin(a), B.u32_to_bin(b)),
      Equal.cong(Bool, B.Bin, z => Bool.pick(B.Bin, z, B.bin_zero(), B.bin_div(B.u32_to_bin(a), B.u32_to_bin(b))),
        B.bin_is_eq(B.u32_to_bin(b), B.bin_zero()), B.bin_is_zero(B.u32_to_bin(b)), bin_is_eq_nil_iff_zero(B.u32_to_bin(b))),
      BL.bool_split(z => {Bool.pick(B.Bin, z, B.bin_zero(), Pair.fst(B.Bin, B.Bin, Bool.pick(B.Bin & B.Bin, z, (B.BNil{}, B.u32_to_bin(a)), B.bin_divmod_go(B.u32_to_bin(a), B.u32_to_bin(b))))) == Pair.fst(B.Bin, B.Bin, Bool.pick(B.Bin & B.Bin, z, (B.BNil{}, B.u32_to_bin(a)), B.bin_divmod_go(B.u32_to_bin(a), B.u32_to_bin(b)))) : B.Bin},
        B.bin_is_zero(B.u32_to_bin(b)), {==}, {==})))

law u32_mod_bin:
  for +a: U32
  for +b: U32
  {B.u32_to_bin(U32.mod(a, b)) == Bool.pick(B.Bin, B.bin_is_eq(B.u32_to_bin(b), B.bin_zero()), B.u32_to_bin(a), B.bin_mod(B.u32_to_bin(a), B.u32_to_bin(b))) : B.Bin}
def u32_mod_bin(a, b):
  match a b:
    case U32{+aw} U32{+bw}:
      +b2 = {U32{bw} : U32}
      %u32_is_zero_bin(b2) : {B.u32_to_bin(U32.mod.if(aw, b2, U32.is_zero(b2))) == Bool.pick(B.Bin, _, B.word_to_bin(32n, aw), B.bin_mod(B.word_to_bin(32n, aw), B.u32_to_bin(b2))) : B.Bin}
      BL.bool_split_eq(U32.is_zero(b2),
        z => {B.u32_to_bin(U32.mod.if(aw, b2, z)) == Bool.pick(B.Bin, z, B.word_to_bin(32n, aw), B.bin_mod(B.word_to_bin(32n, aw), B.u32_to_bin(b2))) : B.Bin},
        _ => {==},
        hz =>
          +hbz = Equal.trans(Bool, B.bin_is_zero(B.u32_to_bin(b2)), U32.is_zero(b2), False{},
            Equal.sym(Bool, U32.is_zero(b2), B.bin_is_zero(B.u32_to_bin(b2)), u32_is_zero_eq_bin_is_zero(b2)), hz)
          +hok = u32_divmod_go_ok(32n, aw, b2, hbz)
          +q = B.word_to_bin(32n, Pair.fst(Word(32n), U32, U32.divmod.go(32n, aw, b2)))
          +ru = Pair.snd(Word(32n), U32, U32.divmod.go(32n, aw, b2))
          +r = B.u32_to_bin(ru)
          Equal.trans(B.Bin, B.u32_to_bin(U32.mod.fin(U32.divmod.go(32n, aw, b2))), r, B.bin_mod(B.word_to_bin(32n, aw), B.u32_to_bin(b2)),
            u32_mod_fin_bin(U32.divmod.go(32n, aw, b2)),
            BL.bin_mod_by_spec(B.word_to_bin(32n, aw), B.u32_to_bin(b2), q, r, hbz, WL.word_to_bin_canon(32n, aw), u32_to_bin_canon(ru),
              BL.DivOk{
                Equal.trans(Nat, Nat.add(Nat.mul(B.bin_to_nat(B.u32_to_bin(b2)), B.bin_to_nat(q)), B.bin_to_nat(r)),
                  Word.to_nat(32n, aw), B.bin_to_nat(B.word_to_bin(32n, aw)),
                  BL.DivOk.eq(Word.to_nat(32n, aw), B.bin_to_nat(B.u32_to_bin(b2)), (q, r), hok), WL.word_to_nat_eq_bin_to_nat(32n, aw)),
                BL.DivOk.lt(Word.to_nat(32n, aw), B.bin_to_nat(B.u32_to_bin(b2)), (q, r), hok)})))

law u32_mod_bin_total:
  for +a: U32
  for +b: U32
  {B.u32_to_bin(U32.mod(a, b)) == B.bin_mod(B.u32_to_bin(a), B.u32_to_bin(b)) : B.Bin}
def u32_mod_bin_total(a, b):
  Equal.trans(B.Bin, B.u32_to_bin(U32.mod(a, b)),
    Bool.pick(B.Bin, B.bin_is_eq(B.u32_to_bin(b), B.bin_zero()), B.u32_to_bin(a), B.bin_mod(B.u32_to_bin(a), B.u32_to_bin(b))),
    B.bin_mod(B.u32_to_bin(a), B.u32_to_bin(b)),
    u32_mod_bin(a, b),
    Equal.trans(B.Bin,
      Bool.pick(B.Bin, B.bin_is_eq(B.u32_to_bin(b), B.bin_zero()), B.u32_to_bin(a), B.bin_mod(B.u32_to_bin(a), B.u32_to_bin(b))),
      Bool.pick(B.Bin, B.bin_is_zero(B.u32_to_bin(b)), B.u32_to_bin(a), B.bin_mod(B.u32_to_bin(a), B.u32_to_bin(b))),
      B.bin_mod(B.u32_to_bin(a), B.u32_to_bin(b)),
      Equal.cong(Bool, B.Bin, z => Bool.pick(B.Bin, z, B.u32_to_bin(a), B.bin_mod(B.u32_to_bin(a), B.u32_to_bin(b))),
        B.bin_is_eq(B.u32_to_bin(b), B.bin_zero()), B.bin_is_zero(B.u32_to_bin(b)), bin_is_eq_nil_iff_zero(B.u32_to_bin(b))),
      BL.bool_split(z => {Bool.pick(B.Bin, z, B.u32_to_bin(a), Pair.snd(B.Bin, B.Bin, Bool.pick(B.Bin & B.Bin, z, (B.BNil{}, B.u32_to_bin(a)), B.bin_divmod_go(B.u32_to_bin(a), B.u32_to_bin(b))))) == Pair.snd(B.Bin, B.Bin, Bool.pick(B.Bin & B.Bin, z, (B.BNil{}, B.u32_to_bin(a)), B.bin_divmod_go(B.u32_to_bin(a), B.u32_to_bin(b)))) : B.Bin},
        B.bin_is_zero(B.u32_to_bin(b)), {==}, {==})))

# ============================================================
# 6. Char bridges (Char.is_eq, Char.from_u32, Char.to_u32)
# ============================================================

law char_to_bin_canon:
  for c: Char
  {B.bin_is_canon(B.char_to_bin(c)) == True{} : Bool}
def char_to_bin_canon(c):
  match c:
    case Chr{u}: u32_to_bin_canon(u)

law char_from_to_bin:
  for c: Char
  {B.char_from_bin(B.char_to_bin(c)) == c : Char}
def char_from_to_bin(c):
  match c:
    case Chr{+u}:
      Equal.cong(U32, Char, x => Chr{x}, B.u32_from_bin(B.u32_to_bin(u)), u, u32_from_to_bin(u))

law char_from_u32_bin:
  for u: U32
  {B.char_to_bin(Char.from_u32(u)) == B.u32_to_bin(u) : B.Bin}
def char_from_u32_bin(u):
  {==}

law char_to_u32_bin:
  for c: Char
  {B.u32_to_bin(Char.to_u32(c)) == B.char_to_bin(c) : B.Bin}
def char_to_u32_bin(c):
  match c:
    case Chr{_}: {==}

law char_is_eq_bin:
  for a: Char
  for b: Char
  {Char.is_eq(a, b) == B.bin_is_eq(B.char_to_bin(a), B.char_to_bin(b)) : Bool}
def char_is_eq_bin(a, b):
  match a b:
    case Chr{u} Chr{v}: u32_is_eq_bin(u, v)

law char_to_from_u32:
  for u: U32
  {Char.to_u32(Char.from_u32(u)) == u : U32}
def char_to_from_u32(u):
  {==}

law char_from_to_u32:
  for c: Char
  {Char.from_u32(Char.to_u32(c)) == c : Char}
def char_from_to_u32(c):
  match c:
    case Chr{_}: {==}

# --- One more decimal digit ---

law bin_times_one:
  for +b: B.Bin
  {B.bin_to_nat(b) == Nat.mul(B.bin_to_nat(b), 1n) : Nat}
def bin_times_one(b):
  Equal.sym(Nat, Nat.mul(B.bin_to_nat(b), 1n), B.bin_to_nat(b), BL.nat_mul_one_r(B.bin_to_nat(b)))

law bin_times_double:
  for +b: B.Bin
  for +k: Nat
  for +c: B.Bin
  for h: {B.bin_to_nat(c) == Nat.mul(B.bin_to_nat(b), k) : Nat}
  {B.bin_to_nat(B.bin_shl1(c)) == Nat.mul(B.bin_to_nat(b), Nat.double(k)) : Nat}
def bin_times_double(b, k, c, h):
  Equal.trans(Nat, B.bin_to_nat(B.bin_shl1(c)), Nat.double(B.bin_to_nat(c)), Nat.mul(B.bin_to_nat(b), Nat.double(k)),
    BL.bin_to_nat_cons(False{}, c),
    Equal.trans(Nat, Nat.double(B.bin_to_nat(c)), Nat.double(Nat.mul(B.bin_to_nat(b), k)), Nat.mul(B.bin_to_nat(b), Nat.double(k)),
      Equal.cong(Nat, Nat, z => Nat.double(z), B.bin_to_nat(c), Nat.mul(B.bin_to_nat(b), k), h),
      Equal.sym(Nat, Nat.mul(B.bin_to_nat(b), Nat.double(k)), Nat.double(Nat.mul(B.bin_to_nat(b), k)), BL.nat_mul_double_r(B.bin_to_nat(b), k))))

law bin_times_ten:
  for +b: B.Bin
  {B.bin_to_nat(B.bin_mul10(b)) == Nat.mul(B.bin_to_nat(b), 10n) : Nat}
def bin_times_ten(b):
  +x = B.bin_to_nat(b)
  +b2 = B.bin_shl1(b)
  +b8 = B.bin_shl1(B.bin_shl1(b2))
  Equal.trans(Nat, B.bin_to_nat(B.bin_add(b2, b8)), Nat.add(B.bin_to_nat(b2), B.bin_to_nat(b8)), Nat.mul(x, 10n),
    BL.bin_to_nat_add(b2, b8),
    Equal.trans(Nat, Nat.add(B.bin_to_nat(b2), B.bin_to_nat(b8)), Nat.add(Nat.mul(x, 2n), Nat.mul(x, 8n)), Nat.mul(x, 10n),
      Equal.trans(Nat, Nat.add(B.bin_to_nat(b2), B.bin_to_nat(b8)), Nat.add(Nat.mul(x, 2n), B.bin_to_nat(b8)), Nat.add(Nat.mul(x, 2n), Nat.mul(x, 8n)),
        Equal.cong(Nat, Nat, z => Nat.add(z, B.bin_to_nat(b8)), B.bin_to_nat(b2), Nat.mul(x, 2n), bin_times_double(b, 1n, b, bin_times_one(b))),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(x, 2n), z), B.bin_to_nat(b8), Nat.mul(x, 8n), bin_times_double(b, 4n, B.bin_shl1(b2), bin_times_double(b, 2n, b2, bin_times_double(b, 1n, b, bin_times_one(b)))))),
      Equal.sym(Nat, Nat.mul(x, 10n), Nat.add(Nat.mul(x, 2n), Nat.mul(x, 8n)), BL.nat_mul_dist_l(x, 2n, 8n))))

law bin_one_more_digit:
  for +b: B.Bin
  for +c: U32
  {B.bin_to_nat(B.bin_add(B.bin_mul10(b), B.bin_sub(B.u32_to_bin(c), B.u32_to_bin(48)))) == Nat.add(Nat.mul(B.bin_to_nat(b), 10n), Nat.sub(U32.to_nat(c), 48n)) : Nat}
def bin_one_more_digit(b, c):
  +d = B.bin_sub(B.u32_to_bin(c), B.u32_to_bin(48))
  Equal.trans(Nat, B.bin_to_nat(B.bin_add(B.bin_mul10(b), d)), Nat.add(B.bin_to_nat(B.bin_mul10(b)), B.bin_to_nat(d)), Nat.add(Nat.mul(B.bin_to_nat(b), 10n), Nat.sub(U32.to_nat(c), 48n)),
    BL.bin_to_nat_add(B.bin_mul10(b), d),
    Equal.trans(Nat, Nat.add(B.bin_to_nat(B.bin_mul10(b)), B.bin_to_nat(d)), Nat.add(Nat.mul(B.bin_to_nat(b), 10n), B.bin_to_nat(d)), Nat.add(Nat.mul(B.bin_to_nat(b), 10n), Nat.sub(U32.to_nat(c), 48n)),
      Equal.cong(Nat, Nat, z => Nat.add(z, B.bin_to_nat(d)), B.bin_to_nat(B.bin_mul10(b)), Nat.mul(B.bin_to_nat(b), 10n), bin_times_ten(b)),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(B.bin_to_nat(b), 10n), z), B.bin_to_nat(d), Nat.sub(U32.to_nat(c), 48n),
        Equal.trans(Nat, B.bin_to_nat(d), Nat.sub(B.bin_to_nat(B.u32_to_bin(c)), 48n), Nat.sub(U32.to_nat(c), 48n),
          BL.bin_to_nat_sub(B.u32_to_bin(c), B.u32_to_bin(48)),
          Equal.cong(Nat, Nat, z => Nat.sub(z, 48n), B.bin_to_nat(B.u32_to_bin(c)), U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), B.bin_to_nat(B.u32_to_bin(c)), u32_to_nat_bin(c)))))))
