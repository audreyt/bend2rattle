import Base
import ./bin.bend as B
import ./bin_lemmas.bend as BL
import ./word_lemmas.bend as WL

# Untrusted, Bend-checked zero-axiom lemmas proving that exact domain limits
# emitted by bend2rattle hold for every value of U32, Char, and Word(n).

law lim_word_le_ones:
  for +n: Nat
  for +w: Word(n)
  {B.bin_is_le(B.word_to_bin(n, w), B.bin_ones(n)) == True{} : Bool}
def lim_word_le_ones(n, w):
  Equal.trans(Bool, B.bin_is_le(B.word_to_bin(n, w), B.bin_ones(n)),
    Nat.is_le(B.bin_to_nat(B.word_to_bin(n, w)), B.bin_to_nat(B.bin_ones(n))), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c),
      B.bin_cmp(B.word_to_bin(n, w), B.bin_ones(n)),
      Nat.cmp(B.bin_to_nat(B.word_to_bin(n, w)), B.bin_to_nat(B.bin_ones(n))),
      BL.bin_cmp_to_nat(B.word_to_bin(n, w), B.bin_ones(n))),
    WL.word_le_ones_nat(n, w))

law lim_u32_le_max:
  for +x: U32
  {B.bin_is_le(B.u32_to_bin(x), B.dec_to_bin("4294967295")) == True{} : Bool}
def lim_u32_le_max(x):
  match x:
    case U32{w}: lim_word_le_ones(32n, w)

law lim_char_le_max:
  for +c: Char
  {B.bin_is_le(B.char_to_bin(c), B.dec_to_bin("4294967295")) == True{} : Bool}
def lim_char_le_max(c):
  match c:
    case Chr{u}: lim_u32_le_max(u)

law lim_and_true:
  for -a: Bool
  for -b: Bool
  for ha: {a == True{} : Bool}
  for hb: {b == True{} : Bool}
  {Bool.and(a, b) == True{} : Bool}
def lim_and_true(a, b, ha, hb):
  Equal.trans(Bool, Bool.and(a, b), Bool.and(True{}, b), True{},
    Equal.cong(Bool, Bool, x => Bool.and(x, b), a, True{}, ha), hb)

law lim_nat_eq_refl:
  for +n: Nat
  {Nat.is_eq(n, n) == True{} : Bool}
def lim_nat_eq_refl(n):
  match n:
    case 0n: {==}
    case 1n+p: lim_nat_eq_refl(p)

law lim_bin_eq_refl:
  for +a: B.Bin
  {B.bin_is_eq(a, a) == True{} : Bool}
def lim_bin_eq_refl(a):
  Equal.trans(Bool, B.bin_is_eq(a, a), Nat.is_eq(B.bin_to_nat(a), B.bin_to_nat(a)), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), B.bin_cmp(a, a), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(a)),
      BL.bin_cmp_to_nat(a, a)),
    lim_nat_eq_refl(B.bin_to_nat(a)))

law lim_bin_eq_of_eq:
  for -a: B.Bin
  for +b: B.Bin
  for h: {a == b : B.Bin}
  {B.bin_is_eq(a, b) == True{} : Bool}
def lim_bin_eq_of_eq(a, b, h):
  Equal.trans(Bool, B.bin_is_eq(a, b), B.bin_is_eq(b, b), True{},
    Equal.cong(B.Bin, Bool, x => B.bin_is_eq(x, b), a, b, h), lim_bin_eq_refl(b))

law lim_bin_add_one:
  for +n: Nat
  {B.bin_add(B.dec_to_bin("1"), B.nat_to_bin(n)) == B.nat_to_bin(1n+n) : B.Bin}
def lim_bin_add_one(n):
  BL.bin_eq_of_to_nat(B.bin_add(B.bin_one(), B.nat_to_bin(n)), B.nat_to_bin(1n+n),
    BL.bin_add_canon(B.bin_one(), B.nat_to_bin(n), {==}, BL.nat_to_bin_canon(n)), BL.nat_to_bin_canon(1n+n),
    Equal.trans(Nat, B.bin_to_nat(B.bin_add(B.bin_one(), B.nat_to_bin(n))),
      Nat.add(1n, B.bin_to_nat(B.nat_to_bin(n))), B.bin_to_nat(B.nat_to_bin(1n+n)),
      BL.bin_to_nat_add(B.bin_one(), B.nat_to_bin(n)),
      Equal.trans(Nat, 1n+B.bin_to_nat(B.nat_to_bin(n)), 1n+n, B.bin_to_nat(B.nat_to_bin(1n+n)),
        Equal.cong(Nat, Nat, x => 1n+x, B.bin_to_nat(B.nat_to_bin(n)), n, BL.bin_to_nat_nat_to_bin(n)),
        Equal.sym(Nat, B.bin_to_nat(B.nat_to_bin(1n+n)), 1n+n, BL.bin_to_nat_nat_to_bin(1n+n)))))

law lim_bin_step:
  for -a: B.Bin
  for +n: Nat
  for h: {a == B.nat_to_bin(n) : B.Bin}
  {B.bin_add(B.dec_to_bin("1"), a) == B.nat_to_bin(1n+n) : B.Bin}
def lim_bin_step(a, n, h):
  Equal.trans(B.Bin, B.bin_add(B.dec_to_bin("1"), a), B.bin_add(B.dec_to_bin("1"), B.nat_to_bin(n)), B.nat_to_bin(1n+n),
    Equal.cong(B.Bin, B.Bin, x => B.bin_add(B.dec_to_bin("1"), x), a, B.nat_to_bin(n), h),
    lim_bin_add_one(n))
