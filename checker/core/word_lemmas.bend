import Base
import ./bin.bend as B
import ./bin_lemmas.bend as BL

# Untrusted, Bend-checked proofs bridging width-n Word(n) operations and
# specs/Lib.antt's U32_to_word / U32_of_word helpers to canonical Bin.

# ============================================================
# 1. Basic Word(n) <-> Bin roundtrips and bounds
# ============================================================

law word_to_bin_canon:
  for +n: Nat
  for +w: Word(n)
  {B.bin_is_canon(B.word_to_bin(n, w)) == True{} : Bool}
def word_to_bin_canon(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}: BL.bin_cons_canon(b, B.word_to_bin(p, t), word_to_bin_canon(p, t))

law word_from_bin_cons:
  for n: Nat
  for b: Bool
  for t: B.Bin
  {WCon{b, B.word_from_bin(n, t)} == B.word_from_bin(1n+n, B.bin_cons(b, t)) : Word(1n+n)}
def word_from_bin_cons(n, b, t):
  match b t:
    case False{} B.BNil{}: {==}
    case False{} B.BCon{_, _}: {==}
    case True{} _: {==}

law word_from_to_bin:
  for +n: Nat
  for +w: Word(n)
  {B.word_from_bin(n, B.word_to_bin(n, w)) == w : Word(n)}
def word_from_to_bin(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Equal.trans(Word(1n+p), B.word_from_bin(1n+p, B.bin_cons(b, B.word_to_bin(p, t))),
            WCon{b, B.word_from_bin(p, B.word_to_bin(p, t))}, WCon{b, t},
            Equal.sym(Word(1n+p), WCon{b, B.word_from_bin(p, B.word_to_bin(p, t))},
              B.word_from_bin(1n+p, B.bin_cons(b, B.word_to_bin(p, t))),
              word_from_bin_cons(p, b, B.word_to_bin(p, t))),
            Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, B.word_from_bin(p, B.word_to_bin(p, t)), t, word_from_to_bin(p, t)))

law word_to_nat_eq_bin_to_nat:
  for +n: Nat
  for +w: Word(n)
  {Word.to_nat(n, w) == B.bin_to_nat(B.word_to_bin(n, w)) : Nat}
def word_to_nat_eq_bin_to_nat(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.trans(Nat, Nat.double(Word.to_nat(p, t)), Nat.double(B.bin_to_nat(B.word_to_bin(p, t))),
            B.bin_to_nat(B.bin_cons(False{}, B.word_to_bin(p, t))),
            Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(p, t), B.bin_to_nat(B.word_to_bin(p, t)), word_to_nat_eq_bin_to_nat(p, t)),
            Equal.sym(Nat, B.bin_to_nat(B.bin_cons(False{}, B.word_to_bin(p, t))), Nat.double(B.bin_to_nat(B.word_to_bin(p, t))),
              BL.bin_to_nat_cons(False{}, B.word_to_bin(p, t))))
        case WCon{True{}, t}:
          Equal.cong(Nat, Nat, x => 1n+Nat.double(x), Word.to_nat(p, t), B.bin_to_nat(B.word_to_bin(p, t)), word_to_nat_eq_bin_to_nat(p, t))

law word_to_bin_eq_nat_to_bin:
  for +n: Nat
  for +w: Word(n)
  {B.word_to_bin(n, w) == B.nat_to_bin(Word.to_nat(n, w)) : B.Bin}
def word_to_bin_eq_nat_to_bin(n, w):
  Equal.trans(B.Bin, B.word_to_bin(n, w), B.nat_to_bin(B.bin_to_nat(B.word_to_bin(n, w))), B.nat_to_bin(Word.to_nat(n, w)),
    Equal.sym(B.Bin, B.nat_to_bin(B.bin_to_nat(B.word_to_bin(n, w))), B.word_to_bin(n, w),
      BL.nat_to_bin_bin_to_nat(B.word_to_bin(n, w), word_to_bin_canon(n, w))),
    Equal.cong(Nat, B.Bin, k => B.nat_to_bin(k), B.bin_to_nat(B.word_to_bin(n, w)), Word.to_nat(n, w),
      Equal.sym(Nat, Word.to_nat(n, w), B.bin_to_nat(B.word_to_bin(n, w)), word_to_nat_eq_bin_to_nat(n, w))))

law word_zero_to_bin:
  for +n: Nat
  {B.word_to_bin(n, Word.zero(n)) == B.BNil{} : B.Bin}
def word_zero_to_bin(n):
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(B.Bin, B.Bin, x => B.bin_cons(False{}, x), B.word_to_bin(p, Word.zero(p)), B.BNil{}, word_zero_to_bin(p))

law word_from_bin_nil:
  for +n: Nat
  {B.word_from_bin(n, B.BNil{}) == Word.zero(n) : Word(n)}
def word_from_bin_nil(n):
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, B.word_from_bin(p, B.BNil{}), Word.zero(p), word_from_bin_nil(p))

law word_to_bin_from_bin_nil:
  for +n: Nat
  {B.word_to_bin(n, B.word_from_bin(n, B.BNil{})) == B.BNil{} : B.Bin}
def word_to_bin_from_bin_nil(n):
  Equal.trans(B.Bin, B.word_to_bin(n, B.word_from_bin(n, B.BNil{})), B.word_to_bin(n, Word.zero(n)), B.BNil{},
    Equal.cong(Word(n), B.Bin, w => B.word_to_bin(n, w), B.word_from_bin(n, B.BNil{}), Word.zero(n), word_from_bin_nil(n)),
    word_zero_to_bin(n))

# ============================================================
# 2. Power-of-two bin_mod / bin_div master theorems
# ============================================================

def bin_lsb(b: B.Bin) -> Bool:
  match b:
    case B.BNil{}: False{}
    case B.BCon{h, _}: h

def bin_low(+n: Nat, b: B.Bin) -> B.Bin:
  B.word_to_bin(n, B.word_from_bin(n, b))

law bin_low_canon:
  for +n: Nat
  for +b: B.Bin
  {B.bin_is_canon(bin_low(n, b)) == True{} : Bool}
def bin_low_canon(n, b):
  word_to_bin_canon(n, B.word_from_bin(n, b))

law bin_cons_lsb_shr1:
  for +b: B.Bin
  for hc: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_cons(bin_lsb(b), B.bin_shr1(b)) == b : B.Bin}
def bin_cons_lsb_shr1(b, hc):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, B.BNil{}}:
      Empty.absurd({B.BNil{} == B.BCon{False{}, B.BNil{}} : B.Bin}, BL.bool_false_ne_true(hc))
    case B.BCon{False{}, B.BCon{_, _}}: {==}
    case B.BCon{True{}, _}: {==}

law bin_lsb_cons:
  for bit: Bool
  for t: B.Bin
  {bin_lsb(B.bin_cons(bit, t)) == bit : Bool}
def bin_lsb_cons(bit, t):
  match bit t:
    case False{} B.BNil{}: {==}
    case False{} B.BCon{_, _}: {==}
    case True{} _: {==}

law bin_shr1_cons:
  for bit: Bool
  for t: B.Bin
  {B.bin_shr1(B.bin_cons(bit, t)) == t : B.Bin}
def bin_shr1_cons(bit, t):
  match bit t:
    case False{} B.BNil{}: {==}
    case False{} B.BCon{_, _}: {==}
    case True{} _: {==}

law bin_shr_step_l:
  for +n: Nat
  for +b: B.Bin
  {B.bin_shr(B.bin_shr1(b), n) == B.bin_shr(b, 1n+n) : B.Bin}
def bin_shr_step_l(n, b):
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(B.Bin, B.Bin, x => B.bin_shr1(x), B.bin_shr(B.bin_shr1(b), p), B.bin_shr(b, 1n+p), bin_shr_step_l(p, b))

law bin_low_step:
  for +p: Nat
  for +b: B.Bin
  {bin_low(1n+p, b) == B.bin_cons(bin_lsb(b), bin_low(p, B.bin_shr1(b))) : B.Bin}
def bin_low_step(p, b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{_, _}: {==}

law bin_low_cons:
  for +p: Nat
  for +bit: Bool
  for +t: B.Bin
  {bin_low(1n+p, B.bin_cons(bit, t)) == B.bin_cons(bit, bin_low(p, t)) : B.Bin}
def bin_low_cons(p, bit, t):
  Equal.trans(B.Bin, bin_low(1n+p, B.bin_cons(bit, t)),
    B.bin_cons(bin_lsb(B.bin_cons(bit, t)), bin_low(p, B.bin_shr1(B.bin_cons(bit, t)))),
    B.bin_cons(bit, bin_low(p, t)),
    bin_low_step(p, B.bin_cons(bit, t)),
    Equal.trans(B.Bin, B.bin_cons(bin_lsb(B.bin_cons(bit, t)), bin_low(p, B.bin_shr1(B.bin_cons(bit, t)))),
      B.bin_cons(bit, bin_low(p, B.bin_shr1(B.bin_cons(bit, t)))), B.bin_cons(bit, bin_low(p, t)),
      Equal.cong(Bool, B.Bin, x => B.bin_cons(x, bin_low(p, B.bin_shr1(B.bin_cons(bit, t)))), bin_lsb(B.bin_cons(bit, t)), bit, bin_lsb_cons(bit, t)),
      Equal.cong(B.Bin, B.Bin, y => B.bin_cons(bit, bin_low(p, y)), B.bin_shr1(B.bin_cons(bit, t)), t, bin_shr1_cons(bit, t))))

law bin_low_word:
  for +n: Nat
  for +w: Word(n)
  {bin_low(n, B.word_to_bin(n, w)) == B.word_to_bin(n, w) : B.Bin}
def bin_low_word(n, w):
  Equal.cong(Word(n), B.Bin, x => B.word_to_bin(n, x), B.word_from_bin(n, B.word_to_bin(n, w)), w, word_from_to_bin(n, w))

law bin_low_low:
  for +n: Nat
  for +b: B.Bin
  {bin_low(n, bin_low(n, b)) == bin_low(n, b) : B.Bin}
def bin_low_low(n, b):
  bin_low_word(n, B.word_from_bin(n, b))

law bin_pow2_nonzero:
  for n: Nat
  {B.bin_is_zero(B.bin_pow2(n)) == False{} : Bool}
def bin_pow2_nonzero(n):
  match n:
    case 0n: {==}
    case 1n+p: bin_pow2_nonzero(p)

law bin_to_nat_lsb_shr1:
  for +b: B.Bin
  {B.bin_to_nat(b) == Bool.pick(Nat, bin_lsb(b), 1n+Nat.double(B.bin_to_nat(B.bin_shr1(b))), Nat.double(B.bin_to_nat(B.bin_shr1(b)))) : Nat}
def bin_to_nat_lsb_shr1(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, _}: {==}
    case B.BCon{True{}, _}: {==}

law bin_low_shr_ok:
  for +n: Nat
  for +b: B.Bin
  BL.DivOk<B.bin_to_nat(b), B.bin_to_nat(B.bin_pow2(n)), (B.bin_shr(b, n), bin_low(n, b))>
def bin_low_shr_ok(n, b):
  match n:
    case 0n:
      e0 = Equal.trans(Nat, Nat.add(Nat.mul(1n, B.bin_to_nat(b)), 0n), Nat.add(B.bin_to_nat(b), 0n), B.bin_to_nat(b),
        Equal.cong(Nat, Nat, x => Nat.add(x, 0n), Nat.add(B.bin_to_nat(b), 0n), B.bin_to_nat(b), BL.nat_add_zero(B.bin_to_nat(b))),
        BL.nat_add_zero(B.bin_to_nat(b)))
      BL.DivOk{e0, {==}}
    case 1n+p:
      +bit = bin_lsb(b)
      +hi = B.bin_shr1(b)
      +ih = bin_low_shr_ok(p, hi)
      +q = B.bin_shr(hi, p)
      +r = bin_low(p, hi)
      heq = BL.DivOk.eq(B.bin_to_nat(hi), B.bin_to_nat(B.bin_pow2(p)), (q, r), ih)
      hlt = BL.DivOk.lt(B.bin_to_nat(hi), B.bin_to_nat(B.bin_pow2(p)), (q, r), ih)
      +P = B.bin_to_nat(B.bin_pow2(p))
      +qn = B.bin_to_nat(q)
      +rn = B.bin_to_nat(r)
      +er = BL.bin_to_nat_cons(bit, r)
      +eb = Equal.sym(Nat, B.bin_to_nat(b), Bool.pick(Nat, bit, 1n+Nat.double(B.bin_to_nat(hi)), Nat.double(B.bin_to_nat(hi))), bin_to_nat_lsb_shr1(b))
      +eq_step = Equal.sym(B.Bin, B.bin_shr(hi, p), B.bin_shr(b, 1n+p), bin_shr_step_l(p, b))
      +er_step = bin_low_step(p, b)
      e_main = Equal.trans(Nat, Nat.add(Nat.mul(Nat.double(P), qn), B.bin_to_nat(B.bin_cons(bit, r))),
        Nat.add(Nat.double(Nat.mul(P, qn)), Bool.pick(Nat, bit, 1n+Nat.double(rn), Nat.double(rn))),
        B.bin_to_nat(b),
        Equal.trans(Nat, Nat.add(Nat.mul(Nat.double(P), qn), B.bin_to_nat(B.bin_cons(bit, r))),
          Nat.add(Nat.double(Nat.mul(P, qn)), B.bin_to_nat(B.bin_cons(bit, r))),
          Nat.add(Nat.double(Nat.mul(P, qn)), Bool.pick(Nat, bit, 1n+Nat.double(rn), Nat.double(rn))),
          Equal.cong(Nat, Nat, x => Nat.add(x, B.bin_to_nat(B.bin_cons(bit, r))), Nat.mul(Nat.double(P), qn), Nat.double(Nat.mul(P, qn)), BL.nat_mul_double_l(P, qn)),
          Equal.cong(Nat, Nat, x => Nat.add(Nat.double(Nat.mul(P, qn)), x), B.bin_to_nat(B.bin_cons(bit, r)), Bool.pick(Nat, bit, 1n+Nat.double(rn), Nat.double(rn)), er)),
        Equal.trans(Nat, Nat.add(Nat.double(Nat.mul(P, qn)), Bool.pick(Nat, bit, 1n+Nat.double(rn), Nat.double(rn))),
          Bool.pick(Nat, bit, 1n+Nat.double(B.bin_to_nat(hi)), Nat.double(B.bin_to_nat(hi))), B.bin_to_nat(b),
          Equal.trans(Nat, Nat.add(Nat.double(Nat.mul(P, qn)), Bool.pick(Nat, bit, 1n+Nat.double(rn), Nat.double(rn))),
            Bool.pick(Nat, bit, 1n+Nat.add(Nat.double(Nat.mul(P, qn)), Nat.double(rn)), Nat.add(Nat.double(Nat.mul(P, qn)), Nat.double(rn))),
            Bool.pick(Nat, bit, 1n+Nat.double(B.bin_to_nat(hi)), Nat.double(B.bin_to_nat(hi))),
            Equal.trans(Nat, Nat.add(Nat.double(Nat.mul(P, qn)), Bool.pick(Nat, bit, 1n+Nat.double(rn), Nat.double(rn))),
              Bool.pick(Nat, bit, Nat.add(Nat.double(Nat.mul(P, qn)), 1n+Nat.double(rn)), Nat.add(Nat.double(Nat.mul(P, qn)), Nat.double(rn))),
              Bool.pick(Nat, bit, 1n+Nat.add(Nat.double(Nat.mul(P, qn)), Nat.double(rn)), Nat.add(Nat.double(Nat.mul(P, qn)), Nat.double(rn))),
              BL.bool_pick_cong(Nat, Nat, x => Nat.add(Nat.double(Nat.mul(P, qn)), x), bit, 1n+Nat.double(rn), Nat.double(rn)),
              Equal.cong(Nat, Nat, x => Bool.pick(Nat, bit, x, Nat.add(Nat.double(Nat.mul(P, qn)), Nat.double(rn))),
                Nat.add(Nat.double(Nat.mul(P, qn)), 1n+Nat.double(rn)), 1n+Nat.add(Nat.double(Nat.mul(P, qn)), Nat.double(rn)),
                BL.nat_add_succ(Nat.double(Nat.mul(P, qn)), Nat.double(rn)))),
            Equal.trans(Nat, Bool.pick(Nat, bit, 1n+Nat.add(Nat.double(Nat.mul(P, qn)), Nat.double(rn)), Nat.add(Nat.double(Nat.mul(P, qn)), Nat.double(rn))),
              Bool.pick(Nat, bit, 1n+Nat.double(Nat.add(Nat.mul(P, qn), rn)), Nat.double(Nat.add(Nat.mul(P, qn), rn))),
              Bool.pick(Nat, bit, 1n+Nat.double(B.bin_to_nat(hi)), Nat.double(B.bin_to_nat(hi))),
              Equal.cong(Nat, Nat, x => Bool.pick(Nat, bit, 1n+x, x), Nat.add(Nat.double(Nat.mul(P, qn)), Nat.double(rn)),
                Nat.double(Nat.add(Nat.mul(P, qn), rn)), Equal.sym(Nat, Nat.double(Nat.add(Nat.mul(P, qn), rn)), Nat.add(Nat.double(Nat.mul(P, qn)), Nat.double(rn)), BL.nat_double_add(Nat.mul(P, qn), rn))),
              Equal.cong(Nat, Nat, x => Bool.pick(Nat, bit, 1n+Nat.double(x), Nat.double(x)), Nat.add(Nat.mul(P, qn), rn), B.bin_to_nat(hi), heq))),
          eb))
      e_fin = Equal.trans(Nat, Nat.add(Nat.mul(Nat.double(P), B.bin_to_nat(B.bin_shr(b, 1n+p))), B.bin_to_nat(bin_low(1n+p, b))),
        Nat.add(Nat.mul(Nat.double(P), qn), B.bin_to_nat(B.bin_cons(bit, r))), B.bin_to_nat(b),
        Equal.trans(Nat, Nat.add(Nat.mul(Nat.double(P), B.bin_to_nat(B.bin_shr(b, 1n+p))), B.bin_to_nat(bin_low(1n+p, b))),
          Nat.add(Nat.mul(Nat.double(P), qn), B.bin_to_nat(bin_low(1n+p, b))),
          Nat.add(Nat.mul(Nat.double(P), qn), B.bin_to_nat(B.bin_cons(bit, r))),
          Equal.cong(B.Bin, Nat, x => Nat.add(Nat.mul(Nat.double(P), B.bin_to_nat(x)), B.bin_to_nat(bin_low(1n+p, b))), B.bin_shr(b, 1n+p), q, eq_step),
          Equal.cong(B.Bin, Nat, x => Nat.add(Nat.mul(Nat.double(P), qn), B.bin_to_nat(x)), bin_low(1n+p, b), B.bin_cons(bit, r), er_step)),
        e_main)
      lt_fin = Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(bin_low(1n+p, b)), Nat.double(P)),
        Nat.is_lt(B.bin_to_nat(B.bin_cons(bit, r)), Nat.double(P)), True{},
        Equal.cong(B.Bin, Bool, x => Nat.is_lt(B.bin_to_nat(x), Nat.double(P)), bin_low(1n+p, b), B.bin_cons(bit, r), er_step),
        Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(B.bin_cons(bit, r)), Nat.double(P)),
          Nat.is_lt(Bool.pick(Nat, bit, 1n+Nat.double(rn), Nat.double(rn)), Nat.double(P)), True{},
          Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.double(P)), B.bin_to_nat(B.bin_cons(bit, r)), Bool.pick(Nat, bit, 1n+Nat.double(rn), Nat.double(rn)), er),
          BL.nat_lt_double_bit(rn, P, bit, hlt)))
      BL.DivOk{e_fin, lt_fin}

law bin_mod_canon_nonzero:
  for +a: B.Bin
  for +b: B.Bin
  for hbz: {B.bin_is_zero(b) == False{} : Bool}
  {B.bin_is_canon(B.bin_mod(a, b)) == True{} : Bool}
def bin_mod_canon_nonzero(a, b, hbz):
  hr = BL.canon_snd({B.bin_is_canon(Pair.fst(B.Bin, B.Bin, B.bin_divmod_go(a, b))) == True{} : Bool},
    {B.bin_is_canon(Pair.snd(B.Bin, B.Bin, B.bin_divmod_go(a, b))) == True{} : Bool},
    BL.bin_divmod_go_canon(a, b))
  %Equal.sym(Bool, B.bin_is_zero(b), False{}, hbz) :
    {B.bin_is_canon(Pair.snd(B.Bin, B.Bin, Bool.pick(B.Bin & B.Bin, _, (B.BNil{}, a), B.bin_divmod_go(a, b)))) == True{} : Bool}
  hr

law bin_mod_by_spec_nonzero:
  for +a: B.Bin
  for +b: B.Bin
  for +q: B.Bin
  for +r: B.Bin
  for +hbz: {B.bin_is_zero(b) == False{} : Bool}
  for hrc: {B.bin_is_canon(r) == True{} : Bool}
  for hok: BL.DivOk<B.bin_to_nat(a), B.bin_to_nat(b), (q, r)>
  {r == B.bin_mod(a, b) : B.Bin}
def bin_mod_by_spec_nonzero(a, b, q, r, hbz, hrc, hok):
  match hok:
    case BL.DivOk{heq1, hlt1}:
      +hok2 = BL.bin_divmod_ok(a, b, hbz)
      heq2 = BL.DivOk.eq(B.bin_to_nat(a), B.bin_to_nat(b), B.bin_divmod(a, b), hok2)
      hlt2 = BL.DivOk.lt(B.bin_to_nat(a), B.bin_to_nat(b), B.bin_divmod(a, b), hok2)
      eq12 = Equal.trans(Nat, Nat.add(Nat.mul(B.bin_to_nat(b), B.bin_to_nat(q)), B.bin_to_nat(r)), B.bin_to_nat(a),
        Nat.add(Nat.mul(B.bin_to_nat(b), B.bin_to_nat(B.bin_div(a, b))), B.bin_to_nat(B.bin_mod(a, b))),
        heq1, Equal.sym(Nat, Nat.add(Nat.mul(B.bin_to_nat(b), B.bin_to_nat(B.bin_div(a, b))), B.bin_to_nat(B.bin_mod(a, b))), B.bin_to_nat(a), heq2))
      BL.bin_eq_of_to_nat(r, B.bin_mod(a, b), hrc, bin_mod_canon_nonzero(a, b, hbz),
        BL.nat_divmod_unique_r(B.bin_to_nat(b), B.bin_to_nat(q), B.bin_to_nat(r),
          B.bin_to_nat(B.bin_div(a, b)), B.bin_to_nat(B.bin_mod(a, b)), hlt1, hlt2, eq12))

law bin_mod_pow2:
  for +n: Nat
  for +b: B.Bin
  {bin_low(n, b) == B.bin_mod(b, B.bin_pow2(n)) : B.Bin}
def bin_mod_pow2(n, b):
  bin_mod_by_spec_nonzero(b, B.bin_pow2(n), B.bin_shr(b, n), bin_low(n, b), bin_pow2_nonzero(n), bin_low_canon(n, b), bin_low_shr_ok(n, b))

law bin_div_pow2:
  for +n: Nat
  for +b: B.Bin
  for hc: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_shr(b, n) == B.bin_div(b, B.bin_pow2(n)) : B.Bin}
def bin_div_pow2(n, b, hc):
  BL.bin_div_by_spec(b, B.bin_pow2(n), B.bin_shr(b, n), bin_low(n, b), bin_pow2_nonzero(n), BL.bin_shr_canon(b, n, hc), bin_low_shr_ok(n, b))

law bin_low_lt_pow2:
  for +n: Nat
  for +b: B.Bin
  {B.bin_is_lt(bin_low(n, b), B.bin_pow2(n)) == True{} : Bool}
def bin_low_lt_pow2(n, b):
  Equal.trans(Bool, B.bin_is_lt(bin_low(n, b), B.bin_pow2(n)),
    Nat.is_lt(B.bin_to_nat(bin_low(n, b)), B.bin_to_nat(B.bin_pow2(n))), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), B.bin_cmp(bin_low(n, b), B.bin_pow2(n)),
      Nat.cmp(B.bin_to_nat(bin_low(n, b)), B.bin_to_nat(B.bin_pow2(n))),
      BL.bin_cmp_to_nat(bin_low(n, b), B.bin_pow2(n))),
    BL.DivOk.lt(B.bin_to_nat(b), B.bin_to_nat(B.bin_pow2(n)), (B.bin_shr(b, n), bin_low(n, b)), bin_low_shr_ok(n, b)))

law word_lt_pow2:
  for +n: Nat
  for +w: Word(n)
  {B.bin_is_lt(B.word_to_bin(n, w), B.bin_pow2(n)) == True{} : Bool}
def word_lt_pow2(n, w):
  Equal.trans(Bool, B.bin_is_lt(B.word_to_bin(n, w), B.bin_pow2(n)), B.bin_is_lt(bin_low(n, B.word_to_bin(n, w)), B.bin_pow2(n)), True{},
    Equal.cong(B.Bin, Bool, x => B.bin_is_lt(x, B.bin_pow2(n)), B.word_to_bin(n, w), bin_low(n, B.word_to_bin(n, w)),
      Equal.sym(B.Bin, bin_low(n, B.word_to_bin(n, w)), B.word_to_bin(n, w), bin_low_word(n, w))),
    bin_low_lt_pow2(n, B.word_to_bin(n, w)))

# ============================================================
# 3. Width-n Word(n) operation bridges
# ============================================================

# --- Word.cmp ---
law bin_cmp_nil_l_cons:
  for b: Bool
  for t: B.Bin
  {B.bin_cmp(B.BNil{}, B.bin_cons(b, t)) == Word.cmp.fin(False{}, b, B.bin_cmp(B.BNil{}, t)) : Cmp}
def bin_cmp_nil_l_cons(b, t):
  match b t:
    case False{} B.BNil{}: {==}
    case False{} B.BCon{h, r}:
      BL.bool_split(z => {Bool.pick(Cmp, z, EQ{}, LT{}) == Word.cmp.fin(False{}, False{}, Bool.pick(Cmp, z, EQ{}, LT{})) : Cmp},
        B.bin_is_zero(B.BCon{h, r}), {==}, {==})
    case True{} B.BNil{}: {==}
    case True{} B.BCon{h, r}:
      BL.bool_split(z => {LT{} == Word.cmp.fin(False{}, True{}, Bool.pick(Cmp, z, EQ{}, LT{})) : Cmp},
        B.bin_is_zero(B.BCon{h, r}), {==}, {==})

law bin_cmp_nil_r_cons:
  for b: Bool
  for t: B.Bin
  {B.bin_cmp(B.bin_cons(b, t), B.BNil{}) == Word.cmp.fin(b, False{}, B.bin_cmp(t, B.BNil{})) : Cmp}
def bin_cmp_nil_r_cons(b, t):
  match b t:
    case False{} B.BNil{}: {==}
    case False{} B.BCon{h, r}:
      BL.bool_split(z => {Bool.pick(Cmp, z, EQ{}, GT{}) == Word.cmp.fin(False{}, False{}, Bool.pick(Cmp, z, EQ{}, GT{})) : Cmp},
        B.bin_is_zero(B.BCon{h, r}), {==}, {==})
    case True{} B.BNil{}: {==}
    case True{} B.BCon{h, r}:
      BL.bool_split(z => {GT{} == Word.cmp.fin(True{}, False{}, Bool.pick(Cmp, z, EQ{}, GT{})) : Cmp},
        B.bin_is_zero(B.BCon{h, r}), {==}, {==})

law bin_cmp_cons:
  for ab: Bool
  for at: B.Bin
  for bb: Bool
  for bt: B.Bin
  {B.bin_cmp(B.bin_cons(ab, at), B.bin_cons(bb, bt)) == Word.cmp.fin(ab, bb, B.bin_cmp(at, bt)) : Cmp}
def bin_cmp_cons(ab, at, bb, bt):
  match ab at bb bt:
    case False{} B.BNil{} False{} B.BNil{}: {==}
    case False{} B.BNil{} False{} B.BCon{h, r}: bin_cmp_nil_l_cons(False{}, B.BCon{h, r})
    case False{} B.BNil{} True{} _: bin_cmp_nil_l_cons(True{}, bt)
    case False{} B.BCon{h, r} False{} B.BNil{}: bin_cmp_nil_r_cons(False{}, B.BCon{h, r})
    case False{} B.BCon{_, _} False{} B.BCon{_, _}: {==}
    case False{} B.BCon{_, _} True{} _: {==}
    case True{} _ False{} B.BNil{}: bin_cmp_nil_r_cons(True{}, at)
    case True{} _ False{} B.BCon{_, _}: {==}
    case True{} _ True{} _: {==}

law word_cmp_bin:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {Word.cmp(n, a, b) == B.bin_cmp(B.word_to_bin(n, a), B.word_to_bin(n, b)) : Cmp}
def word_cmp_bin(n, a, b):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n+p:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          Equal.trans(Cmp, Word.cmp.fin(ab, bb, Word.cmp(p, at, bt)),
            Word.cmp.fin(ab, bb, B.bin_cmp(B.word_to_bin(p, at), B.word_to_bin(p, bt))),
            B.bin_cmp(B.bin_cons(ab, B.word_to_bin(p, at)), B.bin_cons(bb, B.word_to_bin(p, bt))),
            Equal.cong(Cmp, Cmp, c => Word.cmp.fin(ab, bb, c), Word.cmp(p, at, bt), B.bin_cmp(B.word_to_bin(p, at), B.word_to_bin(p, bt)), word_cmp_bin(p, at, bt)),
            Equal.sym(Cmp, B.bin_cmp(B.bin_cons(ab, B.word_to_bin(p, at)), B.bin_cons(bb, B.word_to_bin(p, bt))),
              Word.cmp.fin(ab, bb, B.bin_cmp(B.word_to_bin(p, at), B.word_to_bin(p, bt))),
              bin_cmp_cons(ab, B.word_to_bin(p, at), bb, B.word_to_bin(p, bt))))

# --- Word.and, Word.or, Word.xor ---
law bin_and_nil_r:
  for a: B.Bin
  {B.bin_and(a, B.BNil{}) == B.BNil{} : B.Bin}
def bin_and_nil_r(a):
  match a:
    case B.BNil{}: {==}
    case B.BCon{_, _}: {==}

law bin_and_cons:
  for ab: Bool
  for +at: B.Bin
  for bb: Bool
  for +bt: B.Bin
  {B.bin_and(B.bin_cons(ab, at), B.bin_cons(bb, bt)) == B.bin_cons(Bool.and(ab, bb), B.bin_and(at, bt)) : B.Bin}
def bin_and_cons(ab, at, bb, bt):
  match ab at bb bt:
    case False{} B.BNil{} False{} B.BNil{}: {==}
    case False{} B.BNil{} False{} B.BCon{_, _}: {==}
    case False{} B.BNil{} True{} _: {==}
    case False{} B.BCon{h, r} False{} B.BNil{}:
      Equal.trans(B.Bin, B.bin_and(B.BCon{False{}, B.BCon{h, r}}, B.BNil{}), B.BNil{}, B.bin_cons(False{}, B.bin_and(B.BCon{h, r}, B.BNil{})),
        bin_and_nil_r(B.BCon{False{}, B.BCon{h, r}}),
        Equal.cong(B.Bin, B.Bin, x => B.bin_cons(False{}, x), B.BNil{}, B.bin_and(B.BCon{h, r}, B.BNil{}),
          Equal.sym(B.Bin, B.bin_and(B.BCon{h, r}, B.BNil{}), B.BNil{}, bin_and_nil_r(B.BCon{h, r}))))
    case False{} B.BCon{_, _} False{} B.BCon{_, _}: {==}
    case False{} B.BCon{_, _} True{} _: {==}
    case True{} _ False{} B.BNil{}:
      Equal.trans(B.Bin, B.bin_and(B.BCon{True{}, at}, B.BNil{}), B.BNil{}, B.bin_cons(False{}, B.bin_and(at, B.BNil{})),
        bin_and_nil_r(B.BCon{True{}, at}),
        Equal.cong(B.Bin, B.Bin, x => B.bin_cons(False{}, x), B.BNil{}, B.bin_and(at, B.BNil{}),
          Equal.sym(B.Bin, B.bin_and(at, B.BNil{}), B.BNil{}, bin_and_nil_r(at))))
    case True{} _ False{} B.BCon{_, _}: {==}
    case True{} _ True{} _: {==}

law word_and_bin:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {B.word_to_bin(n, Word.and(n, a, b)) == B.bin_and(B.word_to_bin(n, a), B.word_to_bin(n, b)) : B.Bin}
def word_and_bin(n, a, b):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n+p:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          Equal.trans(B.Bin, B.bin_cons(Bool.and(ab, bb), B.word_to_bin(p, Word.and(p, at, bt))),
            B.bin_cons(Bool.and(ab, bb), B.bin_and(B.word_to_bin(p, at), B.word_to_bin(p, bt))),
            B.bin_and(B.bin_cons(ab, B.word_to_bin(p, at)), B.bin_cons(bb, B.word_to_bin(p, bt))),
            Equal.cong(B.Bin, B.Bin, x => B.bin_cons(Bool.and(ab, bb), x), B.word_to_bin(p, Word.and(p, at, bt)),
              B.bin_and(B.word_to_bin(p, at), B.word_to_bin(p, bt)), word_and_bin(p, at, bt)),
            Equal.sym(B.Bin, B.bin_and(B.bin_cons(ab, B.word_to_bin(p, at)), B.bin_cons(bb, B.word_to_bin(p, bt))),
              B.bin_cons(Bool.and(ab, bb), B.bin_and(B.word_to_bin(p, at), B.word_to_bin(p, bt))),
              bin_and_cons(ab, B.word_to_bin(p, at), bb, B.word_to_bin(p, bt))))

law bin_or_nil_l:
  for a: B.Bin
  {B.bin_or(B.BNil{}, a) == a : B.Bin}
def bin_or_nil_l(a):
  match a:
    case B.BNil{}: {==}
    case B.BCon{_, _}: {==}

law bin_or_nil_r:
  for a: B.Bin
  {B.bin_or(a, B.BNil{}) == a : B.Bin}
def bin_or_nil_r(a):
  match a:
    case B.BNil{}: {==}
    case B.BCon{_, _}: {==}

law bin_or_cons:
  for ab: Bool
  for +at: B.Bin
  for bb: Bool
  for +bt: B.Bin
  {B.bin_or(B.bin_cons(ab, at), B.bin_cons(bb, bt)) == B.bin_cons(Bool.or(ab, bb), B.bin_or(at, bt)) : B.Bin}
def bin_or_cons(ab, at, bb, bt):
  match ab at bb bt:
    case False{} B.BNil{} False{} B.BNil{}: {==}
    case False{} B.BNil{} False{} B.BCon{_, _}: {==}
    case False{} B.BNil{} True{} _:
      Equal.cong(B.Bin, B.Bin, x => B.BCon{True{}, x}, bt, B.bin_or(B.BNil{}, bt), Equal.sym(B.Bin, B.bin_or(B.BNil{}, bt), bt, bin_or_nil_l(bt)))
    case False{} B.BCon{h, r} False{} B.BNil{}:
      Equal.cong(B.Bin, B.Bin, x => B.bin_cons(False{}, x), B.BCon{h, r}, B.bin_or(B.BCon{h, r}, B.BNil{}), Equal.sym(B.Bin, B.bin_or(B.BCon{h, r}, B.BNil{}), B.BCon{h, r}, bin_or_nil_r(B.BCon{h, r})))
    case False{} B.BCon{_, _} False{} B.BCon{_, _}: {==}
    case False{} B.BCon{_, _} True{} _: {==}
    case True{} _ False{} B.BNil{}:
      Equal.cong(B.Bin, B.Bin, x => B.BCon{True{}, x}, at, B.bin_or(at, B.BNil{}), Equal.sym(B.Bin, B.bin_or(at, B.BNil{}), at, bin_or_nil_r(at)))
    case True{} _ False{} B.BCon{_, _}: {==}
    case True{} _ True{} _: {==}

law word_or_bin:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {B.word_to_bin(n, Word.or(n, a, b)) == B.bin_or(B.word_to_bin(n, a), B.word_to_bin(n, b)) : B.Bin}
def word_or_bin(n, a, b):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n+p:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          Equal.trans(B.Bin, B.bin_cons(Bool.or(ab, bb), B.word_to_bin(p, Word.or(p, at, bt))),
            B.bin_cons(Bool.or(ab, bb), B.bin_or(B.word_to_bin(p, at), B.word_to_bin(p, bt))),
            B.bin_or(B.bin_cons(ab, B.word_to_bin(p, at)), B.bin_cons(bb, B.word_to_bin(p, bt))),
            Equal.cong(B.Bin, B.Bin, x => B.bin_cons(Bool.or(ab, bb), x), B.word_to_bin(p, Word.or(p, at, bt)),
              B.bin_or(B.word_to_bin(p, at), B.word_to_bin(p, bt)), word_or_bin(p, at, bt)),
            Equal.sym(B.Bin, B.bin_or(B.bin_cons(ab, B.word_to_bin(p, at)), B.bin_cons(bb, B.word_to_bin(p, bt))),
              B.bin_cons(Bool.or(ab, bb), B.bin_or(B.word_to_bin(p, at), B.word_to_bin(p, bt))),
              bin_or_cons(ab, B.word_to_bin(p, at), bb, B.word_to_bin(p, bt))))

law bin_xor_nil_l:
  for a: B.Bin
  {B.bin_xor(B.BNil{}, a) == a : B.Bin}
def bin_xor_nil_l(a):
  match a:
    case B.BNil{}: {==}
    case B.BCon{_, _}: {==}

law bin_xor_nil_r:
  for a: B.Bin
  {B.bin_xor(a, B.BNil{}) == a : B.Bin}
def bin_xor_nil_r(a):
  match a:
    case B.BNil{}: {==}
    case B.BCon{_, _}: {==}

law bin_xor_cons:
  for ab: Bool
  for +at: B.Bin
  for bb: Bool
  for +bt: B.Bin
  {B.bin_xor(B.bin_cons(ab, at), B.bin_cons(bb, bt)) == B.bin_cons(Bool.xor(ab, bb), B.bin_xor(at, bt)) : B.Bin}
def bin_xor_cons(ab, at, bb, bt):
  match ab at bb bt:
    case False{} B.BNil{} False{} B.BNil{}: {==}
    case False{} B.BNil{} False{} B.BCon{_, _}: {==}
    case False{} B.BNil{} True{} _:
      Equal.cong(B.Bin, B.Bin, x => B.BCon{True{}, x}, bt, B.bin_xor(B.BNil{}, bt), Equal.sym(B.Bin, B.bin_xor(B.BNil{}, bt), bt, bin_xor_nil_l(bt)))
    case False{} B.BCon{h, r} False{} B.BNil{}:
      Equal.cong(B.Bin, B.Bin, x => B.bin_cons(False{}, x), B.BCon{h, r}, B.bin_xor(B.BCon{h, r}, B.BNil{}), Equal.sym(B.Bin, B.bin_xor(B.BCon{h, r}, B.BNil{}), B.BCon{h, r}, bin_xor_nil_r(B.BCon{h, r})))
    case False{} B.BCon{_, _} False{} B.BCon{_, _}: {==}
    case False{} B.BCon{_, _} True{} _: {==}
    case True{} _ False{} B.BNil{}:
      Equal.cong(B.Bin, B.Bin, x => B.BCon{True{}, x}, at, B.bin_xor(at, B.BNil{}), Equal.sym(B.Bin, B.bin_xor(at, B.BNil{}), at, bin_xor_nil_r(at)))
    case True{} _ False{} B.BCon{_, _}: {==}
    case True{} _ True{} _: {==}

law word_xor_bin:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {B.word_to_bin(n, Word.xor(n, a, b)) == B.bin_xor(B.word_to_bin(n, a), B.word_to_bin(n, b)) : B.Bin}
def word_xor_bin(n, a, b):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n+p:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          Equal.trans(B.Bin, B.bin_cons(Bool.xor(ab, bb), B.word_to_bin(p, Word.xor(p, at, bt))),
            B.bin_cons(Bool.xor(ab, bb), B.bin_xor(B.word_to_bin(p, at), B.word_to_bin(p, bt))),
            B.bin_xor(B.bin_cons(ab, B.word_to_bin(p, at)), B.bin_cons(bb, B.word_to_bin(p, bt))),
            Equal.cong(B.Bin, B.Bin, x => B.bin_cons(Bool.xor(ab, bb), x), B.word_to_bin(p, Word.xor(p, at, bt)),
              B.bin_xor(B.word_to_bin(p, at), B.word_to_bin(p, bt)), word_xor_bin(p, at, bt)),
            Equal.sym(B.Bin, B.bin_xor(B.bin_cons(ab, B.word_to_bin(p, at)), B.bin_cons(bb, B.word_to_bin(p, bt))),
              B.bin_cons(Bool.xor(ab, bb), B.bin_xor(B.word_to_bin(p, at), B.word_to_bin(p, bt))),
              bin_xor_cons(ab, B.word_to_bin(p, at), bb, B.word_to_bin(p, bt))))

# --- Word.not ---
law cmp_is_lt_fin_true:
  for b: Bool
  for c: Cmp
  {Cmp.is_lt(Word.cmp.fin(True{}, b, c)) == Cmp.is_lt(c) : Bool}
def cmp_is_lt_fin_true(b, c):
  match b c:
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

law word_ones_not_lt:
  for +n: Nat
  for +w: Word(n)
  {B.bin_is_lt(B.bin_ones(n), B.word_to_bin(n, w)) == False{} : Bool}
def word_ones_not_lt(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Equal.trans(Bool, Cmp.is_lt(B.bin_cmp(B.BCon{True{}, B.bin_ones(p)}, B.bin_cons(b, B.word_to_bin(p, t)))),
            Cmp.is_lt(B.bin_cmp(B.bin_ones(p), B.word_to_bin(p, t))), False{},
            Equal.trans(Bool, Cmp.is_lt(B.bin_cmp(B.BCon{True{}, B.bin_ones(p)}, B.bin_cons(b, B.word_to_bin(p, t)))),
              Cmp.is_lt(Word.cmp.fin(True{}, b, B.bin_cmp(B.bin_ones(p), B.word_to_bin(p, t)))),
              Cmp.is_lt(B.bin_cmp(B.bin_ones(p), B.word_to_bin(p, t))),
              Equal.cong(Cmp, Bool, c => Cmp.is_lt(c),
                B.bin_cmp(B.bin_cons(True{}, B.bin_ones(p)), B.bin_cons(b, B.word_to_bin(p, t))),
                Word.cmp.fin(True{}, b, B.bin_cmp(B.bin_ones(p), B.word_to_bin(p, t))),
                bin_cmp_cons(True{}, B.bin_ones(p), b, B.word_to_bin(p, t))),
              cmp_is_lt_fin_true(b, B.bin_cmp(B.bin_ones(p), B.word_to_bin(p, t)))),
            word_ones_not_lt(p, t))

law bin_sbb_ones_nil:
  for n: Nat
  {B.bin_sbb(B.bin_ones(n), B.BNil{}, True{}) == B.bin_ones(n) : B.Bin}
def bin_sbb_ones_nil(n):
  match n:
    case 0n: {==}
    case 1n+_: {==}

law bin_sbb_ones_false:
  for n: Nat
  for b: B.Bin
  {B.bin_sbb(B.BCon{True{}, B.bin_ones(n)}, B.bin_cons(False{}, b), True{}) == B.BCon{True{}, B.bin_sbb(B.bin_ones(n), b, True{})} : B.Bin}
def bin_sbb_ones_false(n, b):
  match b:
    case B.BNil{}:
      Equal.cong(B.Bin, B.Bin, x => B.BCon{True{}, x}, B.bin_ones(n), B.bin_sbb(B.bin_ones(n), B.BNil{}, True{}),
        Equal.sym(B.Bin, B.bin_sbb(B.bin_ones(n), B.BNil{}, True{}), B.bin_ones(n), bin_sbb_ones_nil(n)))
    case B.BCon{_, _}: {==}

law word_not_sbb:
  for +n: Nat
  for +w: Word(n)
  {B.word_to_bin(n, Word.not(n, w)) == B.bin_sbb(B.bin_ones(n), B.word_to_bin(n, w), True{}) : B.Bin}
def word_not_sbb(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.trans(B.Bin, B.BCon{True{}, B.word_to_bin(p, Word.not(p, t))},
            B.BCon{True{}, B.bin_sbb(B.bin_ones(p), B.word_to_bin(p, t), True{})},
            B.bin_sbb(B.BCon{True{}, B.bin_ones(p)}, B.bin_cons(False{}, B.word_to_bin(p, t)), True{}),
            Equal.cong(B.Bin, B.Bin, x => B.BCon{True{}, x}, B.word_to_bin(p, Word.not(p, t)), B.bin_sbb(B.bin_ones(p), B.word_to_bin(p, t), True{}), word_not_sbb(p, t)),
            Equal.sym(B.Bin, B.bin_sbb(B.BCon{True{}, B.bin_ones(p)}, B.bin_cons(False{}, B.word_to_bin(p, t)), True{}),
              B.BCon{True{}, B.bin_sbb(B.bin_ones(p), B.word_to_bin(p, t), True{})}, bin_sbb_ones_false(p, B.word_to_bin(p, t))))
        case WCon{True{}, t}:
          Equal.cong(B.Bin, B.Bin, x => B.bin_cons(False{}, x), B.word_to_bin(p, Word.not(p, t)),
            B.bin_sbb(B.bin_ones(p), B.word_to_bin(p, t), True{}), word_not_sbb(p, t))

law word_not_bin:
  for +n: Nat
  for +w: Word(n)
  {B.word_to_bin(n, Word.not(n, w)) == B.bin_sub(B.bin_ones(n), B.word_to_bin(n, w)) : B.Bin}
def word_not_bin(n, w):
  %Equal.sym(Bool, B.bin_is_lt(B.bin_ones(n), B.word_to_bin(n, w)), False{}, word_ones_not_lt(n, w)) :
    {B.word_to_bin(n, Word.not(n, w)) == Bool.pick(B.Bin, _, B.BNil{}, B.bin_sbb(B.bin_ones(n), B.word_to_bin(n, w), True{})) : B.Bin}
  word_not_sbb(n, w)

# --- Word.inc, Word.adc, Word.add, Word.sub ---
law word_from_bin_inc:
  for +n: Nat
  for +b: B.Bin
  {Word.inc(n, B.word_from_bin(n, b)) == B.word_from_bin(n, B.bin_inc(b)) : Word(n)}
def word_from_bin_inc(n, b):
  match n:
    case 0n: {==}
    case 1n+p:
      match b:
        case B.BNil{}: {==}
        case B.BCon{False{}, _}: {==}
        case B.BCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.inc(p, B.word_from_bin(p, t)), B.word_from_bin(p, B.bin_inc(t)), word_from_bin_inc(p, t))

law word_inc_from_bin:
  for +n: Nat
  for +w: Word(n)
  {Word.inc(n, w) == B.word_from_bin(n, B.bin_inc(B.word_to_bin(n, w))) : Word(n)}
def word_inc_from_bin(n, w):
  Equal.trans(Word(n), Word.inc(n, w), Word.inc(n, B.word_from_bin(n, B.word_to_bin(n, w))), B.word_from_bin(n, B.bin_inc(B.word_to_bin(n, w))),
    Equal.cong(Word(n), Word(n), x => Word.inc(n, x), w, B.word_from_bin(n, B.word_to_bin(n, w)),
      Equal.sym(Word(n), B.word_from_bin(n, B.word_to_bin(n, w)), w, word_from_to_bin(n, w))),
    word_from_bin_inc(n, B.word_to_bin(n, w)))

law bin_inc_eq_add_one:
  for +b: B.Bin
  for +hc: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_inc(b) == B.bin_add(b, B.bin_one()) : B.Bin}
def bin_inc_eq_add_one(b, hc):
  BL.bin_eq_of_to_nat(B.bin_inc(b), B.bin_add(b, B.bin_one()), BL.bin_inc_canon(b, hc), BL.bin_add_canon(b, B.bin_one(), hc, {==}),
    Equal.trans(Nat, B.bin_to_nat(B.bin_inc(b)), 1n+B.bin_to_nat(b), B.bin_to_nat(B.bin_add(b, B.bin_one())),
      BL.bin_to_nat_inc(b),
      Equal.trans(Nat, 1n+B.bin_to_nat(b), Nat.add(B.bin_to_nat(b), 1n), B.bin_to_nat(B.bin_add(b, B.bin_one())),
        Equal.sym(Nat, Nat.add(B.bin_to_nat(b), 1n), 1n+B.bin_to_nat(b), BL.nat_add_one(B.bin_to_nat(b))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_add(b, B.bin_one())), Nat.add(B.bin_to_nat(b), 1n), BL.bin_to_nat_add(b, B.bin_one())))))

law word_inc_bin:
  for +n: Nat
  for +w: Word(n)
  {B.word_to_bin(n, Word.inc(n, w)) == B.bin_mod(B.bin_add(B.word_to_bin(n, w), B.bin_one()), B.bin_pow2(n)) : B.Bin}
def word_inc_bin(n, w):
  Equal.trans(B.Bin, B.word_to_bin(n, Word.inc(n, w)), bin_low(n, B.bin_inc(B.word_to_bin(n, w))),
    B.bin_mod(B.bin_add(B.word_to_bin(n, w), B.bin_one()), B.bin_pow2(n)),
    Equal.cong(Word(n), B.Bin, x => B.word_to_bin(n, x), Word.inc(n, w), B.word_from_bin(n, B.bin_inc(B.word_to_bin(n, w))), word_inc_from_bin(n, w)),
    Equal.trans(B.Bin, bin_low(n, B.bin_inc(B.word_to_bin(n, w))), bin_low(n, B.bin_add(B.word_to_bin(n, w), B.bin_one())),
      B.bin_mod(B.bin_add(B.word_to_bin(n, w), B.bin_one()), B.bin_pow2(n)),
      Equal.cong(B.Bin, B.Bin, x => bin_low(n, x), B.bin_inc(B.word_to_bin(n, w)), B.bin_add(B.word_to_bin(n, w), B.bin_one()),
        bin_inc_eq_add_one(B.word_to_bin(n, w), word_to_bin_canon(n, w))),
      bin_mod_pow2(n, B.bin_add(B.word_to_bin(n, w), B.bin_one()))))

law word_adc_zero_l:
  for +n: Nat
  for +b: Word(n)
  for c: Bool
  {Word.adc(n, Word.zero(n), b, False{}, c) == Bool.pick(Word(n), c, Word.inc(n, b), b) : Word(n)}
def word_adc_zero_l(n, b, c):
  match n:
    case 0n:
      match b c:
        case WNil{} False{}: {==}
        case WNil{} True{}: {==}
    case 1n+p:
      match b c:
        case WCon{False{}, bt} False{}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.adc(p, Word.zero(p), bt, False{}, False{}), bt, word_adc_zero_l(p, bt, False{}))
        case WCon{True{}, bt} False{}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, Word.adc(p, Word.zero(p), bt, False{}, False{}), bt, word_adc_zero_l(p, bt, False{}))
        case WCon{False{}, bt} True{}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, Word.adc(p, Word.zero(p), bt, False{}, False{}), bt, word_adc_zero_l(p, bt, False{}))
        case WCon{True{}, bt} True{}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.adc(p, Word.zero(p), bt, False{}, True{}), Word.inc(p, bt), word_adc_zero_l(p, bt, True{}))

law word_adc_zero_r:
  for +n: Nat
  for +a: Word(n)
  for +c: Bool
  {Word.adc(n, a, Word.zero(n), False{}, c) == Bool.pick(Word(n), c, Word.inc(n, a), a) : Word(n)}
def word_adc_zero_r(n, a, c):
  Equal.trans(Word(n), Word.adc(n, a, Word.zero(n), False{}, c), Word.adc(n, Word.zero(n), a, False{}, c),
    Bool.pick(Word(n), c, Word.inc(n, a), a),
    Word.add_comm.go(n, a, Word.zero(n), c), word_adc_zero_l(n, a, c))

law word_from_bin_adc_step:
  for +p: Nat
  for +at: B.Bin
  for +bt: B.Bin
  for sk: Bool & Bool
  for ih: @k: Bool -> {Word.adc(p, B.word_from_bin(p, at), B.word_from_bin(p, bt), False{}, k) == B.word_from_bin(p, B.bin_adc(at, bt, k)) : Word(p)}
  {Word.adc.con(p, B.word_from_bin(p, at), B.word_from_bin(p, bt), False{}, sk) ==
   B.word_from_bin(1n+p, B.bin_pair_con(sk, k => B.bin_adc(at, bt, k))) : Word(1n+p)}
def word_from_bin_adc_step(p, at, bt, sk, ih):
  match sk:
    case Tuple{s, +k}:
      Equal.trans(Word(1n+p), WCon{s, Word.adc(p, B.word_from_bin(p, at), B.word_from_bin(p, bt), False{}, k)},
        WCon{s, B.word_from_bin(p, B.bin_adc(at, bt, k))}, B.word_from_bin(1n+p, B.bin_cons(s, B.bin_adc(at, bt, k))),
        Equal.cong(Word(p), Word(1n+p), x => WCon{s, x}, Word.adc(p, B.word_from_bin(p, at), B.word_from_bin(p, bt), False{}, k),
          B.word_from_bin(p, B.bin_adc(at, bt, k)), ih(k)),
        word_from_bin_cons(p, s, B.bin_adc(at, bt, k)))

law word_from_bin_adc:
  for +n: Nat
  for +a: B.Bin
  for +b: B.Bin
  for c: Bool
  {Word.adc(n, B.word_from_bin(n, a), B.word_from_bin(n, b), False{}, c) == B.word_from_bin(n, B.bin_adc(a, b, c)) : Word(n)}
def word_from_bin_adc(n, a, b, c):
  match n:
    case 0n: {==}
    case 1n+p:
      match a b c:
        case B.BNil{} B.BNil{} False{}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x},
            Word.adc(p, B.word_from_bin(p, B.BNil{}), B.word_from_bin(p, B.BNil{}), False{}, False{}), B.word_from_bin(p, B.BNil{}),
            Equal.trans(Word(p), Word.adc(p, B.word_from_bin(p, B.BNil{}), B.word_from_bin(p, B.BNil{}), False{}, False{}),
              Word.adc(p, Word.zero(p), Word.zero(p), False{}, False{}), B.word_from_bin(p, B.BNil{}),
              Equal.trans(Word(p), Word.adc(p, B.word_from_bin(p, B.BNil{}), B.word_from_bin(p, B.BNil{}), False{}, False{}),
                Word.adc(p, Word.zero(p), B.word_from_bin(p, B.BNil{}), False{}, False{}), Word.adc(p, Word.zero(p), Word.zero(p), False{}, False{}),
                Equal.cong(Word(p), Word(p), x => Word.adc(p, x, B.word_from_bin(p, B.BNil{}), False{}, False{}), B.word_from_bin(p, B.BNil{}), Word.zero(p), word_from_bin_nil(p)),
                Equal.cong(Word(p), Word(p), y => Word.adc(p, Word.zero(p), y, False{}, False{}), B.word_from_bin(p, B.BNil{}), Word.zero(p), word_from_bin_nil(p))),
              Equal.trans(Word(p), Word.adc(p, Word.zero(p), Word.zero(p), False{}, False{}), Word.zero(p), B.word_from_bin(p, B.BNil{}),
                word_adc_zero_l(p, Word.zero(p), False{}), Equal.sym(Word(p), B.word_from_bin(p, B.BNil{}), Word.zero(p), word_from_bin_nil(p)))))
        case B.BNil{} B.BNil{} True{}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x},
            Word.adc(p, B.word_from_bin(p, B.BNil{}), B.word_from_bin(p, B.BNil{}), False{}, False{}), B.word_from_bin(p, B.BNil{}),
            Equal.trans(Word(p), Word.adc(p, B.word_from_bin(p, B.BNil{}), B.word_from_bin(p, B.BNil{}), False{}, False{}),
              Word.adc(p, Word.zero(p), Word.zero(p), False{}, False{}), B.word_from_bin(p, B.BNil{}),
              Equal.trans(Word(p), Word.adc(p, B.word_from_bin(p, B.BNil{}), B.word_from_bin(p, B.BNil{}), False{}, False{}),
                Word.adc(p, Word.zero(p), B.word_from_bin(p, B.BNil{}), False{}, False{}), Word.adc(p, Word.zero(p), Word.zero(p), False{}, False{}),
                Equal.cong(Word(p), Word(p), x => Word.adc(p, x, B.word_from_bin(p, B.BNil{}), False{}, False{}), B.word_from_bin(p, B.BNil{}), Word.zero(p), word_from_bin_nil(p)),
                Equal.cong(Word(p), Word(p), y => Word.adc(p, Word.zero(p), y, False{}, False{}), B.word_from_bin(p, B.BNil{}), Word.zero(p), word_from_bin_nil(p))),
              Equal.trans(Word(p), Word.adc(p, Word.zero(p), Word.zero(p), False{}, False{}), Word.zero(p), B.word_from_bin(p, B.BNil{}),
                word_adc_zero_l(p, Word.zero(p), False{}), Equal.sym(Word(p), B.word_from_bin(p, B.BNil{}), Word.zero(p), word_from_bin_nil(p)))))
        case B.BNil{} B.BCon{bb, bt} False{}:
          Equal.trans(Word(1n+p), Word.adc(1n+p, B.word_from_bin(1n+p, B.BNil{}), WCon{bb, B.word_from_bin(p, bt)}, False{}, False{}),
            WCon{bb, B.word_from_bin(p, bt)}, B.word_from_bin(1n+p, B.bin_cons(bb, bt)),
            Equal.trans(Word(1n+p), Word.adc(1n+p, B.word_from_bin(1n+p, B.BNil{}), WCon{bb, B.word_from_bin(p, bt)}, False{}, False{}),
              Word.adc(1n+p, Word.zero(1n+p), WCon{bb, B.word_from_bin(p, bt)}, False{}, False{}), WCon{bb, B.word_from_bin(p, bt)},
              Equal.cong(Word(1n+p), Word(1n+p), x => Word.adc(1n+p, x, WCon{bb, B.word_from_bin(p, bt)}, False{}, False{}), B.word_from_bin(1n+p, B.BNil{}), Word.zero(1n+p), word_from_bin_nil(1n+p)),
              word_adc_zero_l(1n+p, WCon{bb, B.word_from_bin(p, bt)}, False{})),
            word_from_bin_cons(p, bb, bt))
        case B.BNil{} B.BCon{bb, bt} True{}:
          Equal.trans(Word(1n+p), Word.adc(1n+p, B.word_from_bin(1n+p, B.BNil{}), WCon{bb, B.word_from_bin(p, bt)}, False{}, True{}),
            Word.inc(1n+p, WCon{bb, B.word_from_bin(p, bt)}), B.word_from_bin(1n+p, B.bin_inc(B.BCon{bb, bt})),
            Equal.trans(Word(1n+p), Word.adc(1n+p, B.word_from_bin(1n+p, B.BNil{}), WCon{bb, B.word_from_bin(p, bt)}, False{}, True{}),
              Word.adc(1n+p, Word.zero(1n+p), WCon{bb, B.word_from_bin(p, bt)}, False{}, True{}), Word.inc(1n+p, WCon{bb, B.word_from_bin(p, bt)}),
              Equal.cong(Word(1n+p), Word(1n+p), x => Word.adc(1n+p, x, WCon{bb, B.word_from_bin(p, bt)}, False{}, True{}), B.word_from_bin(1n+p, B.BNil{}), Word.zero(1n+p), word_from_bin_nil(1n+p)),
              word_adc_zero_l(1n+p, WCon{bb, B.word_from_bin(p, bt)}, True{})),
            word_from_bin_inc(1n+p, B.BCon{bb, bt}))
        case B.BCon{ab, at} B.BNil{} False{}:
          Equal.trans(Word(1n+p), Word.adc(1n+p, WCon{ab, B.word_from_bin(p, at)}, B.word_from_bin(1n+p, B.BNil{}), False{}, False{}),
            WCon{ab, B.word_from_bin(p, at)}, B.word_from_bin(1n+p, B.bin_cons(ab, at)),
            Equal.trans(Word(1n+p), Word.adc(1n+p, WCon{ab, B.word_from_bin(p, at)}, B.word_from_bin(1n+p, B.BNil{}), False{}, False{}),
              Word.adc(1n+p, WCon{ab, B.word_from_bin(p, at)}, Word.zero(1n+p), False{}, False{}), WCon{ab, B.word_from_bin(p, at)},
              Equal.cong(Word(1n+p), Word(1n+p), y => Word.adc(1n+p, WCon{ab, B.word_from_bin(p, at)}, y, False{}, False{}), B.word_from_bin(1n+p, B.BNil{}), Word.zero(1n+p), word_from_bin_nil(1n+p)),
              word_adc_zero_r(1n+p, WCon{ab, B.word_from_bin(p, at)}, False{})),
            word_from_bin_cons(p, ab, at))
        case B.BCon{ab, at} B.BNil{} True{}:
          Equal.trans(Word(1n+p), Word.adc(1n+p, WCon{ab, B.word_from_bin(p, at)}, B.word_from_bin(1n+p, B.BNil{}), False{}, True{}),
            Word.inc(1n+p, WCon{ab, B.word_from_bin(p, at)}), B.word_from_bin(1n+p, B.bin_inc(B.BCon{ab, at})),
            Equal.trans(Word(1n+p), Word.adc(1n+p, WCon{ab, B.word_from_bin(p, at)}, B.word_from_bin(1n+p, B.BNil{}), False{}, True{}),
              Word.adc(1n+p, WCon{ab, B.word_from_bin(p, at)}, Word.zero(1n+p), False{}, True{}), Word.inc(1n+p, WCon{ab, B.word_from_bin(p, at)}),
              Equal.cong(Word(1n+p), Word(1n+p), y => Word.adc(1n+p, WCon{ab, B.word_from_bin(p, at)}, y, False{}, True{}), B.word_from_bin(1n+p, B.BNil{}), Word.zero(1n+p), word_from_bin_nil(1n+p)),
              word_adc_zero_r(1n+p, WCon{ab, B.word_from_bin(p, at)}, True{})),
            word_from_bin_inc(1n+p, B.BCon{ab, at}))
        case B.BCon{ab, at} B.BCon{bb, bt} carry:
          word_from_bin_adc_step(p, at, bt, Bool.full_add(ab, bb, carry), k => word_from_bin_adc(p, at, bt, k))

law word_adc_bin:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  for +c: Bool
  {B.word_to_bin(n, Word.adc(n, a, b, False{}, c)) == B.bin_mod(B.bin_adc(B.word_to_bin(n, a), B.word_to_bin(n, b), c), B.bin_pow2(n)) : B.Bin}
def word_adc_bin(n, a, b, c):
  Equal.trans(B.Bin, B.word_to_bin(n, Word.adc(n, a, b, False{}, c)),
    bin_low(n, B.bin_adc(B.word_to_bin(n, a), B.word_to_bin(n, b), c)),
    B.bin_mod(B.bin_adc(B.word_to_bin(n, a), B.word_to_bin(n, b), c), B.bin_pow2(n)),
    Equal.cong(Word(n), B.Bin, w => B.word_to_bin(n, w),
      Word.adc(n, a, b, False{}, c), B.word_from_bin(n, B.bin_adc(B.word_to_bin(n, a), B.word_to_bin(n, b), c)),
      Equal.trans(Word(n), Word.adc(n, a, b, False{}, c),
        Word.adc(n, B.word_from_bin(n, B.word_to_bin(n, a)), B.word_from_bin(n, B.word_to_bin(n, b)), False{}, c),
        B.word_from_bin(n, B.bin_adc(B.word_to_bin(n, a), B.word_to_bin(n, b), c)),
        Equal.trans(Word(n), Word.adc(n, a, b, False{}, c),
          Word.adc(n, B.word_from_bin(n, B.word_to_bin(n, a)), b, False{}, c),
          Word.adc(n, B.word_from_bin(n, B.word_to_bin(n, a)), B.word_from_bin(n, B.word_to_bin(n, b)), False{}, c),
          Equal.cong(Word(n), Word(n), x => Word.adc(n, x, b, False{}, c), a, B.word_from_bin(n, B.word_to_bin(n, a)), Equal.sym(Word(n), B.word_from_bin(n, B.word_to_bin(n, a)), a, word_from_to_bin(n, a))),
          Equal.cong(Word(n), Word(n), y => Word.adc(n, B.word_from_bin(n, B.word_to_bin(n, a)), y, False{}, c), b, B.word_from_bin(n, B.word_to_bin(n, b)), Equal.sym(Word(n), B.word_from_bin(n, B.word_to_bin(n, b)), b, word_from_to_bin(n, b)))),
        word_from_bin_adc(n, B.word_to_bin(n, a), B.word_to_bin(n, b), c))),
    bin_mod_pow2(n, B.bin_adc(B.word_to_bin(n, a), B.word_to_bin(n, b), c)))

law word_add_bin:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {B.word_to_bin(n, Word.add(n, a, b)) == B.bin_mod(B.bin_add(B.word_to_bin(n, a), B.word_to_bin(n, b)), B.bin_pow2(n)) : B.Bin}
def word_add_bin(n, a, b):
  word_adc_bin(n, a, b, False{})

# --- Word.sub ---
law word_adc_con_eq:
  for +p: Nat
  for +at: Word(p)
  for +bt: Word(p)
  for +bt2: Word(p)
  for sk: Bool & Bool
  for h: @k: Bool -> {Word.adc(p, at, bt, True{}, k) == Word.adc(p, at, bt2, False{}, k) : Word(p)}
  {Word.adc.con(p, at, bt, True{}, sk) == Word.adc.con(p, at, bt2, False{}, sk) : Word(1n+p)}
def word_adc_con_eq(p, at, bt, bt2, sk, h):
  match sk:
    case Tuple{s, k}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{s, w}, Word.adc(p, at, bt, True{}, k), Word.adc(p, at, bt2, False{}, k), h(k))

law word_adc_true_not:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  for c: Bool
  {Word.adc(n, a, b, True{}, c) == Word.adc(n, a, Word.not(n, b), False{}, c) : Word(n)}
def word_adc_true_not(n, a, b, c):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n+p:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          word_adc_con_eq(p, at, bt, Word.not(p, bt), Bool.full_add(ab, Bool.not(bb), c), k => word_adc_true_not(p, at, bt, k))

law nat_ones_succ_pow2:
  for +n: Nat
  {1n+B.bin_to_nat(B.bin_ones(n)) == B.bin_to_nat(B.bin_pow2(n)) : Nat}
def nat_ones_succ_pow2(n):
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => Nat.double(x), 1n+B.bin_to_nat(B.bin_ones(p)), B.bin_to_nat(B.bin_pow2(p)), nat_ones_succ_pow2(p))

law word_le_ones_nat:
  for +n: Nat
  for +w: Word(n)
  {Nat.is_le(B.bin_to_nat(B.word_to_bin(n, w)), B.bin_to_nat(B.bin_ones(n))) == True{} : Bool}
def word_le_ones_nat(n, w):
  BL.nat_le_of_not_lt(B.bin_to_nat(B.bin_ones(n)), B.bin_to_nat(B.word_to_bin(n, w)),
    Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(B.bin_ones(n)), B.bin_to_nat(B.word_to_bin(n, w))),
      B.bin_is_lt(B.bin_ones(n), B.word_to_bin(n, w)), False{},
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(B.bin_to_nat(B.bin_ones(n)), B.bin_to_nat(B.word_to_bin(n, w))),
        B.bin_cmp(B.bin_ones(n), B.word_to_bin(n, w)),
        Equal.sym(Cmp, B.bin_cmp(B.bin_ones(n), B.word_to_bin(n, w)), Nat.cmp(B.bin_to_nat(B.bin_ones(n)), B.bin_to_nat(B.word_to_bin(n, w))),
          BL.bin_cmp_to_nat(B.bin_ones(n), B.word_to_bin(n, w)))),
      word_ones_not_lt(n, w)))

law word_sub_arith_bin:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {B.bin_adc(B.word_to_bin(n, a), B.word_to_bin(n, Word.not(n, b)), True{}) ==
   B.bin_sub(B.bin_add(B.word_to_bin(n, a), B.bin_pow2(n)), B.word_to_bin(n, b)) : B.Bin}
def word_sub_arith_bin(n, a, b):
  +ab = B.word_to_bin(n, a)
  +bb = B.word_to_bin(n, b)
  +nb = B.word_to_bin(n, Word.not(n, b))
  +an = B.bin_to_nat(ab)
  +bn = B.bin_to_nat(bb)
  +mn = B.bin_to_nat(B.bin_ones(n))
  +pn = B.bin_to_nat(B.bin_pow2(n))
  +hle = word_le_ones_nat(n, b)
  +enot = Equal.trans(Nat, B.bin_to_nat(nb), B.bin_to_nat(B.bin_sub(B.bin_ones(n), bb)), Nat.sub(mn, bn),
    Equal.cong(B.Bin, Nat, x => B.bin_to_nat(x), nb, B.bin_sub(B.bin_ones(n), bb), word_not_bin(n, b)),
    BL.bin_to_nat_sub(B.bin_ones(n), bb))
  e_lhs = Equal.trans(Nat, B.bin_to_nat(B.bin_adc(ab, nb, True{})), 1n+Nat.add(an, B.bin_to_nat(nb)), Nat.add(an, 1n+Nat.sub(mn, bn)),
    BL.bin_to_nat_adc(ab, nb, True{}),
    Equal.trans(Nat, 1n+Nat.add(an, B.bin_to_nat(nb)), 1n+Nat.add(an, Nat.sub(mn, bn)), Nat.add(an, 1n+Nat.sub(mn, bn)),
      Equal.cong(Nat, Nat, x => 1n+Nat.add(an, x), B.bin_to_nat(nb), Nat.sub(mn, bn), enot),
      Equal.sym(Nat, Nat.add(an, 1n+Nat.sub(mn, bn)), 1n+Nat.add(an, Nat.sub(mn, bn)), BL.nat_add_succ(an, Nat.sub(mn, bn)))))
  e_mid = Equal.trans(Nat, Nat.add(an, 1n+Nat.sub(mn, bn)), Nat.add(an, Nat.sub(1n+mn, bn)), Nat.sub(Nat.add(an, pn), bn),
    Equal.cong(Nat, Nat, x => Nat.add(an, x), 1n+Nat.sub(mn, bn), Nat.sub(1n+mn, bn),
      Equal.sym(Nat, Nat.sub(1n+mn, bn), 1n+Nat.sub(mn, bn), BL.nat_sub_succ_l(mn, bn, hle))),
    Equal.trans(Nat, Nat.add(an, Nat.sub(1n+mn, bn)), Nat.sub(Nat.add(an, 1n+mn), bn), Nat.sub(Nat.add(an, pn), bn),
      BL.nat_add_sub_assoc(an, 1n+mn, bn, BL.nat_le_succ_r(bn, mn, hle)),
      Equal.cong(Nat, Nat, x => Nat.sub(Nat.add(an, x), bn), 1n+mn, pn, nat_ones_succ_pow2(n))))
  e_rhs = Equal.trans(Nat, B.bin_to_nat(B.bin_sub(B.bin_add(ab, B.bin_pow2(n)), bb)),
    Nat.sub(B.bin_to_nat(B.bin_add(ab, B.bin_pow2(n))), bn), Nat.sub(Nat.add(an, pn), bn),
    BL.bin_to_nat_sub(B.bin_add(ab, B.bin_pow2(n)), bb),
    Equal.cong(Nat, Nat, x => Nat.sub(x, bn), B.bin_to_nat(B.bin_add(ab, B.bin_pow2(n))), Nat.add(an, pn), BL.bin_to_nat_add(ab, B.bin_pow2(n))))
  BL.bin_eq_of_to_nat(B.bin_adc(ab, nb, True{}), B.bin_sub(B.bin_add(ab, B.bin_pow2(n)), bb),
    BL.bin_adc_canon(ab, nb, True{}, word_to_bin_canon(n, a), word_to_bin_canon(n, Word.not(n, b))),
    BL.bin_sub_canon(B.bin_add(ab, B.bin_pow2(n)), bb, BL.bin_add_canon(ab, B.bin_pow2(n), word_to_bin_canon(n, a), BL.bin_pow2_canon(n))),
    Equal.trans(Nat, B.bin_to_nat(B.bin_adc(ab, nb, True{})), Nat.sub(Nat.add(an, pn), bn), B.bin_to_nat(B.bin_sub(B.bin_add(ab, B.bin_pow2(n)), bb)),
      Equal.trans(Nat, B.bin_to_nat(B.bin_adc(ab, nb, True{})), Nat.add(an, 1n+Nat.sub(mn, bn)), Nat.sub(Nat.add(an, pn), bn), e_lhs, e_mid),
      Equal.sym(Nat, B.bin_to_nat(B.bin_sub(B.bin_add(ab, B.bin_pow2(n)), bb)), Nat.sub(Nat.add(an, pn), bn), e_rhs)))

law word_sub_bin:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {B.word_to_bin(n, Word.sub(n, a, b)) == B.bin_mod(B.bin_sub(B.bin_add(B.word_to_bin(n, a), B.bin_pow2(n)), B.word_to_bin(n, b)), B.bin_pow2(n)) : B.Bin}
def word_sub_bin(n, a, b):
  Equal.trans(B.Bin, B.word_to_bin(n, Word.adc(n, a, b, True{}, True{})),
    B.word_to_bin(n, Word.adc(n, a, Word.not(n, b), False{}, True{})),
    B.bin_mod(B.bin_sub(B.bin_add(B.word_to_bin(n, a), B.bin_pow2(n)), B.word_to_bin(n, b)), B.bin_pow2(n)),
    Equal.cong(Word(n), B.Bin, w => B.word_to_bin(n, w), Word.adc(n, a, b, True{}, True{}), Word.adc(n, a, Word.not(n, b), False{}, True{}), word_adc_true_not(n, a, b, True{})),
    Equal.trans(B.Bin, B.word_to_bin(n, Word.adc(n, a, Word.not(n, b), False{}, True{})),
      B.bin_mod(B.bin_adc(B.word_to_bin(n, a), B.word_to_bin(n, Word.not(n, b)), True{}), B.bin_pow2(n)),
      B.bin_mod(B.bin_sub(B.bin_add(B.word_to_bin(n, a), B.bin_pow2(n)), B.word_to_bin(n, b)), B.bin_pow2(n)),
      word_adc_bin(n, a, Word.not(n, b), True{}),
      Equal.cong(B.Bin, B.Bin, x => B.bin_mod(x, B.bin_pow2(n)),
        B.bin_adc(B.word_to_bin(n, a), B.word_to_bin(n, Word.not(n, b)), True{}),
        B.bin_sub(B.bin_add(B.word_to_bin(n, a), B.bin_pow2(n)), B.word_to_bin(n, b)),
        word_sub_arith_bin(n, a, b))))

# --- Word.shl, Word.shl.out, Word.shr ---
law word_shl_put_low:
  for +n: Nat
  for +c: Bool
  for +w: Word(n)
  {B.word_to_bin(n, Word.shl.put(n, c, w)) == bin_low(n, B.bin_cons(c, B.word_to_bin(n, w))) : B.Bin}
def word_shl_put_low(n, c, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Equal.trans(B.Bin, B.bin_cons(c, B.word_to_bin(p, Word.shl.put(p, b, t))),
            B.bin_cons(c, bin_low(p, B.bin_cons(b, B.word_to_bin(p, t)))),
            bin_low(1n+p, B.bin_cons(c, B.bin_cons(b, B.word_to_bin(p, t)))),
            Equal.cong(B.Bin, B.Bin, x => B.bin_cons(c, x), B.word_to_bin(p, Word.shl.put(p, b, t)),
              bin_low(p, B.bin_cons(b, B.word_to_bin(p, t))), word_shl_put_low(p, b, t)),
            Equal.sym(B.Bin, bin_low(1n+p, B.bin_cons(c, B.bin_cons(b, B.word_to_bin(p, t)))),
              B.bin_cons(c, bin_low(p, B.bin_cons(b, B.word_to_bin(p, t)))), bin_low_cons(p, c, B.bin_cons(b, B.word_to_bin(p, t)))))

law word_shl_low:
  for +n: Nat
  for +w: Word(n)
  {B.word_to_bin(n, Word.shl(n, w)) == bin_low(n, B.bin_shl1(B.word_to_bin(n, w))) : B.Bin}
def word_shl_low(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Equal.trans(B.Bin, B.bin_cons(False{}, B.word_to_bin(p, Word.shl.put(p, b, t))),
            B.bin_cons(False{}, bin_low(p, B.bin_cons(b, B.word_to_bin(p, t)))),
            bin_low(1n+p, B.bin_cons(False{}, B.bin_cons(b, B.word_to_bin(p, t)))),
            Equal.cong(B.Bin, B.Bin, x => B.bin_cons(False{}, x), B.word_to_bin(p, Word.shl.put(p, b, t)),
              bin_low(p, B.bin_cons(b, B.word_to_bin(p, t))), word_shl_put_low(p, b, t)),
            Equal.sym(B.Bin, bin_low(1n+p, B.bin_cons(False{}, B.bin_cons(b, B.word_to_bin(p, t)))),
              B.bin_cons(False{}, bin_low(p, B.bin_cons(b, B.word_to_bin(p, t)))), bin_low_cons(p, False{}, B.bin_cons(b, B.word_to_bin(p, t)))))

law bin_shl1_eq_mul_two:
  for +b: B.Bin
  for +hc: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_shl1(b) == B.bin_mul(b, B.bin_two()) : B.Bin}
def bin_shl1_eq_mul_two(b, hc):
  BL.bin_eq_of_to_nat(B.bin_shl1(b), B.bin_mul(b, B.bin_two()), BL.bin_shl1_canon(b, hc), BL.bin_mul_canon(b, B.bin_two(), {==}),
    Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, b)), Nat.double(B.bin_to_nat(b)), B.bin_to_nat(B.bin_mul(b, B.bin_two())),
      BL.bin_to_nat_cons(False{}, b),
      Equal.trans(Nat, Nat.double(B.bin_to_nat(b)), Nat.mul(B.bin_to_nat(b), 2n), B.bin_to_nat(B.bin_mul(b, B.bin_two())),
        Equal.sym(Nat, Nat.mul(B.bin_to_nat(b), 2n), Nat.double(B.bin_to_nat(b)), BL.nat_mul_two(B.bin_to_nat(b))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_mul(b, B.bin_two())), Nat.mul(B.bin_to_nat(b), 2n), BL.bin_to_nat_mul(b, B.bin_two())))))

law word_shl_bin:
  for +n: Nat
  for +w: Word(n)
  {B.word_to_bin(n, Word.shl(n, w)) == B.bin_mod(B.bin_mul(B.word_to_bin(n, w), B.bin_two()), B.bin_pow2(n)) : B.Bin}
def word_shl_bin(n, w):
  Equal.trans(B.Bin, B.word_to_bin(n, Word.shl(n, w)), bin_low(n, B.bin_shl1(B.word_to_bin(n, w))),
    B.bin_mod(B.bin_mul(B.word_to_bin(n, w), B.bin_two()), B.bin_pow2(n)),
    word_shl_low(n, w),
    Equal.trans(B.Bin, bin_low(n, B.bin_shl1(B.word_to_bin(n, w))), bin_low(n, B.bin_mul(B.word_to_bin(n, w), B.bin_two())),
      B.bin_mod(B.bin_mul(B.word_to_bin(n, w), B.bin_two()), B.bin_pow2(n)),
      Equal.cong(B.Bin, B.Bin, x => bin_low(n, x), B.bin_shl1(B.word_to_bin(n, w)), B.bin_mul(B.word_to_bin(n, w), B.bin_two()),
        bin_shl1_eq_mul_two(B.word_to_bin(n, w), word_to_bin_canon(n, w))),
      bin_mod_pow2(n, B.bin_mul(B.word_to_bin(n, w), B.bin_two()))))

law word_shr_pad_bin:
  for +n: Nat
  for +w: Word(n)
  {B.word_to_bin(1n+n, Word.shr.pad(n, w)) == B.word_to_bin(n, w) : B.Bin}
def word_shr_pad_bin(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Equal.cong(B.Bin, B.Bin, x => B.bin_cons(b, x), B.word_to_bin(1n+p, Word.shr.pad(p, t)), B.word_to_bin(p, t), word_shr_pad_bin(p, t))

law word_shr_shr1:
  for +n: Nat
  for +w: Word(n)
  {B.word_to_bin(n, Word.shr(n, w)) == B.bin_shr1(B.word_to_bin(n, w)) : B.Bin}
def word_shr_shr1(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Equal.trans(B.Bin, B.word_to_bin(1n+p, Word.shr.pad(p, t)), B.word_to_bin(p, t), B.bin_shr1(B.bin_cons(b, B.word_to_bin(p, t))),
            word_shr_pad_bin(p, t),
            Equal.sym(B.Bin, B.bin_shr1(B.bin_cons(b, B.word_to_bin(p, t))), B.word_to_bin(p, t), bin_shr1_cons(b, B.word_to_bin(p, t))))

law word_shr_bin:
  for +n: Nat
  for +w: Word(n)
  {B.word_to_bin(n, Word.shr(n, w)) == B.bin_div(B.word_to_bin(n, w), B.bin_two()) : B.Bin}
def word_shr_bin(n, w):
  Equal.trans(B.Bin, B.word_to_bin(n, Word.shr(n, w)), B.bin_shr1(B.word_to_bin(n, w)), B.bin_div(B.word_to_bin(n, w), B.bin_two()),
    word_shr_shr1(n, w), bin_div_pow2(1n, B.word_to_bin(n, w), word_to_bin_canon(n, w)))

# --- Word.shl.out (for U32.div / U32.mod) ---
law bin_cons_add_double_nat:
  for +c: Bool
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_cons(c, B.bin_add(a, b))) == B.bin_to_nat(B.bin_add(B.bin_shl1(a), B.bin_cons(c, b))) : Nat}
def bin_cons_add_double_nat(c, a, b):
  match c:
    case False{}:
      +an = B.bin_to_nat(a); +bn = B.bin_to_nat(b)
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_add(a, b))), Nat.add(Nat.double(an), Nat.double(bn)),
        B.bin_to_nat(B.bin_add(B.bin_shl1(a), B.bin_shl1(b))),
        Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_add(a, b))), Nat.double(B.bin_to_nat(B.bin_add(a, b))), Nat.add(Nat.double(an), Nat.double(bn)),
          BL.bin_to_nat_cons(False{}, B.bin_add(a, b)),
          Equal.trans(Nat, Nat.double(B.bin_to_nat(B.bin_add(a, b))), Nat.double(Nat.add(an, bn)), Nat.add(Nat.double(an), Nat.double(bn)),
            Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(B.bin_add(a, b)), Nat.add(an, bn), BL.bin_to_nat_add(a, b)), BL.nat_double_add(an, bn))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_add(B.bin_shl1(a), B.bin_shl1(b))), Nat.add(Nat.double(an), Nat.double(bn)),
          Equal.trans(Nat, B.bin_to_nat(B.bin_add(B.bin_shl1(a), B.bin_shl1(b))), Nat.add(B.bin_to_nat(B.bin_shl1(a)), B.bin_to_nat(B.bin_shl1(b))),
            Nat.add(Nat.double(an), Nat.double(bn)), BL.bin_to_nat_add(B.bin_shl1(a), B.bin_shl1(b)),
            Equal.trans(Nat, Nat.add(B.bin_to_nat(B.bin_shl1(a)), B.bin_to_nat(B.bin_shl1(b))), Nat.add(Nat.double(an), B.bin_to_nat(B.bin_shl1(b))), Nat.add(Nat.double(an), Nat.double(bn)),
              Equal.cong(Nat, Nat, x => Nat.add(x, B.bin_to_nat(B.bin_shl1(b))), B.bin_to_nat(B.bin_shl1(a)), Nat.double(an), BL.bin_to_nat_cons(False{}, a)),
              Equal.cong(Nat, Nat, y => Nat.add(Nat.double(an), y), B.bin_to_nat(B.bin_shl1(b)), Nat.double(bn), BL.bin_to_nat_cons(False{}, b))))))
    case True{}:
      +an = B.bin_to_nat(a); +bn = B.bin_to_nat(b)
      Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(B.bin_add(a, b))), Nat.add(Nat.double(an), 1n+Nat.double(bn)),
        B.bin_to_nat(B.bin_add(B.bin_shl1(a), B.BCon{True{}, b})),
        Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(B.bin_add(a, b))), 1n+Nat.add(Nat.double(an), Nat.double(bn)), Nat.add(Nat.double(an), 1n+Nat.double(bn)),
          Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(B.bin_add(a, b))), 1n+Nat.double(Nat.add(an, bn)), 1n+Nat.add(Nat.double(an), Nat.double(bn)),
            Equal.cong(Nat, Nat, x => 1n+Nat.double(x), B.bin_to_nat(B.bin_add(a, b)), Nat.add(an, bn), BL.bin_to_nat_add(a, b)),
            Equal.cong(Nat, Nat, x => 1n+x, Nat.double(Nat.add(an, bn)), Nat.add(Nat.double(an), Nat.double(bn)), BL.nat_double_add(an, bn))),
          Equal.sym(Nat, Nat.add(Nat.double(an), 1n+Nat.double(bn)), 1n+Nat.add(Nat.double(an), Nat.double(bn)), BL.nat_add_succ(Nat.double(an), Nat.double(bn)))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_add(B.bin_shl1(a), B.BCon{True{}, b})), Nat.add(Nat.double(an), 1n+Nat.double(bn)),
          Equal.trans(Nat, B.bin_to_nat(B.bin_add(B.bin_shl1(a), B.BCon{True{}, b})), Nat.add(B.bin_to_nat(B.bin_shl1(a)), 1n+Nat.double(bn)),
            Nat.add(Nat.double(an), 1n+Nat.double(bn)), BL.bin_to_nat_add(B.bin_shl1(a), B.BCon{True{}, b}),
            Equal.cong(Nat, Nat, x => Nat.add(x, 1n+Nat.double(bn)), B.bin_to_nat(B.bin_shl1(a)), Nat.double(an), BL.bin_to_nat_cons(False{}, a)))))

law bin_cons_add_double:
  for +c: Bool
  for +a: B.Bin
  for +b: B.Bin
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  for +hb: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_cons(c, B.bin_add(a, b)) == B.bin_add(B.bin_shl1(a), B.bin_cons(c, b)) : B.Bin}
def bin_cons_add_double(c, a, b, ha, hb):
  BL.bin_eq_of_to_nat(B.bin_cons(c, B.bin_add(a, b)), B.bin_add(B.bin_shl1(a), B.bin_cons(c, b)),
    BL.bin_cons_canon(c, B.bin_add(a, b), BL.bin_add_canon(a, b, ha, hb)),
    BL.bin_add_canon(B.bin_shl1(a), B.bin_cons(c, b), BL.bin_shl1_canon(a, ha), BL.bin_cons_canon(c, b, hb)),
    bin_cons_add_double_nat(c, a, b))

law bin_pow2_shl1:
  for p: Nat
  {B.bin_shl1(B.bin_pow2(p)) == B.bin_pow2(1n+p) : B.Bin}
def bin_pow2_shl1(p):
  match p:
    case 0n: {==}
    case 1n+_: {==}

law word_shl_out_step:
  for +p: Nat
  for +c: Bool
  for r: Bool & Word(p)
  for +b: Bool
  for +t: Word(p)
  for ih: {B.bin_cons(b, B.word_to_bin(p, t)) == Bool.pick(B.Bin, Pair.fst(Bool, Word(p), r), B.bin_add(B.bin_pow2(p), B.word_to_bin(p, Pair.snd(Bool, Word(p), r))), B.word_to_bin(p, Pair.snd(Bool, Word(p), r))) : B.Bin}
  {B.bin_cons(c, B.bin_cons(b, B.word_to_bin(p, t))) == Bool.pick(B.Bin, Pair.fst(Bool, Word(1n+p), Word.shl.out.con(p, c, r)), B.bin_add(B.bin_pow2(1n+p), B.word_to_bin(1n+p, Pair.snd(Bool, Word(1n+p), Word.shl.out.con(p, c, r)))), B.word_to_bin(1n+p, Pair.snd(Bool, Word(1n+p), Word.shl.out.con(p, c, r)))) : B.Bin}
def word_shl_out_step(p, c, r, b, t, ih):
  match r:
    case Tuple{False{}, +s}:
      Equal.cong(B.Bin, B.Bin, x => B.bin_cons(c, x), B.bin_cons(b, B.word_to_bin(p, t)), B.word_to_bin(p, s), ih)
    case Tuple{True{}, +s}:
      Equal.trans(B.Bin, B.bin_cons(c, B.bin_cons(b, B.word_to_bin(p, t))),
        B.bin_cons(c, B.bin_add(B.bin_pow2(p), B.word_to_bin(p, s))),
        B.bin_add(B.bin_pow2(1n+p), B.bin_cons(c, B.word_to_bin(p, s))),
        Equal.cong(B.Bin, B.Bin, x => B.bin_cons(c, x), B.bin_cons(b, B.word_to_bin(p, t)), B.bin_add(B.bin_pow2(p), B.word_to_bin(p, s)), ih),
        Equal.trans(B.Bin, B.bin_cons(c, B.bin_add(B.bin_pow2(p), B.word_to_bin(p, s))),
          B.bin_add(B.bin_shl1(B.bin_pow2(p)), B.bin_cons(c, B.word_to_bin(p, s))),
          B.bin_add(B.bin_pow2(1n+p), B.bin_cons(c, B.word_to_bin(p, s))),
          bin_cons_add_double(c, B.bin_pow2(p), B.word_to_bin(p, s), BL.bin_pow2_canon(p), word_to_bin_canon(p, s)),
          Equal.cong(B.Bin, B.Bin, x => B.bin_add(x, B.bin_cons(c, B.word_to_bin(p, s))), B.bin_shl1(B.bin_pow2(p)), B.bin_pow2(1n+p), bin_pow2_shl1(p))))

law word_shl_out_bin:
  for +n: Nat
  for +c: Bool
  for +w: Word(n)
  {B.bin_cons(c, B.word_to_bin(n, w)) == Bool.pick(B.Bin, Pair.fst(Bool, Word(n), Word.shl.out(n, c, w)), B.bin_add(B.bin_pow2(n), B.word_to_bin(n, Pair.snd(Bool, Word(n), Word.shl.out(n, c, w)))), B.word_to_bin(n, Pair.snd(Bool, Word(n), Word.shl.out(n, c, w)))) : B.Bin}
def word_shl_out_bin(n, c, w):
  match n:
    case 0n:
      match c w:
        case False{} WNil{}: {==}
        case True{} WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          word_shl_out_step(p, c, Word.shl.out(p, b, t), b, t, word_shl_out_bin(p, b, t))

# --- Congruence of bin_low under add and mul, plus Word.mul ---
law bin_add_comm:
  for +a: B.Bin
  for +b: B.Bin
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  for +hb: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_add(a, b) == B.bin_add(b, a) : B.Bin}
def bin_add_comm(a, b, ha, hb):
  BL.bin_eq_of_to_nat(B.bin_add(a, b), B.bin_add(b, a), BL.bin_add_canon(a, b, ha, hb), BL.bin_add_canon(b, a, hb, ha),
    Equal.trans(Nat, B.bin_to_nat(B.bin_add(a, b)), Nat.add(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_to_nat(B.bin_add(b, a)),
      BL.bin_to_nat_add(a, b),
      Equal.trans(Nat, Nat.add(B.bin_to_nat(a), B.bin_to_nat(b)), Nat.add(B.bin_to_nat(b), B.bin_to_nat(a)), B.bin_to_nat(B.bin_add(b, a)),
        BL.nat_add_comm(B.bin_to_nat(a), B.bin_to_nat(b)), Equal.sym(Nat, B.bin_to_nat(B.bin_add(b, a)), Nat.add(B.bin_to_nat(b), B.bin_to_nat(a)), BL.bin_to_nat_add(b, a)))))

law bin_add_assoc:
  for +a: B.Bin
  for +b: B.Bin
  for +c: B.Bin
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  for +hb: {B.bin_is_canon(b) == True{} : Bool}
  for +hc: {B.bin_is_canon(c) == True{} : Bool}
  {B.bin_add(B.bin_add(a, b), c) == B.bin_add(a, B.bin_add(b, c)) : B.Bin}
def bin_add_assoc(a, b, c, ha, hb, hc):
  BL.bin_eq_of_to_nat(B.bin_add(B.bin_add(a, b), c), B.bin_add(a, B.bin_add(b, c)),
    BL.bin_add_canon(B.bin_add(a, b), c, BL.bin_add_canon(a, b, ha, hb), hc),
    BL.bin_add_canon(a, B.bin_add(b, c), ha, BL.bin_add_canon(b, c, hb, hc)),
    Equal.trans(Nat, B.bin_to_nat(B.bin_add(B.bin_add(a, b), c)), Nat.add(Nat.add(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_to_nat(c)),
      B.bin_to_nat(B.bin_add(a, B.bin_add(b, c))),
      Equal.trans(Nat, B.bin_to_nat(B.bin_add(B.bin_add(a, b), c)), Nat.add(B.bin_to_nat(B.bin_add(a, b)), B.bin_to_nat(c)),
        Nat.add(Nat.add(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_to_nat(c)),
        BL.bin_to_nat_add(B.bin_add(a, b), c),
        Equal.cong(Nat, Nat, x => Nat.add(x, B.bin_to_nat(c)), B.bin_to_nat(B.bin_add(a, b)), Nat.add(B.bin_to_nat(a), B.bin_to_nat(b)), BL.bin_to_nat_add(a, b))),
      Equal.trans(Nat, Nat.add(Nat.add(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_to_nat(c)), Nat.add(B.bin_to_nat(a), Nat.add(B.bin_to_nat(b), B.bin_to_nat(c))),
        B.bin_to_nat(B.bin_add(a, B.bin_add(b, c))),
        BL.nat_add_assoc(B.bin_to_nat(a), B.bin_to_nat(b), B.bin_to_nat(c)),
        Equal.trans(Nat, Nat.add(B.bin_to_nat(a), Nat.add(B.bin_to_nat(b), B.bin_to_nat(c))), Nat.add(B.bin_to_nat(a), B.bin_to_nat(B.bin_add(b, c))),
          B.bin_to_nat(B.bin_add(a, B.bin_add(b, c))),
          Equal.cong(Nat, Nat, x => Nat.add(B.bin_to_nat(a), x), Nat.add(B.bin_to_nat(b), B.bin_to_nat(c)), B.bin_to_nat(B.bin_add(b, c)),
            Equal.sym(Nat, B.bin_to_nat(B.bin_add(b, c)), Nat.add(B.bin_to_nat(b), B.bin_to_nat(c)), BL.bin_to_nat_add(b, c))),
          Equal.sym(Nat, B.bin_to_nat(B.bin_add(a, B.bin_add(b, c))), Nat.add(B.bin_to_nat(a), B.bin_to_nat(B.bin_add(b, c))), BL.bin_to_nat_add(a, B.bin_add(b, c)))))))

law bin_mul_comm:
  for +a: B.Bin
  for +b: B.Bin
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  for +hb: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_mul(a, b) == B.bin_mul(b, a) : B.Bin}
def bin_mul_comm(a, b, ha, hb):
  BL.bin_eq_of_to_nat(B.bin_mul(a, b), B.bin_mul(b, a), BL.bin_mul_canon(a, b, hb), BL.bin_mul_canon(b, a, ha),
    Equal.trans(Nat, B.bin_to_nat(B.bin_mul(a, b)), Nat.mul(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_to_nat(B.bin_mul(b, a)),
      BL.bin_to_nat_mul(a, b),
      Equal.trans(Nat, Nat.mul(B.bin_to_nat(a), B.bin_to_nat(b)), Nat.mul(B.bin_to_nat(b), B.bin_to_nat(a)), B.bin_to_nat(B.bin_mul(b, a)),
        BL.nat_mul_comm(B.bin_to_nat(a), B.bin_to_nat(b)), Equal.sym(Nat, B.bin_to_nat(B.bin_mul(b, a)), Nat.mul(B.bin_to_nat(b), B.bin_to_nat(a)), BL.bin_to_nat_mul(b, a)))))

law bin_low_add_r:
  for +n: Nat
  for +a: B.Bin
  for +b: B.Bin
  {bin_low(n, B.bin_add(a, bin_low(n, b))) == bin_low(n, B.bin_add(a, b)) : B.Bin}
def bin_low_add_r(n, a, b):
  +P = B.bin_to_nat(B.bin_pow2(n))
  +qb = B.bin_shr(b, n)
  +rb = bin_low(n, b)
  +hb = bin_low_shr_ok(n, b)
  heqb = BL.DivOk.eq(B.bin_to_nat(b), P, (qb, rb), hb)
  +s = B.bin_add(a, rb)
  +qs = B.bin_shr(s, n)
  +rs = bin_low(n, s)
  +hs = bin_low_shr_ok(n, s)
  heqs = BL.DivOk.eq(B.bin_to_nat(s), P, (qs, rs), hs)
  hlts = BL.DivOk.lt(B.bin_to_nat(s), P, (qs, rs), hs)
  +qtot = B.bin_add(qs, qb)
  +an = B.bin_to_nat(a); +bn = B.bin_to_nat(b); +qbn = B.bin_to_nat(qb); +rbn = B.bin_to_nat(rb); +qsn = B.bin_to_nat(qs); +rsn = B.bin_to_nat(rs)
  e_eq = Equal.trans(Nat, Nat.add(Nat.mul(P, B.bin_to_nat(qtot)), rsn), Nat.add(Nat.mul(P, Nat.add(qsn, qbn)), rsn), B.bin_to_nat(B.bin_add(a, b)),
    Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(P, x), rsn), B.bin_to_nat(qtot), Nat.add(qsn, qbn), BL.bin_to_nat_add(qs, qb)),
    Equal.trans(Nat, Nat.add(Nat.mul(P, Nat.add(qsn, qbn)), rsn), Nat.add(Nat.mul(P, qbn), Nat.add(Nat.mul(P, qsn), rsn)), B.bin_to_nat(B.bin_add(a, b)),
      Equal.trans(Nat, Nat.add(Nat.mul(P, Nat.add(qsn, qbn)), rsn), Nat.add(Nat.add(Nat.mul(P, qbn), Nat.mul(P, qsn)), rsn),
        Nat.add(Nat.mul(P, qbn), Nat.add(Nat.mul(P, qsn), rsn)),
        Equal.cong(Nat, Nat, x => Nat.add(x, rsn), Nat.mul(P, Nat.add(qsn, qbn)), Nat.add(Nat.mul(P, qbn), Nat.mul(P, qsn)),
          Equal.trans(Nat, Nat.mul(P, Nat.add(qsn, qbn)), Nat.add(Nat.mul(P, qsn), Nat.mul(P, qbn)), Nat.add(Nat.mul(P, qbn), Nat.mul(P, qsn)),
            BL.nat_mul_dist_l(P, qsn, qbn), BL.nat_add_comm(Nat.mul(P, qsn), Nat.mul(P, qbn)))),
        BL.nat_add_assoc(Nat.mul(P, qbn), Nat.mul(P, qsn), rsn)),
      Equal.trans(Nat, Nat.add(Nat.mul(P, qbn), Nat.add(Nat.mul(P, qsn), rsn)), Nat.add(an, bn), B.bin_to_nat(B.bin_add(a, b)),
        Equal.trans(Nat, Nat.add(Nat.mul(P, qbn), Nat.add(Nat.mul(P, qsn), rsn)), Nat.add(Nat.mul(P, qbn), Nat.add(an, rbn)), Nat.add(an, bn),
          Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(P, qbn), x), Nat.add(Nat.mul(P, qsn), rsn), Nat.add(an, rbn),
            Equal.trans(Nat, Nat.add(Nat.mul(P, qsn), rsn), B.bin_to_nat(s), Nat.add(an, rbn), heqs, BL.bin_to_nat_add(a, rb))),
          Equal.trans(Nat, Nat.add(Nat.mul(P, qbn), Nat.add(an, rbn)), Nat.add(an, Nat.add(Nat.mul(P, qbn), rbn)), Nat.add(an, bn),
            Equal.trans(Nat, Nat.add(Nat.mul(P, qbn), Nat.add(an, rbn)), Nat.add(Nat.add(Nat.mul(P, qbn), an), rbn),
              Nat.add(an, Nat.add(Nat.mul(P, qbn), rbn)),
              Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(P, qbn), an), rbn), Nat.add(Nat.mul(P, qbn), Nat.add(an, rbn)), BL.nat_add_assoc(Nat.mul(P, qbn), an, rbn)),
              Equal.trans(Nat, Nat.add(Nat.add(Nat.mul(P, qbn), an), rbn), Nat.add(Nat.add(an, Nat.mul(P, qbn)), rbn),
                Nat.add(an, Nat.add(Nat.mul(P, qbn), rbn)),
                Equal.cong(Nat, Nat, x => Nat.add(x, rbn), Nat.add(Nat.mul(P, qbn), an), Nat.add(an, Nat.mul(P, qbn)), BL.nat_add_comm(Nat.mul(P, qbn), an)),
                BL.nat_add_assoc(an, Nat.mul(P, qbn), rbn))),
            Equal.cong(Nat, Nat, x => Nat.add(an, x), Nat.add(Nat.mul(P, qbn), rbn), bn, heqb))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_add(a, b)), Nat.add(an, bn), BL.bin_to_nat_add(a, b)))))
  Equal.trans(B.Bin, rs, B.bin_mod(B.bin_add(a, b), B.bin_pow2(n)), bin_low(n, B.bin_add(a, b)),
    bin_mod_by_spec_nonzero(B.bin_add(a, b), B.bin_pow2(n), qtot, rs, bin_pow2_nonzero(n), bin_low_canon(n, s), BL.DivOk{e_eq, hlts}),
    Equal.sym(B.Bin, bin_low(n, B.bin_add(a, b)), B.bin_mod(B.bin_add(a, b), B.bin_pow2(n)), bin_mod_pow2(n, B.bin_add(a, b))))

law bin_low_add_l:
  for +n: Nat
  for +a: B.Bin
  for +b: B.Bin
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  for +hb: {B.bin_is_canon(b) == True{} : Bool}
  {bin_low(n, B.bin_add(bin_low(n, a), b)) == bin_low(n, B.bin_add(a, b)) : B.Bin}
def bin_low_add_l(n, a, b, ha, hb):
  Equal.trans(B.Bin, bin_low(n, B.bin_add(bin_low(n, a), b)), bin_low(n, B.bin_add(b, bin_low(n, a))), bin_low(n, B.bin_add(a, b)),
    Equal.cong(B.Bin, B.Bin, x => bin_low(n, x), B.bin_add(bin_low(n, a), b), B.bin_add(b, bin_low(n, a)), bin_add_comm(bin_low(n, a), b, bin_low_canon(n, a), hb)),
    Equal.trans(B.Bin, bin_low(n, B.bin_add(b, bin_low(n, a))), bin_low(n, B.bin_add(b, a)), bin_low(n, B.bin_add(a, b)),
      bin_low_add_r(n, b, a),
      Equal.cong(B.Bin, B.Bin, x => bin_low(n, x), B.bin_add(b, a), B.bin_add(a, b), bin_add_comm(b, a, hb, ha))))

law bin_low_mul_r:
  for +n: Nat
  for +a: B.Bin
  for +b: B.Bin
  {bin_low(n, B.bin_mul(a, bin_low(n, b))) == bin_low(n, B.bin_mul(a, b)) : B.Bin}
def bin_low_mul_r(n, a, b):
  +P = B.bin_to_nat(B.bin_pow2(n))
  +qb = B.bin_shr(b, n)
  +rb = bin_low(n, b)
  +hb = bin_low_shr_ok(n, b)
  heqb = BL.DivOk.eq(B.bin_to_nat(b), P, (qb, rb), hb)
  +p = B.bin_mul(a, rb)
  +qp = B.bin_shr(p, n)
  +rp = bin_low(n, p)
  +hp = bin_low_shr_ok(n, p)
  heqp = BL.DivOk.eq(B.bin_to_nat(p), P, (qp, rp), hp)
  hltp = BL.DivOk.lt(B.bin_to_nat(p), P, (qp, rp), hp)
  +qtot = B.bin_add(B.bin_mul(a, qb), qp)
  +an = B.bin_to_nat(a); +bn = B.bin_to_nat(b); +qbn = B.bin_to_nat(qb); +rbn = B.bin_to_nat(rb); +qpn = B.bin_to_nat(qp); +rpn = B.bin_to_nat(rp)
  e_qtot = Equal.trans(Nat, B.bin_to_nat(qtot), Nat.add(B.bin_to_nat(B.bin_mul(a, qb)), qpn), Nat.add(Nat.mul(an, qbn), qpn),
    BL.bin_to_nat_add(B.bin_mul(a, qb), qp),
    Equal.cong(Nat, Nat, x => Nat.add(x, qpn), B.bin_to_nat(B.bin_mul(a, qb)), Nat.mul(an, qbn), BL.bin_to_nat_mul(a, qb)))
  e_eq = Equal.trans(Nat, Nat.add(Nat.mul(P, B.bin_to_nat(qtot)), rpn), Nat.add(Nat.mul(P, Nat.add(Nat.mul(an, qbn), qpn)), rpn), B.bin_to_nat(B.bin_mul(a, b)),
    Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(P, x), rpn), B.bin_to_nat(qtot), Nat.add(Nat.mul(an, qbn), qpn), e_qtot),
    Equal.trans(Nat, Nat.add(Nat.mul(P, Nat.add(Nat.mul(an, qbn), qpn)), rpn), Nat.add(Nat.mul(an, Nat.mul(P, qbn)), Nat.mul(an, rbn)), B.bin_to_nat(B.bin_mul(a, b)),
      Equal.trans(Nat, Nat.add(Nat.mul(P, Nat.add(Nat.mul(an, qbn), qpn)), rpn), Nat.add(Nat.mul(P, Nat.mul(an, qbn)), Nat.add(Nat.mul(P, qpn), rpn)),
        Nat.add(Nat.mul(an, Nat.mul(P, qbn)), Nat.mul(an, rbn)),
        Equal.trans(Nat, Nat.add(Nat.mul(P, Nat.add(Nat.mul(an, qbn), qpn)), rpn), Nat.add(Nat.add(Nat.mul(P, Nat.mul(an, qbn)), Nat.mul(P, qpn)), rpn),
          Nat.add(Nat.mul(P, Nat.mul(an, qbn)), Nat.add(Nat.mul(P, qpn), rpn)),
          Equal.cong(Nat, Nat, x => Nat.add(x, rpn), Nat.mul(P, Nat.add(Nat.mul(an, qbn), qpn)), Nat.add(Nat.mul(P, Nat.mul(an, qbn)), Nat.mul(P, qpn)),
            BL.nat_mul_dist_l(P, Nat.mul(an, qbn), qpn)),
          BL.nat_add_assoc(Nat.mul(P, Nat.mul(an, qbn)), Nat.mul(P, qpn), rpn)),
        Equal.trans(Nat, Nat.add(Nat.mul(P, Nat.mul(an, qbn)), Nat.add(Nat.mul(P, qpn), rpn)), Nat.add(Nat.mul(an, Nat.mul(P, qbn)), Nat.add(Nat.mul(P, qpn), rpn)),
          Nat.add(Nat.mul(an, Nat.mul(P, qbn)), Nat.mul(an, rbn)),
          Equal.cong(Nat, Nat, x => Nat.add(x, Nat.add(Nat.mul(P, qpn), rpn)), Nat.mul(P, Nat.mul(an, qbn)), Nat.mul(an, Nat.mul(P, qbn)),
            Equal.trans(Nat, Nat.mul(P, Nat.mul(an, qbn)), Nat.mul(Nat.mul(P, an), qbn), Nat.mul(an, Nat.mul(P, qbn)),
              Equal.sym(Nat, Nat.mul(Nat.mul(P, an), qbn), Nat.mul(P, Nat.mul(an, qbn)), BL.nat_mul_assoc(P, an, qbn)),
              Equal.trans(Nat, Nat.mul(Nat.mul(P, an), qbn), Nat.mul(Nat.mul(an, P), qbn), Nat.mul(an, Nat.mul(P, qbn)),
                Equal.cong(Nat, Nat, x => Nat.mul(x, qbn), Nat.mul(P, an), Nat.mul(an, P), BL.nat_mul_comm(P, an)),
                BL.nat_mul_assoc(an, P, qbn)))),
          Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(an, Nat.mul(P, qbn)), x), Nat.add(Nat.mul(P, qpn), rpn), Nat.mul(an, rbn),
            Equal.trans(Nat, Nat.add(Nat.mul(P, qpn), rpn), B.bin_to_nat(p), Nat.mul(an, rbn), heqp, BL.bin_to_nat_mul(a, rb))))),
      Equal.trans(Nat, Nat.add(Nat.mul(an, Nat.mul(P, qbn)), Nat.mul(an, rbn)), Nat.mul(an, bn), B.bin_to_nat(B.bin_mul(a, b)),
        Equal.trans(Nat, Nat.add(Nat.mul(an, Nat.mul(P, qbn)), Nat.mul(an, rbn)), Nat.mul(an, Nat.add(Nat.mul(P, qbn), rbn)), Nat.mul(an, bn),
          Equal.sym(Nat, Nat.mul(an, Nat.add(Nat.mul(P, qbn), rbn)), Nat.add(Nat.mul(an, Nat.mul(P, qbn)), Nat.mul(an, rbn)), BL.nat_mul_dist_l(an, Nat.mul(P, qbn), rbn)),
          Equal.cong(Nat, Nat, x => Nat.mul(an, x), Nat.add(Nat.mul(P, qbn), rbn), bn, heqb)),
        Equal.sym(Nat, B.bin_to_nat(B.bin_mul(a, b)), Nat.mul(an, bn), BL.bin_to_nat_mul(a, b)))))
  Equal.trans(B.Bin, rp, B.bin_mod(B.bin_mul(a, b), B.bin_pow2(n)), bin_low(n, B.bin_mul(a, b)),
    bin_mod_by_spec_nonzero(B.bin_mul(a, b), B.bin_pow2(n), qtot, rp, bin_pow2_nonzero(n), bin_low_canon(n, p), BL.DivOk{e_eq, hltp}),
    Equal.sym(B.Bin, bin_low(n, B.bin_mul(a, b)), B.bin_mod(B.bin_mul(a, b), B.bin_pow2(n)), bin_mod_pow2(n, B.bin_mul(a, b))))

law bin_low_mul_l:
  for +n: Nat
  for +a: B.Bin
  for +b: B.Bin
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  for +hb: {B.bin_is_canon(b) == True{} : Bool}
  {bin_low(n, B.bin_mul(bin_low(n, a), b)) == bin_low(n, B.bin_mul(a, b)) : B.Bin}
def bin_low_mul_l(n, a, b, ha, hb):
  Equal.trans(B.Bin, bin_low(n, B.bin_mul(bin_low(n, a), b)), bin_low(n, B.bin_mul(b, bin_low(n, a))), bin_low(n, B.bin_mul(a, b)),
    Equal.cong(B.Bin, B.Bin, x => bin_low(n, x), B.bin_mul(bin_low(n, a), b), B.bin_mul(b, bin_low(n, a)), bin_mul_comm(bin_low(n, a), b, bin_low_canon(n, a), hb)),
    Equal.trans(B.Bin, bin_low(n, B.bin_mul(b, bin_low(n, a))), bin_low(n, B.bin_mul(b, a)), bin_low(n, B.bin_mul(a, b)),
      bin_low_mul_r(n, b, a),
      Equal.cong(B.Bin, B.Bin, x => bin_low(n, x), B.bin_mul(b, a), B.bin_mul(a, b), bin_mul_comm(b, a, hb, ha))))

law bin_mul_cons_l_nat:
  for +bit: Bool
  for +at: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_add(Bool.pick(B.Bin, bit, b, B.BNil{}), B.bin_mul(at, B.bin_shl1(b)))) == B.bin_to_nat(B.bin_mul(B.bin_cons(bit, at), b)) : Nat}
def bin_mul_cons_l_nat(bit, at, b):
  match bit:
    case False{}:
      +atn = B.bin_to_nat(at); +bn = B.bin_to_nat(b)
      +emul = Equal.trans(Nat, B.bin_to_nat(B.bin_mul(at, B.bin_shl1(b))), Nat.mul(atn, Nat.double(bn)), Nat.mul(Nat.double(atn), bn),
        Equal.trans(Nat, B.bin_to_nat(B.bin_mul(at, B.bin_shl1(b))), Nat.mul(atn, B.bin_to_nat(B.bin_shl1(b))), Nat.mul(atn, Nat.double(bn)),
          BL.bin_to_nat_mul(at, B.bin_shl1(b)), Equal.cong(Nat, Nat, x => Nat.mul(atn, x), B.bin_to_nat(B.bin_shl1(b)), Nat.double(bn), BL.bin_to_nat_cons(False{}, b))),
        Equal.trans(Nat, Nat.mul(atn, Nat.double(bn)), Nat.double(Nat.mul(atn, bn)), Nat.mul(Nat.double(atn), bn),
          BL.nat_mul_double_r(atn, bn), Equal.sym(Nat, Nat.mul(Nat.double(atn), bn), Nat.double(Nat.mul(atn, bn)), BL.nat_mul_double_l(atn, bn))))
      Equal.trans(Nat, B.bin_to_nat(B.bin_add(B.BNil{}, B.bin_mul(at, B.bin_shl1(b)))), Nat.mul(Nat.double(atn), bn), B.bin_to_nat(B.bin_mul(B.bin_shl1(at), b)),
        Equal.trans(Nat, B.bin_to_nat(B.bin_add(B.BNil{}, B.bin_mul(at, B.bin_shl1(b)))), B.bin_to_nat(B.bin_mul(at, B.bin_shl1(b))), Nat.mul(Nat.double(atn), bn),
          BL.bin_to_nat_add(B.BNil{}, B.bin_mul(at, B.bin_shl1(b))), emul),
        Equal.sym(Nat, B.bin_to_nat(B.bin_mul(B.bin_shl1(at), b)), Nat.mul(Nat.double(atn), bn),
          Equal.trans(Nat, B.bin_to_nat(B.bin_mul(B.bin_shl1(at), b)), Nat.mul(B.bin_to_nat(B.bin_shl1(at)), bn), Nat.mul(Nat.double(atn), bn),
            BL.bin_to_nat_mul(B.bin_shl1(at), b), Equal.cong(Nat, Nat, x => Nat.mul(x, bn), B.bin_to_nat(B.bin_shl1(at)), Nat.double(atn), BL.bin_to_nat_cons(False{}, at)))))
    case True{}:
      +atn = B.bin_to_nat(at); +bn = B.bin_to_nat(b)
      +emul = Equal.trans(Nat, B.bin_to_nat(B.bin_mul(at, B.bin_shl1(b))), Nat.mul(atn, Nat.double(bn)), Nat.mul(Nat.double(atn), bn),
        Equal.trans(Nat, B.bin_to_nat(B.bin_mul(at, B.bin_shl1(b))), Nat.mul(atn, B.bin_to_nat(B.bin_shl1(b))), Nat.mul(atn, Nat.double(bn)),
          BL.bin_to_nat_mul(at, B.bin_shl1(b)), Equal.cong(Nat, Nat, x => Nat.mul(atn, x), B.bin_to_nat(B.bin_shl1(b)), Nat.double(bn), BL.bin_to_nat_cons(False{}, b))),
        Equal.trans(Nat, Nat.mul(atn, Nat.double(bn)), Nat.double(Nat.mul(atn, bn)), Nat.mul(Nat.double(atn), bn),
          BL.nat_mul_double_r(atn, bn), Equal.sym(Nat, Nat.mul(Nat.double(atn), bn), Nat.double(Nat.mul(atn, bn)), BL.nat_mul_double_l(atn, bn))))
      Equal.trans(Nat, B.bin_to_nat(B.bin_add(b, B.bin_mul(at, B.bin_shl1(b)))), Nat.add(bn, Nat.mul(Nat.double(atn), bn)), B.bin_to_nat(B.bin_mul(B.BCon{True{}, at}, b)),
        Equal.trans(Nat, B.bin_to_nat(B.bin_add(b, B.bin_mul(at, B.bin_shl1(b)))), Nat.add(bn, B.bin_to_nat(B.bin_mul(at, B.bin_shl1(b)))), Nat.add(bn, Nat.mul(Nat.double(atn), bn)),
          BL.bin_to_nat_add(b, B.bin_mul(at, B.bin_shl1(b))), Equal.cong(Nat, Nat, x => Nat.add(bn, x), B.bin_to_nat(B.bin_mul(at, B.bin_shl1(b))), Nat.mul(Nat.double(atn), bn), emul)),
        Equal.sym(Nat, B.bin_to_nat(B.bin_mul(B.BCon{True{}, at}, b)), Nat.mul(1n+Nat.double(atn), bn), BL.bin_to_nat_mul(B.BCon{True{}, at}, b)))

law bin_mul_cons_l:
  for +bit: Bool
  for +at: B.Bin
  for +b: B.Bin
  for +hb: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_add(Bool.pick(B.Bin, bit, b, B.BNil{}), B.bin_mul(at, B.bin_shl1(b))) == B.bin_mul(B.bin_cons(bit, at), b) : B.Bin}
def bin_mul_cons_l(bit, at, b, hb):
  BL.bin_eq_of_to_nat(B.bin_add(Bool.pick(B.Bin, bit, b, B.BNil{}), B.bin_mul(at, B.bin_shl1(b))), B.bin_mul(B.bin_cons(bit, at), b),
    BL.bin_add_canon(Bool.pick(B.Bin, bit, b, B.BNil{}), B.bin_mul(at, B.bin_shl1(b)),
      BL.bool_split(c => {B.bin_is_canon(Bool.pick(B.Bin, c, b, B.BNil{})) == True{} : Bool}, bit, hb, {==}),
      BL.bin_mul_canon(at, B.bin_shl1(b), BL.bin_shl1_canon(b, hb))),
    BL.bin_mul_canon(B.bin_cons(bit, at), b, hb),
    bin_mul_cons_l_nat(bit, at, b))

law bin_add_nil_r:
  for +b: B.Bin
  for +hc: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_add(b, B.BNil{}) == b : B.Bin}
def bin_add_nil_r(b, hc):
  BL.bin_eq_of_to_nat(B.bin_add(b, B.BNil{}), b, BL.bin_add_canon(b, B.BNil{}, hc, {==}), hc,
    Equal.trans(Nat, B.bin_to_nat(B.bin_add(b, B.BNil{})), Nat.add(B.bin_to_nat(b), 0n), B.bin_to_nat(b),
      BL.bin_to_nat_add(b, B.BNil{}), BL.nat_add_zero(B.bin_to_nat(b))))

law bin_add_nil_l:
  for +b: B.Bin
  for +hc: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_add(B.BNil{}, b) == b : B.Bin}
def bin_add_nil_l(b, hc):
  BL.bin_eq_of_to_nat(B.bin_add(B.BNil{}, b), b, BL.bin_add_canon(B.BNil{}, b, {==}, hc), hc, BL.bin_to_nat_add(B.BNil{}, b))

law word_mul_go_low:
  for +n: Nat
  for +m: Nat
  for +a: Word(m)
  for +b: Word(n)
  for +acc: Word(n)
  {B.word_to_bin(n, Word.mul.go(n, m, a, b, acc)) == bin_low(n, B.bin_add(B.word_to_bin(n, acc), B.bin_mul(B.word_to_bin(m, a), B.word_to_bin(n, b)))) : B.Bin}
def word_mul_go_low(n, m, a, b, acc):
  match m:
    case 0n:
      match a:
        case WNil{}:
          Equal.trans(B.Bin, B.word_to_bin(n, acc), bin_low(n, B.word_to_bin(n, acc)), bin_low(n, B.bin_add(B.word_to_bin(n, acc), B.BNil{})),
            Equal.sym(B.Bin, bin_low(n, B.word_to_bin(n, acc)), B.word_to_bin(n, acc), bin_low_word(n, acc)),
            Equal.cong(B.Bin, B.Bin, x => bin_low(n, x), B.word_to_bin(n, acc), B.bin_add(B.word_to_bin(n, acc), B.BNil{}),
              Equal.sym(B.Bin, B.bin_add(B.word_to_bin(n, acc), B.BNil{}), B.word_to_bin(n, acc), bin_add_nil_r(B.word_to_bin(n, acc), word_to_bin_canon(n, acc)))))
    case 1n+mp:
      match a:
        case WCon{False{}, at}:
          +b_bin = B.word_to_bin(n, b)
          +at_bin = B.word_to_bin(mp, at)
          +acc_bin = B.word_to_bin(n, acc)
          +hb = word_to_bin_canon(n, b)
          ih = word_mul_go_low(n, mp, at, Word.shl(n, b), acc)
          e_shl = Equal.cong(B.Bin, B.Bin, x => bin_low(n, B.bin_add(acc_bin, B.bin_mul(at_bin, x))), B.word_to_bin(n, Word.shl(n, b)), bin_low(n, B.bin_shl1(b_bin)), word_shl_low(n, b))
          e_low = Equal.trans(B.Bin, bin_low(n, B.bin_add(acc_bin, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))))),
            bin_low(n, B.bin_add(acc_bin, bin_low(n, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin)))))),
            bin_low(n, B.bin_add(acc_bin, B.bin_mul(at_bin, B.bin_shl1(b_bin)))),
            Equal.sym(B.Bin, bin_low(n, B.bin_add(acc_bin, bin_low(n, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin)))))),
              bin_low(n, B.bin_add(acc_bin, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))))), bin_low_add_r(n, acc_bin, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))))),
            Equal.trans(B.Bin, bin_low(n, B.bin_add(acc_bin, bin_low(n, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin)))))),
              bin_low(n, B.bin_add(acc_bin, bin_low(n, B.bin_mul(at_bin, B.bin_shl1(b_bin))))),
              bin_low(n, B.bin_add(acc_bin, B.bin_mul(at_bin, B.bin_shl1(b_bin)))),
              Equal.cong(B.Bin, B.Bin, x => bin_low(n, B.bin_add(acc_bin, x)), bin_low(n, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin)))), bin_low(n, B.bin_mul(at_bin, B.bin_shl1(b_bin))), bin_low_mul_r(n, at_bin, B.bin_shl1(b_bin))),
              bin_low_add_r(n, acc_bin, B.bin_mul(at_bin, B.bin_shl1(b_bin)))))
          e_cons = Equal.cong(B.Bin, B.Bin, x => bin_low(n, B.bin_add(acc_bin, x)), B.bin_mul(at_bin, B.bin_shl1(b_bin)), B.bin_mul(B.bin_shl1(at_bin), b_bin),
            Equal.trans(B.Bin, B.bin_mul(at_bin, B.bin_shl1(b_bin)), B.bin_add(B.BNil{}, B.bin_mul(at_bin, B.bin_shl1(b_bin))), B.bin_mul(B.bin_shl1(at_bin), b_bin),
              Equal.sym(B.Bin, B.bin_add(B.BNil{}, B.bin_mul(at_bin, B.bin_shl1(b_bin))), B.bin_mul(at_bin, B.bin_shl1(b_bin)), bin_add_nil_l(B.bin_mul(at_bin, B.bin_shl1(b_bin)), BL.bin_mul_canon(at_bin, B.bin_shl1(b_bin), BL.bin_shl1_canon(b_bin, hb)))),
              bin_mul_cons_l(False{}, at_bin, b_bin, hb)))
          Equal.trans(B.Bin, B.word_to_bin(n, Word.mul.go(n, mp, at, Word.shl(n, b), acc)),
            bin_low(n, B.bin_add(acc_bin, B.bin_mul(at_bin, B.word_to_bin(n, Word.shl(n, b))))),
            bin_low(n, B.bin_add(acc_bin, B.bin_mul(B.bin_shl1(at_bin), b_bin))),
            ih, Equal.trans(B.Bin, bin_low(n, B.bin_add(acc_bin, B.bin_mul(at_bin, B.word_to_bin(n, Word.shl(n, b))))),
              bin_low(n, B.bin_add(acc_bin, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))))),
              bin_low(n, B.bin_add(acc_bin, B.bin_mul(B.bin_shl1(at_bin), b_bin))),
              e_shl, Equal.trans(B.Bin, bin_low(n, B.bin_add(acc_bin, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))))),
                bin_low(n, B.bin_add(acc_bin, B.bin_mul(at_bin, B.bin_shl1(b_bin)))),
                bin_low(n, B.bin_add(acc_bin, B.bin_mul(B.bin_shl1(at_bin), b_bin))), e_low, e_cons)))
        case WCon{True{}, at}:
          +b_bin = B.word_to_bin(n, b)
          +at_bin = B.word_to_bin(mp, at)
          +acc_bin = B.word_to_bin(n, acc)
          +hb = word_to_bin_canon(n, b)
          +hacc = word_to_bin_canon(n, acc)
          +p_bin = B.bin_mul(at_bin, B.bin_shl1(b_bin))
          +hp = BL.bin_mul_canon(at_bin, B.bin_shl1(b_bin), BL.bin_shl1_canon(b_bin, hb))
          ih = word_mul_go_low(n, mp, at, Word.shl(n, b), Word.add(n, acc, b))
          e_add = Equal.trans(B.Bin, B.word_to_bin(n, Word.add(n, acc, b)), B.bin_mod(B.bin_add(acc_bin, b_bin), B.bin_pow2(n)), bin_low(n, B.bin_add(acc_bin, b_bin)),
            word_add_bin(n, acc, b), Equal.sym(B.Bin, bin_low(n, B.bin_add(acc_bin, b_bin)), B.bin_mod(B.bin_add(acc_bin, b_bin), B.bin_pow2(n)), bin_mod_pow2(n, B.bin_add(acc_bin, b_bin))))
          e_step = Equal.trans(B.Bin, bin_low(n, B.bin_add(B.word_to_bin(n, Word.add(n, acc, b)), B.bin_mul(at_bin, B.word_to_bin(n, Word.shl(n, b))))),
            bin_low(n, B.bin_add(bin_low(n, B.bin_add(acc_bin, b_bin)), B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))))),
            bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), p_bin)),
            Equal.trans(B.Bin, bin_low(n, B.bin_add(B.word_to_bin(n, Word.add(n, acc, b)), B.bin_mul(at_bin, B.word_to_bin(n, Word.shl(n, b))))),
              bin_low(n, B.bin_add(bin_low(n, B.bin_add(acc_bin, b_bin)), B.bin_mul(at_bin, B.word_to_bin(n, Word.shl(n, b))))),
              bin_low(n, B.bin_add(bin_low(n, B.bin_add(acc_bin, b_bin)), B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))))),
              Equal.cong(B.Bin, B.Bin, x => bin_low(n, B.bin_add(x, B.bin_mul(at_bin, B.word_to_bin(n, Word.shl(n, b))))), B.word_to_bin(n, Word.add(n, acc, b)), bin_low(n, B.bin_add(acc_bin, b_bin)), e_add),
              Equal.cong(B.Bin, B.Bin, x => bin_low(n, B.bin_add(bin_low(n, B.bin_add(acc_bin, b_bin)), B.bin_mul(at_bin, x))), B.word_to_bin(n, Word.shl(n, b)), bin_low(n, B.bin_shl1(b_bin)), word_shl_low(n, b))),
            Equal.trans(B.Bin, bin_low(n, B.bin_add(bin_low(n, B.bin_add(acc_bin, b_bin)), B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))))),
              bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))))),
              bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), p_bin)),
              bin_low_add_l(n, B.bin_add(acc_bin, b_bin), B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))),
                BL.bin_add_canon(acc_bin, b_bin, hacc, hb), BL.bin_mul_canon(at_bin, bin_low(n, B.bin_shl1(b_bin)), bin_low_canon(n, B.bin_shl1(b_bin)))),
              Equal.trans(B.Bin, bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))))),
                bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), bin_low(n, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin)))))),
                bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), p_bin)),
                Equal.sym(B.Bin, bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), bin_low(n, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin)))))),
                  bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))))),
                  bin_low_add_r(n, B.bin_add(acc_bin, b_bin), B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin))))),
                Equal.trans(B.Bin, bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), bin_low(n, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin)))))),
                  bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), bin_low(n, p_bin))),
                  bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), p_bin)),
                  Equal.cong(B.Bin, B.Bin, x => bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), x)),
                    bin_low(n, B.bin_mul(at_bin, bin_low(n, B.bin_shl1(b_bin)))), bin_low(n, p_bin), bin_low_mul_r(n, at_bin, B.bin_shl1(b_bin))),
                  bin_low_add_r(n, B.bin_add(acc_bin, b_bin), p_bin)))))
          e_fin = Equal.trans(B.Bin, bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), p_bin)),
            bin_low(n, B.bin_add(acc_bin, B.bin_add(b_bin, p_bin))),
            bin_low(n, B.bin_add(acc_bin, B.bin_mul(B.BCon{True{}, at_bin}, b_bin))),
            Equal.cong(B.Bin, B.Bin, x => bin_low(n, x), B.bin_add(B.bin_add(acc_bin, b_bin), p_bin), B.bin_add(acc_bin, B.bin_add(b_bin, p_bin)),
              bin_add_assoc(acc_bin, b_bin, p_bin, hacc, hb, hp)),
            Equal.cong(B.Bin, B.Bin, x => bin_low(n, B.bin_add(acc_bin, x)), B.bin_add(b_bin, p_bin), B.bin_mul(B.BCon{True{}, at_bin}, b_bin),
              bin_mul_cons_l(True{}, at_bin, b_bin, hb)))
          Equal.trans(B.Bin, B.word_to_bin(n, Word.mul.go(n, mp, at, Word.shl(n, b), Word.add(n, acc, b))),
            bin_low(n, B.bin_add(B.word_to_bin(n, Word.add(n, acc, b)), B.bin_mul(at_bin, B.word_to_bin(n, Word.shl(n, b))))),
            bin_low(n, B.bin_add(acc_bin, B.bin_mul(B.BCon{True{}, at_bin}, b_bin))),
            ih, Equal.trans(B.Bin, bin_low(n, B.bin_add(B.word_to_bin(n, Word.add(n, acc, b)), B.bin_mul(at_bin, B.word_to_bin(n, Word.shl(n, b))))),
              bin_low(n, B.bin_add(B.bin_add(acc_bin, b_bin), p_bin)),
              bin_low(n, B.bin_add(acc_bin, B.bin_mul(B.BCon{True{}, at_bin}, b_bin))), e_step, e_fin))

law word_mul_bin:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {B.word_to_bin(n, Word.mul(n, a, b)) == B.bin_mod(B.bin_mul(B.word_to_bin(n, a), B.word_to_bin(n, b)), B.bin_pow2(n)) : B.Bin}
def word_mul_bin(n, a, b):
  +ab = B.word_to_bin(n, a)
  +bb = B.word_to_bin(n, b)
  +hb = word_to_bin_canon(n, b)
  Equal.trans(B.Bin, B.word_to_bin(n, Word.mul.go(n, n, a, b, Word.zero(n))),
    bin_low(n, B.bin_mul(ab, bb)), B.bin_mod(B.bin_mul(ab, bb), B.bin_pow2(n)),
    Equal.trans(B.Bin, B.word_to_bin(n, Word.mul.go(n, n, a, b, Word.zero(n))),
      bin_low(n, B.bin_add(B.word_to_bin(n, Word.zero(n)), B.bin_mul(ab, bb))), bin_low(n, B.bin_mul(ab, bb)),
      word_mul_go_low(n, n, a, b, Word.zero(n)),
      Equal.trans(B.Bin, bin_low(n, B.bin_add(B.word_to_bin(n, Word.zero(n)), B.bin_mul(ab, bb))),
        bin_low(n, B.bin_add(B.BNil{}, B.bin_mul(ab, bb))), bin_low(n, B.bin_mul(ab, bb)),
        Equal.cong(B.Bin, B.Bin, x => bin_low(n, B.bin_add(x, B.bin_mul(ab, bb))), B.word_to_bin(n, Word.zero(n)), B.BNil{}, word_zero_to_bin(n)),
        Equal.cong(B.Bin, B.Bin, x => bin_low(n, x), B.bin_add(B.BNil{}, B.bin_mul(ab, bb)), B.bin_mul(ab, bb),
          bin_add_nil_l(B.bin_mul(ab, bb), BL.bin_mul_canon(ab, bb, hb))))),
    bin_mod_pow2(n, B.bin_mul(ab, bb)))

# ============================================================
# 4. specs/Lib.antt U32_to_word / U32_of_word spec helper bridges
# ============================================================

def u32_word(u: U32) -> Word(32n):
  match u:
    case U32{w}: w

law bin_and_one_eq_lsb:
  for +b: B.Bin
  {B.bin_is_eq(B.bin_and(b, B.bin_one()), B.bin_one()) == bin_lsb(b) : Bool}
def bin_and_one_eq_lsb(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, t}:
      Equal.cong(B.Bin, Bool, x => B.bin_is_eq(B.bin_cons(False{}, x), B.bin_one()), B.bin_and(t, B.BNil{}), B.BNil{}, bin_and_nil_r(t))
    case B.BCon{True{}, t}:
      Equal.cong(B.Bin, Bool, x => B.bin_is_eq(B.BCon{True{}, x}, B.bin_one()), B.bin_and(t, B.BNil{}), B.BNil{}, bin_and_nil_r(t))

law bin_low1_eq_lsb:
  for b: B.Bin
  {B.bin_is_eq(bin_low(1n, b), B.bin_one()) == bin_lsb(b) : Bool}
def bin_low1_eq_lsb(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, _}: {==}
    case B.BCon{True{}, _}: {==}

law bin_mod_two_eq_lsb:
  for +b: B.Bin
  {B.bin_is_eq(B.bin_mod(b, B.bin_two()), B.bin_one()) == bin_lsb(b) : Bool}
def bin_mod_two_eq_lsb(b):
  Equal.trans(Bool, B.bin_is_eq(B.bin_mod(b, B.bin_two()), B.bin_one()), B.bin_is_eq(bin_low(1n, b), B.bin_one()), bin_lsb(b),
    Equal.cong(B.Bin, Bool, x => B.bin_is_eq(x, B.bin_one()), B.bin_mod(b, B.bin_two()), bin_low(1n, b),
      Equal.sym(B.Bin, bin_low(1n, b), B.bin_mod(b, B.bin_two()), bin_mod_pow2(1n, b))),
    bin_low1_eq_lsb(b))

law bin_div_two_eq_shr1:
  for +b: B.Bin
  for hc: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_div(b, B.bin_two()) == B.bin_shr1(b) : B.Bin}
def bin_div_two_eq_shr1(b, hc):
  Equal.sym(B.Bin, B.bin_shr1(b), B.bin_div(b, B.bin_two()), bin_div_pow2(1n, b, hc))

# Exact models of specs/Lib.antt's U32_to_word and U32_of_word on Bin.
def spec_u32_to_word(n: Nat, +b: B.Bin) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p:
      WCon{B.bin_is_eq(B.bin_and(b, B.bin_one()), B.bin_one()),
           spec_u32_to_word(p, B.bin_div(b, B.bin_two()))}

def spec_u32_to_word_mod(n: Nat, +b: B.Bin) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p:
      WCon{B.bin_is_eq(B.bin_mod(b, B.bin_two()), B.bin_one()),
           spec_u32_to_word_mod(p, B.bin_div(b, B.bin_two()))}

def spec_u32_of_word(n: Nat, w: Word(n)) -> B.Bin:
  match n:
    case 0n: B.bin_zero()
    case 1n+p:
      match w:
        case WCon{b, t}:
          B.bin_mod(
            B.bin_add(
              Bool.pick(B.Bin, b, B.bin_one(), B.bin_zero()),
              B.bin_mod(B.bin_mul(spec_u32_of_word(p, t), B.bin_two()), B.bin_pow2(32n))),
            B.bin_pow2(32n))

law word_from_bin_step:
  for p: Nat
  for b: B.Bin
  {B.word_from_bin(1n+p, b) == WCon{bin_lsb(b), B.word_from_bin(p, B.bin_shr1(b))} : Word(1n+p)}
def word_from_bin_step(p, b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{_, _}: {==}

law spec_u32_to_word_eq_word_from_bin:
  for +n: Nat
  for +b: B.Bin
  for +hc: {B.bin_is_canon(b) == True{} : Bool}
  {spec_u32_to_word(n, b) == B.word_from_bin(n, b) : Word(n)}
def spec_u32_to_word_eq_word_from_bin(n, b, hc):
  match n:
    case 0n: {==}
    case 1n+p:
      e_bit = bin_and_one_eq_lsb(b)
      e_tail = Equal.trans(Word(p), spec_u32_to_word(p, B.bin_div(b, B.bin_two())),
        spec_u32_to_word(p, B.bin_shr1(b)), B.word_from_bin(p, B.bin_shr1(b)),
        Equal.cong(B.Bin, Word(p), x => spec_u32_to_word(p, x), B.bin_div(b, B.bin_two()), B.bin_shr1(b), bin_div_two_eq_shr1(b, hc)),
        spec_u32_to_word_eq_word_from_bin(p, B.bin_shr1(b), BL.bin_shr1_canon(b, hc)))
      Equal.trans(Word(1n+p), WCon{B.bin_is_eq(B.bin_and(b, B.bin_one()), B.bin_one()), spec_u32_to_word(p, B.bin_div(b, B.bin_two()))},
        WCon{bin_lsb(b), B.word_from_bin(p, B.bin_shr1(b))}, B.word_from_bin(1n+p, b),
        Equal.trans(Word(1n+p), WCon{B.bin_is_eq(B.bin_and(b, B.bin_one()), B.bin_one()), spec_u32_to_word(p, B.bin_div(b, B.bin_two()))},
          WCon{bin_lsb(b), spec_u32_to_word(p, B.bin_div(b, B.bin_two()))}, WCon{bin_lsb(b), B.word_from_bin(p, B.bin_shr1(b))},
          Equal.cong(Bool, Word(1n+p), bit => WCon{bit, spec_u32_to_word(p, B.bin_div(b, B.bin_two()))},
            B.bin_is_eq(B.bin_and(b, B.bin_one()), B.bin_one()), bin_lsb(b), e_bit),
          Equal.cong(Word(p), Word(1n+p), tl => WCon{bin_lsb(b), tl}, spec_u32_to_word(p, B.bin_div(b, B.bin_two())), B.word_from_bin(p, B.bin_shr1(b)), e_tail)),
        Equal.sym(Word(1n+p), B.word_from_bin(1n+p, b), WCon{bin_lsb(b), B.word_from_bin(p, B.bin_shr1(b))}, word_from_bin_step(p, b)))

law spec_u32_to_word_mod_eq_word_from_bin:
  for +n: Nat
  for +b: B.Bin
  for +hc: {B.bin_is_canon(b) == True{} : Bool}
  {spec_u32_to_word_mod(n, b) == B.word_from_bin(n, b) : Word(n)}
def spec_u32_to_word_mod_eq_word_from_bin(n, b, hc):
  match n:
    case 0n: {==}
    case 1n+p:
      e_bit = bin_mod_two_eq_lsb(b)
      e_tail = Equal.trans(Word(p), spec_u32_to_word_mod(p, B.bin_div(b, B.bin_two())),
        spec_u32_to_word_mod(p, B.bin_shr1(b)), B.word_from_bin(p, B.bin_shr1(b)),
        Equal.cong(B.Bin, Word(p), x => spec_u32_to_word_mod(p, x), B.bin_div(b, B.bin_two()), B.bin_shr1(b), bin_div_two_eq_shr1(b, hc)),
        spec_u32_to_word_mod_eq_word_from_bin(p, B.bin_shr1(b), BL.bin_shr1_canon(b, hc)))
      Equal.trans(Word(1n+p), WCon{B.bin_is_eq(B.bin_mod(b, B.bin_two()), B.bin_one()), spec_u32_to_word_mod(p, B.bin_div(b, B.bin_two()))},
        WCon{bin_lsb(b), B.word_from_bin(p, B.bin_shr1(b))}, B.word_from_bin(1n+p, b),
        Equal.trans(Word(1n+p), WCon{B.bin_is_eq(B.bin_mod(b, B.bin_two()), B.bin_one()), spec_u32_to_word_mod(p, B.bin_div(b, B.bin_two()))},
          WCon{bin_lsb(b), spec_u32_to_word_mod(p, B.bin_div(b, B.bin_two()))}, WCon{bin_lsb(b), B.word_from_bin(p, B.bin_shr1(b))},
          Equal.cong(Bool, Word(1n+p), bit => WCon{bit, spec_u32_to_word_mod(p, B.bin_div(b, B.bin_two()))},
            B.bin_is_eq(B.bin_mod(b, B.bin_two()), B.bin_one()), bin_lsb(b), e_bit),
          Equal.cong(Word(p), Word(1n+p), tl => WCon{bin_lsb(b), tl}, spec_u32_to_word_mod(p, B.bin_div(b, B.bin_two())), B.word_from_bin(p, B.bin_shr1(b)), e_tail)),
        Equal.sym(Word(1n+p), B.word_from_bin(1n+p, b), WCon{bin_lsb(b), B.word_from_bin(p, B.bin_shr1(b))}, word_from_bin_step(p, b)))

law spec_u32_to_word_u32:
  for u: U32
  {spec_u32_to_word(32n, B.u32_to_bin(u)) == u32_word(u) : Word(32n)}
def spec_u32_to_word_u32(u):
  match u:
    case U32{+w}:
      Equal.trans(Word(32n), spec_u32_to_word(32n, B.word_to_bin(32n, w)), B.word_from_bin(32n, B.word_to_bin(32n, w)), w,
        spec_u32_to_word_eq_word_from_bin(32n, B.word_to_bin(32n, w), word_to_bin_canon(32n, w)),
        word_from_to_bin(32n, w))

law bin_add_bit_mul_two:
  for +bit: Bool
  for +x: B.Bin
  for +hc: {B.bin_is_canon(x) == True{} : Bool}
  {B.bin_add(Bool.pick(B.Bin, bit, B.bin_one(), B.bin_zero()), B.bin_mul(x, B.bin_two())) == B.bin_cons(bit, x) : B.Bin}
def bin_add_bit_mul_two(bit, x, hc):
  BL.bin_eq_of_to_nat(B.bin_add(Bool.pick(B.Bin, bit, B.bin_one(), B.bin_zero()), B.bin_mul(x, B.bin_two())), B.bin_cons(bit, x),
    BL.bin_add_canon(Bool.pick(B.Bin, bit, B.bin_one(), B.bin_zero()), B.bin_mul(x, B.bin_two()),
      BL.bool_split(c => {B.bin_is_canon(Bool.pick(B.Bin, c, B.bin_one(), B.bin_zero())) == True{} : Bool}, bit, {==}, {==}),
      BL.bin_mul_canon(x, B.bin_two(), {==})),
    BL.bin_cons_canon(bit, x, hc),
    Equal.trans(Nat, B.bin_to_nat(B.bin_add(Bool.pick(B.Bin, bit, B.bin_one(), B.bin_zero()), B.bin_mul(x, B.bin_two()))),
      Bool.pick(Nat, bit, 1n+Nat.double(B.bin_to_nat(x)), Nat.double(B.bin_to_nat(x))), B.bin_to_nat(B.bin_cons(bit, x)),
      Equal.trans(Nat, B.bin_to_nat(B.bin_add(Bool.pick(B.Bin, bit, B.bin_one(), B.bin_zero()), B.bin_mul(x, B.bin_two()))),
        Nat.add(B.bin_to_nat(Bool.pick(B.Bin, bit, B.bin_one(), B.bin_zero())), Nat.double(B.bin_to_nat(x))),
        Bool.pick(Nat, bit, 1n+Nat.double(B.bin_to_nat(x)), Nat.double(B.bin_to_nat(x))),
        Equal.trans(Nat, B.bin_to_nat(B.bin_add(Bool.pick(B.Bin, bit, B.bin_one(), B.bin_zero()), B.bin_mul(x, B.bin_two()))),
          Nat.add(B.bin_to_nat(Bool.pick(B.Bin, bit, B.bin_one(), B.bin_zero())), B.bin_to_nat(B.bin_mul(x, B.bin_two()))),
          Nat.add(B.bin_to_nat(Bool.pick(B.Bin, bit, B.bin_one(), B.bin_zero())), Nat.double(B.bin_to_nat(x))),
          BL.bin_to_nat_add(Bool.pick(B.Bin, bit, B.bin_one(), B.bin_zero()), B.bin_mul(x, B.bin_two())),
          Equal.cong(Nat, Nat, k => Nat.add(B.bin_to_nat(Bool.pick(B.Bin, bit, B.bin_one(), B.bin_zero())), k),
            B.bin_to_nat(B.bin_mul(x, B.bin_two())), Nat.double(B.bin_to_nat(x)),
            Equal.trans(Nat, B.bin_to_nat(B.bin_mul(x, B.bin_two())), Nat.mul(B.bin_to_nat(x), 2n), Nat.double(B.bin_to_nat(x)),
              BL.bin_to_nat_mul(x, B.bin_two()), BL.nat_mul_two(B.bin_to_nat(x))))),
        BL.bool_split(c => {Nat.add(B.bin_to_nat(Bool.pick(B.Bin, c, B.bin_one(), B.bin_zero())), Nat.double(B.bin_to_nat(x))) == Bool.pick(Nat, c, 1n+Nat.double(B.bin_to_nat(x)), Nat.double(B.bin_to_nat(x))) : Nat},
          bit, {==}, {==})),
      Equal.sym(Nat, B.bin_to_nat(B.bin_cons(bit, x)), Bool.pick(Nat, bit, 1n+Nat.double(B.bin_to_nat(x)), Nat.double(B.bin_to_nat(x))), BL.bin_to_nat_cons(bit, x))))

law spec_u32_of_word_eq_low32:
  for +n: Nat
  for +w: Word(n)
  {spec_u32_of_word(n, w) == bin_low(32n, B.word_to_bin(n, w)) : B.Bin}
def spec_u32_of_word_eq_low32(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Equal.sym(B.Bin, bin_low(32n, B.BNil{}), B.BNil{}, word_to_bin_from_bin_nil(32n))
    case 1n+p:
      match w:
        case WCon{b, t}:
          +tb = B.word_to_bin(p, t)
          +ht = word_to_bin_canon(p, t)
          +bit_b = Bool.pick(B.Bin, b, B.bin_one(), B.bin_zero())
          ih = spec_u32_of_word_eq_low32(p, t)
          # mod(..., 2^32) -> bin_low(32n, ...)
          e1 = Equal.sym(B.Bin,
            bin_low(32n, B.bin_add(bit_b, B.bin_mod(B.bin_mul(spec_u32_of_word(p, t), B.bin_two()), B.bin_pow2(32n)))),
            B.bin_mod(B.bin_add(bit_b, B.bin_mod(B.bin_mul(spec_u32_of_word(p, t), B.bin_two()), B.bin_pow2(32n))), B.bin_pow2(32n)),
            bin_mod_pow2(32n, B.bin_add(bit_b, B.bin_mod(B.bin_mul(spec_u32_of_word(p, t), B.bin_two()), B.bin_pow2(32n)))))
          e2 = Equal.cong(B.Bin, B.Bin, x => bin_low(32n, B.bin_add(bit_b, x)),
            B.bin_mod(B.bin_mul(spec_u32_of_word(p, t), B.bin_two()), B.bin_pow2(32n)),
            bin_low(32n, B.bin_mul(spec_u32_of_word(p, t), B.bin_two())),
            Equal.sym(B.Bin, bin_low(32n, B.bin_mul(spec_u32_of_word(p, t), B.bin_two())),
              B.bin_mod(B.bin_mul(spec_u32_of_word(p, t), B.bin_two()), B.bin_pow2(32n)),
              bin_mod_pow2(32n, B.bin_mul(spec_u32_of_word(p, t), B.bin_two()))))
          e3 = bin_low_add_r(32n, bit_b, B.bin_mul(spec_u32_of_word(p, t), B.bin_two()))
          e4 = Equal.cong(B.Bin, B.Bin, x => bin_low(32n, B.bin_add(bit_b, B.bin_mul(x, B.bin_two()))), spec_u32_of_word(p, t), bin_low(32n, tb), ih)
          e5 = Equal.trans(B.Bin, bin_low(32n, B.bin_add(bit_b, B.bin_mul(bin_low(32n, tb), B.bin_two()))),
            bin_low(32n, B.bin_add(bit_b, bin_low(32n, B.bin_mul(bin_low(32n, tb), B.bin_two())))),
            bin_low(32n, B.bin_add(bit_b, B.bin_mul(tb, B.bin_two()))),
            Equal.sym(B.Bin, bin_low(32n, B.bin_add(bit_b, bin_low(32n, B.bin_mul(bin_low(32n, tb), B.bin_two())))),
              bin_low(32n, B.bin_add(bit_b, B.bin_mul(bin_low(32n, tb), B.bin_two()))), bin_low_add_r(32n, bit_b, B.bin_mul(bin_low(32n, tb), B.bin_two()))),
            Equal.trans(B.Bin, bin_low(32n, B.bin_add(bit_b, bin_low(32n, B.bin_mul(bin_low(32n, tb), B.bin_two())))),
              bin_low(32n, B.bin_add(bit_b, bin_low(32n, B.bin_mul(tb, B.bin_two())))),
              bin_low(32n, B.bin_add(bit_b, B.bin_mul(tb, B.bin_two()))),
              Equal.cong(B.Bin, B.Bin, x => bin_low(32n, B.bin_add(bit_b, x)),
                bin_low(32n, B.bin_mul(bin_low(32n, tb), B.bin_two())), bin_low(32n, B.bin_mul(tb, B.bin_two())), bin_low_mul_l(32n, tb, B.bin_two(), ht, {==})),
              bin_low_add_r(32n, bit_b, B.bin_mul(tb, B.bin_two()))))
          e6 = Equal.cong(B.Bin, B.Bin, x => bin_low(32n, x), B.bin_add(bit_b, B.bin_mul(tb, B.bin_two())), B.bin_cons(b, tb), bin_add_bit_mul_two(b, tb, ht))
          Equal.trans(B.Bin,
            B.bin_mod(B.bin_add(bit_b, B.bin_mod(B.bin_mul(spec_u32_of_word(p, t), B.bin_two()), B.bin_pow2(32n))), B.bin_pow2(32n)),
            bin_low(32n, B.bin_add(bit_b, B.bin_mul(spec_u32_of_word(p, t), B.bin_two()))),
            bin_low(32n, B.bin_cons(b, tb)),
            Equal.trans(B.Bin,
              B.bin_mod(B.bin_add(bit_b, B.bin_mod(B.bin_mul(spec_u32_of_word(p, t), B.bin_two()), B.bin_pow2(32n))), B.bin_pow2(32n)),
              bin_low(32n, B.bin_add(bit_b, bin_low(32n, B.bin_mul(spec_u32_of_word(p, t), B.bin_two())))),
              bin_low(32n, B.bin_add(bit_b, B.bin_mul(spec_u32_of_word(p, t), B.bin_two()))),
              Equal.trans(B.Bin,
                B.bin_mod(B.bin_add(bit_b, B.bin_mod(B.bin_mul(spec_u32_of_word(p, t), B.bin_two()), B.bin_pow2(32n))), B.bin_pow2(32n)),
                bin_low(32n, B.bin_add(bit_b, B.bin_mod(B.bin_mul(spec_u32_of_word(p, t), B.bin_two()), B.bin_pow2(32n)))),
                bin_low(32n, B.bin_add(bit_b, bin_low(32n, B.bin_mul(spec_u32_of_word(p, t), B.bin_two())))), e1, e2),
              e3),
            Equal.trans(B.Bin, bin_low(32n, B.bin_add(bit_b, B.bin_mul(spec_u32_of_word(p, t), B.bin_two()))),
              bin_low(32n, B.bin_add(bit_b, B.bin_mul(bin_low(32n, tb), B.bin_two()))),
              bin_low(32n, B.bin_cons(b, tb)),
              e4, Equal.trans(B.Bin, bin_low(32n, B.bin_add(bit_b, B.bin_mul(bin_low(32n, tb), B.bin_two()))),
                bin_low(32n, B.bin_add(bit_b, B.bin_mul(tb, B.bin_two()))), bin_low(32n, B.bin_cons(b, tb)), e5, e6)))

law spec_u32_of_word_eq_mod32:
  for +n: Nat
  for +w: Word(n)
  {spec_u32_of_word(n, w) == B.bin_mod(B.word_to_bin(n, w), B.bin_pow2(32n)) : B.Bin}
def spec_u32_of_word_eq_mod32(n, w):
  Equal.trans(B.Bin, spec_u32_of_word(n, w), bin_low(32n, B.word_to_bin(n, w)), B.bin_mod(B.word_to_bin(n, w), B.bin_pow2(32n)),
    spec_u32_of_word_eq_low32(n, w), bin_mod_pow2(32n, B.word_to_bin(n, w)))

law spec_u32_of_word_32:
  for +w: Word(32n)
  {spec_u32_of_word(32n, w) == B.word_to_bin(32n, w) : B.Bin}
def spec_u32_of_word_32(w):
  Equal.trans(B.Bin, spec_u32_of_word(32n, w), bin_low(32n, B.word_to_bin(32n, w)), B.word_to_bin(32n, w),
    spec_u32_of_word_eq_low32(32n, w), bin_low_word(32n, w))

law spec_u32_of_to_word:
  for +u: U32
  {spec_u32_of_word(32n, spec_u32_to_word(32n, B.u32_to_bin(u))) == B.u32_to_bin(u) : B.Bin}
def spec_u32_of_to_word(u):
  match u:
    case U32{+w}:
      Equal.trans(B.Bin, spec_u32_of_word(32n, spec_u32_to_word(32n, B.u32_to_bin(U32{w}))),
        spec_u32_of_word(32n, w), B.word_to_bin(32n, w),
        Equal.cong(Word(32n), B.Bin, x => spec_u32_of_word(32n, x), spec_u32_to_word(32n, B.u32_to_bin(U32{w})), w, spec_u32_to_word_u32(U32{w})),
        spec_u32_of_word_32(w))

law spec_u32_to_of_word:
  for +w: Word(32n)
  {spec_u32_to_word(32n, spec_u32_of_word(32n, w)) == w : Word(32n)}
def spec_u32_to_of_word(w):
  Equal.trans(Word(32n), spec_u32_to_word(32n, spec_u32_of_word(32n, w)),
    spec_u32_to_word(32n, B.word_to_bin(32n, w)), w,
    Equal.cong(B.Bin, Word(32n), x => spec_u32_to_word(32n, x), spec_u32_of_word(32n, w), B.word_to_bin(32n, w), spec_u32_of_word_32(w)),
    spec_u32_to_word_u32(U32{w}))
