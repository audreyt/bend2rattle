import Base
import ./bin.bend as B

# Untrusted, Bend-checked proofs for Bin: canonicality, roundtrips,
# exact decimal constants, Nat equivalences (including bitwise Nat ops),
# Euclidean division, and fits_u64 monotonicity.

# ============================================================
# 1. Basic Bool, Cmp, and Nat helpers
# ============================================================

def bool_nat(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

law bool_true_ne_false:
  for e: {True{} == False{} : Bool}
  Empty
def bool_true_ne_false(e):
  %e : Bool.pick(Type, _, Unit, Empty)
  Unit{}

law bool_false_ne_true:
  for e: {False{} == True{} : Bool}
  Empty
def bool_false_ne_true(e):
  bool_true_ne_false(Equal.sym(Bool, False{}, True{}, e))

law bool_split:
  for -P: @b: Bool -> Type
  for b: Bool
  for pt: P(True{})
  for pf: P(False{})
  P(b)
def bool_split(P, b, pt, pf):
  match b:
    case True{}: pt
    case False{}: pf

law bool_split_eq:
  for +c: Bool
  for -P: @b: Bool -> Type
  for pt: @+_h: {c == True{} : Bool} -> P(True{})
  for pf: @+_h: {c == False{} : Bool} -> P(False{})
  P(c)
def bool_split_eq(c, P, pt, pf):
  match c:
    case True{}: pt({==})
    case False{}: pf({==})

law bool_pick_cong:
  for -A: Type
  for -C: Type
  for -f: A -> C
  for c: Bool
  for a: A
  for b: A
  {f(Bool.pick(A, c, a, b)) == Bool.pick(C, c, f(a), f(b)) : C}
def bool_pick_cong(A, C, f, c, a, b):
  match c:
    case True{}: {==}
    case False{}: {==}

law bool_and_true_r:
  for b: Bool
  {Bool.and(b, True{}) == b : Bool}
def bool_and_true_r(b):
  match b:
    case True{}: {==}
    case False{}: {==}

law bool_and_false_r:
  for b: Bool
  {Bool.and(b, False{}) == False{} : Bool}
def bool_and_false_r(b):
  match b:
    case True{}: {==}
    case False{}: {==}

def cmp_flip(c: Cmp) -> Cmp:
  match c:
    case LT{}: GT{}
    case EQ{}: EQ{}
    case GT{}: LT{}

law cmp_is_gt_flip:
  for c: Cmp
  {Cmp.is_gt(cmp_flip(c)) == Cmp.is_lt(c) : Bool}
def cmp_is_gt_flip(c):
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

law cmp_is_ge_flip:
  for c: Cmp
  {Cmp.is_ge(cmp_flip(c)) == Cmp.is_le(c) : Bool}
def cmp_is_ge_flip(c):
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

law cmp_from_lt_eq:
  for +c: Cmp
  {c == Bool.pick(Cmp, Cmp.is_lt(c), LT{}, Bool.pick(Cmp, Cmp.is_eq(c), EQ{}, GT{})) : Cmp}
def cmp_from_lt_eq(c):
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

law cmp_lt_not_ge:
  for c: Cmp
  {Cmp.is_lt(c) == Bool.not(Cmp.is_ge(c)) : Bool}
def cmp_lt_not_ge(c):
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

law word_cmp_fin_flip:
  for ab: Bool
  for bb: Bool
  for c: Cmp
  {cmp_flip(Word.cmp.fin(bb, ab, c)) == Word.cmp.fin(ab, bb, cmp_flip(c)) : Cmp}
def word_cmp_fin_flip(ab, bb, c):
  match ab bb c:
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

def nat_pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

law nat_add_zero:
  for a: Nat
  {Nat.add(a, 0n) == a : Nat}
def nat_add_zero(a):
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, nat_add_zero(p))

law nat_add_succ:
  for a: Nat
  for b: Nat
  {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}
def nat_add_succ(a, b):
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+b), 1n+Nat.add(p, b), nat_add_succ(p, b))

law nat_add_one:
  for +a: Nat
  {Nat.add(a, 1n) == 1n+a : Nat}
def nat_add_one(a):
  Equal.trans(Nat, Nat.add(a, 1n), 1n+Nat.add(a, 0n), 1n+a,
    nat_add_succ(a, 0n), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(a, 0n), a, nat_add_zero(a)))

law nat_add_comm:
  for +a: Nat
  for +b: Nat
  {Nat.add(a, b) == Nat.add(b, a) : Nat}
def nat_add_comm(a, b):
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, nat_add_zero(b))
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, b), Nat.add(b, p), nat_add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), nat_add_succ(b, p)))

law nat_add_assoc:
  for a: Nat
  for b: Nat
  for c: Nat
  {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}
def nat_add_assoc(a, b, c):
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), nat_add_assoc(p, b, c))

law nat_add_cancel_l:
  for a: Nat
  for b: Nat
  for c: Nat
  for e: {Nat.add(a, b) == Nat.add(a, c) : Nat}
  {b == c : Nat}
def nat_add_cancel_l(a, b, c, e):
  match a:
    case 0n: e
    case 1n+p:
      nat_add_cancel_l(p, b, c, Equal.cong(Nat, Nat, x => nat_pred(x), 1n+Nat.add(p, b), 1n+Nat.add(p, c), e))

law nat_double_eq_add:
  for +n: Nat
  {Nat.double(n) == Nat.add(n, n) : Nat}
def nat_double_eq_add(n):
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Nat, 2n+Nat.double(p), 2n+Nat.add(p, p), 1n+Nat.add(p, 1n+p),
        Equal.cong(Nat, Nat, x => 2n+x, Nat.double(p), Nat.add(p, p), nat_double_eq_add(p)),
        Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.add(p, p), Nat.add(p, 1n+p),
          Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), nat_add_succ(p, p))))

law nat_double_add:
  for +a: Nat
  for +b: Nat
  {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}
def nat_double_add(a, b):
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 2n+x, Nat.double(Nat.add(p, b)), Nat.add(Nat.double(p), Nat.double(b)), nat_double_add(p, b))

law nat_mul_zero_r:
  for a: Nat
  {Nat.mul(a, 0n) == 0n : Nat}
def nat_mul_zero_r(a):
  match a:
    case 0n: {==}
    case 1n+p: nat_mul_zero_r(p)

law nat_mul_one_r:
  for a: Nat
  {Nat.mul(a, 1n) == a : Nat}
def nat_mul_one_r(a):
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, x => 1n+x, Nat.mul(p, 1n), p, nat_mul_one_r(p))

law nat_mul_two:
  for +a: Nat
  {Nat.mul(a, 2n) == Nat.double(a) : Nat}
def nat_mul_two(a):
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, x => 2n+x, Nat.mul(p, 2n), Nat.double(p), nat_mul_two(p))

law nat_mul_succ_r:
  for +a: Nat
  for +b: Nat
  {Nat.mul(a, 1n+b) == Nat.add(a, Nat.mul(a, b)) : Nat}
def nat_mul_succ_r(a, b):
  match a:
    case 0n: {==}
    case 1n+p:
      e1 = Equal.cong(Nat, Nat, x => 1n+Nat.add(b, x), Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), nat_mul_succ_r(p, b))
      e2 = Equal.sym(Nat, Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(b, Nat.add(p, Nat.mul(p, b))), nat_add_assoc(b, p, Nat.mul(p, b)))
      e3 = Equal.cong(Nat, Nat, x => Nat.add(x, Nat.mul(p, b)), Nat.add(b, p), Nat.add(p, b), nat_add_comm(b, p))
      e4 = nat_add_assoc(p, b, Nat.mul(p, b))
      Equal.trans(Nat, 1n+Nat.add(b, Nat.mul(p, 1n+b)), 1n+Nat.add(b, Nat.add(p, Nat.mul(p, b))), 1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))),
        e1, Equal.cong(Nat, Nat, x => 1n+x, Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
          Equal.trans(Nat, Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))),
            e2, Equal.trans(Nat, Nat.add(Nat.add(b, p), Nat.mul(p, b)), Nat.add(Nat.add(p, b), Nat.mul(p, b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))), e3, e4))))

law nat_mul_comm:
  for +a: Nat
  for +b: Nat
  {Nat.mul(a, b) == Nat.mul(b, a) : Nat}
def nat_mul_comm(a, b):
  match a:
    case 0n: Equal.sym(Nat, Nat.mul(b, 0n), 0n, nat_mul_zero_r(b))
    case 1n+p:
      Equal.trans(Nat, Nat.add(b, Nat.mul(p, b)), Nat.add(b, Nat.mul(b, p)), Nat.mul(b, 1n+p),
        Equal.cong(Nat, Nat, x => Nat.add(b, x), Nat.mul(p, b), Nat.mul(b, p), nat_mul_comm(p, b)),
        Equal.sym(Nat, Nat.mul(b, 1n+p), Nat.add(b, Nat.mul(b, p)), nat_mul_succ_r(b, p)))

law nat_mul_dist_r:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.mul(Nat.add(a, b), c) == Nat.add(Nat.mul(a, c), Nat.mul(b, c)) : Nat}
def nat_mul_dist_r(a, b, c):
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Nat, Nat.add(c, Nat.mul(Nat.add(p, b), c)), Nat.add(c, Nat.add(Nat.mul(p, c), Nat.mul(b, c))),
        Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.mul(b, c)),
        Equal.cong(Nat, Nat, x => Nat.add(c, x), Nat.mul(Nat.add(p, b), c), Nat.add(Nat.mul(p, c), Nat.mul(b, c)), nat_mul_dist_r(p, b, c)),
        Equal.sym(Nat, Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.mul(b, c)), Nat.add(c, Nat.add(Nat.mul(p, c), Nat.mul(b, c))),
          nat_add_assoc(c, Nat.mul(p, c), Nat.mul(b, c))))

law nat_mul_dist_l:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.mul(a, Nat.add(b, c)) == Nat.add(Nat.mul(a, b), Nat.mul(a, c)) : Nat}
def nat_mul_dist_l(a, b, c):
  Equal.trans(Nat, Nat.mul(a, Nat.add(b, c)), Nat.mul(Nat.add(b, c), a), Nat.add(Nat.mul(a, b), Nat.mul(a, c)),
    nat_mul_comm(a, Nat.add(b, c)),
    Equal.trans(Nat, Nat.mul(Nat.add(b, c), a), Nat.add(Nat.mul(b, a), Nat.mul(c, a)), Nat.add(Nat.mul(a, b), Nat.mul(a, c)),
      nat_mul_dist_r(b, c, a),
      Equal.trans(Nat, Nat.add(Nat.mul(b, a), Nat.mul(c, a)), Nat.add(Nat.mul(a, b), Nat.mul(c, a)), Nat.add(Nat.mul(a, b), Nat.mul(a, c)),
        Equal.cong(Nat, Nat, x => Nat.add(x, Nat.mul(c, a)), Nat.mul(b, a), Nat.mul(a, b), nat_mul_comm(b, a)),
        Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(a, b), x), Nat.mul(c, a), Nat.mul(a, c), nat_mul_comm(c, a)))))

law nat_mul_assoc:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.mul(Nat.mul(a, b), c) == Nat.mul(a, Nat.mul(b, c)) : Nat}
def nat_mul_assoc(a, b, c):
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Nat, Nat.mul(Nat.add(b, Nat.mul(p, b)), c), Nat.add(Nat.mul(b, c), Nat.mul(Nat.mul(p, b), c)),
        Nat.add(Nat.mul(b, c), Nat.mul(p, Nat.mul(b, c))),
        nat_mul_dist_r(b, Nat.mul(p, b), c),
        Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(b, c), x), Nat.mul(Nat.mul(p, b), c), Nat.mul(p, Nat.mul(b, c)), nat_mul_assoc(p, b, c)))

law nat_mul_double_r:
  for +a: Nat
  for +b: Nat
  {Nat.mul(a, Nat.double(b)) == Nat.double(Nat.mul(a, b)) : Nat}
def nat_mul_double_r(a, b):
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Nat, Nat.add(Nat.double(b), Nat.mul(p, Nat.double(b))), Nat.add(Nat.double(b), Nat.double(Nat.mul(p, b))),
        Nat.double(Nat.add(b, Nat.mul(p, b))),
        Equal.cong(Nat, Nat, x => Nat.add(Nat.double(b), x), Nat.mul(p, Nat.double(b)), Nat.double(Nat.mul(p, b)), nat_mul_double_r(p, b)),
        Equal.sym(Nat, Nat.double(Nat.add(b, Nat.mul(p, b))), Nat.add(Nat.double(b), Nat.double(Nat.mul(p, b))), nat_double_add(b, Nat.mul(p, b))))

law nat_mul_double_l:
  for +a: Nat
  for +b: Nat
  {Nat.mul(Nat.double(a), b) == Nat.double(Nat.mul(a, b)) : Nat}
def nat_mul_double_l(a, b):
  Equal.trans(Nat, Nat.mul(Nat.double(a), b), Nat.mul(b, Nat.double(a)), Nat.double(Nat.mul(a, b)),
    nat_mul_comm(Nat.double(a), b),
    Equal.trans(Nat, Nat.mul(b, Nat.double(a)), Nat.double(Nat.mul(b, a)), Nat.double(Nat.mul(a, b)),
      nat_mul_double_r(b, a), Equal.cong(Nat, Nat, x => Nat.double(x), Nat.mul(b, a), Nat.mul(a, b), nat_mul_comm(b, a))))

law nat_pow_add:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.pow(a, Nat.add(b, c)) == Nat.mul(Nat.pow(a, b), Nat.pow(a, c)) : Nat}
def nat_pow_add(a, b, c):
  match b:
    case 0n: Equal.sym(Nat, Nat.add(Nat.pow(a, c), 0n), Nat.pow(a, c), nat_add_zero(Nat.pow(a, c)))
    case 1n+p:
      Equal.trans(Nat, Nat.mul(a, Nat.pow(a, Nat.add(p, c))), Nat.mul(a, Nat.mul(Nat.pow(a, p), Nat.pow(a, c))),
        Nat.mul(Nat.mul(a, Nat.pow(a, p)), Nat.pow(a, c)),
        Equal.cong(Nat, Nat, x => Nat.mul(a, x), Nat.pow(a, Nat.add(p, c)), Nat.mul(Nat.pow(a, p), Nat.pow(a, c)), nat_pow_add(a, p, c)),
        Equal.sym(Nat, Nat.mul(Nat.mul(a, Nat.pow(a, p)), Nat.pow(a, c)), Nat.mul(a, Nat.mul(Nat.pow(a, p), Nat.pow(a, c))),
          nat_mul_assoc(a, Nat.pow(a, p), Nat.pow(a, c))))

law nat_pow2_succ:
  for +n: Nat
  {Nat.pow(2n, 1n+n) == Nat.double(Nat.pow(2n, n)) : Nat}
def nat_pow2_succ(n):
  Equal.trans(Nat, Nat.mul(2n, Nat.pow(2n, n)), Nat.mul(Nat.pow(2n, n), 2n), Nat.double(Nat.pow(2n, n)),
    nat_mul_comm(2n, Nat.pow(2n, n)), nat_mul_two(Nat.pow(2n, n)))

# Order and subtraction on Nat
law nat_lt_zero_absurd:
  for a: Nat
  for h: {Nat.is_lt(a, 0n) == True{} : Bool}
  Empty
def nat_lt_zero_absurd(a, h):
  match a:
    case 0n: bool_false_ne_true(h)
    case 1n+_: bool_false_ne_true(h)

law nat_le_refl:
  for a: Nat
  {Nat.is_le(a, a) == True{} : Bool}
def nat_le_refl(a):
  match a:
    case 0n: {==}
    case 1n+p: nat_le_refl(p)

law nat_le_zero_l:
  for b: Nat
  {Nat.is_le(0n, b) == True{} : Bool}
def nat_le_zero_l(b):
  match b:
    case 0n: {==}
    case 1n+_: {==}

law nat_le_succ_r:
  for c: Nat
  for x: Nat
  for h: {Nat.is_le(c, x) == True{} : Bool}
  {Nat.is_le(c, 1n+x) == True{} : Bool}
def nat_le_succ_r(c, x, h):
  match c x:
    case 0n _: {==}
    case 1n+cp 0n: Empty.absurd({Nat.is_le(1n+cp, 1n) == True{} : Bool}, bool_false_ne_true(h))
    case 1n+cp 1n+xp: nat_le_succ_r(cp, xp, h)

law nat_le_add_l:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for h: {Nat.is_le(c, b) == True{} : Bool}
  {Nat.is_le(c, Nat.add(a, b)) == True{} : Bool}
def nat_le_add_l(a, b, c, h):
  match a:
    case 0n: h
    case 1n+ap: nat_le_succ_r(c, Nat.add(ap, b), nat_le_add_l(ap, b, c, h))

law nat_le_add_r:
  for +a: Nat
  for +b: Nat
  {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}
def nat_le_add_r(a, b):
  match a:
    case 0n: nat_le_zero_l(b)
    case 1n+ap: nat_le_add_r(ap, b)

law nat_le_of_lt:
  for a: Nat
  for b: Nat
  for h: {Nat.is_lt(a, b) == True{} : Bool}
  {Nat.is_le(a, b) == True{} : Bool}
def nat_le_of_lt(a, b, h):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+ap 0n: Empty.absurd({False{} == True{} : Bool}, bool_false_ne_true(h))
    case 1n+ap 1n+bp: nat_le_of_lt(ap, bp, h)

law nat_lt_succ_of_le:
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_lt(a, 1n+b) == True{} : Bool}
def nat_lt_succ_of_le(a, b, h):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+ap 0n: Empty.absurd({Nat.is_lt(1n+ap, 1n) == True{} : Bool}, bool_false_ne_true(h))
    case 1n+ap 1n+bp: nat_lt_succ_of_le(ap, bp, h)

law nat_lt_trans:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for h1: {Nat.is_lt(a, b) == True{} : Bool}
  for h2: {Nat.is_lt(b, c) == True{} : Bool}
  {Nat.is_lt(a, c) == True{} : Bool}
def nat_lt_trans(a, b, c, h1, h2):
  match a b c:
    case 0n 0n _: Empty.absurd({Nat.is_lt(0n, c) == True{} : Bool}, bool_false_ne_true(h1))
    case 0n 1n+_ 0n: Empty.absurd({False{} == True{} : Bool}, bool_false_ne_true(h2))
    case 0n 1n+_ 1n+_: {==}
    case 1n+ap 0n _: Empty.absurd({Nat.is_lt(1n+ap, c) == True{} : Bool}, bool_false_ne_true(h1))
    case 1n+ap 1n+_ 0n: Empty.absurd({False{} == True{} : Bool}, bool_false_ne_true(h2))
    case 1n+ap 1n+bp 1n+cp: nat_lt_trans(ap, bp, cp, h1, h2)

law nat_le_trans:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for h1: {Nat.is_le(a, b) == True{} : Bool}
  for h2: {Nat.is_le(b, c) == True{} : Bool}
  {Nat.is_le(a, c) == True{} : Bool}
def nat_le_trans(a, b, c, h1, h2):
  match a b c:
    case 0n _ _: nat_le_zero_l(c)
    case 1n+ap 0n _: Empty.absurd({Nat.is_le(1n+ap, c) == True{} : Bool}, bool_false_ne_true(h1))
    case 1n+ap 1n+_ 0n: Empty.absurd({False{} == True{} : Bool}, bool_false_ne_true(h2))
    case 1n+ap 1n+bp 1n+cp: nat_le_trans(ap, bp, cp, h1, h2)

law nat_lt_of_le_lt:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for h1: {Nat.is_le(a, b) == True{} : Bool}
  for h2: {Nat.is_lt(b, c) == True{} : Bool}
  {Nat.is_lt(a, c) == True{} : Bool}
def nat_lt_of_le_lt(a, b, c, h1, h2):
  match a b c:
    case 0n _ 0n: Empty.absurd({False{} == True{} : Bool}, nat_lt_zero_absurd(b, h2))
    case 0n _ 1n+_: {==}
    case 1n+ap 0n _: Empty.absurd({Nat.is_lt(1n+ap, c) == True{} : Bool}, bool_false_ne_true(h1))
    case 1n+ap 1n+_ 0n: Empty.absurd({False{} == True{} : Bool}, bool_false_ne_true(h2))
    case 1n+ap 1n+bp 1n+cp: nat_lt_of_le_lt(ap, bp, cp, h1, h2)

law nat_lt_of_not_le:
  for a: Nat
  for b: Nat
  for h: {Nat.is_le(b, a) == False{} : Bool}
  {Nat.is_lt(a, b) == True{} : Bool}
def nat_lt_of_not_le(a, b, h):
  match a b:
    case 0n 0n: Empty.absurd({False{} == True{} : Bool}, bool_true_ne_false(h))
    case 0n 1n+_: {==}
    case 1n+_ 0n: Empty.absurd({False{} == True{} : Bool}, bool_true_ne_false(h))
    case 1n+ap 1n+bp: nat_lt_of_not_le(ap, bp, h)

law nat_le_of_not_lt:
  for a: Nat
  for b: Nat
  for h: {Nat.is_lt(a, b) == False{} : Bool}
  {Nat.is_le(b, a) == True{} : Bool}
def nat_le_of_not_lt(a, b, h):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: Empty.absurd({False{} == True{} : Bool}, bool_true_ne_false(h))
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_le_of_not_lt(ap, bp, h)

law nat_le_add_sub:
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_le(b, a) == True{} : Bool}
  {Nat.add(b, Nat.sub(a, b)) == a : Nat}
def nat_le_add_sub(a, b, h):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: Empty.absurd({1n+Nat.add(bp, 0n) == 0n : Nat}, bool_false_ne_true(h))
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: Equal.cong(Nat, Nat, x => 1n+x, Nat.add(bp, Nat.sub(ap, bp)), ap, nat_le_add_sub(ap, bp, h))

law nat_sub_le:
  for +a: Nat
  for +b: Nat
  {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}
def nat_sub_le(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+ap 0n: nat_le_refl(ap)
    case 1n+ap 1n+bp: nat_le_succ_r(Nat.sub(ap, bp), ap, nat_sub_le(ap, bp))

law nat_sub_of_lt:
  for a: Nat
  for b: Nat
  for h: {Nat.is_lt(a, b) == True{} : Bool}
  {Nat.sub(a, b) == 0n : Nat}
def nat_sub_of_lt(a, b, h):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+ap 0n: Empty.absurd({1n+ap == 0n : Nat}, bool_false_ne_true(h))
    case 1n+ap 1n+bp: nat_sub_of_lt(ap, bp, h)

law nat_sub_succ_l:
  for x: Nat
  for c: Nat
  for h: {Nat.is_le(c, x) == True{} : Bool}
  {Nat.sub(1n+x, c) == 1n+Nat.sub(x, c) : Nat}
def nat_sub_succ_l(x, c, h):
  match x c:
    case 0n 0n: {==}
    case 0n 1n+cp: Empty.absurd({Nat.sub(0n, cp) == 1n : Nat}, bool_false_ne_true(h))
    case 1n+_ 0n: {==}
    case 1n+xp 1n+cp: nat_sub_succ_l(xp, cp, h)

law nat_sub_zero:
  for a: Nat
  {Nat.sub(a, 0n) == a : Nat}
def nat_sub_zero(a):
  match a:
    case 0n: {==}
    case 1n+_: {==}

law nat_add_sub_assoc:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +h: {Nat.is_le(c, b) == True{} : Bool}
  {Nat.add(a, Nat.sub(b, c)) == Nat.sub(Nat.add(a, b), c) : Nat}
def nat_add_sub_assoc(a, b, c, h):
  match a:
    case 0n: {==}
    case 1n+ap:
      match b c:
        case 0n 0n: {==}
        case 0n 1n+cp:
          Empty.absurd({1n+Nat.add(ap, 0n) == Nat.sub(1n+Nat.add(ap, 0n), 1n+cp) : Nat}, bool_false_ne_true(h))
        case 1n+_ 0n: {==}
        case 1n+bp 1n+cp:
          Equal.trans(Nat, 1n+Nat.add(ap, Nat.sub(bp, cp)), 1n+Nat.sub(Nat.add(ap, bp), cp), Nat.sub(Nat.add(ap, 1n+bp), cp),
            Equal.cong(Nat, Nat, x => 1n+x, Nat.add(ap, Nat.sub(bp, cp)), Nat.sub(Nat.add(ap, bp), cp), nat_add_sub_assoc(ap, bp, cp, h)),
            Equal.trans(Nat, 1n+Nat.sub(Nat.add(ap, bp), cp), Nat.sub(1n+Nat.add(ap, bp), cp), Nat.sub(Nat.add(ap, 1n+bp), cp),
              Equal.sym(Nat, Nat.sub(1n+Nat.add(ap, bp), cp), 1n+Nat.sub(Nat.add(ap, bp), cp),
                nat_sub_succ_l(Nat.add(ap, bp), cp, nat_le_add_l(ap, bp, cp, h))),
              Equal.cong(Nat, Nat, x => Nat.sub(x, cp), 1n+Nat.add(ap, bp), Nat.add(ap, 1n+bp),
                Equal.sym(Nat, Nat.add(ap, 1n+bp), 1n+Nat.add(ap, bp), nat_add_succ(ap, bp)))))

law nat_ge_add_sub:
  for +n: Nat
  for +k: Nat
  for h: {Nat.is_lt(k, n) == False{} : Bool}
  {Nat.add(n, Nat.sub(k, n)) == k : Nat}
def nat_ge_add_sub(n, k, h):
  nat_le_add_sub(k, n, nat_le_of_not_lt(k, n, h))

law nat_lt_add_absurd:
  for +b: Nat
  for +x: Nat
  for h: {Nat.is_lt(Nat.add(b, x), b) == True{} : Bool}
  Empty
def nat_lt_add_absurd(b, x, h):
  match b:
    case 0n: nat_lt_zero_absurd(x, h)
    case 1n+bp: nat_lt_add_absurd(bp, x, h)

law nat_lt_sub_add:
  for +a: Nat
  for +b: Nat
  for +x: Nat
  for hpos: {Nat.is_lt(0n, b) == True{} : Bool}
  for h: {Nat.is_lt(x, Nat.add(a, b)) == True{} : Bool}
  {Nat.is_lt(Nat.sub(x, a), b) == True{} : Bool}
def nat_lt_sub_add(a, b, x, hpos, h):
  match a x:
    case 0n 0n: h
    case 0n 1n+_: h
    case 1n+_ 0n: hpos
    case 1n+ap 1n+xp: nat_lt_sub_add(ap, b, xp, hpos, h)

law nat_lt_double_bit:
  for +r: Nat
  for +b: Nat
  for bit: Bool
  for h: {Nat.is_lt(r, b) == True{} : Bool}
  {Nat.is_lt(Bool.pick(Nat, bit, 1n+Nat.double(r), Nat.double(r)), Nat.double(b)) == True{} : Bool}
def nat_lt_double_bit(r, b, bit, h):
  match r b:
    case 0n 0n: Empty.absurd({Nat.is_lt(Bool.pick(Nat, bit, 1n, 0n), 0n) == True{} : Bool}, bool_false_ne_true(h))
    case 0n 1n+_:
      match bit:
        case False{}: {==}
        case True{}: {==}
    case 1n+rp 0n: Empty.absurd({Nat.is_lt(Bool.pick(Nat, bit, 1n+Nat.double(1n+rp), Nat.double(1n+rp)), 0n) == True{} : Bool}, bool_false_ne_true(h))
    case 1n+rp 1n+bp:
      match bit:
        case False{}: nat_lt_double_bit(rp, bp, False{}, h)
        case True{}: nat_lt_double_bit(rp, bp, True{}, h)

law nat_cmp_flip:
  for a: Nat
  for b: Nat
  {cmp_flip(Nat.cmp(b, a)) == Nat.cmp(a, b) : Cmp}
def nat_cmp_flip(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_cmp_flip(ap, bp)

law nat_is_gt_lt:
  for +a: Nat
  for +b: Nat
  {Nat.is_gt(a, b) == Nat.is_lt(b, a) : Bool}
def nat_is_gt_lt(a, b):
  %nat_cmp_flip(a, b) : {Cmp.is_gt(_) == Nat.is_lt(b, a) : Bool}
  cmp_is_gt_flip(Nat.cmp(b, a))

law nat_is_ge_le:
  for +a: Nat
  for +b: Nat
  {Nat.is_ge(a, b) == Nat.is_le(b, a) : Bool}
def nat_is_ge_le(a, b):
  %nat_cmp_flip(a, b) : {Cmp.is_ge(_) == Nat.is_le(b, a) : Bool}
  cmp_is_ge_flip(Nat.cmp(b, a))

law nat_cmp_cond:
  for +a: Nat
  for +b: Nat
  {Nat.cmp(a, b) == Bool.pick(Cmp, Nat.is_lt(a, b), LT{}, Bool.pick(Cmp, Nat.is_eq(a, b), EQ{}, GT{})) : Cmp}
def nat_cmp_cond(a, b):
  cmp_from_lt_eq(Nat.cmp(a, b))

law nat_cmp_double:
  for a: Nat
  for b: Nat
  {Nat.cmp(Nat.double(a), Nat.double(b)) == Nat.cmp(a, b) : Cmp}
def nat_cmp_double(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_cmp_double(ap, bp)

law nat_cmp_double_01:
  for a: Nat
  for b: Nat
  {Nat.cmp(Nat.double(a), 1n+Nat.double(b)) == Word.cmp.fin(False{}, True{}, Nat.cmp(a, b)) : Cmp}
def nat_cmp_double_01(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_cmp_double_01(ap, bp)

law nat_cmp_double_10:
  for a: Nat
  for b: Nat
  {Nat.cmp(1n+Nat.double(a), Nat.double(b)) == Word.cmp.fin(True{}, False{}, Nat.cmp(a, b)) : Cmp}
def nat_cmp_double_10(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_cmp_double_10(ap, bp)

law nat_min_pick:
  for +a: Nat
  for +b: Nat
  {Nat.min(a, b) == Bool.pick(Nat, Nat.is_le(a, b), a, b) : Nat}
def nat_min_pick(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp:
      Equal.trans(Nat, 1n+Nat.min(ap, bp), 1n+Bool.pick(Nat, Nat.is_le(ap, bp), ap, bp),
        Bool.pick(Nat, Nat.is_le(ap, bp), 1n+ap, 1n+bp),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.min(ap, bp), Bool.pick(Nat, Nat.is_le(ap, bp), ap, bp), nat_min_pick(ap, bp)),
        bool_pick_cong(Nat, Nat, x => 1n+x, Nat.is_le(ap, bp), ap, bp))

law nat_max_pick:
  for +a: Nat
  for +b: Nat
  {Nat.max(a, b) == Bool.pick(Nat, Nat.is_le(a, b), b, a) : Nat}
def nat_max_pick(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp:
      Equal.trans(Nat, 1n+Nat.max(ap, bp), 1n+Bool.pick(Nat, Nat.is_le(ap, bp), bp, ap),
        Bool.pick(Nat, Nat.is_le(ap, bp), 1n+bp, 1n+ap),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.max(ap, bp), Bool.pick(Nat, Nat.is_le(ap, bp), bp, ap), nat_max_pick(ap, bp)),
        bool_pick_cong(Nat, Nat, x => 1n+x, Nat.is_le(ap, bp), bp, ap))

# ============================================================
# 2. Euclidean uniqueness and Nat.divmod specification
# ============================================================

law nat_divmod_unique_q:
  for +b: Nat
  for +q1: Nat
  for +r1: Nat
  for +q2: Nat
  for +r2: Nat
  for h1: {Nat.is_lt(r1, b) == True{} : Bool}
  for h2: {Nat.is_lt(r2, b) == True{} : Bool}
  for eq: {Nat.add(Nat.mul(b, q1), r1) == Nat.add(Nat.mul(b, q2), r2) : Nat}
  {q1 == q2 : Nat}
def nat_divmod_unique_q(b, q1, r1, q2, r2, h1, h2, eq):
  match q1 q2:
    case 0n 0n: {==}
    case 0n 1n+q2p:
      +rhs = Nat.add(Nat.mul(b, q2p), r2)
      e1 = Equal.trans(Nat, r1, Nat.add(Nat.mul(b, 0n), r1), Nat.add(Nat.mul(b, 1n+q2p), r2),
        Equal.cong(Nat, Nat, x => Nat.add(x, r1), 0n, Nat.mul(b, 0n), Equal.sym(Nat, Nat.mul(b, 0n), 0n, nat_mul_zero_r(b))), eq)
      e2 = Equal.trans(Nat, Nat.add(Nat.mul(b, 1n+q2p), r2), Nat.add(Nat.add(b, Nat.mul(b, q2p)), r2), Nat.add(b, rhs),
        Equal.cong(Nat, Nat, x => Nat.add(x, r2), Nat.mul(b, 1n+q2p), Nat.add(b, Nat.mul(b, q2p)), nat_mul_succ_r(b, q2p)),
        nat_add_assoc(b, Nat.mul(b, q2p), r2))
      e3 = Equal.trans(Nat, r1, Nat.add(Nat.mul(b, 1n+q2p), r2), Nat.add(b, rhs), e1, e2)
      hbad = Equal.trans(Bool, Nat.is_lt(Nat.add(b, rhs), b), Nat.is_lt(r1, b), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(x, b), Nat.add(b, rhs), r1, Equal.sym(Nat, r1, Nat.add(b, rhs), e3)), h1)
      Empty.absurd({0n == 1n+q2p : Nat}, nat_lt_add_absurd(b, rhs, hbad))
    case 1n+q1p 0n:
      +lhs = Nat.add(Nat.mul(b, q1p), r1)
      e1 = Equal.trans(Nat, r2, Nat.add(Nat.mul(b, 0n), r2), Nat.add(Nat.mul(b, 1n+q1p), r1),
        Equal.cong(Nat, Nat, x => Nat.add(x, r2), 0n, Nat.mul(b, 0n), Equal.sym(Nat, Nat.mul(b, 0n), 0n, nat_mul_zero_r(b))),
        Equal.sym(Nat, Nat.add(Nat.mul(b, 1n+q1p), r1), Nat.add(Nat.mul(b, 0n), r2), eq))
      e2 = Equal.trans(Nat, Nat.add(Nat.mul(b, 1n+q1p), r1), Nat.add(Nat.add(b, Nat.mul(b, q1p)), r1), Nat.add(b, lhs),
        Equal.cong(Nat, Nat, x => Nat.add(x, r1), Nat.mul(b, 1n+q1p), Nat.add(b, Nat.mul(b, q1p)), nat_mul_succ_r(b, q1p)),
        nat_add_assoc(b, Nat.mul(b, q1p), r1))
      e3 = Equal.trans(Nat, r2, Nat.add(Nat.mul(b, 1n+q1p), r1), Nat.add(b, lhs), e1, e2)
      hbad = Equal.trans(Bool, Nat.is_lt(Nat.add(b, lhs), b), Nat.is_lt(r2, b), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(x, b), Nat.add(b, lhs), r2, Equal.sym(Nat, r2, Nat.add(b, lhs), e3)), h2)
      Empty.absurd({1n+q1p == 0n : Nat}, nat_lt_add_absurd(b, lhs, hbad))
    case 1n+q1p 1n+q2p:
      eL = Equal.trans(Nat, Nat.add(b, Nat.add(Nat.mul(b, q1p), r1)), Nat.add(Nat.add(b, Nat.mul(b, q1p)), r1), Nat.add(Nat.mul(b, 1n+q1p), r1),
        Equal.sym(Nat, Nat.add(Nat.add(b, Nat.mul(b, q1p)), r1), Nat.add(b, Nat.add(Nat.mul(b, q1p), r1)), nat_add_assoc(b, Nat.mul(b, q1p), r1)),
        Equal.cong(Nat, Nat, x => Nat.add(x, r1), Nat.add(b, Nat.mul(b, q1p)), Nat.mul(b, 1n+q1p),
          Equal.sym(Nat, Nat.mul(b, 1n+q1p), Nat.add(b, Nat.mul(b, q1p)), nat_mul_succ_r(b, q1p))))
      eR = Equal.trans(Nat, Nat.add(Nat.mul(b, 1n+q2p), r2), Nat.add(Nat.add(b, Nat.mul(b, q2p)), r2), Nat.add(b, Nat.add(Nat.mul(b, q2p), r2)),
        Equal.cong(Nat, Nat, x => Nat.add(x, r2), Nat.mul(b, 1n+q2p), Nat.add(b, Nat.mul(b, q2p)), nat_mul_succ_r(b, q2p)),
        nat_add_assoc(b, Nat.mul(b, q2p), r2))
      ec = nat_add_cancel_l(b, Nat.add(Nat.mul(b, q1p), r1), Nat.add(Nat.mul(b, q2p), r2),
        Equal.trans(Nat, Nat.add(b, Nat.add(Nat.mul(b, q1p), r1)), Nat.add(Nat.mul(b, 1n+q2p), r2), Nat.add(b, Nat.add(Nat.mul(b, q2p), r2)),
          Equal.trans(Nat, Nat.add(b, Nat.add(Nat.mul(b, q1p), r1)), Nat.add(Nat.mul(b, 1n+q1p), r1), Nat.add(Nat.mul(b, 1n+q2p), r2), eL, eq), eR))
      Equal.cong(Nat, Nat, k => 1n+k, q1p, q2p, nat_divmod_unique_q(b, q1p, r1, q2p, r2, h1, h2, ec))

law nat_divmod_unique_r:
  for +b: Nat
  for +q1: Nat
  for +r1: Nat
  for +q2: Nat
  for +r2: Nat
  for h1: {Nat.is_lt(r1, b) == True{} : Bool}
  for h2: {Nat.is_lt(r2, b) == True{} : Bool}
  for +eq: {Nat.add(Nat.mul(b, q1), r1) == Nat.add(Nat.mul(b, q2), r2) : Nat}
  {r1 == r2 : Nat}
def nat_divmod_unique_r(b, q1, r1, q2, r2, h1, h2, eq):
  hq = nat_divmod_unique_q(b, q1, r1, q2, r2, h1, h2, eq)
  e2 = Equal.trans(Nat, Nat.add(Nat.mul(b, q1), r1), Nat.add(Nat.mul(b, q2), r2), Nat.add(Nat.mul(b, q1), r2),
    eq, Equal.cong(Nat, Nat, q => Nat.add(Nat.mul(b, q), r2), q2, q1, Equal.sym(Nat, q1, q2, hq)))
  nat_add_cancel_l(Nat.mul(b, q1), r1, r2, e2)

type NatDivOk<-a: Nat, -b: Nat, -qr: Nat & Nat> is Data:
  NatDivOk{
    eq: {Nat.add(Nat.mul(b, Nat.div.go(qr)), Nat.mod.go(qr)) == a : Nat},
    lt: {Nat.is_lt(Nat.mod.go(qr), b) == True{} : Bool}
  }

def NatDivOk.eq(-a: Nat, -b: Nat, -qr: Nat & Nat, h: NatDivOk<a, b, qr>) -> {Nat.add(Nat.mul(b, Nat.div.go(qr)), Nat.mod.go(qr)) == a : Nat}:
  match h:
    case NatDivOk{heq, _}: heq

def NatDivOk.lt(-a: Nat, -b: Nat, -qr: Nat & Nat, h: NatDivOk<a, b, qr>) -> {Nat.is_lt(Nat.mod.go(qr), b) == True{} : Bool}:
  match h:
    case NatDivOk{_, hlt}: hlt

law nat_lt_add_r:
  for +r: Nat
  for +m: Nat
  {Nat.is_lt(r, 1n+Nat.add(m, r)) == True{} : Bool}
def nat_lt_add_r(r, m):
  match r:
    case 0n: {==}
    case 1n+rp:
      %Equal.sym(Nat, Nat.add(m, 1n+rp), 1n+Nat.add(m, rp), nat_add_succ(m, rp)) : {Nat.is_lt(1n+rp, 1n+_) == True{} : Bool}
      nat_lt_add_r(rp, m)

law nat_divmod_go_ok:
  for +n: Nat
  for +m: Nat
  for +d: Nat
  for +r: Nat
  NatDivOk<Nat.add(Nat.mul(1n+Nat.add(m, r), d), Nat.add(r, n)), 1n+Nat.add(m, r), Nat.divmod.go(n, m, d, r)>
def nat_divmod_go_ok(n, m, d, r):
  match n:
    case 0n:
      +b = {1n+Nat.add(m, r) : Nat}
      e0 = Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(b, d), x), r, Nat.add(r, 0n), Equal.sym(Nat, Nat.add(r, 0n), r, nat_add_zero(r)))
      NatDivOk{e0, nat_lt_add_r(r, m)}
    case 1n+np:
      match m:
        case 0n:
          +ih = nat_divmod_go_ok(np, r, 1n+d, 0n)
          +eb = Equal.cong(Nat, Nat, x => 1n+x, r, Nat.add(r, 0n), Equal.sym(Nat, Nat.add(r, 0n), r, nat_add_zero(r)))
          +e_lhs = Equal.trans(Nat, Nat.add(Nat.mul(1n+Nat.add(r, 0n), 1n+d), np),
            Nat.add(Nat.mul(1n+r, 1n+d), np), Nat.add(Nat.mul(1n+r, d), Nat.add(r, 1n+np)),
            Equal.cong(Nat, Nat, b => Nat.add(Nat.mul(b, 1n+d), np), 1n+Nat.add(r, 0n), 1n+r, Equal.sym(Nat, 1n+r, 1n+Nat.add(r, 0n), eb)),
            Equal.trans(Nat, Nat.add(Nat.mul(1n+r, 1n+d), np), Nat.add(Nat.add(Nat.mul(1n+r, d), 1n+r), np),
              Nat.add(Nat.mul(1n+r, d), Nat.add(r, 1n+np)),
              Equal.cong(Nat, Nat, x => Nat.add(x, np), Nat.mul(1n+r, 1n+d), Nat.add(Nat.mul(1n+r, d), 1n+r),
                Equal.trans(Nat, Nat.mul(1n+r, 1n+d), Nat.add(1n+r, Nat.mul(1n+r, d)), Nat.add(Nat.mul(1n+r, d), 1n+r),
                  nat_mul_succ_r(1n+r, d), nat_add_comm(1n+r, Nat.mul(1n+r, d)))),
              Equal.trans(Nat, Nat.add(Nat.add(Nat.mul(1n+r, d), 1n+r), np), Nat.add(Nat.mul(1n+r, d), 1n+Nat.add(r, np)),
                Nat.add(Nat.mul(1n+r, d), Nat.add(r, 1n+np)),
                nat_add_assoc(Nat.mul(1n+r, d), 1n+r, np),
                Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(1n+r, d), x), 1n+Nat.add(r, np), Nat.add(r, 1n+np),
                  Equal.sym(Nat, Nat.add(r, 1n+np), 1n+Nat.add(r, np), nat_add_succ(r, np))))))
          -qr = Nat.divmod.go(np, r, 1n+d, 0n)
          heq = NatDivOk.eq(Nat.add(Nat.mul(1n+Nat.add(r, 0n), 1n+d), np), 1n+Nat.add(r, 0n), qr, ih)
          hlt = NatDivOk.lt(Nat.add(Nat.mul(1n+Nat.add(r, 0n), 1n+d), np), 1n+Nat.add(r, 0n), qr, ih)
          eq_final = Equal.trans(Nat, Nat.add(Nat.mul(1n+r, Nat.div.go(qr)), Nat.mod.go(qr)),
            Nat.add(Nat.mul(1n+Nat.add(r, 0n), Nat.div.go(qr)), Nat.mod.go(qr)),
            Nat.add(Nat.mul(1n+r, d), Nat.add(r, 1n+np)),
            Equal.cong(Nat, Nat, b => Nat.add(Nat.mul(b, Nat.div.go(qr)), Nat.mod.go(qr)), 1n+r, 1n+Nat.add(r, 0n), eb),
            Equal.trans(Nat, Nat.add(Nat.mul(1n+Nat.add(r, 0n), Nat.div.go(qr)), Nat.mod.go(qr)),
              Nat.add(Nat.mul(1n+Nat.add(r, 0n), 1n+d), np), Nat.add(Nat.mul(1n+r, d), Nat.add(r, 1n+np)), heq, e_lhs))
          lt_final = Equal.trans(Bool, Nat.is_lt(Nat.mod.go(qr), 1n+r), Nat.is_lt(Nat.mod.go(qr), 1n+Nat.add(r, 0n)), True{},
            Equal.cong(Nat, Bool, b => Nat.is_lt(Nat.mod.go(qr), b), 1n+r, 1n+Nat.add(r, 0n), eb), hlt)
          NatDivOk{eq_final, lt_final}
        case 1n+mp:
          +ih = nat_divmod_go_ok(np, mp, d, 1n+r)
          +eb = Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.add(mp, r), Nat.add(mp, 1n+r),
            Equal.sym(Nat, Nat.add(mp, 1n+r), 1n+Nat.add(mp, r), nat_add_succ(mp, r)))
          +er = nat_add_succ(r, np)
          -qr = Nat.divmod.go(np, mp, d, 1n+r)
          heq = NatDivOk.eq(Nat.add(Nat.mul(1n+Nat.add(mp, 1n+r), d), 1n+Nat.add(r, np)), 1n+Nat.add(mp, 1n+r), qr, ih)
          hlt = NatDivOk.lt(Nat.add(Nat.mul(1n+Nat.add(mp, 1n+r), d), 1n+Nat.add(r, np)), 1n+Nat.add(mp, 1n+r), qr, ih)
          eq_final = Equal.trans(Nat, Nat.add(Nat.mul(2n+Nat.add(mp, r), Nat.div.go(qr)), Nat.mod.go(qr)),
            Nat.add(Nat.mul(1n+Nat.add(mp, 1n+r), Nat.div.go(qr)), Nat.mod.go(qr)),
            Nat.add(Nat.mul(2n+Nat.add(mp, r), d), Nat.add(r, 1n+np)),
            Equal.cong(Nat, Nat, b => Nat.add(Nat.mul(b, Nat.div.go(qr)), Nat.mod.go(qr)), 2n+Nat.add(mp, r), 1n+Nat.add(mp, 1n+r), eb),
            Equal.trans(Nat, Nat.add(Nat.mul(1n+Nat.add(mp, 1n+r), Nat.div.go(qr)), Nat.mod.go(qr)),
              Nat.add(Nat.mul(1n+Nat.add(mp, 1n+r), d), 1n+Nat.add(r, np)),
              Nat.add(Nat.mul(2n+Nat.add(mp, r), d), Nat.add(r, 1n+np)), heq,
              Equal.trans(Nat, Nat.add(Nat.mul(1n+Nat.add(mp, 1n+r), d), 1n+Nat.add(r, np)),
                Nat.add(Nat.mul(2n+Nat.add(mp, r), d), 1n+Nat.add(r, np)),
                Nat.add(Nat.mul(2n+Nat.add(mp, r), d), Nat.add(r, 1n+np)),
                Equal.cong(Nat, Nat, b => Nat.add(Nat.mul(b, d), 1n+Nat.add(r, np)), 1n+Nat.add(mp, 1n+r), 2n+Nat.add(mp, r),
                  Equal.sym(Nat, 2n+Nat.add(mp, r), 1n+Nat.add(mp, 1n+r), eb)),
                Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(2n+Nat.add(mp, r), d), x), 1n+Nat.add(r, np), Nat.add(r, 1n+np),
                  Equal.sym(Nat, Nat.add(r, 1n+np), 1n+Nat.add(r, np), er)))))
          lt_final = Equal.trans(Bool, Nat.is_lt(Nat.mod.go(qr), 2n+Nat.add(mp, r)), Nat.is_lt(Nat.mod.go(qr), 1n+Nat.add(mp, 1n+r)), True{},
            Equal.cong(Nat, Bool, b => Nat.is_lt(Nat.mod.go(qr), b), 2n+Nat.add(mp, r), 1n+Nat.add(mp, 1n+r), eb), hlt)
          NatDivOk{eq_final, lt_final}

law nat_divmod_ok:
  for +a: Nat
  for +bp: Nat
  NatDivOk<a, 1n+bp, Nat.divmod(a, 1n+bp)>
def nat_divmod_ok(a, bp):
  +eb = Equal.cong(Nat, Nat, x => 1n+x, bp, Nat.add(bp, 0n), Equal.sym(Nat, Nat.add(bp, 0n), bp, nat_add_zero(bp)))
  +h = nat_divmod_go_ok(a, bp, 0n, 0n)
  -qr = Nat.divmod.go(a, bp, 0n, 0n)
  heq = NatDivOk.eq(Nat.add(Nat.mul(1n+Nat.add(bp, 0n), 0n), a), 1n+Nat.add(bp, 0n), qr, h)
  hlt = NatDivOk.lt(Nat.add(Nat.mul(1n+Nat.add(bp, 0n), 0n), a), 1n+Nat.add(bp, 0n), qr, h)
  eq_final = Equal.trans(Nat, Nat.add(Nat.mul(1n+bp, Nat.div.go(qr)), Nat.mod.go(qr)),
    Nat.add(Nat.mul(1n+Nat.add(bp, 0n), Nat.div.go(qr)), Nat.mod.go(qr)), a,
    Equal.cong(Nat, Nat, b => Nat.add(Nat.mul(b, Nat.div.go(qr)), Nat.mod.go(qr)), 1n+bp, 1n+Nat.add(bp, 0n), eb),
    Equal.trans(Nat, Nat.add(Nat.mul(1n+Nat.add(bp, 0n), Nat.div.go(qr)), Nat.mod.go(qr)),
      Nat.add(Nat.mul(1n+Nat.add(bp, 0n), 0n), a), a, heq,
      Equal.cong(Nat, Nat, x => Nat.add(x, a), Nat.mul(1n+Nat.add(bp, 0n), 0n), 0n, nat_mul_zero_r(1n+Nat.add(bp, 0n)))))
  lt_final = Equal.trans(Bool, Nat.is_lt(Nat.mod.go(qr), 1n+bp), Nat.is_lt(Nat.mod.go(qr), 1n+Nat.add(bp, 0n)), True{},
    Equal.cong(Nat, Bool, b => Nat.is_lt(Nat.mod.go(qr), b), 1n+bp, 1n+Nat.add(bp, 0n), eb), hlt)
  NatDivOk{eq_final, lt_final}

law pair_eta_nat:
  for p: Nat & Nat
  {p == Tuple{Nat.div.go(p), Nat.mod.go(p)} : Nat & Nat}
def pair_eta_nat(p):
  match p:
    case Tuple{_, _}: {==}

law nat_divmod_cond:
  for +a: Nat
  for +b: Nat
  {Nat.divmod(a, b) == Bool.pick(Nat & Nat, Nat.is_eq(b, 0n), Tuple{0n, a}, Tuple{Nat.div(a, b), Nat.mod(a, b)}) : Nat & Nat}
def nat_divmod_cond(a, b):
  match b:
    case 0n: {==}
    case 1n+bp: pair_eta_nat(Nat.divmod.go(a, bp, 0n, 0n))

# ============================================================
# 3. Canonicality and Bin <-> Nat roundtrips
# ============================================================

law bin_cons_canon:
  for bit: Bool
  for t: B.Bin
  for h: {B.bin_is_canon(t) == True{} : Bool}
  {B.bin_is_canon(B.bin_cons(bit, t)) == True{} : Bool}
def bin_cons_canon(bit, t, h):
  match bit t:
    case False{} B.BNil{}: {==}
    case False{} B.BCon{_, _}: h
    case True{} _: h

law bin_canon_is_canon:
  for +b: B.Bin
  {B.bin_is_canon(B.bin_canon(b)) == True{} : Bool}
def bin_canon_is_canon(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{h, t}: bin_cons_canon(h, B.bin_canon(t), bin_canon_is_canon(t))

law bin_canon_eq_self:
  for +b: B.Bin
  for h: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_canon(b) == b : B.Bin}
def bin_canon_eq_self(b, h):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, B.BNil{}}:
      Empty.absurd({B.BNil{} == B.BCon{False{}, B.BNil{}} : B.Bin}, bool_false_ne_true(h))
    case B.BCon{False{}, B.BCon{h2, t2}}:
      Equal.cong(B.Bin, B.Bin, x => B.bin_cons(False{}, x), B.bin_canon(B.BCon{h2, t2}), B.BCon{h2, t2},
        bin_canon_eq_self(B.BCon{h2, t2}, h))
    case B.BCon{True{}, t}:
      Equal.cong(B.Bin, B.Bin, x => B.BCon{True{}, x}, B.bin_canon(t), t, bin_canon_eq_self(t, h))

law bin_canon_idem:
  for +b: B.Bin
  {B.bin_canon(B.bin_canon(b)) == B.bin_canon(b) : B.Bin}
def bin_canon_idem(b):
  bin_canon_eq_self(B.bin_canon(b), bin_canon_is_canon(b))

law bin_canon_cons:
  for bit: Bool
  for t: B.Bin
  {B.bin_canon(B.bin_cons(bit, t)) == B.bin_cons(bit, B.bin_canon(t)) : B.Bin}
def bin_canon_cons(bit, t):
  match bit t:
    case False{} B.BNil{}: {==}
    case False{} B.BCon{_, _}: {==}
    case True{} _: {==}

law bin_to_nat_cons:
  for bit: Bool
  for t: B.Bin
  {B.bin_to_nat(B.bin_cons(bit, t)) == Bool.pick(Nat, bit, 1n+Nat.double(B.bin_to_nat(t)), Nat.double(B.bin_to_nat(t))) : Nat}
def bin_to_nat_cons(bit, t):
  match bit t:
    case False{} B.BNil{}: {==}
    case False{} B.BCon{_, _}: {==}
    case True{} _: {==}

law bin_to_nat_canon:
  for +b: B.Bin
  {B.bin_to_nat(B.bin_canon(b)) == B.bin_to_nat(b) : Nat}
def bin_to_nat_canon(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, t}:
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_canon(t))), Nat.double(B.bin_to_nat(B.bin_canon(t))),
        Nat.double(B.bin_to_nat(t)),
        bin_to_nat_cons(False{}, B.bin_canon(t)),
        Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(B.bin_canon(t)), B.bin_to_nat(t), bin_to_nat_canon(t)))
    case B.BCon{True{}, t}:
      Equal.cong(Nat, Nat, x => 1n+Nat.double(x), B.bin_to_nat(B.bin_canon(t)), B.bin_to_nat(t), bin_to_nat_canon(t))

law bin_to_nat_inc:
  for +b: B.Bin
  {B.bin_to_nat(B.bin_inc(b)) == 1n+B.bin_to_nat(b) : Nat}
def bin_to_nat_inc(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, _}: {==}
    case B.BCon{True{}, t}:
      Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(B.bin_inc(t)), 1n+B.bin_to_nat(t), bin_to_nat_inc(t))

law bin_to_nat_nat_to_bin:
  for +n: Nat
  {B.bin_to_nat(B.nat_to_bin(n)) == n : Nat}
def bin_to_nat_nat_to_bin(n):
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Nat, B.bin_to_nat(B.bin_inc(B.nat_to_bin(p))), 1n+B.bin_to_nat(B.nat_to_bin(p)), 1n+p,
        bin_to_nat_inc(B.nat_to_bin(p)),
        Equal.cong(Nat, Nat, x => 1n+x, B.bin_to_nat(B.nat_to_bin(p)), p, bin_to_nat_nat_to_bin(p)))

law bin_inc_cons_false:
  for b: B.Bin
  {B.bin_inc(B.bin_cons(False{}, b)) == B.BCon{True{}, b} : B.Bin}
def bin_inc_cons_false(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{_, _}: {==}

law bin_inc_cons_true:
  for b: B.Bin
  {B.bin_inc(B.BCon{True{}, b}) == B.bin_cons(False{}, B.bin_inc(b)) : B.Bin}
def bin_inc_cons_true(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, _}: {==}
    case B.BCon{True{}, _}: {==}

law nat_to_bin_double:
  for +n: Nat
  {B.nat_to_bin(Nat.double(n)) == B.bin_cons(False{}, B.nat_to_bin(n)) : B.Bin}
def nat_to_bin_double(n):
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.trans(B.Bin, B.bin_inc(B.bin_inc(B.nat_to_bin(Nat.double(p)))),
        B.bin_inc(B.bin_inc(B.bin_cons(False{}, B.nat_to_bin(p)))),
        B.bin_cons(False{}, B.bin_inc(B.nat_to_bin(p))),
        Equal.cong(B.Bin, B.Bin, x => B.bin_inc(B.bin_inc(x)), B.nat_to_bin(Nat.double(p)), B.bin_cons(False{}, B.nat_to_bin(p)), nat_to_bin_double(p)),
        Equal.trans(B.Bin, B.bin_inc(B.bin_inc(B.bin_cons(False{}, B.nat_to_bin(p)))),
          B.bin_inc(B.BCon{True{}, B.nat_to_bin(p)}),
          B.bin_cons(False{}, B.bin_inc(B.nat_to_bin(p))),
          Equal.cong(B.Bin, B.Bin, x => B.bin_inc(x), B.bin_inc(B.bin_cons(False{}, B.nat_to_bin(p))), B.BCon{True{}, B.nat_to_bin(p)}, bin_inc_cons_false(B.nat_to_bin(p))),
          bin_inc_cons_true(B.nat_to_bin(p))))

law nat_to_bin_bin_to_nat_canon:
  for +b: B.Bin
  {B.nat_to_bin(B.bin_to_nat(b)) == B.bin_canon(b) : B.Bin}
def nat_to_bin_bin_to_nat_canon(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, t}:
      Equal.trans(B.Bin, B.nat_to_bin(Nat.double(B.bin_to_nat(t))), B.bin_cons(False{}, B.nat_to_bin(B.bin_to_nat(t))),
        B.bin_cons(False{}, B.bin_canon(t)),
        nat_to_bin_double(B.bin_to_nat(t)),
        Equal.cong(B.Bin, B.Bin, x => B.bin_cons(False{}, x), B.nat_to_bin(B.bin_to_nat(t)), B.bin_canon(t), nat_to_bin_bin_to_nat_canon(t)))
    case B.BCon{True{}, t}:
      Equal.trans(B.Bin, B.bin_inc(B.nat_to_bin(Nat.double(B.bin_to_nat(t)))),
        B.bin_inc(B.bin_cons(False{}, B.nat_to_bin(B.bin_to_nat(t)))),
        B.BCon{True{}, B.bin_canon(t)},
        Equal.cong(B.Bin, B.Bin, x => B.bin_inc(x), B.nat_to_bin(Nat.double(B.bin_to_nat(t))), B.bin_cons(False{}, B.nat_to_bin(B.bin_to_nat(t))), nat_to_bin_double(B.bin_to_nat(t))),
        Equal.trans(B.Bin, B.bin_inc(B.bin_cons(False{}, B.nat_to_bin(B.bin_to_nat(t)))),
          B.BCon{True{}, B.nat_to_bin(B.bin_to_nat(t))},
          B.BCon{True{}, B.bin_canon(t)},
          bin_inc_cons_false(B.nat_to_bin(B.bin_to_nat(t))),
          Equal.cong(B.Bin, B.Bin, x => B.BCon{True{}, x}, B.nat_to_bin(B.bin_to_nat(t)), B.bin_canon(t), nat_to_bin_bin_to_nat_canon(t))))

law nat_to_bin_bin_to_nat:
  for +b: B.Bin
  for h: {B.bin_is_canon(b) == True{} : Bool}
  {B.nat_to_bin(B.bin_to_nat(b)) == b : B.Bin}
def nat_to_bin_bin_to_nat(b, h):
  Equal.trans(B.Bin, B.nat_to_bin(B.bin_to_nat(b)), B.bin_canon(b), b,
    nat_to_bin_bin_to_nat_canon(b), bin_canon_eq_self(b, h))

law bin_inc_canon:
  for +b: B.Bin
  for h: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_is_canon(B.bin_inc(b)) == True{} : Bool}
def bin_inc_canon(b, h):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, B.BNil{}}:
      Empty.absurd({True{} == True{} : Bool}, bool_false_ne_true(h))
    case B.BCon{False{}, B.BCon{_, _}}: h
    case B.BCon{True{}, t}:
      Equal.trans(Bool, B.bin_is_canon(B.BCon{False{}, B.bin_inc(t)}), B.bin_is_canon(B.bin_cons(False{}, B.bin_inc(t))), True{},
        Equal.cong(B.Bin, Bool, x => B.bin_is_canon(x), B.BCon{False{}, B.bin_inc(t)}, B.bin_cons(False{}, B.bin_inc(t)), bin_inc_cons_true(t)),
        bin_cons_canon(False{}, B.bin_inc(t), bin_inc_canon(t, h)))

law nat_to_bin_canon:
  for +n: Nat
  {B.bin_is_canon(B.nat_to_bin(n)) == True{} : Bool}
def nat_to_bin_canon(n):
  match n:
    case 0n: {==}
    case 1n+p: bin_inc_canon(B.nat_to_bin(p), nat_to_bin_canon(p))

law bin_eq_of_to_nat:
  for +a: B.Bin
  for +b: B.Bin
  for ha: {B.bin_is_canon(a) == True{} : Bool}
  for hb: {B.bin_is_canon(b) == True{} : Bool}
  for e: {B.bin_to_nat(a) == B.bin_to_nat(b) : Nat}
  {a == b : B.Bin}
def bin_eq_of_to_nat(a, b, ha, hb, e):
  Equal.trans(B.Bin, a, B.nat_to_bin(B.bin_to_nat(a)), b,
    Equal.sym(B.Bin, B.nat_to_bin(B.bin_to_nat(a)), a, nat_to_bin_bin_to_nat(a, ha)),
    Equal.trans(B.Bin, B.nat_to_bin(B.bin_to_nat(a)), B.nat_to_bin(B.bin_to_nat(b)), b,
      Equal.cong(Nat, B.Bin, k => B.nat_to_bin(k), B.bin_to_nat(a), B.bin_to_nat(b), e),
      nat_to_bin_bin_to_nat(b, hb)))

# Canonicality preservation for Bin operations
law bin_pair_con_canon:
  for sk: Bool & Bool
  for f: Bool -> B.Bin
  for hf: @k: Bool -> {B.bin_is_canon(f(k)) == True{} : Bool}
  {B.bin_is_canon(B.bin_pair_con(sk, f)) == True{} : Bool}
def bin_pair_con_canon(sk, f, hf):
  match sk:
    case Tuple{s, +k}: bin_cons_canon(s, f(k), hf(k))

law bin_bcon_canon_tail:
  for bit: Bool
  for t: B.Bin
  for h: {B.bin_is_canon(B.BCon{bit, t}) == True{} : Bool}
  {B.bin_is_canon(t) == True{} : Bool}
def bin_bcon_canon_tail(bit, t, h):
  match bit t:
    case False{} B.BNil{}: Empty.absurd({True{} == True{} : Bool}, bool_false_ne_true(h))
    case False{} B.BCon{_, _}: h
    case True{} _: h

law bin_cons_canon_bcon:
  for bit: Bool
  for t: B.Bin
  for h: {B.bin_is_canon(B.BCon{bit, t}) == True{} : Bool}
  {B.bin_is_canon(B.bin_cons(bit, t)) == True{} : Bool}
def bin_cons_canon_bcon(bit, t, h):
  match bit t:
    case False{} B.BNil{}: {==}
    case False{} B.BCon{_, _}: h
    case True{} _: h

law bin_adc_canon:
  for +a: B.Bin
  for +b: B.Bin
  for c: Bool
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  for +hb: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_is_canon(B.bin_adc(a, b, c)) == True{} : Bool}
def bin_adc_canon(a, b, c, ha, hb):
  match a b c:
    case B.BNil{} B.BNil{} False{}: {==}
    case B.BNil{} B.BNil{} True{}: {==}
    case B.BNil{} B.BCon{bb, bt} False{}: bin_cons_canon_bcon(bb, bt, hb)
    case B.BNil{} B.BCon{bb, bt} True{}: bin_inc_canon(B.BCon{bb, bt}, hb)
    case B.BCon{ab, at} B.BNil{} False{}: bin_cons_canon_bcon(ab, at, ha)
    case B.BCon{ab, at} B.BNil{} True{}: bin_inc_canon(B.BCon{ab, at}, ha)
    case B.BCon{ab, at} B.BCon{bb, bt} carry:
      +hat = bin_bcon_canon_tail(ab, at, ha)
      +hbt = bin_bcon_canon_tail(bb, bt, hb)
      bin_pair_con_canon(Bool.full_add(ab, bb, carry), k => B.bin_adc(at, bt, k), k => bin_adc_canon(at, bt, k, hat, hbt))

law bin_add_canon:
  for +a: B.Bin
  for +b: B.Bin
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  for +hb: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_is_canon(B.bin_add(a, b)) == True{} : Bool}
def bin_add_canon(a, b, ha, hb):
  bin_adc_canon(a, b, False{}, ha, hb)

law bin_sbb_canon:
  for +a: B.Bin
  for +b: B.Bin
  for c: Bool
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  {B.bin_is_canon(B.bin_sbb(a, b, c)) == True{} : Bool}
def bin_sbb_canon(a, b, c, ha):
  match a b c:
    case B.BNil{} _ _: {==}
    case B.BCon{ab, at} B.BNil{} True{}: bin_cons_canon_bcon(ab, at, ha)
    case B.BCon{ab, at} B.BNil{} False{}:
      +hat = bin_bcon_canon_tail(ab, at, ha)
      bin_pair_con_canon(Bool.full_add(ab, True{}, False{}), k => B.bin_sbb(at, B.BNil{}, k), k => bin_sbb_canon(at, B.BNil{}, k, hat))
    case B.BCon{ab, at} B.BCon{bb, bt} carry:
      +hat = bin_bcon_canon_tail(ab, at, ha)
      bin_pair_con_canon(Bool.full_add(ab, Bool.not(bb), carry), k => B.bin_sbb(at, bt, k), k => bin_sbb_canon(at, bt, k, hat))

law bin_sub_canon:
  for +a: B.Bin
  for +b: B.Bin
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  {B.bin_is_canon(B.bin_sub(a, b)) == True{} : Bool}
def bin_sub_canon(a, b, ha):
  bool_split(c => {B.bin_is_canon(Bool.pick(B.Bin, c, B.BNil{}, B.bin_sbb(a, b, True{}))) == True{} : Bool},
    B.bin_is_lt(a, b), {==}, bin_sbb_canon(a, b, True{}, ha))

law bin_mul_canon:
  for +a: B.Bin
  for +b: B.Bin
  for +hb: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_is_canon(B.bin_mul(a, b)) == True{} : Bool}
def bin_mul_canon(a, b, hb):
  match a:
    case B.BNil{}: {==}
    case B.BCon{False{}, at}: bin_cons_canon(False{}, B.bin_mul(at, b), bin_mul_canon(at, b, hb))
    case B.BCon{True{}, at}:
      bin_add_canon(b, B.bin_cons(False{}, B.bin_mul(at, b)), hb, bin_cons_canon(False{}, B.bin_mul(at, b), bin_mul_canon(at, b, hb)))

law bin_pow2_canon:
  for n: Nat
  {B.bin_is_canon(B.bin_pow2(n)) == True{} : Bool}
def bin_pow2_canon(n):
  match n:
    case 0n: {==}
    case 1n+p:
      match p:
        case 0n: {==}
        case 1n+q: bin_pow2_canon(1n+q)

law bin_ones_canon:
  for n: Nat
  {B.bin_is_canon(B.bin_ones(n)) == True{} : Bool}
def bin_ones_canon(n):
  match n:
    case 0n: {==}
    case 1n+p: bin_ones_canon(p)

law bin_pow_nat_canon:
  for +a: B.Bin
  for +n: Nat
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  {B.bin_is_canon(B.bin_pow_nat(a, n)) == True{} : Bool}
def bin_pow_nat_canon(a, n, ha):
  match n:
    case 0n: {==}
    case 1n+p: bin_mul_canon(a, B.bin_pow_nat(a, p), bin_pow_nat_canon(a, p, ha))

law bin_pow_canon:
  for +a: B.Bin
  for +e: B.Bin
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  {B.bin_is_canon(B.bin_pow(a, e)) == True{} : Bool}
def bin_pow_canon(a, e, ha):
  match e:
    case B.BNil{}: {==}
    case B.BCon{False{}, et}:
      +hp = bin_pow_canon(a, et, ha)
      bin_mul_canon(B.bin_pow(a, et), B.bin_pow(a, et), hp)
    case B.BCon{True{}, et}:
      +hp = bin_pow_canon(a, et, ha)
      bin_mul_canon(a, B.bin_mul(B.bin_pow(a, et), B.bin_pow(a, et)), bin_mul_canon(B.bin_pow(a, et), B.bin_pow(a, et), hp))

law bin_and_canon:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_is_canon(B.bin_and(a, b)) == True{} : Bool}
def bin_and_canon(a, b):
  match a b:
    case B.BNil{} _: {==}
    case B.BCon{_, _} B.BNil{}: {==}
    case B.BCon{ab, at} B.BCon{bb, bt}: bin_cons_canon(Bool.and(ab, bb), B.bin_and(at, bt), bin_and_canon(at, bt))

law bin_or_canon:
  for +a: B.Bin
  for +b: B.Bin
  for ha: {B.bin_is_canon(a) == True{} : Bool}
  for hb: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_is_canon(B.bin_or(a, b)) == True{} : Bool}
def bin_or_canon(a, b, ha, hb):
  match a b:
    case B.BNil{} B.BNil{}: {==}
    case B.BNil{} B.BCon{_, _}: hb
    case B.BCon{_, _} B.BNil{}: ha
    case B.BCon{ab, at} B.BCon{bb, bt}:
      hat = bin_bcon_canon_tail(ab, at, ha)
      hbt = bin_bcon_canon_tail(bb, bt, hb)
      bin_cons_canon(Bool.or(ab, bb), B.bin_or(at, bt), bin_or_canon(at, bt, hat, hbt))

law bin_xor_canon:
  for +a: B.Bin
  for +b: B.Bin
  for ha: {B.bin_is_canon(a) == True{} : Bool}
  for hb: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_is_canon(B.bin_xor(a, b)) == True{} : Bool}
def bin_xor_canon(a, b, ha, hb):
  match a b:
    case B.BNil{} B.BNil{}: {==}
    case B.BNil{} B.BCon{_, _}: hb
    case B.BCon{_, _} B.BNil{}: ha
    case B.BCon{ab, at} B.BCon{bb, bt}:
      hat = bin_bcon_canon_tail(ab, at, ha)
      hbt = bin_bcon_canon_tail(bb, bt, hb)
      bin_cons_canon(Bool.xor(ab, bb), B.bin_xor(at, bt), bin_xor_canon(at, bt, hat, hbt))

law bin_shl1_canon:
  for +b: B.Bin
  for h: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_is_canon(B.bin_shl1(b)) == True{} : Bool}
def bin_shl1_canon(b, h):
  bin_cons_canon(False{}, b, h)

law bin_shr1_canon:
  for +b: B.Bin
  for h: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_is_canon(B.bin_shr1(b)) == True{} : Bool}
def bin_shr1_canon(b, h):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, B.BNil{}}: {==}
    case B.BCon{False{}, B.BCon{_, _}}: h
    case B.BCon{True{}, _}: h

law bin_shl_canon:
  for +b: B.Bin
  for +n: Nat
  for h: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_is_canon(B.bin_shl(b, n)) == True{} : Bool}
def bin_shl_canon(b, n, h):
  match n:
    case 0n: h
    case 1n+p: bin_shl1_canon(B.bin_shl(b, p), bin_shl_canon(b, p, h))

law bin_shr_canon:
  for +b: B.Bin
  for +n: Nat
  for h: {B.bin_is_canon(b) == True{} : Bool}
  {B.bin_is_canon(B.bin_shr(b, n)) == True{} : Bool}
def bin_shr_canon(b, n, h):
  match n:
    case 0n: h
    case 1n+p: bin_shr1_canon(B.bin_shr(b, p), bin_shr_canon(b, p, h))

law bin_divmod_step_canon:
  for +a0: Bool
  for +b: B.Bin
  for qr: B.Bin & B.Bin
  for +hq: {B.bin_is_canon(Pair.fst(B.Bin, B.Bin, qr)) == True{} : Bool}
  for +hr: {B.bin_is_canon(Pair.snd(B.Bin, B.Bin, qr)) == True{} : Bool}
  {B.bin_is_canon(Pair.fst(B.Bin, B.Bin, B.bin_divmod_step(a0, b, qr))) == True{} : Bool}
  & {B.bin_is_canon(Pair.snd(B.Bin, B.Bin, B.bin_divmod_step(a0, b, qr))) == True{} : Bool}
def bin_divmod_step_canon(a0, b, qr, hq, hr):
  match qr:
    case Tuple{+q, +r}:
      +s = B.bin_cons(a0, r)
      +hs = bin_cons_canon(a0, r, hr)
      bool_split(c =>
        {B.bin_is_canon(Pair.fst(B.Bin, B.Bin, Bool.pick(B.Bin & B.Bin, c, (B.BCon{True{}, q}, B.bin_sub(s, b)), (B.bin_cons(False{}, q), s)))) == True{} : Bool}
        & {B.bin_is_canon(Pair.snd(B.Bin, B.Bin, Bool.pick(B.Bin & B.Bin, c, (B.BCon{True{}, q}, B.bin_sub(s, b)), (B.bin_cons(False{}, q), s)))) == True{} : Bool},
        B.bin_is_ge(s, b),
        (hq, bin_sub_canon(s, b, hs)),
        (bin_cons_canon(False{}, q, hq), hs))

law bin_divmod_step_canon_p:
  for +a0: Bool
  for +b: B.Bin
  for qr: B.Bin & B.Bin
  for hqr: {B.bin_is_canon(Pair.fst(B.Bin, B.Bin, qr)) == True{} : Bool}
           & {B.bin_is_canon(Pair.snd(B.Bin, B.Bin, qr)) == True{} : Bool}
  {B.bin_is_canon(Pair.fst(B.Bin, B.Bin, B.bin_divmod_step(a0, b, qr))) == True{} : Bool}
  & {B.bin_is_canon(Pair.snd(B.Bin, B.Bin, B.bin_divmod_step(a0, b, qr))) == True{} : Bool}
def bin_divmod_step_canon_p(a0, b, qr, hqr):
  match hqr:
    case Tuple{hq, hr}: bin_divmod_step_canon(a0, b, qr, hq, hr)

law bin_divmod_go_canon:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_is_canon(Pair.fst(B.Bin, B.Bin, B.bin_divmod_go(a, b))) == True{} : Bool}
  & {B.bin_is_canon(Pair.snd(B.Bin, B.Bin, B.bin_divmod_go(a, b))) == True{} : Bool}
def bin_divmod_go_canon(a, b):
  match a:
    case B.BNil{}: ({==}, {==})
    case B.BCon{a0, hi}:
      bin_divmod_step_canon_p(a0, b, B.bin_divmod_go(hi, b), bin_divmod_go_canon(hi, b))

def canon_fst(-A: Type, -C: Type, p: A & C) -> A:
  match p:
    case Tuple{x, _}: x

def canon_snd(-A: Type, -C: Type, p: A & C) -> C:
  match p:
    case Tuple{_, y}: y

law bin_div_canon:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_is_canon(B.bin_div(a, b)) == True{} : Bool}
def bin_div_canon(a, b):
  hq = canon_fst({B.bin_is_canon(Pair.fst(B.Bin, B.Bin, B.bin_divmod_go(a, b))) == True{} : Bool},
    {B.bin_is_canon(Pair.snd(B.Bin, B.Bin, B.bin_divmod_go(a, b))) == True{} : Bool},
    bin_divmod_go_canon(a, b))
  bool_split(c => {B.bin_is_canon(Pair.fst(B.Bin, B.Bin, Bool.pick(B.Bin & B.Bin, c, (B.BNil{}, a), B.bin_divmod_go(a, b)))) == True{} : Bool},
    B.bin_is_zero(b), {==}, hq)

law bin_mod_canon:
  for +a: B.Bin
  for +b: B.Bin
  for +ha: {B.bin_is_canon(a) == True{} : Bool}
  {B.bin_is_canon(B.bin_mod(a, b)) == True{} : Bool}
def bin_mod_canon(a, b, ha):
  hr = canon_snd({B.bin_is_canon(Pair.fst(B.Bin, B.Bin, B.bin_divmod_go(a, b))) == True{} : Bool},
    {B.bin_is_canon(Pair.snd(B.Bin, B.Bin, B.bin_divmod_go(a, b))) == True{} : Bool},
    bin_divmod_go_canon(a, b))
  bool_split(c => {B.bin_is_canon(Pair.snd(B.Bin, B.Bin, Bool.pick(B.Bin & B.Bin, c, (B.BNil{}, a), B.bin_divmod_go(a, b)))) == True{} : Bool},
    B.bin_is_zero(b), ha, hr)

# ============================================================
# 4. Exact decimal constants (no unary expansion)
# ============================================================

law dec_pow2_32:
  {B.dec_to_bin("4294967296") == B.bin_pow2(32n) : B.Bin}
def dec_pow2_32():
  {==}

law dec_ones_32:
  {B.dec_to_bin("4294967295") == B.bin_ones(32n) : B.Bin}
def dec_ones_32():
  {==}

law dec_pow2_64:
  {B.dec_to_bin("18446744073709551616") == B.bin_pow2(64n) : B.Bin}
def dec_pow2_64():
  {==}

# ============================================================
# 5. Arithmetic and order homomorphisms (Bin <-> Nat)
# ============================================================

# --- bin_is_zero ---
law bin_is_zero_to_nat:
  for +b: B.Bin
  {B.bin_is_zero(b) == Nat.is_eq(B.bin_to_nat(b), 0n) : Bool}
def bin_is_zero_to_nat(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, t}:
      Equal.trans(Bool, B.bin_is_zero(t), Nat.is_eq(B.bin_to_nat(t), 0n), Nat.is_eq(Nat.double(B.bin_to_nat(t)), 0n),
        bin_is_zero_to_nat(t),
        Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(B.bin_to_nat(t), 0n), Nat.cmp(Nat.double(B.bin_to_nat(t)), 0n),
          Equal.sym(Cmp, Nat.cmp(Nat.double(B.bin_to_nat(t)), 0n), Nat.cmp(B.bin_to_nat(t), 0n), nat_cmp_double(B.bin_to_nat(t), 0n))))
    case B.BCon{True{}, _}: {==}

law bin_is_zero_nat:
  for +n: Nat
  {B.bin_is_zero(B.nat_to_bin(n)) == Nat.is_eq(n, 0n) : Bool}
def bin_is_zero_nat(n):
  Equal.trans(Bool, B.bin_is_zero(B.nat_to_bin(n)), Nat.is_eq(B.bin_to_nat(B.nat_to_bin(n)), 0n), Nat.is_eq(n, 0n),
    bin_is_zero_to_nat(B.nat_to_bin(n)),
    Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), B.bin_to_nat(B.nat_to_bin(n)), n, bin_to_nat_nat_to_bin(n)))

def bin_is_nil(b: B.Bin) -> Bool:
  match b:
    case B.BNil{}: True{}
    case B.BCon{_, _}: False{}

law bin_is_zero_eq_nil:
  for +b: B.Bin
  for +hc: {B.bin_is_canon(b) == True{} : Bool}
  for +hz: {B.bin_is_zero(b) == True{} : Bool}
  {b == B.BNil{} : B.Bin}
def bin_is_zero_eq_nil(b, hc, hz):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, B.BNil{}}:
      Empty.absurd({B.BCon{False{}, B.BNil{}} == B.BNil{} : B.Bin}, bool_false_ne_true(hc))
    case B.BCon{False{}, B.BCon{h2, t2}}:
      e = bin_is_zero_eq_nil(B.BCon{h2, t2}, hc, hz)
      Empty.absurd({B.BCon{False{}, B.BCon{h2, t2}} == B.BNil{} : B.Bin},
        bool_false_ne_true(Equal.cong(B.Bin, Bool, x => bin_is_nil(x), B.BCon{h2, t2}, B.BNil{}, e)))
    case B.BCon{True{}, t}:
      Empty.absurd({B.BCon{True{}, t} == B.BNil{} : B.Bin}, bool_false_ne_true(hz))

law nat_cmp_zero_l_pick:
  for n: Nat
  {Bool.pick(Cmp, Nat.is_eq(n, 0n), EQ{}, LT{}) == Nat.cmp(0n, n) : Cmp}
def nat_cmp_zero_l_pick(n):
  match n:
    case 0n: {==}
    case 1n+_: {==}

law nat_cmp_zero_r_pick:
  for n: Nat
  {Bool.pick(Cmp, Nat.is_eq(n, 0n), EQ{}, GT{}) == Nat.cmp(n, 0n) : Cmp}
def nat_cmp_zero_r_pick(n):
  match n:
    case 0n: {==}
    case 1n+_: {==}

# --- bin_cmp and order ---
law bin_cmp_nil_l_to_nat:
  for +b: B.Bin
  {B.bin_cmp(B.BNil{}, b) == Nat.cmp(0n, B.bin_to_nat(b)) : Cmp}
def bin_cmp_nil_l_to_nat(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{bb, bt}:
      +bn = B.bin_to_nat(B.BCon{bb, bt})
      Equal.trans(Cmp, Bool.pick(Cmp, B.bin_is_zero(B.BCon{bb, bt}), EQ{}, LT{}),
        Bool.pick(Cmp, Nat.is_eq(bn, 0n), EQ{}, LT{}), Nat.cmp(0n, bn),
        Equal.cong(Bool, Cmp, z => Bool.pick(Cmp, z, EQ{}, LT{}), B.bin_is_zero(B.BCon{bb, bt}), Nat.is_eq(bn, 0n),
          bin_is_zero_to_nat(B.BCon{bb, bt})),
        nat_cmp_zero_l_pick(bn))

law bin_cmp_nil_r_to_nat:
  for +a: B.Bin
  {B.bin_cmp(a, B.BNil{}) == Nat.cmp(B.bin_to_nat(a), 0n) : Cmp}
def bin_cmp_nil_r_to_nat(a):
  match a:
    case B.BNil{}: {==}
    case B.BCon{ab, at}:
      +an = B.bin_to_nat(B.BCon{ab, at})
      Equal.trans(Cmp, Bool.pick(Cmp, B.bin_is_zero(B.BCon{ab, at}), EQ{}, GT{}),
        Bool.pick(Cmp, Nat.is_eq(an, 0n), EQ{}, GT{}), Nat.cmp(an, 0n),
        Equal.cong(Bool, Cmp, z => Bool.pick(Cmp, z, EQ{}, GT{}), B.bin_is_zero(B.BCon{ab, at}), Nat.is_eq(an, 0n),
          bin_is_zero_to_nat(B.BCon{ab, at})),
        nat_cmp_zero_r_pick(an))

law cmp_fin_same:
  for b: Bool
  for c: Cmp
  {Word.cmp.fin(b, b, c) == c : Cmp}
def cmp_fin_same(b, c):
  match b c:
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

law bin_cmp_to_nat:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_cmp(a, b) == Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)) : Cmp}
def bin_cmp_to_nat(a, b):
  match a b:
    case B.BNil{} _: bin_cmp_nil_l_to_nat(b)
    case B.BCon{ab, at} B.BNil{}: bin_cmp_nil_r_to_nat(B.BCon{ab, at})
    case B.BCon{False{}, at} B.BCon{False{}, bt}:
      Equal.trans(Cmp, Word.cmp.fin(False{}, False{}, B.bin_cmp(at, bt)), B.bin_cmp(at, bt),
        Nat.cmp(Nat.double(B.bin_to_nat(at)), Nat.double(B.bin_to_nat(bt))),
        cmp_fin_same(False{}, B.bin_cmp(at, bt)),
        Equal.trans(Cmp, B.bin_cmp(at, bt), Nat.cmp(B.bin_to_nat(at), B.bin_to_nat(bt)),
          Nat.cmp(Nat.double(B.bin_to_nat(at)), Nat.double(B.bin_to_nat(bt))),
          bin_cmp_to_nat(at, bt),
          Equal.sym(Cmp, Nat.cmp(Nat.double(B.bin_to_nat(at)), Nat.double(B.bin_to_nat(bt))), Nat.cmp(B.bin_to_nat(at), B.bin_to_nat(bt)),
            nat_cmp_double(B.bin_to_nat(at), B.bin_to_nat(bt)))))
    case B.BCon{False{}, at} B.BCon{True{}, bt}:
      Equal.trans(Cmp, Word.cmp.fin(False{}, True{}, B.bin_cmp(at, bt)),
        Word.cmp.fin(False{}, True{}, Nat.cmp(B.bin_to_nat(at), B.bin_to_nat(bt))),
        Nat.cmp(Nat.double(B.bin_to_nat(at)), 1n+Nat.double(B.bin_to_nat(bt))),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(False{}, True{}, c), B.bin_cmp(at, bt), Nat.cmp(B.bin_to_nat(at), B.bin_to_nat(bt)), bin_cmp_to_nat(at, bt)),
        Equal.sym(Cmp, Nat.cmp(Nat.double(B.bin_to_nat(at)), 1n+Nat.double(B.bin_to_nat(bt))),
          Word.cmp.fin(False{}, True{}, Nat.cmp(B.bin_to_nat(at), B.bin_to_nat(bt))), nat_cmp_double_01(B.bin_to_nat(at), B.bin_to_nat(bt))))
    case B.BCon{True{}, at} B.BCon{False{}, bt}:
      Equal.trans(Cmp, Word.cmp.fin(True{}, False{}, B.bin_cmp(at, bt)),
        Word.cmp.fin(True{}, False{}, Nat.cmp(B.bin_to_nat(at), B.bin_to_nat(bt))),
        Nat.cmp(1n+Nat.double(B.bin_to_nat(at)), Nat.double(B.bin_to_nat(bt))),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(True{}, False{}, c), B.bin_cmp(at, bt), Nat.cmp(B.bin_to_nat(at), B.bin_to_nat(bt)), bin_cmp_to_nat(at, bt)),
        Equal.sym(Cmp, Nat.cmp(1n+Nat.double(B.bin_to_nat(at)), Nat.double(B.bin_to_nat(bt))),
          Word.cmp.fin(True{}, False{}, Nat.cmp(B.bin_to_nat(at), B.bin_to_nat(bt))), nat_cmp_double_10(B.bin_to_nat(at), B.bin_to_nat(bt))))
    case B.BCon{True{}, at} B.BCon{True{}, bt}:
      Equal.trans(Cmp, Word.cmp.fin(True{}, True{}, B.bin_cmp(at, bt)), B.bin_cmp(at, bt),
        Nat.cmp(Nat.double(B.bin_to_nat(at)), Nat.double(B.bin_to_nat(bt))),
        cmp_fin_same(True{}, B.bin_cmp(at, bt)),
        Equal.trans(Cmp, B.bin_cmp(at, bt), Nat.cmp(B.bin_to_nat(at), B.bin_to_nat(bt)),
          Nat.cmp(Nat.double(B.bin_to_nat(at)), Nat.double(B.bin_to_nat(bt))),
          bin_cmp_to_nat(at, bt),
          Equal.sym(Cmp, Nat.cmp(Nat.double(B.bin_to_nat(at)), Nat.double(B.bin_to_nat(bt))), Nat.cmp(B.bin_to_nat(at), B.bin_to_nat(bt)),
            nat_cmp_double(B.bin_to_nat(at), B.bin_to_nat(bt)))))

law bin_cmp_nat:
  for +a: Nat
  for +b: Nat
  {B.bin_cmp(B.nat_to_bin(a), B.nat_to_bin(b)) == Nat.cmp(a, b) : Cmp}
def bin_cmp_nat(a, b):
  Equal.trans(Cmp, B.bin_cmp(B.nat_to_bin(a), B.nat_to_bin(b)),
    Nat.cmp(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(B.nat_to_bin(b))), Nat.cmp(a, b),
    bin_cmp_to_nat(B.nat_to_bin(a), B.nat_to_bin(b)),
    Equal.trans(Cmp, Nat.cmp(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(B.nat_to_bin(b))),
      Nat.cmp(a, B.bin_to_nat(B.nat_to_bin(b))), Nat.cmp(a, b),
      Equal.cong(Nat, Cmp, x => Nat.cmp(x, B.bin_to_nat(B.nat_to_bin(b))), B.bin_to_nat(B.nat_to_bin(a)), a, bin_to_nat_nat_to_bin(a)),
      Equal.cong(Nat, Cmp, y => Nat.cmp(a, y), B.bin_to_nat(B.nat_to_bin(b)), b, bin_to_nat_nat_to_bin(b))))

law bin_is_eq_nat:
  for +a: Nat
  for +b: Nat
  {B.bin_is_eq(B.nat_to_bin(a), B.nat_to_bin(b)) == Nat.is_eq(a, b) : Bool}
def bin_is_eq_nat(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), B.bin_cmp(B.nat_to_bin(a), B.nat_to_bin(b)), Nat.cmp(a, b), bin_cmp_nat(a, b))

law bin_is_lt_nat:
  for +a: Nat
  for +b: Nat
  {B.bin_is_lt(B.nat_to_bin(a), B.nat_to_bin(b)) == Nat.is_lt(a, b) : Bool}
def bin_is_lt_nat(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), B.bin_cmp(B.nat_to_bin(a), B.nat_to_bin(b)), Nat.cmp(a, b), bin_cmp_nat(a, b))

law bin_is_le_nat:
  for +a: Nat
  for +b: Nat
  {B.bin_is_le(B.nat_to_bin(a), B.nat_to_bin(b)) == Nat.is_le(a, b) : Bool}
def bin_is_le_nat(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_le(c), B.bin_cmp(B.nat_to_bin(a), B.nat_to_bin(b)), Nat.cmp(a, b), bin_cmp_nat(a, b))

law bin_is_gt_nat:
  for +a: Nat
  for +b: Nat
  {B.bin_is_gt(B.nat_to_bin(a), B.nat_to_bin(b)) == Nat.is_gt(a, b) : Bool}
def bin_is_gt_nat(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), B.bin_cmp(B.nat_to_bin(a), B.nat_to_bin(b)), Nat.cmp(a, b), bin_cmp_nat(a, b))

law bin_is_ge_nat:
  for +a: Nat
  for +b: Nat
  {B.bin_is_ge(B.nat_to_bin(a), B.nat_to_bin(b)) == Nat.is_ge(a, b) : Bool}
def bin_is_ge_nat(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), B.bin_cmp(B.nat_to_bin(a), B.nat_to_bin(b)), Nat.cmp(a, b), bin_cmp_nat(a, b))

law bin_cmp_flip:
  for +a: B.Bin
  for +b: B.Bin
  {cmp_flip(B.bin_cmp(b, a)) == B.bin_cmp(a, b) : Cmp}
def bin_cmp_flip(a, b):
  match a b:
    case B.BNil{} B.BNil{}: {==}
    case B.BNil{} B.BCon{bh, bt}:
      bool_split(z => {cmp_flip(Bool.pick(Cmp, z, EQ{}, GT{})) == Bool.pick(Cmp, z, EQ{}, LT{}) : Cmp},
        B.bin_is_zero(B.BCon{bh, bt}), {==}, {==})
    case B.BCon{ah, at} B.BNil{}:
      bool_split(z => {cmp_flip(Bool.pick(Cmp, z, EQ{}, LT{})) == Bool.pick(Cmp, z, EQ{}, GT{}) : Cmp},
        B.bin_is_zero(B.BCon{ah, at}), {==}, {==})
    case B.BCon{ab, at} B.BCon{bb, bt}:
      %bin_cmp_flip(at, bt) : {cmp_flip(Word.cmp.fin(bb, ab, B.bin_cmp(bt, at))) == Word.cmp.fin(ab, bb, _) : Cmp}
      word_cmp_fin_flip(ab, bb, B.bin_cmp(bt, at))

law bin_is_gt_lt:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_is_gt(a, b) == B.bin_is_lt(b, a) : Bool}
def bin_is_gt_lt(a, b):
  %bin_cmp_flip(a, b) : {Cmp.is_gt(_) == B.bin_is_lt(b, a) : Bool}
  cmp_is_gt_flip(B.bin_cmp(b, a))

law bin_is_ge_le:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_is_ge(a, b) == B.bin_is_le(b, a) : Bool}
def bin_is_ge_le(a, b):
  %bin_cmp_flip(a, b) : {Cmp.is_ge(_) == B.bin_is_le(b, a) : Bool}
  cmp_is_ge_flip(B.bin_cmp(b, a))

law bin_min_nat:
  for +a: Nat
  for +b: Nat
  {B.nat_to_bin(Nat.min(a, b)) == B.bin_min(B.nat_to_bin(a), B.nat_to_bin(b)) : B.Bin}
def bin_min_nat(a, b):
  Equal.trans(B.Bin, B.nat_to_bin(Nat.min(a, b)), B.nat_to_bin(Bool.pick(Nat, Nat.is_le(a, b), a, b)),
    B.bin_min(B.nat_to_bin(a), B.nat_to_bin(b)),
    Equal.cong(Nat, B.Bin, k => B.nat_to_bin(k), Nat.min(a, b), Bool.pick(Nat, Nat.is_le(a, b), a, b), nat_min_pick(a, b)),
    Equal.trans(B.Bin, B.nat_to_bin(Bool.pick(Nat, Nat.is_le(a, b), a, b)),
      Bool.pick(B.Bin, Nat.is_le(a, b), B.nat_to_bin(a), B.nat_to_bin(b)),
      B.bin_min(B.nat_to_bin(a), B.nat_to_bin(b)),
      bool_pick_cong(Nat, B.Bin, k => B.nat_to_bin(k), Nat.is_le(a, b), a, b),
      Equal.cong(Bool, B.Bin, c => Bool.pick(B.Bin, c, B.nat_to_bin(a), B.nat_to_bin(b)),
        Nat.is_le(a, b), B.bin_is_le(B.nat_to_bin(a), B.nat_to_bin(b)),
        Equal.sym(Bool, B.bin_is_le(B.nat_to_bin(a), B.nat_to_bin(b)), Nat.is_le(a, b), bin_is_le_nat(a, b)))))

law bin_max_nat:
  for +a: Nat
  for +b: Nat
  {B.nat_to_bin(Nat.max(a, b)) == B.bin_max(B.nat_to_bin(a), B.nat_to_bin(b)) : B.Bin}
def bin_max_nat(a, b):
  Equal.trans(B.Bin, B.nat_to_bin(Nat.max(a, b)), B.nat_to_bin(Bool.pick(Nat, Nat.is_le(a, b), b, a)),
    B.bin_max(B.nat_to_bin(a), B.nat_to_bin(b)),
    Equal.cong(Nat, B.Bin, k => B.nat_to_bin(k), Nat.max(a, b), Bool.pick(Nat, Nat.is_le(a, b), b, a), nat_max_pick(a, b)),
    Equal.trans(B.Bin, B.nat_to_bin(Bool.pick(Nat, Nat.is_le(a, b), b, a)),
      Bool.pick(B.Bin, Nat.is_le(a, b), B.nat_to_bin(b), B.nat_to_bin(a)),
      B.bin_max(B.nat_to_bin(a), B.nat_to_bin(b)),
      bool_pick_cong(Nat, B.Bin, k => B.nat_to_bin(k), Nat.is_le(a, b), b, a),
      Equal.cong(Bool, B.Bin, c => Bool.pick(B.Bin, c, B.nat_to_bin(b), B.nat_to_bin(a)),
        Nat.is_le(a, b), B.bin_is_le(B.nat_to_bin(a), B.nat_to_bin(b)),
        Equal.sym(Bool, B.bin_is_le(B.nat_to_bin(a), B.nat_to_bin(b)), Nat.is_le(a, b), bin_is_le_nat(a, b)))))

# --- bin_add ---
law bin_adc_step_to_nat:
  for +an: Nat
  for +bn: Nat
  for ab: Bool
  for bb: Bool
  for c: Bool
  for f: Bool -> B.Bin
  for ih: @k: Bool -> {B.bin_to_nat(f(k)) == Nat.add(bool_nat(k), Nat.add(an, bn)) : Nat}
  {B.bin_to_nat(B.bin_pair_con(Bool.full_add(ab, bb, c), f)) ==
   Nat.add(bool_nat(c), Nat.add(Nat.add(bool_nat(ab), Nat.double(an)), Nat.add(bool_nat(bb), Nat.double(bn)))) : Nat}
def bin_adc_step_to_nat(an, bn, ab, bb, c, f, ih):
  match ab bb c:
    case False{} False{} False{}:
      +da = Nat.double(an); +db = Nat.double(bn); +dab = Nat.double(Nat.add(an, bn))
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, f(False{}))), Nat.double(B.bin_to_nat(f(False{}))), Nat.add(da, db),
        bin_to_nat_cons(False{}, f(False{})),
        Equal.trans(Nat, Nat.double(B.bin_to_nat(f(False{}))), dab, Nat.add(da, db),
          Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(f(False{})), Nat.add(an, bn), ih(False{})), nat_double_add(an, bn)))
    case False{} False{} True{}:
      +da = Nat.double(an); +db = Nat.double(bn); +dab = Nat.double(Nat.add(an, bn))
      Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(f(False{}))), 1n+dab, 1n+Nat.add(da, db),
        Equal.cong(Nat, Nat, x => 1n+Nat.double(x), B.bin_to_nat(f(False{})), Nat.add(an, bn), ih(False{})),
        Equal.cong(Nat, Nat, x => 1n+x, dab, Nat.add(da, db), nat_double_add(an, bn)))
    case False{} True{} False{}:
      +da = Nat.double(an); +db = Nat.double(bn); +dab = Nat.double(Nat.add(an, bn))
      Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(f(False{}))), 1n+Nat.add(da, db), Nat.add(da, 1n+db),
        Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(f(False{}))), 1n+dab, 1n+Nat.add(da, db),
          Equal.cong(Nat, Nat, x => 1n+Nat.double(x), B.bin_to_nat(f(False{})), Nat.add(an, bn), ih(False{})),
          Equal.cong(Nat, Nat, x => 1n+x, dab, Nat.add(da, db), nat_double_add(an, bn))),
        Equal.sym(Nat, Nat.add(da, 1n+db), 1n+Nat.add(da, db), nat_add_succ(da, db)))
    case False{} True{} True{}:
      +da = Nat.double(an); +db = Nat.double(bn); +dab = Nat.double(Nat.add(an, bn))
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, f(True{}))), 2n+Nat.add(da, db), 1n+Nat.add(da, 1n+db),
        Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, f(True{}))), Nat.double(B.bin_to_nat(f(True{}))), 2n+Nat.add(da, db),
          bin_to_nat_cons(False{}, f(True{})),
          Equal.trans(Nat, Nat.double(B.bin_to_nat(f(True{}))), 2n+dab, 2n+Nat.add(da, db),
            Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(f(True{})), 1n+Nat.add(an, bn), ih(True{})),
            Equal.cong(Nat, Nat, x => 2n+x, dab, Nat.add(da, db), nat_double_add(an, bn)))),
        Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.add(da, db), Nat.add(da, 1n+db),
          Equal.sym(Nat, Nat.add(da, 1n+db), 1n+Nat.add(da, db), nat_add_succ(da, db))))
    case True{} False{} False{}:
      +da = Nat.double(an); +db = Nat.double(bn); +dab = Nat.double(Nat.add(an, bn))
      Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(f(False{}))), 1n+dab, 1n+Nat.add(da, db),
        Equal.cong(Nat, Nat, x => 1n+Nat.double(x), B.bin_to_nat(f(False{})), Nat.add(an, bn), ih(False{})),
        Equal.cong(Nat, Nat, x => 1n+x, dab, Nat.add(da, db), nat_double_add(an, bn)))
    case True{} False{} True{}:
      +da = Nat.double(an); +db = Nat.double(bn); +dab = Nat.double(Nat.add(an, bn))
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, f(True{}))), Nat.double(B.bin_to_nat(f(True{}))), 2n+Nat.add(da, db),
        bin_to_nat_cons(False{}, f(True{})),
        Equal.trans(Nat, Nat.double(B.bin_to_nat(f(True{}))), 2n+dab, 2n+Nat.add(da, db),
          Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(f(True{})), 1n+Nat.add(an, bn), ih(True{})),
          Equal.cong(Nat, Nat, x => 2n+x, dab, Nat.add(da, db), nat_double_add(an, bn))))
    case True{} True{} False{}:
      +da = Nat.double(an); +db = Nat.double(bn); +dab = Nat.double(Nat.add(an, bn))
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, f(True{}))), 2n+Nat.add(da, db), 1n+Nat.add(da, 1n+db),
        Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, f(True{}))), Nat.double(B.bin_to_nat(f(True{}))), 2n+Nat.add(da, db),
          bin_to_nat_cons(False{}, f(True{})),
          Equal.trans(Nat, Nat.double(B.bin_to_nat(f(True{}))), 2n+dab, 2n+Nat.add(da, db),
            Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(f(True{})), 1n+Nat.add(an, bn), ih(True{})),
            Equal.cong(Nat, Nat, x => 2n+x, dab, Nat.add(da, db), nat_double_add(an, bn)))),
        Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.add(da, db), Nat.add(da, 1n+db),
          Equal.sym(Nat, Nat.add(da, 1n+db), 1n+Nat.add(da, db), nat_add_succ(da, db))))
    case True{} True{} True{}:
      +da = Nat.double(an); +db = Nat.double(bn); +dab = Nat.double(Nat.add(an, bn))
      Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(f(True{}))), 3n+Nat.add(da, db), 2n+Nat.add(da, 1n+db),
        Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(f(True{}))), 3n+dab, 3n+Nat.add(da, db),
          Equal.cong(Nat, Nat, x => 1n+Nat.double(x), B.bin_to_nat(f(True{})), 1n+Nat.add(an, bn), ih(True{})),
          Equal.cong(Nat, Nat, x => 3n+x, dab, Nat.add(da, db), nat_double_add(an, bn))),
        Equal.cong(Nat, Nat, x => 2n+x, 1n+Nat.add(da, db), Nat.add(da, 1n+db),
          Equal.sym(Nat, Nat.add(da, 1n+db), 1n+Nat.add(da, db), nat_add_succ(da, db))))

law bin_to_nat_bcon:
  for b: Bool
  for t: B.Bin
  {B.bin_to_nat(B.BCon{b, t}) == Nat.add(bool_nat(b), Nat.double(B.bin_to_nat(t))) : Nat}
def bin_to_nat_bcon(b, t):
  match b:
    case False{}: {==}
    case True{}: {==}

law bin_cons_to_nat_bcon:
  for bit: Bool
  for t: B.Bin
  {B.bin_to_nat(B.bin_cons(bit, t)) == B.bin_to_nat(B.BCon{bit, t}) : Nat}
def bin_cons_to_nat_bcon(bit, t):
  match bit t:
    case False{} B.BNil{}: {==}
    case False{} B.BCon{_, _}: {==}
    case True{} _: {==}

law bin_to_nat_adc:
  for +a: B.Bin
  for +b: B.Bin
  for c: Bool
  {B.bin_to_nat(B.bin_adc(a, b, c)) == Nat.add(bool_nat(c), Nat.add(B.bin_to_nat(a), B.bin_to_nat(b))) : Nat}
def bin_to_nat_adc(a, b, c):
  match a b c:
    case B.BNil{} B.BNil{} False{}: {==}
    case B.BNil{} B.BNil{} True{}: {==}
    case B.BNil{} B.BCon{bb, bt} False{}:
      bin_cons_to_nat_bcon(bb, bt)
    case B.BNil{} B.BCon{bb, bt} True{}:
      bin_to_nat_inc(B.BCon{bb, bt})
    case B.BCon{ab, at} B.BNil{} False{}:
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(ab, at)), B.bin_to_nat(B.BCon{ab, at}), Nat.add(B.bin_to_nat(B.BCon{ab, at}), 0n),
        bin_cons_to_nat_bcon(ab, at),
        Equal.sym(Nat, Nat.add(B.bin_to_nat(B.BCon{ab, at}), 0n), B.bin_to_nat(B.BCon{ab, at}), nat_add_zero(B.bin_to_nat(B.BCon{ab, at}))))
    case B.BCon{ab, at} B.BNil{} True{}:
      Equal.trans(Nat, B.bin_to_nat(B.bin_inc(B.BCon{ab, at})), 1n+B.bin_to_nat(B.BCon{ab, at}), 1n+Nat.add(B.bin_to_nat(B.BCon{ab, at}), 0n),
        bin_to_nat_inc(B.BCon{ab, at}),
        Equal.cong(Nat, Nat, x => 1n+x, B.bin_to_nat(B.BCon{ab, at}), Nat.add(B.bin_to_nat(B.BCon{ab, at}), 0n),
          Equal.sym(Nat, Nat.add(B.bin_to_nat(B.BCon{ab, at}), 0n), B.bin_to_nat(B.BCon{ab, at}), nat_add_zero(B.bin_to_nat(B.BCon{ab, at})))))
    case B.BCon{ab, at} B.BCon{bb, bt} carry:
      Equal.trans(Nat, B.bin_to_nat(B.bin_pair_con(Bool.full_add(ab, bb, carry), k => B.bin_adc(at, bt, k))),
        Nat.add(bool_nat(carry), Nat.add(Nat.add(bool_nat(ab), Nat.double(B.bin_to_nat(at))), Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt))))),
        Nat.add(bool_nat(carry), Nat.add(B.bin_to_nat(B.BCon{ab, at}), B.bin_to_nat(B.BCon{bb, bt}))),
        bin_adc_step_to_nat(B.bin_to_nat(at), B.bin_to_nat(bt), ab, bb, carry, k => B.bin_adc(at, bt, k), k => bin_to_nat_adc(at, bt, k)),
        Equal.cong(Nat, Nat, x => Nat.add(bool_nat(carry), x),
          Nat.add(Nat.add(bool_nat(ab), Nat.double(B.bin_to_nat(at))), Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt)))),
          Nat.add(B.bin_to_nat(B.BCon{ab, at}), B.bin_to_nat(B.BCon{bb, bt})),
          Equal.trans(Nat,
            Nat.add(Nat.add(bool_nat(ab), Nat.double(B.bin_to_nat(at))), Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt)))),
            Nat.add(B.bin_to_nat(B.BCon{ab, at}), Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt)))),
            Nat.add(B.bin_to_nat(B.BCon{ab, at}), B.bin_to_nat(B.BCon{bb, bt})),
            Equal.cong(Nat, Nat, x => Nat.add(x, Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt)))),
              Nat.add(bool_nat(ab), Nat.double(B.bin_to_nat(at))), B.bin_to_nat(B.BCon{ab, at}),
              Equal.sym(Nat, B.bin_to_nat(B.BCon{ab, at}), Nat.add(bool_nat(ab), Nat.double(B.bin_to_nat(at))), bin_to_nat_bcon(ab, at))),
            Equal.cong(Nat, Nat, y => Nat.add(B.bin_to_nat(B.BCon{ab, at}), y),
              Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt))), B.bin_to_nat(B.BCon{bb, bt}),
              Equal.sym(Nat, B.bin_to_nat(B.BCon{bb, bt}), Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt))), bin_to_nat_bcon(bb, bt))))))

law bin_to_nat_add:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_add(a, b)) == Nat.add(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def bin_to_nat_add(a, b):
  bin_to_nat_adc(a, b, False{})

law bin_add_nat:
  for +a: Nat
  for +b: Nat
  {B.nat_to_bin(Nat.add(a, b)) == B.bin_add(B.nat_to_bin(a), B.nat_to_bin(b)) : B.Bin}
def bin_add_nat(a, b):
  +x = B.nat_to_bin(a)
  +y = B.nat_to_bin(b)
  bin_eq_of_to_nat(B.nat_to_bin(Nat.add(a, b)), B.bin_add(x, y),
    nat_to_bin_canon(Nat.add(a, b)), bin_add_canon(x, y, nat_to_bin_canon(a), nat_to_bin_canon(b)),
    Equal.trans(Nat, B.bin_to_nat(B.nat_to_bin(Nat.add(a, b))), Nat.add(a, b), B.bin_to_nat(B.bin_add(x, y)),
      bin_to_nat_nat_to_bin(Nat.add(a, b)),
      Equal.trans(Nat, Nat.add(a, b), Nat.add(B.bin_to_nat(x), B.bin_to_nat(y)), B.bin_to_nat(B.bin_add(x, y)),
        Equal.trans(Nat, Nat.add(a, b), Nat.add(B.bin_to_nat(x), b), Nat.add(B.bin_to_nat(x), B.bin_to_nat(y)),
          Equal.cong(Nat, Nat, k => Nat.add(k, b), a, B.bin_to_nat(x), Equal.sym(Nat, B.bin_to_nat(x), a, bin_to_nat_nat_to_bin(a))),
          Equal.cong(Nat, Nat, k => Nat.add(B.bin_to_nat(x), k), b, B.bin_to_nat(y), Equal.sym(Nat, B.bin_to_nat(y), b, bin_to_nat_nat_to_bin(b)))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_add(x, y)), Nat.add(B.bin_to_nat(x), B.bin_to_nat(y)), bin_to_nat_add(x, y)))))

# --- bin_sub ---
law nat_sub_double:
  for a: Nat
  for b: Nat
  {Nat.sub(Nat.double(a), Nat.double(b)) == Nat.double(Nat.sub(a, b)) : Nat}
def nat_sub_double(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_sub_double(ap, bp)

law nat_sub_double_10:
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_le(b, a) == True{} : Bool}
  {Nat.sub(1n+Nat.double(a), Nat.double(b)) == 1n+Nat.double(Nat.sub(a, b)) : Nat}
def nat_sub_double_10(a, b, h):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: Empty.absurd({Nat.sub(1n, 2n+Nat.double(bp)) == 1n : Nat}, bool_false_ne_true(h))
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_sub_double_10(ap, bp, h)

law nat_sub_double_01:
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_le(1n+b, a) == True{} : Bool}
  {Nat.sub(Nat.double(a), 1n+Nat.double(b)) == 1n+Nat.double(Nat.sub(a, 1n+b)) : Nat}
def nat_sub_double_01(a, b, h):
  match a b:
    case 0n _: Empty.absurd({0n == 1n : Nat}, bool_false_ne_true(h))
    case 1n+0n 0n: {==}
    case 1n+1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_sub_double_01(ap, bp, h)

law nat_le_double_cancel:
  for a: Nat
  for b: Nat
  for h: {Nat.is_le(Nat.double(b), Nat.double(a)) == True{} : Bool}
  {Nat.is_le(b, a) == True{} : Bool}
def nat_le_double_cancel(a, b, h):
  Equal.trans(Bool, Nat.is_le(b, a), Nat.is_le(Nat.double(b), Nat.double(a)), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Nat.cmp(b, a), Nat.cmp(Nat.double(b), Nat.double(a)),
      Equal.sym(Cmp, Nat.cmp(Nat.double(b), Nat.double(a)), Nat.cmp(b, a), nat_cmp_double(b, a))), h)

law nat_le_double_10_cancel:
  for a: Nat
  for b: Nat
  for h: {Nat.is_le(Nat.double(b), 1n+Nat.double(a)) == True{} : Bool}
  {Nat.is_le(b, a) == True{} : Bool}
def nat_le_double_10_cancel(a, b, h):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: Empty.absurd({False{} == True{} : Bool}, bool_false_ne_true(h))
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_le_double_10_cancel(ap, bp, h)

law nat_le_double_01_cancel:
  for a: Nat
  for b: Nat
  for h: {Nat.is_le(1n+Nat.double(b), Nat.double(a)) == True{} : Bool}
  {Nat.is_le(1n+b, a) == True{} : Bool}
def nat_le_double_01_cancel(a, b, h):
  match a b:
    case 0n _: Empty.absurd({False{} == True{} : Bool}, bool_false_ne_true(h))
    case 1n+ap 0n: nat_le_zero_l(ap)
    case 1n+ap 1n+bp: nat_le_double_01_cancel(ap, bp, h)

law nat_le_double_11_cancel:
  for a: Nat
  for b: Nat
  for h: {Nat.is_le(2n+Nat.double(b), 1n+Nat.double(a)) == True{} : Bool}
  {Nat.is_le(1n+b, a) == True{} : Bool}
def nat_le_double_11_cancel(a, b, h):
  nat_le_double_01_cancel(a, b, h)

law bin_to_nat_sbb:
  for +a: B.Bin
  for +b: B.Bin
  for c: Bool
  for h: {Nat.is_le(Nat.add(bool_nat(Bool.not(c)), B.bin_to_nat(b)), B.bin_to_nat(a)) == True{} : Bool}
  {B.bin_to_nat(B.bin_sbb(a, b, c)) == Nat.sub(B.bin_to_nat(a), Nat.add(bool_nat(Bool.not(c)), B.bin_to_nat(b))) : Nat}
def bin_to_nat_sbb(a, b, c, h):
  match a b c:
    case B.BNil{} _ False{}:
      Empty.absurd({0n == 0n : Nat}, bool_false_ne_true(h))
    case B.BNil{} _ True{}:
      {==}
    case B.BCon{ab, at} B.BNil{} True{}:
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(ab, at)),
        B.bin_to_nat(B.BCon{ab, at}),
        Nat.sub(B.bin_to_nat(B.BCon{ab, at}), 0n),
        bin_cons_to_nat_bcon(ab, at),
        Equal.sym(Nat, Nat.sub(B.bin_to_nat(B.BCon{ab, at}), 0n), B.bin_to_nat(B.BCon{ab, at}), nat_sub_zero(B.bin_to_nat(B.BCon{ab, at}))))
    case B.BCon{False{}, at} B.BNil{} False{}:
      +atn = B.bin_to_nat(at)
      +h1 = nat_le_double_01_cancel(atn, 0n, h)
      Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(B.bin_sbb(at, B.BNil{}, False{}))),
        1n+Nat.double(Nat.sub(atn, 1n)), Nat.sub(Nat.double(atn), 1n),
        Equal.cong(Nat, Nat, x => 1n+Nat.double(x), B.bin_to_nat(B.bin_sbb(at, B.BNil{}, False{})), Nat.sub(atn, 1n),
          bin_to_nat_sbb(at, B.BNil{}, False{}, h1)),
        Equal.sym(Nat, Nat.sub(Nat.double(atn), 1n), 1n+Nat.double(Nat.sub(atn, 1n)), nat_sub_double_01(atn, 0n, h1)))
    case B.BCon{True{}, at} B.BNil{} False{}:
      +atn = B.bin_to_nat(at)
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_sbb(at, B.BNil{}, True{}))),
        Nat.double(atn), Nat.sub(Nat.double(atn), 0n),
        Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_sbb(at, B.BNil{}, True{}))),
          Nat.double(B.bin_to_nat(B.bin_sbb(at, B.BNil{}, True{}))), Nat.double(atn),
          bin_to_nat_cons(False{}, B.bin_sbb(at, B.BNil{}, True{})),
          Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(B.bin_sbb(at, B.BNil{}, True{})), atn,
            Equal.trans(Nat, B.bin_to_nat(B.bin_sbb(at, B.BNil{}, True{})), Nat.sub(atn, 0n), atn,
              bin_to_nat_sbb(at, B.BNil{}, True{}, nat_le_zero_l(atn)), nat_sub_zero(atn)))),
        Equal.sym(Nat, Nat.sub(Nat.double(atn), 0n), Nat.double(atn), nat_sub_zero(Nat.double(atn))))
    case B.BCon{False{}, at} B.BCon{False{}, bt} True{}:
      +atn = B.bin_to_nat(at)
      +btn = B.bin_to_nat(bt)
      +h1 = nat_le_double_cancel(atn, btn, h)
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_sbb(at, bt, True{}))),
        Nat.double(Nat.sub(atn, btn)), Nat.sub(Nat.double(atn), Nat.double(btn)),
        Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_sbb(at, bt, True{}))),
          Nat.double(B.bin_to_nat(B.bin_sbb(at, bt, True{}))), Nat.double(Nat.sub(atn, btn)),
          bin_to_nat_cons(False{}, B.bin_sbb(at, bt, True{})),
          Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(B.bin_sbb(at, bt, True{})), Nat.sub(atn, btn), bin_to_nat_sbb(at, bt, True{}, h1))),
        Equal.sym(Nat, Nat.sub(Nat.double(atn), Nat.double(btn)), Nat.double(Nat.sub(atn, btn)), nat_sub_double(atn, btn)))
    case B.BCon{False{}, at} B.BCon{False{}, bt} False{}:
      +atn = B.bin_to_nat(at)
      +btn = B.bin_to_nat(bt)
      +h1 = nat_le_double_01_cancel(atn, btn, h)
      Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(B.bin_sbb(at, bt, False{}))),
        1n+Nat.double(Nat.sub(atn, 1n+btn)), Nat.sub(Nat.double(atn), 1n+Nat.double(btn)),
        Equal.cong(Nat, Nat, x => 1n+Nat.double(x), B.bin_to_nat(B.bin_sbb(at, bt, False{})), Nat.sub(atn, 1n+btn), bin_to_nat_sbb(at, bt, False{}, h1)),
        Equal.sym(Nat, Nat.sub(Nat.double(atn), 1n+Nat.double(btn)), 1n+Nat.double(Nat.sub(atn, 1n+btn)), nat_sub_double_01(atn, btn, h1)))
    case B.BCon{False{}, at} B.BCon{True{}, bt} True{}:
      +atn = B.bin_to_nat(at)
      +btn = B.bin_to_nat(bt)
      +h1 = nat_le_double_01_cancel(atn, btn, h)
      Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(B.bin_sbb(at, bt, False{}))),
        1n+Nat.double(Nat.sub(atn, 1n+btn)), Nat.sub(Nat.double(atn), 1n+Nat.double(btn)),
        Equal.cong(Nat, Nat, x => 1n+Nat.double(x), B.bin_to_nat(B.bin_sbb(at, bt, False{})), Nat.sub(atn, 1n+btn), bin_to_nat_sbb(at, bt, False{}, h1)),
        Equal.sym(Nat, Nat.sub(Nat.double(atn), 1n+Nat.double(btn)), 1n+Nat.double(Nat.sub(atn, 1n+btn)), nat_sub_double_01(atn, btn, h1)))
    case B.BCon{False{}, at} B.BCon{True{}, bt} False{}:
      +atn = B.bin_to_nat(at)
      +btn = B.bin_to_nat(bt)
      +h1 = nat_le_double_cancel(atn, 1n+btn, h)
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_sbb(at, bt, False{}))),
        Nat.double(Nat.sub(atn, 1n+btn)), Nat.sub(Nat.double(atn), Nat.double(1n+btn)),
        Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_sbb(at, bt, False{}))),
          Nat.double(B.bin_to_nat(B.bin_sbb(at, bt, False{}))), Nat.double(Nat.sub(atn, 1n+btn)),
          bin_to_nat_cons(False{}, B.bin_sbb(at, bt, False{})),
          Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(B.bin_sbb(at, bt, False{})), Nat.sub(atn, 1n+btn), bin_to_nat_sbb(at, bt, False{}, h1))),
        Equal.sym(Nat, Nat.sub(Nat.double(atn), Nat.double(1n+btn)), Nat.double(Nat.sub(atn, 1n+btn)), nat_sub_double(atn, 1n+btn)))
    case B.BCon{True{}, at} B.BCon{False{}, bt} True{}:
      +atn = B.bin_to_nat(at)
      +btn = B.bin_to_nat(bt)
      +h1 = nat_le_double_10_cancel(atn, btn, h)
      Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(B.bin_sbb(at, bt, True{}))),
        1n+Nat.double(Nat.sub(atn, btn)), Nat.sub(1n+Nat.double(atn), Nat.double(btn)),
        Equal.cong(Nat, Nat, x => 1n+Nat.double(x), B.bin_to_nat(B.bin_sbb(at, bt, True{})), Nat.sub(atn, btn), bin_to_nat_sbb(at, bt, True{}, h1)),
        Equal.sym(Nat, Nat.sub(1n+Nat.double(atn), Nat.double(btn)), 1n+Nat.double(Nat.sub(atn, btn)), nat_sub_double_10(atn, btn, h1)))
    case B.BCon{True{}, at} B.BCon{False{}, bt} False{}:
      +atn = B.bin_to_nat(at)
      +btn = B.bin_to_nat(bt)
      +h1 = nat_le_double_cancel(atn, btn, h)
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_sbb(at, bt, True{}))),
        Nat.double(Nat.sub(atn, btn)), Nat.sub(Nat.double(atn), Nat.double(btn)),
        Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_sbb(at, bt, True{}))),
          Nat.double(B.bin_to_nat(B.bin_sbb(at, bt, True{}))), Nat.double(Nat.sub(atn, btn)),
          bin_to_nat_cons(False{}, B.bin_sbb(at, bt, True{})),
          Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(B.bin_sbb(at, bt, True{})), Nat.sub(atn, btn), bin_to_nat_sbb(at, bt, True{}, h1))),
        Equal.sym(Nat, Nat.sub(Nat.double(atn), Nat.double(btn)), Nat.double(Nat.sub(atn, btn)), nat_sub_double(atn, btn)))
    case B.BCon{True{}, at} B.BCon{True{}, bt} True{}:
      +atn = B.bin_to_nat(at)
      +btn = B.bin_to_nat(bt)
      +h1 = nat_le_double_cancel(atn, btn, h)
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_sbb(at, bt, True{}))),
        Nat.double(Nat.sub(atn, btn)), Nat.sub(Nat.double(atn), Nat.double(btn)),
        Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_sbb(at, bt, True{}))),
          Nat.double(B.bin_to_nat(B.bin_sbb(at, bt, True{}))), Nat.double(Nat.sub(atn, btn)),
          bin_to_nat_cons(False{}, B.bin_sbb(at, bt, True{})),
          Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(B.bin_sbb(at, bt, True{})), Nat.sub(atn, btn), bin_to_nat_sbb(at, bt, True{}, h1))),
        Equal.sym(Nat, Nat.sub(Nat.double(atn), Nat.double(btn)), Nat.double(Nat.sub(atn, btn)), nat_sub_double(atn, btn)))
    case B.BCon{True{}, at} B.BCon{True{}, bt} False{}:
      +atn = B.bin_to_nat(at)
      +btn = B.bin_to_nat(bt)
      +h1 = nat_le_double_11_cancel(atn, btn, h)
      Equal.trans(Nat, 1n+Nat.double(B.bin_to_nat(B.bin_sbb(at, bt, False{}))),
        1n+Nat.double(Nat.sub(atn, 1n+btn)), Nat.sub(Nat.double(atn), 1n+Nat.double(btn)),
        Equal.cong(Nat, Nat, x => 1n+Nat.double(x), B.bin_to_nat(B.bin_sbb(at, bt, False{})), Nat.sub(atn, 1n+btn), bin_to_nat_sbb(at, bt, False{}, h1)),
        Equal.sym(Nat, Nat.sub(Nat.double(atn), 1n+Nat.double(btn)), 1n+Nat.double(Nat.sub(atn, 1n+btn)), nat_sub_double_01(atn, btn, h1)))

law bin_to_nat_sub:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_sub(a, b)) == Nat.sub(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def bin_to_nat_sub(a, b):
  +elt = Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), B.bin_cmp(a, b), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)), bin_cmp_to_nat(a, b))
  bool_split_eq(B.bin_is_lt(a, b),
    c => {B.bin_to_nat(Bool.pick(B.Bin, c, B.BNil{}, B.bin_sbb(a, b, True{}))) == Nat.sub(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat},
    ht => Equal.sym(Nat, Nat.sub(B.bin_to_nat(a), B.bin_to_nat(b)), 0n,
      nat_sub_of_lt(B.bin_to_nat(a), B.bin_to_nat(b),
        Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_is_lt(a, b), True{},
          Equal.sym(Bool, B.bin_is_lt(a, b), Nat.is_lt(B.bin_to_nat(a), B.bin_to_nat(b)), elt), ht))),
    hf => bin_to_nat_sbb(a, b, True{},
      nat_le_of_not_lt(B.bin_to_nat(a), B.bin_to_nat(b),
        Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_is_lt(a, b), False{},
          Equal.sym(Bool, B.bin_is_lt(a, b), Nat.is_lt(B.bin_to_nat(a), B.bin_to_nat(b)), elt), hf))))

law bin_sub_nat:
  for +a: Nat
  for +b: Nat
  {B.nat_to_bin(Nat.sub(a, b)) == B.bin_sub(B.nat_to_bin(a), B.nat_to_bin(b)) : B.Bin}
def bin_sub_nat(a, b):
  +x = B.nat_to_bin(a)
  +y = B.nat_to_bin(b)
  bin_eq_of_to_nat(B.nat_to_bin(Nat.sub(a, b)), B.bin_sub(x, y),
    nat_to_bin_canon(Nat.sub(a, b)), bin_sub_canon(x, y, nat_to_bin_canon(a)),
    Equal.trans(Nat, B.bin_to_nat(B.nat_to_bin(Nat.sub(a, b))), Nat.sub(a, b), B.bin_to_nat(B.bin_sub(x, y)),
      bin_to_nat_nat_to_bin(Nat.sub(a, b)),
      Equal.trans(Nat, Nat.sub(a, b), Nat.sub(B.bin_to_nat(x), B.bin_to_nat(y)), B.bin_to_nat(B.bin_sub(x, y)),
        Equal.trans(Nat, Nat.sub(a, b), Nat.sub(B.bin_to_nat(x), b), Nat.sub(B.bin_to_nat(x), B.bin_to_nat(y)),
          Equal.cong(Nat, Nat, k => Nat.sub(k, b), a, B.bin_to_nat(x), Equal.sym(Nat, B.bin_to_nat(x), a, bin_to_nat_nat_to_bin(a))),
          Equal.cong(Nat, Nat, k => Nat.sub(B.bin_to_nat(x), k), b, B.bin_to_nat(y), Equal.sym(Nat, B.bin_to_nat(y), b, bin_to_nat_nat_to_bin(b)))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_sub(x, y)), Nat.sub(B.bin_to_nat(x), B.bin_to_nat(y)), bin_to_nat_sub(x, y)))))

# --- bin_mul ---
law bin_to_nat_mul:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_mul(a, b)) == Nat.mul(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def bin_to_nat_mul(a, b):
  match a:
    case B.BNil{}: {==}
    case B.BCon{False{}, at}:
      Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_mul(at, b))), Nat.double(B.bin_to_nat(B.bin_mul(at, b))),
        Nat.mul(Nat.double(B.bin_to_nat(at)), B.bin_to_nat(b)),
        bin_to_nat_cons(False{}, B.bin_mul(at, b)),
        Equal.trans(Nat, Nat.double(B.bin_to_nat(B.bin_mul(at, b))), Nat.double(Nat.mul(B.bin_to_nat(at), B.bin_to_nat(b))),
          Nat.mul(Nat.double(B.bin_to_nat(at)), B.bin_to_nat(b)),
          Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(B.bin_mul(at, b)), Nat.mul(B.bin_to_nat(at), B.bin_to_nat(b)), bin_to_nat_mul(at, b)),
          Equal.sym(Nat, Nat.mul(Nat.double(B.bin_to_nat(at)), B.bin_to_nat(b)), Nat.double(Nat.mul(B.bin_to_nat(at), B.bin_to_nat(b))),
            nat_mul_double_l(B.bin_to_nat(at), B.bin_to_nat(b)))))
    case B.BCon{True{}, at}:
      Equal.trans(Nat, B.bin_to_nat(B.bin_add(b, B.bin_cons(False{}, B.bin_mul(at, b)))),
        Nat.add(B.bin_to_nat(b), B.bin_to_nat(B.bin_cons(False{}, B.bin_mul(at, b)))),
        Nat.add(B.bin_to_nat(b), Nat.mul(Nat.double(B.bin_to_nat(at)), B.bin_to_nat(b))),
        bin_to_nat_add(b, B.bin_cons(False{}, B.bin_mul(at, b))),
        Equal.cong(Nat, Nat, x => Nat.add(B.bin_to_nat(b), x),
          B.bin_to_nat(B.bin_cons(False{}, B.bin_mul(at, b))), Nat.mul(Nat.double(B.bin_to_nat(at)), B.bin_to_nat(b)),
          Equal.trans(Nat, B.bin_to_nat(B.bin_cons(False{}, B.bin_mul(at, b))), Nat.double(B.bin_to_nat(B.bin_mul(at, b))),
            Nat.mul(Nat.double(B.bin_to_nat(at)), B.bin_to_nat(b)),
            bin_to_nat_cons(False{}, B.bin_mul(at, b)),
            Equal.trans(Nat, Nat.double(B.bin_to_nat(B.bin_mul(at, b))), Nat.double(Nat.mul(B.bin_to_nat(at), B.bin_to_nat(b))),
              Nat.mul(Nat.double(B.bin_to_nat(at)), B.bin_to_nat(b)),
              Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(B.bin_mul(at, b)), Nat.mul(B.bin_to_nat(at), B.bin_to_nat(b)), bin_to_nat_mul(at, b)),
              Equal.sym(Nat, Nat.mul(Nat.double(B.bin_to_nat(at)), B.bin_to_nat(b)), Nat.double(Nat.mul(B.bin_to_nat(at), B.bin_to_nat(b))),
                nat_mul_double_l(B.bin_to_nat(at), B.bin_to_nat(b)))))))

law bin_mul_nat:
  for +a: Nat
  for +b: Nat
  {B.nat_to_bin(Nat.mul(a, b)) == B.bin_mul(B.nat_to_bin(a), B.nat_to_bin(b)) : B.Bin}
def bin_mul_nat(a, b):
  +x = B.nat_to_bin(a)
  +y = B.nat_to_bin(b)
  bin_eq_of_to_nat(B.nat_to_bin(Nat.mul(a, b)), B.bin_mul(x, y),
    nat_to_bin_canon(Nat.mul(a, b)), bin_mul_canon(x, y, nat_to_bin_canon(b)),
    Equal.trans(Nat, B.bin_to_nat(B.nat_to_bin(Nat.mul(a, b))), Nat.mul(a, b), B.bin_to_nat(B.bin_mul(x, y)),
      bin_to_nat_nat_to_bin(Nat.mul(a, b)),
      Equal.trans(Nat, Nat.mul(a, b), Nat.mul(B.bin_to_nat(x), B.bin_to_nat(y)), B.bin_to_nat(B.bin_mul(x, y)),
        Equal.trans(Nat, Nat.mul(a, b), Nat.mul(B.bin_to_nat(x), b), Nat.mul(B.bin_to_nat(x), B.bin_to_nat(y)),
          Equal.cong(Nat, Nat, k => Nat.mul(k, b), a, B.bin_to_nat(x), Equal.sym(Nat, B.bin_to_nat(x), a, bin_to_nat_nat_to_bin(a))),
          Equal.cong(Nat, Nat, k => Nat.mul(B.bin_to_nat(x), k), b, B.bin_to_nat(y), Equal.sym(Nat, B.bin_to_nat(y), b, bin_to_nat_nat_to_bin(b)))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_mul(x, y)), Nat.mul(B.bin_to_nat(x), B.bin_to_nat(y)), bin_to_nat_mul(x, y)))))

# --- bin_pow2, bin_pow_nat, bin_pow ---
law bin_to_nat_pow2:
  for +n: Nat
  {B.bin_to_nat(B.bin_pow2(n)) == Nat.pow(2n, n) : Nat}
def bin_to_nat_pow2(n):
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Nat, Nat.double(B.bin_to_nat(B.bin_pow2(p))), Nat.double(Nat.pow(2n, p)), Nat.pow(2n, 1n+p),
        Equal.cong(Nat, Nat, x => Nat.double(x), B.bin_to_nat(B.bin_pow2(p)), Nat.pow(2n, p), bin_to_nat_pow2(p)),
        Equal.sym(Nat, Nat.pow(2n, 1n+p), Nat.double(Nat.pow(2n, p)), nat_pow2_succ(p)))

law bin_to_nat_pow_nat:
  for +a: B.Bin
  for +n: Nat
  {B.bin_to_nat(B.bin_pow_nat(a, n)) == Nat.pow(B.bin_to_nat(a), n) : Nat}
def bin_to_nat_pow_nat(a, n):
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.trans(Nat, B.bin_to_nat(B.bin_mul(a, B.bin_pow_nat(a, p))),
        Nat.mul(B.bin_to_nat(a), B.bin_to_nat(B.bin_pow_nat(a, p))),
        Nat.mul(B.bin_to_nat(a), Nat.pow(B.bin_to_nat(a), p)),
        bin_to_nat_mul(a, B.bin_pow_nat(a, p)),
        Equal.cong(Nat, Nat, x => Nat.mul(B.bin_to_nat(a), x), B.bin_to_nat(B.bin_pow_nat(a, p)), Nat.pow(B.bin_to_nat(a), p), bin_to_nat_pow_nat(a, p)))

law bin_to_nat_pow:
  for +a: B.Bin
  for +e: B.Bin
  {B.bin_to_nat(B.bin_pow(a, e)) == Nat.pow(B.bin_to_nat(a), B.bin_to_nat(e)) : Nat}
def bin_to_nat_pow(a, e):
  match e:
    case B.BNil{}: {==}
    case B.BCon{False{}, et}:
      +p = B.bin_pow(a, et)
      +an = B.bin_to_nat(a)
      +en = B.bin_to_nat(et)
      Equal.trans(Nat, B.bin_to_nat(B.bin_mul(p, p)), Nat.mul(Nat.pow(an, en), Nat.pow(an, en)), Nat.pow(an, Nat.double(en)),
        Equal.trans(Nat, B.bin_to_nat(B.bin_mul(p, p)), Nat.mul(B.bin_to_nat(p), B.bin_to_nat(p)), Nat.mul(Nat.pow(an, en), Nat.pow(an, en)),
          bin_to_nat_mul(p, p),
          Equal.trans(Nat, Nat.mul(B.bin_to_nat(p), B.bin_to_nat(p)), Nat.mul(Nat.pow(an, en), B.bin_to_nat(p)), Nat.mul(Nat.pow(an, en), Nat.pow(an, en)),
            Equal.cong(Nat, Nat, x => Nat.mul(x, B.bin_to_nat(p)), B.bin_to_nat(p), Nat.pow(an, en), bin_to_nat_pow(a, et)),
            Equal.cong(Nat, Nat, x => Nat.mul(Nat.pow(an, en), x), B.bin_to_nat(p), Nat.pow(an, en), bin_to_nat_pow(a, et)))),
        Equal.trans(Nat, Nat.mul(Nat.pow(an, en), Nat.pow(an, en)), Nat.pow(an, Nat.add(en, en)), Nat.pow(an, Nat.double(en)),
          Equal.sym(Nat, Nat.pow(an, Nat.add(en, en)), Nat.mul(Nat.pow(an, en), Nat.pow(an, en)), nat_pow_add(an, en, en)),
          Equal.cong(Nat, Nat, x => Nat.pow(an, x), Nat.add(en, en), Nat.double(en), Equal.sym(Nat, Nat.double(en), Nat.add(en, en), nat_double_eq_add(en)))))
    case B.BCon{True{}, et}:
      +p = B.bin_pow(a, et)
      +an = B.bin_to_nat(a)
      +en = B.bin_to_nat(et)
      e_sq = Equal.trans(Nat, B.bin_to_nat(B.bin_mul(p, p)), Nat.mul(Nat.pow(an, en), Nat.pow(an, en)), Nat.pow(an, Nat.double(en)),
        Equal.trans(Nat, B.bin_to_nat(B.bin_mul(p, p)), Nat.mul(B.bin_to_nat(p), B.bin_to_nat(p)), Nat.mul(Nat.pow(an, en), Nat.pow(an, en)),
          bin_to_nat_mul(p, p),
          Equal.trans(Nat, Nat.mul(B.bin_to_nat(p), B.bin_to_nat(p)), Nat.mul(Nat.pow(an, en), B.bin_to_nat(p)), Nat.mul(Nat.pow(an, en), Nat.pow(an, en)),
            Equal.cong(Nat, Nat, x => Nat.mul(x, B.bin_to_nat(p)), B.bin_to_nat(p), Nat.pow(an, en), bin_to_nat_pow(a, et)),
            Equal.cong(Nat, Nat, x => Nat.mul(Nat.pow(an, en), x), B.bin_to_nat(p), Nat.pow(an, en), bin_to_nat_pow(a, et)))),
        Equal.trans(Nat, Nat.mul(Nat.pow(an, en), Nat.pow(an, en)), Nat.pow(an, Nat.add(en, en)), Nat.pow(an, Nat.double(en)),
          Equal.sym(Nat, Nat.pow(an, Nat.add(en, en)), Nat.mul(Nat.pow(an, en), Nat.pow(an, en)), nat_pow_add(an, en, en)),
          Equal.cong(Nat, Nat, x => Nat.pow(an, x), Nat.add(en, en), Nat.double(en), Equal.sym(Nat, Nat.double(en), Nat.add(en, en), nat_double_eq_add(en)))))
      Equal.trans(Nat, B.bin_to_nat(B.bin_mul(a, B.bin_mul(p, p))), Nat.mul(an, B.bin_to_nat(B.bin_mul(p, p))), Nat.mul(an, Nat.pow(an, Nat.double(en))),
        bin_to_nat_mul(a, B.bin_mul(p, p)),
        Equal.cong(Nat, Nat, x => Nat.mul(an, x), B.bin_to_nat(B.bin_mul(p, p)), Nat.pow(an, Nat.double(en)), e_sq))

law bin_pow_nat_hom:
  for +a: Nat
  for +b: Nat
  {B.nat_to_bin(Nat.pow(a, b)) == B.bin_pow(B.nat_to_bin(a), B.nat_to_bin(b)) : B.Bin}
def bin_pow_nat_hom(a, b):
  +x = B.nat_to_bin(a)
  +y = B.nat_to_bin(b)
  bin_eq_of_to_nat(B.nat_to_bin(Nat.pow(a, b)), B.bin_pow(x, y),
    nat_to_bin_canon(Nat.pow(a, b)), bin_pow_canon(x, y, nat_to_bin_canon(a)),
    Equal.trans(Nat, B.bin_to_nat(B.nat_to_bin(Nat.pow(a, b))), Nat.pow(a, b), B.bin_to_nat(B.bin_pow(x, y)),
      bin_to_nat_nat_to_bin(Nat.pow(a, b)),
      Equal.trans(Nat, Nat.pow(a, b), Nat.pow(B.bin_to_nat(x), B.bin_to_nat(y)), B.bin_to_nat(B.bin_pow(x, y)),
        Equal.trans(Nat, Nat.pow(a, b), Nat.pow(B.bin_to_nat(x), b), Nat.pow(B.bin_to_nat(x), B.bin_to_nat(y)),
          Equal.cong(Nat, Nat, k => Nat.pow(k, b), a, B.bin_to_nat(x), Equal.sym(Nat, B.bin_to_nat(x), a, bin_to_nat_nat_to_bin(a))),
          Equal.cong(Nat, Nat, k => Nat.pow(B.bin_to_nat(x), k), b, B.bin_to_nat(y), Equal.sym(Nat, B.bin_to_nat(y), b, bin_to_nat_nat_to_bin(b)))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_pow(x, y)), Nat.pow(B.bin_to_nat(x), B.bin_to_nat(y)), bin_to_nat_pow(x, y)))))

law bin_pow2_eq_pow:
  for +k: Nat
  {B.bin_pow2(k) == B.bin_pow(B.bin_two(), B.nat_to_bin(k)) : B.Bin}
def bin_pow2_eq_pow(k):
  bin_eq_of_to_nat(B.bin_pow2(k), B.bin_pow(B.bin_two(), B.nat_to_bin(k)),
    bin_pow2_canon(k), bin_pow_canon(B.bin_two(), B.nat_to_bin(k), {==}),
    Equal.trans(Nat, B.bin_to_nat(B.bin_pow2(k)), Nat.pow(2n, k), B.bin_to_nat(B.bin_pow(B.bin_two(), B.nat_to_bin(k))),
      bin_to_nat_pow2(k),
      Equal.trans(Nat, Nat.pow(2n, k), Nat.pow(2n, B.bin_to_nat(B.nat_to_bin(k))), B.bin_to_nat(B.bin_pow(B.bin_two(), B.nat_to_bin(k))),
        Equal.cong(Nat, Nat, x => Nat.pow(2n, x), k, B.bin_to_nat(B.nat_to_bin(k)), Equal.sym(Nat, B.bin_to_nat(B.nat_to_bin(k)), k, bin_to_nat_nat_to_bin(k))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_pow(B.bin_two(), B.nat_to_bin(k))), Nat.pow(2n, B.bin_to_nat(B.nat_to_bin(k))), bin_to_nat_pow(B.bin_two(), B.nat_to_bin(k))))))

law bin_pow2_eq_pow_nat:
  for +k: Nat
  {B.bin_pow2(k) == B.bin_pow_nat(B.bin_two(), k) : B.Bin}
def bin_pow2_eq_pow_nat(k):
  bin_eq_of_to_nat(B.bin_pow2(k), B.bin_pow_nat(B.bin_two(), k),
    bin_pow2_canon(k), bin_pow_nat_canon(B.bin_two(), k, {==}),
    Equal.trans(Nat, B.bin_to_nat(B.bin_pow2(k)), Nat.pow(2n, k), B.bin_to_nat(B.bin_pow_nat(B.bin_two(), k)),
      bin_to_nat_pow2(k),
      Equal.sym(Nat, B.bin_to_nat(B.bin_pow_nat(B.bin_two(), k)), Nat.pow(2n, k), bin_to_nat_pow_nat(B.bin_two(), k))))

# ============================================================
# 6. Euclidean division on Bin (bin_divmod, bin_div, bin_mod)
# ============================================================

type DivOk<-a: Nat, -b: Nat, -qr: B.Bin & B.Bin> is Data:
  DivOk{
    eq: {Nat.add(Nat.mul(b, B.bin_to_nat(Pair.fst(B.Bin, B.Bin, qr))), B.bin_to_nat(Pair.snd(B.Bin, B.Bin, qr))) == a : Nat},
    lt: {Nat.is_lt(B.bin_to_nat(Pair.snd(B.Bin, B.Bin, qr)), b) == True{} : Bool}
  }

def DivOk.eq(-a: Nat, -b: Nat, -qr: B.Bin & B.Bin, h: DivOk<a, b, qr>) -> {Nat.add(Nat.mul(b, B.bin_to_nat(Pair.fst(B.Bin, B.Bin, qr))), B.bin_to_nat(Pair.snd(B.Bin, B.Bin, qr))) == a : Nat}:
  match h:
    case DivOk{heq, _}: heq

def DivOk.lt(-a: Nat, -b: Nat, -qr: B.Bin & B.Bin, h: DivOk<a, b, qr>) -> {Nat.is_lt(B.bin_to_nat(Pair.snd(B.Bin, B.Bin, qr)), b) == True{} : Bool}:
  match h:
    case DivOk{_, hlt}: hlt

law nat_pos_of_ne_zero:
  for n: Nat
  for h: {Nat.is_eq(n, 0n) == False{} : Bool}
  {Nat.is_lt(0n, n) == True{} : Bool}
def nat_pos_of_ne_zero(n, h):
  match n:
    case 0n: Empty.absurd({False{} == True{} : Bool}, bool_true_ne_false(h))
    case 1n+_: {==}

law bin_pos_of_nonzero:
  for +b: B.Bin
  for h: {B.bin_is_zero(b) == False{} : Bool}
  {Nat.is_lt(0n, B.bin_to_nat(b)) == True{} : Bool}
def bin_pos_of_nonzero(b, h):
  nat_pos_of_ne_zero(B.bin_to_nat(b),
    Equal.trans(Bool, Nat.is_eq(B.bin_to_nat(b), 0n), B.bin_is_zero(b), False{},
      Equal.sym(Bool, B.bin_is_zero(b), Nat.is_eq(B.bin_to_nat(b), 0n), bin_is_zero_to_nat(b)), h))

law bin_divmod_step_ok:
  for +a0: Bool
  for +hi: Nat
  for +b: B.Bin
  for +q: B.Bin
  for +r: B.Bin
  for hbz: {B.bin_is_zero(b) == False{} : Bool}
  for hok: DivOk<hi, B.bin_to_nat(b), (q, r)>
  DivOk<Bool.pick(Nat, a0, 1n+Nat.double(hi), Nat.double(hi)), B.bin_to_nat(b), B.bin_divmod_step(a0, b, (q, r))>
def bin_divmod_step_ok(a0, hi, b, q, r, hbz, hok):
  match hok:
    case DivOk{heq, hlt}:
      +bn = B.bin_to_nat(b)
      +s = B.bin_cons(a0, r)
      +sn = B.bin_to_nat(s)
      +qn = B.bin_to_nat(q)
      +rn = B.bin_to_nat(r)
      +target = Bool.pick(Nat, a0, 1n+Nat.double(hi), Nat.double(hi))
      +es = bin_to_nat_cons(a0, r)
      +e_2hi = Equal.trans(Nat, Nat.add(Nat.double(Nat.mul(bn, qn)), sn),
        Bool.pick(Nat, a0, 1n+Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn)), Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn))),
        target,
        Equal.trans(Nat, Nat.add(Nat.double(Nat.mul(bn, qn)), sn),
          Nat.add(Nat.double(Nat.mul(bn, qn)), Bool.pick(Nat, a0, 1n+Nat.double(rn), Nat.double(rn))),
          Bool.pick(Nat, a0, 1n+Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn)), Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn))),
          Equal.cong(Nat, Nat, x => Nat.add(Nat.double(Nat.mul(bn, qn)), x), sn, Bool.pick(Nat, a0, 1n+Nat.double(rn), Nat.double(rn)), es),
          Equal.trans(Nat, Nat.add(Nat.double(Nat.mul(bn, qn)), Bool.pick(Nat, a0, 1n+Nat.double(rn), Nat.double(rn))),
            Bool.pick(Nat, a0, Nat.add(Nat.double(Nat.mul(bn, qn)), 1n+Nat.double(rn)), Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn))),
            Bool.pick(Nat, a0, 1n+Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn)), Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn))),
            bool_pick_cong(Nat, Nat, x => Nat.add(Nat.double(Nat.mul(bn, qn)), x), a0, 1n+Nat.double(rn), Nat.double(rn)),
            Equal.cong(Nat, Nat, x => Bool.pick(Nat, a0, x, Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn))),
              Nat.add(Nat.double(Nat.mul(bn, qn)), 1n+Nat.double(rn)), 1n+Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn)),
              nat_add_succ(Nat.double(Nat.mul(bn, qn)), Nat.double(rn))))),
        Equal.trans(Nat, Bool.pick(Nat, a0, 1n+Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn)), Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn))),
          Bool.pick(Nat, a0, 1n+Nat.double(Nat.add(Nat.mul(bn, qn), rn)), Nat.double(Nat.add(Nat.mul(bn, qn), rn))), target,
          Equal.cong(Nat, Nat, x => Bool.pick(Nat, a0, 1n+x, x), Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn)),
            Nat.double(Nat.add(Nat.mul(bn, qn), rn)), Equal.sym(Nat, Nat.double(Nat.add(Nat.mul(bn, qn), rn)), Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.double(rn)), nat_double_add(Nat.mul(bn, qn), rn))),
          Equal.cong(Nat, Nat, x => Bool.pick(Nat, a0, 1n+Nat.double(x), Nat.double(x)), Nat.add(Nat.mul(bn, qn), rn), hi, heq)))
      +ege = Equal.trans(Bool, B.bin_is_ge(s, b), B.bin_is_le(b, s), Nat.is_le(bn, sn),
        bin_is_ge_le(s, b),
        Equal.cong(Cmp, Bool, c => Cmp.is_le(c), B.bin_cmp(b, s), Nat.cmp(bn, sn), bin_cmp_to_nat(b, s)))
      +hbpos = bin_pos_of_nonzero(b, hbz)
      +hs_lt_2b = Equal.trans(Bool, Nat.is_lt(sn, Nat.add(bn, bn)), Nat.is_lt(sn, Nat.double(bn)), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(sn, x), Nat.add(bn, bn), Nat.double(bn), Equal.sym(Nat, Nat.double(bn), Nat.add(bn, bn), nat_double_eq_add(bn))),
        Equal.trans(Bool, Nat.is_lt(sn, Nat.double(bn)), Nat.is_lt(Bool.pick(Nat, a0, 1n+Nat.double(rn), Nat.double(rn)), Nat.double(bn)), True{},
          Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.double(bn)), sn, Bool.pick(Nat, a0, 1n+Nat.double(rn), Nat.double(rn)), es),
          nat_lt_double_bit(rn, bn, a0, hlt)))
      bool_split_eq(B.bin_is_ge(s, b),
        c => DivOk<target, bn, Bool.pick(B.Bin & B.Bin, c, (B.BCon{True{}, q}, B.bin_sub(s, b)), (B.bin_cons(False{}, q), s))>,
        ht =>
          hle = Equal.trans(Bool, Nat.is_le(bn, sn), B.bin_is_ge(s, b), True{}, Equal.sym(Bool, B.bin_is_ge(s, b), Nat.is_le(bn, sn), ege), ht)
          +esub = bin_to_nat_sub(s, b)
          e_mul = Equal.trans(Nat, Nat.mul(bn, 1n+Nat.double(qn)), Nat.add(bn, Nat.mul(bn, Nat.double(qn))), Nat.add(Nat.double(Nat.mul(bn, qn)), bn),
            nat_mul_succ_r(bn, Nat.double(qn)),
            Equal.trans(Nat, Nat.add(bn, Nat.mul(bn, Nat.double(qn))), Nat.add(Nat.mul(bn, Nat.double(qn)), bn), Nat.add(Nat.double(Nat.mul(bn, qn)), bn),
              nat_add_comm(bn, Nat.mul(bn, Nat.double(qn))),
              Equal.cong(Nat, Nat, x => Nat.add(x, bn), Nat.mul(bn, Nat.double(qn)), Nat.double(Nat.mul(bn, qn)), nat_mul_double_r(bn, qn))))
          e_sum = Equal.trans(Nat, Nat.add(Nat.mul(bn, 1n+Nat.double(qn)), B.bin_to_nat(B.bin_sub(s, b))),
            Nat.add(Nat.add(Nat.double(Nat.mul(bn, qn)), bn), Nat.sub(sn, bn)), target,
            Equal.trans(Nat, Nat.add(Nat.mul(bn, 1n+Nat.double(qn)), B.bin_to_nat(B.bin_sub(s, b))),
              Nat.add(Nat.add(Nat.double(Nat.mul(bn, qn)), bn), B.bin_to_nat(B.bin_sub(s, b))),
              Nat.add(Nat.add(Nat.double(Nat.mul(bn, qn)), bn), Nat.sub(sn, bn)),
              Equal.cong(Nat, Nat, x => Nat.add(x, B.bin_to_nat(B.bin_sub(s, b))), Nat.mul(bn, 1n+Nat.double(qn)), Nat.add(Nat.double(Nat.mul(bn, qn)), bn), e_mul),
              Equal.cong(Nat, Nat, x => Nat.add(Nat.add(Nat.double(Nat.mul(bn, qn)), bn), x), B.bin_to_nat(B.bin_sub(s, b)), Nat.sub(sn, bn), esub)),
            Equal.trans(Nat, Nat.add(Nat.add(Nat.double(Nat.mul(bn, qn)), bn), Nat.sub(sn, bn)),
              Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.add(bn, Nat.sub(sn, bn))), target,
              nat_add_assoc(Nat.double(Nat.mul(bn, qn)), bn, Nat.sub(sn, bn)),
              Equal.trans(Nat, Nat.add(Nat.double(Nat.mul(bn, qn)), Nat.add(bn, Nat.sub(sn, bn))),
                Nat.add(Nat.double(Nat.mul(bn, qn)), sn), target,
                Equal.cong(Nat, Nat, x => Nat.add(Nat.double(Nat.mul(bn, qn)), x), Nat.add(bn, Nat.sub(sn, bn)), sn, nat_le_add_sub(sn, bn, hle)),
                e_2hi)))
          e_lt = Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(B.bin_sub(s, b)), bn), Nat.is_lt(Nat.sub(sn, bn), bn), True{},
            Equal.cong(Nat, Bool, x => Nat.is_lt(x, bn), B.bin_to_nat(B.bin_sub(s, b)), Nat.sub(sn, bn), esub),
            nat_lt_sub_add(bn, bn, sn, hbpos, hs_lt_2b))
          DivOk{e_sum, e_lt},
        hf =>
          hnle = Equal.trans(Bool, Nat.is_le(bn, sn), B.bin_is_ge(s, b), False{}, Equal.sym(Bool, B.bin_is_ge(s, b), Nat.is_le(bn, sn), ege), hf)
          ed0 = bin_to_nat_cons(False{}, q)
          e_mul = Equal.trans(Nat, Nat.mul(bn, B.bin_to_nat(B.bin_cons(False{}, q))), Nat.mul(bn, Nat.double(qn)), Nat.double(Nat.mul(bn, qn)),
            Equal.cong(Nat, Nat, x => Nat.mul(bn, x), B.bin_to_nat(B.bin_cons(False{}, q)), Nat.double(qn), ed0),
            nat_mul_double_r(bn, qn))
          e_sum = Equal.trans(Nat, Nat.add(Nat.mul(bn, B.bin_to_nat(B.bin_cons(False{}, q))), sn),
            Nat.add(Nat.double(Nat.mul(bn, qn)), sn), target,
            Equal.cong(Nat, Nat, x => Nat.add(x, sn), Nat.mul(bn, B.bin_to_nat(B.bin_cons(False{}, q))), Nat.double(Nat.mul(bn, qn)), e_mul),
            e_2hi)
          DivOk{e_sum, nat_lt_of_not_le(sn, bn, hnle)})

law bin_divmod_step_ok_pair:
  for +a0: Bool
  for +hi: Nat
  for +b: B.Bin
  for qr: B.Bin & B.Bin
  for hbz: {B.bin_is_zero(b) == False{} : Bool}
  for hok: DivOk<hi, B.bin_to_nat(b), qr>
  DivOk<Bool.pick(Nat, a0, 1n+Nat.double(hi), Nat.double(hi)), B.bin_to_nat(b), B.bin_divmod_step(a0, b, qr)>
def bin_divmod_step_ok_pair(a0, hi, b, qr, hbz, hok):
  match qr:
    case Tuple{+q, +r}: bin_divmod_step_ok(a0, hi, b, q, r, hbz, hok)

law bin_divmod_go_ok:
  for +a: B.Bin
  for +b: B.Bin
  for +hbz: {B.bin_is_zero(b) == False{} : Bool}
  DivOk<B.bin_to_nat(a), B.bin_to_nat(b), B.bin_divmod_go(a, b)>
def bin_divmod_go_ok(a, b, hbz):
  match a:
    case B.BNil{}:
      e0 = Equal.cong(Nat, Nat, x => Nat.add(x, 0n), Nat.mul(B.bin_to_nat(b), 0n), 0n, nat_mul_zero_r(B.bin_to_nat(b)))
      DivOk{e0, bin_pos_of_nonzero(b, hbz)}
    case B.BCon{False{}, hi}:
      bin_divmod_step_ok_pair(False{}, B.bin_to_nat(hi), b, B.bin_divmod_go(hi, b), hbz, bin_divmod_go_ok(hi, b, hbz))
    case B.BCon{True{}, hi}:
      bin_divmod_step_ok_pair(True{}, B.bin_to_nat(hi), b, B.bin_divmod_go(hi, b), hbz, bin_divmod_go_ok(hi, b, hbz))

law bin_divmod_ok:
  for +a: B.Bin
  for +b: B.Bin
  for +hbz: {B.bin_is_zero(b) == False{} : Bool}
  DivOk<B.bin_to_nat(a), B.bin_to_nat(b), B.bin_divmod(a, b)>
def bin_divmod_ok(a, b, hbz):
  %Equal.sym(Bool, B.bin_is_zero(b), False{}, hbz) : DivOk<B.bin_to_nat(a), B.bin_to_nat(b), Bool.pick(B.Bin & B.Bin, _, (B.BNil{}, a), B.bin_divmod_go(a, b))>
  bin_divmod_go_ok(a, b, hbz)

law bin_div_by_spec:
  for +a: B.Bin
  for +b: B.Bin
  for +q: B.Bin
  for +r: B.Bin
  for +hbz: {B.bin_is_zero(b) == False{} : Bool}
  for hqc: {B.bin_is_canon(q) == True{} : Bool}
  for hok: DivOk<B.bin_to_nat(a), B.bin_to_nat(b), (q, r)>
  {q == B.bin_div(a, b) : B.Bin}
def bin_div_by_spec(a, b, q, r, hbz, hqc, hok):
  match hok:
    case DivOk{heq1, hlt1}:
      +hok2 = bin_divmod_ok(a, b, hbz)
      heq2 = DivOk.eq(B.bin_to_nat(a), B.bin_to_nat(b), B.bin_divmod(a, b), hok2)
      hlt2 = DivOk.lt(B.bin_to_nat(a), B.bin_to_nat(b), B.bin_divmod(a, b), hok2)
      eq12 = Equal.trans(Nat, Nat.add(Nat.mul(B.bin_to_nat(b), B.bin_to_nat(q)), B.bin_to_nat(r)), B.bin_to_nat(a),
        Nat.add(Nat.mul(B.bin_to_nat(b), B.bin_to_nat(B.bin_div(a, b))), B.bin_to_nat(B.bin_mod(a, b))),
        heq1, Equal.sym(Nat, Nat.add(Nat.mul(B.bin_to_nat(b), B.bin_to_nat(B.bin_div(a, b))), B.bin_to_nat(B.bin_mod(a, b))), B.bin_to_nat(a), heq2))
      bin_eq_of_to_nat(q, B.bin_div(a, b), hqc, bin_div_canon(a, b),
        nat_divmod_unique_q(B.bin_to_nat(b), B.bin_to_nat(q), B.bin_to_nat(r),
          B.bin_to_nat(B.bin_div(a, b)), B.bin_to_nat(B.bin_mod(a, b)), hlt1, hlt2, eq12))

law bin_mod_by_spec:
  for +a: B.Bin
  for +b: B.Bin
  for +q: B.Bin
  for +r: B.Bin
  for +hbz: {B.bin_is_zero(b) == False{} : Bool}
  for hac: {B.bin_is_canon(a) == True{} : Bool}
  for hrc: {B.bin_is_canon(r) == True{} : Bool}
  for hok: DivOk<B.bin_to_nat(a), B.bin_to_nat(b), (q, r)>
  {r == B.bin_mod(a, b) : B.Bin}
def bin_mod_by_spec(a, b, q, r, hbz, hac, hrc, hok):
  match hok:
    case DivOk{heq1, hlt1}:
      +hok2 = bin_divmod_ok(a, b, hbz)
      heq2 = DivOk.eq(B.bin_to_nat(a), B.bin_to_nat(b), B.bin_divmod(a, b), hok2)
      hlt2 = DivOk.lt(B.bin_to_nat(a), B.bin_to_nat(b), B.bin_divmod(a, b), hok2)
      eq12 = Equal.trans(Nat, Nat.add(Nat.mul(B.bin_to_nat(b), B.bin_to_nat(q)), B.bin_to_nat(r)), B.bin_to_nat(a),
        Nat.add(Nat.mul(B.bin_to_nat(b), B.bin_to_nat(B.bin_div(a, b))), B.bin_to_nat(B.bin_mod(a, b))),
        heq1, Equal.sym(Nat, Nat.add(Nat.mul(B.bin_to_nat(b), B.bin_to_nat(B.bin_div(a, b))), B.bin_to_nat(B.bin_mod(a, b))), B.bin_to_nat(a), heq2))
      bin_eq_of_to_nat(r, B.bin_mod(a, b), hrc, bin_mod_canon(a, b, hac),
        nat_divmod_unique_r(B.bin_to_nat(b), B.bin_to_nat(q), B.bin_to_nat(r),
          B.bin_to_nat(B.bin_div(a, b)), B.bin_to_nat(B.bin_mod(a, b)), hlt1, hlt2, eq12))

law bin_inc_nonzero:
  for b: B.Bin
  {B.bin_is_zero(B.bin_inc(b)) == False{} : Bool}
def bin_inc_nonzero(b):
  match b:
    case B.BNil{}: {==}
    case B.BCon{False{}, _}: {==}
    case B.BCon{True{}, t}: bin_inc_nonzero(t)

law nat_div_bin_ok:
  for +a: Nat
  for +bp: Nat
  DivOk<B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(B.nat_to_bin(1n+bp)), (B.nat_to_bin(Nat.div(a, 1n+bp)), B.nat_to_bin(Nat.mod(a, 1n+bp)))>
def nat_div_bin_ok(a, bp):
  +h = nat_divmod_ok(a, bp)
  heq = NatDivOk.eq(a, 1n+bp, Nat.divmod(a, 1n+bp), h)
  hlt = NatDivOk.lt(a, 1n+bp, Nat.divmod(a, 1n+bp), h)
  +q = Nat.div(a, 1n+bp)
  +r = Nat.mod(a, 1n+bp)
  eq1 = Equal.trans(Nat, Nat.add(Nat.mul(B.bin_to_nat(B.nat_to_bin(1n+bp)), B.bin_to_nat(B.nat_to_bin(q))), B.bin_to_nat(B.nat_to_bin(r))),
    Nat.add(Nat.mul(1n+bp, q), r), B.bin_to_nat(B.nat_to_bin(a)),
    Equal.trans(Nat, Nat.add(Nat.mul(B.bin_to_nat(B.nat_to_bin(1n+bp)), B.bin_to_nat(B.nat_to_bin(q))), B.bin_to_nat(B.nat_to_bin(r))),
      Nat.add(Nat.mul(1n+bp, B.bin_to_nat(B.nat_to_bin(q))), B.bin_to_nat(B.nat_to_bin(r))),
      Nat.add(Nat.mul(1n+bp, q), r),
      Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(x, B.bin_to_nat(B.nat_to_bin(q))), B.bin_to_nat(B.nat_to_bin(r))),
        B.bin_to_nat(B.nat_to_bin(1n+bp)), 1n+bp, bin_to_nat_nat_to_bin(1n+bp)),
      Equal.trans(Nat, Nat.add(Nat.mul(1n+bp, B.bin_to_nat(B.nat_to_bin(q))), B.bin_to_nat(B.nat_to_bin(r))),
        Nat.add(Nat.mul(1n+bp, q), B.bin_to_nat(B.nat_to_bin(r))), Nat.add(Nat.mul(1n+bp, q), r),
        Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(1n+bp, x), B.bin_to_nat(B.nat_to_bin(r))), B.bin_to_nat(B.nat_to_bin(q)), q, bin_to_nat_nat_to_bin(q)),
        Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(1n+bp, q), x), B.bin_to_nat(B.nat_to_bin(r)), r, bin_to_nat_nat_to_bin(r)))),
    Equal.trans(Nat, Nat.add(Nat.mul(1n+bp, q), r), a, B.bin_to_nat(B.nat_to_bin(a)), heq,
      Equal.sym(Nat, B.bin_to_nat(B.nat_to_bin(a)), a, bin_to_nat_nat_to_bin(a))))
  lt1 = Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(B.nat_to_bin(r)), B.bin_to_nat(B.nat_to_bin(1n+bp))), Nat.is_lt(r, 1n+bp), True{},
    Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(B.nat_to_bin(r)), B.bin_to_nat(B.nat_to_bin(1n+bp))),
      Nat.is_lt(r, B.bin_to_nat(B.nat_to_bin(1n+bp))), Nat.is_lt(r, 1n+bp),
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, B.bin_to_nat(B.nat_to_bin(1n+bp))), B.bin_to_nat(B.nat_to_bin(r)), r, bin_to_nat_nat_to_bin(r)),
      Equal.cong(Nat, Bool, x => Nat.is_lt(r, x), B.bin_to_nat(B.nat_to_bin(1n+bp)), 1n+bp, bin_to_nat_nat_to_bin(1n+bp))),
    hlt)
  DivOk{eq1, lt1}

law bin_div_nat:
  for +a: Nat
  for +b: Nat
  {B.nat_to_bin(Nat.div(a, b)) == B.bin_div(B.nat_to_bin(a), B.nat_to_bin(b)) : B.Bin}
def bin_div_nat(a, b):
  match b:
    case 0n: {==}
    case 1n+bp:
      bin_div_by_spec(B.nat_to_bin(a), B.nat_to_bin(1n+bp), B.nat_to_bin(Nat.div(a, 1n+bp)), B.nat_to_bin(Nat.mod(a, 1n+bp)),
        bin_inc_nonzero(B.nat_to_bin(bp)), nat_to_bin_canon(Nat.div(a, 1n+bp)), nat_div_bin_ok(a, bp))

law bin_mod_nat:
  for +a: Nat
  for +b: Nat
  {B.nat_to_bin(Nat.mod(a, b)) == B.bin_mod(B.nat_to_bin(a), B.nat_to_bin(b)) : B.Bin}
def bin_mod_nat(a, b):
  match b:
    case 0n: {==}
    case 1n+bp:
      bin_mod_by_spec(B.nat_to_bin(a), B.nat_to_bin(1n+bp), B.nat_to_bin(Nat.div(a, 1n+bp)), B.nat_to_bin(Nat.mod(a, 1n+bp)),
        bin_inc_nonzero(B.nat_to_bin(bp)), nat_to_bin_canon(a), nat_to_bin_canon(Nat.mod(a, 1n+bp)), nat_div_bin_ok(a, bp))

law nat_eq_zero_of_is_eq:
  for n: Nat
  for h: {Nat.is_eq(n, 0n) == True{} : Bool}
  {n == 0n : Nat}
def nat_eq_zero_of_is_eq(n, h):
  match n:
    case 0n: {==}
    case 1n+p: Empty.absurd({1n+p == 0n : Nat}, bool_false_ne_true(h))

law div_unique_pos_q:
  for +an: Nat
  for +bn: Nat
  for +q: Nat
  for +r: Nat
  for hpos: {Nat.is_lt(0n, bn) == True{} : Bool}
  for heq: {Nat.add(Nat.mul(bn, q), r) == an : Nat}
  for hlt: {Nat.is_lt(r, bn) == True{} : Bool}
  {q == Nat.div(an, bn) : Nat}
def div_unique_pos_q(an, bn, q, r, hpos, heq, hlt):
  match bn:
    case 0n: Empty.absurd({q == 0n : Nat}, bool_false_ne_true(hpos))
    case 1n+bp:
      +h2 = nat_divmod_ok(an, bp)
      heq2 = NatDivOk.eq(an, 1n+bp, Nat.divmod(an, 1n+bp), h2)
      hlt2 = NatDivOk.lt(an, 1n+bp, Nat.divmod(an, 1n+bp), h2)
      eq12 = Equal.trans(Nat, Nat.add(Nat.mul(1n+bp, q), r), an, Nat.add(Nat.mul(1n+bp, Nat.div(an, 1n+bp)), Nat.mod(an, 1n+bp)),
        heq, Equal.sym(Nat, Nat.add(Nat.mul(1n+bp, Nat.div(an, 1n+bp)), Nat.mod(an, 1n+bp)), an, heq2))
      nat_divmod_unique_q(1n+bp, q, r, Nat.div(an, 1n+bp), Nat.mod(an, 1n+bp), hlt, hlt2, eq12)

law div_unique_pos_r:
  for +an: Nat
  for +bn: Nat
  for +q: Nat
  for +r: Nat
  for hpos: {Nat.is_lt(0n, bn) == True{} : Bool}
  for heq: {Nat.add(Nat.mul(bn, q), r) == an : Nat}
  for hlt: {Nat.is_lt(r, bn) == True{} : Bool}
  {r == Nat.mod(an, bn) : Nat}
def div_unique_pos_r(an, bn, q, r, hpos, heq, hlt):
  match bn:
    case 0n: Empty.absurd({r == an : Nat}, bool_false_ne_true(hpos))
    case 1n+bp:
      +h2 = nat_divmod_ok(an, bp)
      heq2 = NatDivOk.eq(an, 1n+bp, Nat.divmod(an, 1n+bp), h2)
      hlt2 = NatDivOk.lt(an, 1n+bp, Nat.divmod(an, 1n+bp), h2)
      eq12 = Equal.trans(Nat, Nat.add(Nat.mul(1n+bp, q), r), an, Nat.add(Nat.mul(1n+bp, Nat.div(an, 1n+bp)), Nat.mod(an, 1n+bp)),
        heq, Equal.sym(Nat, Nat.add(Nat.mul(1n+bp, Nat.div(an, 1n+bp)), Nat.mod(an, 1n+bp)), an, heq2))
      nat_divmod_unique_r(1n+bp, q, r, Nat.div(an, 1n+bp), Nat.mod(an, 1n+bp), hlt, hlt2, eq12)

law bin_to_nat_div:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_div(a, b)) == Nat.div(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def bin_to_nat_div(a, b):
  +an = B.bin_to_nat(a)
  +bn = B.bin_to_nat(b)
  bool_split_eq(B.bin_is_zero(b),
    z => {B.bin_to_nat(Pair.fst(B.Bin, B.Bin, Bool.pick(B.Bin & B.Bin, z, (B.BNil{}, a), B.bin_divmod_go(a, b)))) == Nat.div(an, bn) : Nat},
    hz =>
      e0 = nat_eq_zero_of_is_eq(bn,
        Equal.trans(Bool, Nat.is_eq(bn, 0n), B.bin_is_zero(b), True{}, Equal.sym(Bool, B.bin_is_zero(b), Nat.is_eq(bn, 0n), bin_is_zero_to_nat(b)), hz))
      Equal.cong(Nat, Nat, x => Nat.div(an, x), 0n, bn, Equal.sym(Nat, bn, 0n, e0)),
    hnz =>
      +hok = bin_divmod_go_ok(a, b, hnz)
      div_unique_pos_q(an, bn, B.bin_to_nat(Pair.fst(B.Bin, B.Bin, B.bin_divmod_go(a, b))), B.bin_to_nat(Pair.snd(B.Bin, B.Bin, B.bin_divmod_go(a, b))),
        bin_pos_of_nonzero(b, hnz), DivOk.eq(an, bn, B.bin_divmod_go(a, b), hok), DivOk.lt(an, bn, B.bin_divmod_go(a, b), hok)))

law bin_to_nat_mod:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_mod(a, b)) == Nat.mod(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def bin_to_nat_mod(a, b):
  +an = B.bin_to_nat(a)
  +bn = B.bin_to_nat(b)
  bool_split_eq(B.bin_is_zero(b),
    z => {B.bin_to_nat(Pair.snd(B.Bin, B.Bin, Bool.pick(B.Bin & B.Bin, z, (B.BNil{}, a), B.bin_divmod_go(a, b)))) == Nat.mod(an, bn) : Nat},
    hz =>
      e0 = nat_eq_zero_of_is_eq(bn,
        Equal.trans(Bool, Nat.is_eq(bn, 0n), B.bin_is_zero(b), True{}, Equal.sym(Bool, B.bin_is_zero(b), Nat.is_eq(bn, 0n), bin_is_zero_to_nat(b)), hz))
      Equal.cong(Nat, Nat, x => Nat.mod(an, x), 0n, bn, Equal.sym(Nat, bn, 0n, e0)),
    hnz =>
      +hok = bin_divmod_go_ok(a, b, hnz)
      div_unique_pos_r(an, bn, B.bin_to_nat(Pair.fst(B.Bin, B.Bin, B.bin_divmod_go(a, b))), B.bin_to_nat(Pair.snd(B.Bin, B.Bin, B.bin_divmod_go(a, b))),
        bin_pos_of_nonzero(b, hnz), DivOk.eq(an, bn, B.bin_divmod_go(a, b), hok), DivOk.lt(an, bn, B.bin_divmod_go(a, b), hok)))

# ============================================================
# 7. Bitwise Nat operations (matching AnTT Prim.Native.Nat.bit_*)
# ============================================================

type BitOp is Data:
  OpAnd{}
  OpOr{}
  OpXor{}

def bit_zero(op: BitOp, b: Nat) -> Nat:
  match op:
    case OpAnd{}: 0n
    case OpOr{}: b
    case OpXor{}: b

def nat_differ(x: Nat, y: Nat) -> Nat:
  match x y:
    case 0n _: y
    case 1n+xp 0n: 1n+xp
    case 1n+xp 1n+yp: nat_differ(xp, yp)

def bit_digit(op: BitOp, x: Nat, y: Nat) -> Nat:
  match op:
    case OpAnd{}: Nat.min(x, y)
    case OpOr{}: Nat.max(x, y)
    case OpXor{}: nat_differ(x, y)

def nat_digits(+op: BitOp, n: Nat, a: Nat, b: Nat) -> Nat:
  match n:
    case 0n: bit_zero(op, b)
    case 1n+np:
      match a:
        case 0n: bit_zero(op, b)
        case 1n+ap:
          +aap = ap
          +bb = b
          Nat.add(Nat.mul(nat_digits(op, np, Nat.div(1n+aap, 2n), Nat.div(bb, 2n)), 2n),
            bit_digit(op, Nat.mod(1n+aap, 2n), Nat.mod(bb, 2n)))

def nat_bitwise(+op: BitOp, +a: Nat, b: Nat) -> Nat:
  nat_digits(op, a, a, b)

def nat_bit_and(a: Nat, b: Nat) -> Nat:
  nat_bitwise(OpAnd{}, a, b)

def nat_bit_or(a: Nat, b: Nat) -> Nat:
  nat_bitwise(OpOr{}, a, b)

def nat_bit_xor(a: Nat, b: Nat) -> Nat:
  nat_bitwise(OpXor{}, a, b)

def bin_bitop(op: BitOp, a: B.Bin, b: B.Bin) -> B.Bin:
  match op:
    case OpAnd{}: B.bin_and(a, b)
    case OpOr{}: B.bin_or(a, b)
    case OpXor{}: B.bin_xor(a, b)

def bool_bitop(op: BitOp, a: Bool, b: Bool) -> Bool:
  match op:
    case OpAnd{}: Bool.and(a, b)
    case OpOr{}: Bool.or(a, b)
    case OpXor{}: Bool.xor(a, b)

law nat_div2_double:
  for +a: Nat
  {Nat.div(Nat.double(a), 2n) == a : Nat}
def nat_div2_double(a):
  +h = nat_divmod_ok(Nat.double(a), 1n)
  heq = NatDivOk.eq(Nat.double(a), 2n, Nat.divmod(Nat.double(a), 2n), h)
  hlt = NatDivOk.lt(Nat.double(a), 2n, Nat.divmod(Nat.double(a), 2n), h)
  e0 = Equal.trans(Nat, Nat.add(Nat.mul(2n, a), 0n), Nat.mul(2n, a), Nat.double(a),
    nat_add_zero(Nat.mul(2n, a)),
    Equal.trans(Nat, Nat.mul(2n, a), Nat.mul(a, 2n), Nat.double(a), nat_mul_comm(2n, a), nat_mul_two(a)))
  nat_divmod_unique_q(2n, Nat.div(Nat.double(a), 2n), Nat.mod(Nat.double(a), 2n), a, 0n, hlt, {==},
    Equal.trans(Nat, Nat.add(Nat.mul(2n, Nat.div(Nat.double(a), 2n)), Nat.mod(Nat.double(a), 2n)), Nat.double(a), Nat.add(Nat.mul(2n, a), 0n),
      heq, Equal.sym(Nat, Nat.add(Nat.mul(2n, a), 0n), Nat.double(a), e0)))

law nat_mod2_double:
  for +a: Nat
  {Nat.mod(Nat.double(a), 2n) == 0n : Nat}
def nat_mod2_double(a):
  +h = nat_divmod_ok(Nat.double(a), 1n)
  heq = NatDivOk.eq(Nat.double(a), 2n, Nat.divmod(Nat.double(a), 2n), h)
  hlt = NatDivOk.lt(Nat.double(a), 2n, Nat.divmod(Nat.double(a), 2n), h)
  e0 = Equal.trans(Nat, Nat.add(Nat.mul(2n, a), 0n), Nat.mul(2n, a), Nat.double(a),
    nat_add_zero(Nat.mul(2n, a)),
    Equal.trans(Nat, Nat.mul(2n, a), Nat.mul(a, 2n), Nat.double(a), nat_mul_comm(2n, a), nat_mul_two(a)))
  nat_divmod_unique_r(2n, Nat.div(Nat.double(a), 2n), Nat.mod(Nat.double(a), 2n), a, 0n, hlt, {==},
    Equal.trans(Nat, Nat.add(Nat.mul(2n, Nat.div(Nat.double(a), 2n)), Nat.mod(Nat.double(a), 2n)), Nat.double(a), Nat.add(Nat.mul(2n, a), 0n),
      heq, Equal.sym(Nat, Nat.add(Nat.mul(2n, a), 0n), Nat.double(a), e0)))

law nat_div2_succ_double:
  for +a: Nat
  {Nat.div(1n+Nat.double(a), 2n) == a : Nat}
def nat_div2_succ_double(a):
  +h = nat_divmod_ok(1n+Nat.double(a), 1n)
  heq = NatDivOk.eq(1n+Nat.double(a), 2n, Nat.divmod(1n+Nat.double(a), 2n), h)
  hlt = NatDivOk.lt(1n+Nat.double(a), 2n, Nat.divmod(1n+Nat.double(a), 2n), h)
  e0 = Equal.trans(Nat, Nat.add(Nat.mul(2n, a), 1n), 1n+Nat.mul(2n, a), 1n+Nat.double(a),
    nat_add_one(Nat.mul(2n, a)),
    Equal.cong(Nat, Nat, x => 1n+x, Nat.mul(2n, a), Nat.double(a),
      Equal.trans(Nat, Nat.mul(2n, a), Nat.mul(a, 2n), Nat.double(a), nat_mul_comm(2n, a), nat_mul_two(a))))
  nat_divmod_unique_q(2n, Nat.div(1n+Nat.double(a), 2n), Nat.mod(1n+Nat.double(a), 2n), a, 1n, hlt, {==},
    Equal.trans(Nat, Nat.add(Nat.mul(2n, Nat.div(1n+Nat.double(a), 2n)), Nat.mod(1n+Nat.double(a), 2n)), 1n+Nat.double(a), Nat.add(Nat.mul(2n, a), 1n),
      heq, Equal.sym(Nat, Nat.add(Nat.mul(2n, a), 1n), 1n+Nat.double(a), e0)))

law nat_mod2_succ_double:
  for +a: Nat
  {Nat.mod(1n+Nat.double(a), 2n) == 1n : Nat}
def nat_mod2_succ_double(a):
  +h = nat_divmod_ok(1n+Nat.double(a), 1n)
  heq = NatDivOk.eq(1n+Nat.double(a), 2n, Nat.divmod(1n+Nat.double(a), 2n), h)
  hlt = NatDivOk.lt(1n+Nat.double(a), 2n, Nat.divmod(1n+Nat.double(a), 2n), h)
  e0 = Equal.trans(Nat, Nat.add(Nat.mul(2n, a), 1n), 1n+Nat.mul(2n, a), 1n+Nat.double(a),
    nat_add_one(Nat.mul(2n, a)),
    Equal.cong(Nat, Nat, x => 1n+x, Nat.mul(2n, a), Nat.double(a),
      Equal.trans(Nat, Nat.mul(2n, a), Nat.mul(a, 2n), Nat.double(a), nat_mul_comm(2n, a), nat_mul_two(a))))
  nat_divmod_unique_r(2n, Nat.div(1n+Nat.double(a), 2n), Nat.mod(1n+Nat.double(a), 2n), a, 1n, hlt, {==},
    Equal.trans(Nat, Nat.add(Nat.mul(2n, Nat.div(1n+Nat.double(a), 2n)), Nat.mod(1n+Nat.double(a), 2n)), 1n+Nat.double(a), Nat.add(Nat.mul(2n, a), 1n),
      heq, Equal.sym(Nat, Nat.add(Nat.mul(2n, a), 1n), 1n+Nat.double(a), e0)))

law nat_div2_succ_le_go:
  for +a: Nat
  for +q: Nat
  for +r: Nat
  for heq: {Nat.add(Nat.mul(2n, q), r) == 1n+a : Nat}
  {Nat.is_le(q, a) == True{} : Bool}
def nat_div2_succ_le_go(a, q, r, heq):
  match q:
    case 0n: nat_le_zero_l(a)
    case 1n+qp:
      e2q = Equal.trans(Nat, Nat.mul(2n, 1n+qp), Nat.double(1n+qp), 2n+Nat.add(qp, qp),
        Equal.trans(Nat, Nat.mul(2n, 1n+qp), Nat.mul(1n+qp, 2n), Nat.double(1n+qp), nat_mul_comm(2n, 1n+qp), nat_mul_two(1n+qp)),
        Equal.cong(Nat, Nat, x => 2n+x, Nat.double(qp), Nat.add(qp, qp), nat_double_eq_add(qp)))
      ea = Equal.cong(Nat, Nat, x => nat_pred(x), 2n+Nat.add(Nat.add(qp, qp), r), 1n+a,
        Equal.trans(Nat, 2n+Nat.add(Nat.add(qp, qp), r), Nat.add(Nat.mul(2n, 1n+qp), r), 1n+a,
          Equal.cong(Nat, Nat, x => Nat.add(x, r), 2n+Nat.add(qp, qp), Nat.mul(2n, 1n+qp),
            Equal.sym(Nat, Nat.mul(2n, 1n+qp), 2n+Nat.add(qp, qp), e2q)), heq))
      %ea : {Nat.is_le(1n+qp, _) == True{} : Bool}
      nat_le_trans(qp, Nat.add(qp, qp), Nat.add(Nat.add(qp, qp), r), nat_le_add_r(qp, qp), nat_le_add_r(Nat.add(qp, qp), r))

law nat_div2_succ_le:
  for +a: Nat
  {Nat.is_le(Nat.div(1n+a, 2n), a) == True{} : Bool}
def nat_div2_succ_le(a):
  +h = nat_divmod_ok(1n+a, 1n)
  nat_div2_succ_le_go(a, Nat.div(1n+a, 2n), Nat.mod(1n+a, 2n), NatDivOk.eq(1n+a, 2n, Nat.divmod(1n+a, 2n), h))

law nat_eq_of_le_not_le_pred:
  for a: Nat
  for p: Nat
  for h1: {Nat.is_le(a, 1n+p) == True{} : Bool}
  for h2: {Nat.is_le(a, p) == False{} : Bool}
  {a == 1n+p : Nat}
def nat_eq_of_le_not_le_pred(a, p, h1, h2):
  match a p:
    case 0n _: Empty.absurd({0n == 1n+p : Nat},
      bool_true_ne_false(Equal.trans(Bool, True{}, Nat.is_le(0n, p), False{}, Equal.sym(Bool, Nat.is_le(0n, p), True{}, nat_le_zero_l(p)), h2)))
    case 1n+0n 0n: {==}
    case 1n+1n+app 0n: Empty.absurd({2n+app == 1n : Nat}, bool_false_ne_true(h1))
    case 1n+ap 1n+pp:
      Equal.cong(Nat, Nat, x => 1n+x, ap, 1n+pp, nat_eq_of_le_not_le_pred(ap, pp, h1, h2))

law digits_more:
  for +op: BitOp
  for n: Nat
  for a: Nat
  for b: Nat
  for h: {Nat.is_le(a, n) == True{} : Bool}
  {nat_digits(op, 1n+n, a, b) == nat_digits(op, n, a, b) : Nat}
def digits_more(op, n, a, b, h):
  match n a:
    case 0n 0n: {==}
    case 0n 1n+ap: Empty.absurd({nat_digits(op, 1n, 1n+ap, b) == nat_digits(op, 0n, 1n+ap, b) : Nat}, bool_false_ne_true(h))
    case 1n+_ 0n: {==}
    case 1n+np 1n+ap:
      +nnp = np
      +aap = ap
      +bb = b
      h_div = nat_le_trans(Nat.div(1n+aap, 2n), aap, nnp, nat_div2_succ_le(aap), h)
      Equal.cong(Nat, Nat,
        x => Nat.add(Nat.mul(x, 2n), bit_digit(op, Nat.mod(1n+aap, 2n), Nat.mod(bb, 2n))),
        nat_digits(op, 1n+nnp, Nat.div(1n+aap, 2n), Nat.div(bb, 2n)),
        nat_digits(op, nnp, Nat.div(1n+aap, 2n), Nat.div(bb, 2n)),
        digits_more(op, nnp, Nat.div(1n+aap, 2n), Nat.div(bb, 2n), h_div))

law digits_enough:
  for +op: BitOp
  for +n: Nat
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_le(a, n) == True{} : Bool}
  {nat_digits(op, n, a, b) == nat_bitwise(op, a, b) : Nat}
def digits_enough(op, n, a, b, h):
  match n:
    case 0n:
      match a:
        case 0n: {==}
        case 1n+ap: Empty.absurd({nat_digits(op, 0n, 1n+ap, b) == nat_bitwise(op, 1n+ap, b) : Nat}, bool_false_ne_true(h))
    case 1n+np:
      bool_split_eq(Nat.is_le(a, np),
        c => {nat_digits(op, 1n+np, a, b) == nat_bitwise(op, a, b) : Nat},
        ht => Equal.trans(Nat, nat_digits(op, 1n+np, a, b), nat_digits(op, np, a, b), nat_bitwise(op, a, b),
          digits_more(op, np, a, b, ht), digits_enough(op, np, a, b, ht)),
        hf =>
          ea = nat_eq_of_le_not_le_pred(a, np, h, hf)
          Equal.cong(Nat, Nat, k => nat_digits(op, k, a, b), 1n+np, a, Equal.sym(Nat, a, 1n+np, ea)))

law nat_bitwise_step:
  for +op: BitOp
  for +a: Nat
  for +b: Nat
  {nat_bitwise(op, 1n+a, b) ==
   Nat.add(Nat.mul(nat_bitwise(op, Nat.div(1n+a, 2n), Nat.div(b, 2n)), 2n),
     bit_digit(op, Nat.mod(1n+a, 2n), Nat.mod(b, 2n))) : Nat}
def nat_bitwise_step(op, a, b):
  Equal.cong(Nat, Nat,
    x => Nat.add(Nat.mul(x, 2n), bit_digit(op, Nat.mod(1n+a, 2n), Nat.mod(b, 2n))),
    nat_digits(op, a, Nat.div(1n+a, 2n), Nat.div(b, 2n)),
    nat_bitwise(op, Nat.div(1n+a, 2n), Nat.div(b, 2n)),
    digits_enough(op, a, Nat.div(1n+a, 2n), Nat.div(b, 2n), nat_div2_succ_le(a)))

law bit_digit_bool:
  for op: BitOp
  for x: Bool
  for y: Bool
  {bit_digit(op, bool_nat(x), bool_nat(y)) == bool_nat(bool_bitop(op, x, y)) : Nat}
def bit_digit_bool(op, x, y):
  match op x y:
    case OpAnd{} False{} False{}: {==}
    case OpAnd{} False{} True{}: {==}
    case OpAnd{} True{} False{}: {==}
    case OpAnd{} True{} True{}: {==}
    case OpOr{} False{} False{}: {==}
    case OpOr{} False{} True{}: {==}
    case OpOr{} True{} False{}: {==}
    case OpOr{} True{} True{}: {==}
    case OpXor{} False{} False{}: {==}
    case OpXor{} False{} True{}: {==}
    case OpXor{} True{} False{}: {==}
    case OpXor{} True{} True{}: {==}

law bit_digit_00:
  for op: BitOp
  {bit_digit(op, 0n, 0n) == 0n : Nat}
def bit_digit_00(op):
  match op:
    case OpAnd{}: {==}
    case OpOr{}: {==}
    case OpXor{}: {==}

law bool_bitop_ff:
  for op: BitOp
  {bool_nat(bool_bitop(op, False{}, False{})) == 0n : Nat}
def bool_bitop_ff(op):
  match op:
    case OpAnd{}: {==}
    case OpOr{}: {==}
    case OpXor{}: {==}

law bit_zero_double:
  for op: BitOp
  for x: Nat
  {Nat.double(bit_zero(op, x)) == bit_zero(op, Nat.double(x)) : Nat}
def bit_zero_double(op, x):
  match op:
    case OpAnd{}: {==}
    case OpOr{}: {==}
    case OpXor{}: {==}

law bit_zero_succ_double:
  for op: BitOp
  for x: Nat
  {Nat.add(bool_nat(bool_bitop(op, True{}, False{})), Nat.double(bit_zero(op, x))) == bit_zero(op, 1n+Nat.double(x)) : Nat}
def bit_zero_succ_double(op, x):
  match op:
    case OpAnd{}: {==}
    case OpOr{}: {==}
    case OpXor{}: {==}

law bin_bitop_nil_r_to_nat:
  for op: BitOp
  for a: B.Bin
  {B.bin_to_nat(bin_bitop(op, a, B.BNil{})) == bit_zero(op, B.bin_to_nat(a)) : Nat}
def bin_bitop_nil_r_to_nat(op, a):
  match op a:
    case OpAnd{} B.BNil{}: {==}
    case OpAnd{} B.BCon{_, _}: {==}
    case OpOr{} B.BNil{}: {==}
    case OpOr{} B.BCon{_, _}: {==}
    case OpXor{} B.BNil{}: {==}
    case OpXor{} B.BCon{_, _}: {==}

law bin_bitop_bcon_eq:
  for op: BitOp
  for ab: Bool
  for at: B.Bin
  for bb: Bool
  for bt: B.Bin
  {bin_bitop(op, B.BCon{ab, at}, B.BCon{bb, bt}) == B.bin_cons(bool_bitop(op, ab, bb), bin_bitop(op, at, bt)) : B.Bin}
def bin_bitop_bcon_eq(op, ab, at, bb, bt):
  match op:
    case OpAnd{}: {==}
    case OpOr{}: {==}
    case OpXor{}: {==}

law bool_pick_to_add_double:
  for b: Bool
  for x: Nat
  {Bool.pick(Nat, b, 1n+Nat.double(x), Nat.double(x)) == Nat.add(bool_nat(b), Nat.double(x)) : Nat}
def bool_pick_to_add_double(b, x):
  match b:
    case False{}: {==}
    case True{}: {==}

law bit_zero_00:
  for op: BitOp
  for b: Nat
  {bit_zero(op, Nat.double(b)) == Nat.double(bit_zero(op, b)) : Nat}
def bit_zero_00(op, b):
  match op:
    case OpAnd{}: {==}
    case OpOr{}: {==}
    case OpXor{}: {==}

law bit_zero_01:
  for op: BitOp
  for b: Nat
  {bit_zero(op, 1n+Nat.double(b)) == Nat.add(bool_nat(bool_bitop(op, False{}, True{})), Nat.double(bit_zero(op, b))) : Nat}
def bit_zero_01(op, b):
  match op:
    case OpAnd{}: {==}
    case OpOr{}: {==}
    case OpXor{}: {==}

law bit_zero_nil:
  for op: BitOp
  {bit_zero(op, 0n) == 0n : Nat}
def bit_zero_nil(op):
  match op:
    case OpAnd{}: {==}
    case OpOr{}: {==}
    case OpXor{}: {==}

law bin_bitop_nil_l_to_nat:
  for op: BitOp
  for b: B.Bin
  {B.bin_to_nat(bin_bitop(op, B.BNil{}, b)) == bit_zero(op, B.bin_to_nat(b)) : Nat}
def bin_bitop_nil_l_to_nat(op, b):
  match op b:
    case OpAnd{} B.BNil{}: {==}
    case OpAnd{} B.BCon{_, _}: {==}
    case OpOr{} B.BNil{}: {==}
    case OpOr{} B.BCon{_, _}: {==}
    case OpXor{} B.BNil{}: {==}
    case OpXor{} B.BCon{_, _}: {==}

law nat_bitwise_double_00:
  for +op: BitOp
  for +a: Nat
  for +b: Nat
  {nat_bitwise(op, Nat.double(a), Nat.double(b)) == Nat.double(nat_bitwise(op, a, b)) : Nat}
def nat_bitwise_double_00(op, a, b):
  match a:
    case 0n: bit_zero_00(op, b)
    case 1n+ap:
      +aa = {1n+ap : Nat}
      e_step = nat_bitwise_step(op, 1n+Nat.double(ap), Nat.double(b))
      e_da = nat_div2_double(aa)
      e_ma = nat_mod2_double(aa)
      e_db = nat_div2_double(b)
      e_mb = nat_mod2_double(b)
      e_r = Equal.trans(Nat,
        Nat.add(Nat.mul(nat_bitwise(op, Nat.div(Nat.double(aa), 2n), Nat.div(Nat.double(b), 2n)), 2n),
          bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(Nat.double(b), 2n))),
        Nat.add(Nat.mul(nat_bitwise(op, aa, b), 2n), 0n),
        Nat.double(nat_bitwise(op, aa, b)),
        Equal.trans(Nat,
          Nat.add(Nat.mul(nat_bitwise(op, Nat.div(Nat.double(aa), 2n), Nat.div(Nat.double(b), 2n)), 2n),
            bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(Nat.double(b), 2n))),
          Nat.add(Nat.mul(nat_bitwise(op, aa, b), 2n), bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(Nat.double(b), 2n))),
          Nat.add(Nat.mul(nat_bitwise(op, aa, b), 2n), 0n),
          Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(x, 2n), bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(Nat.double(b), 2n))),
            nat_bitwise(op, Nat.div(Nat.double(aa), 2n), Nat.div(Nat.double(b), 2n)), nat_bitwise(op, aa, b),
            Equal.trans(Nat, nat_bitwise(op, Nat.div(Nat.double(aa), 2n), Nat.div(Nat.double(b), 2n)),
              nat_bitwise(op, aa, Nat.div(Nat.double(b), 2n)), nat_bitwise(op, aa, b),
              Equal.cong(Nat, Nat, x => nat_bitwise(op, x, Nat.div(Nat.double(b), 2n)), Nat.div(Nat.double(aa), 2n), aa, e_da),
              Equal.cong(Nat, Nat, y => nat_bitwise(op, aa, y), Nat.div(Nat.double(b), 2n), b, e_db))),
          Equal.cong(Nat, Nat, d => Nat.add(Nat.mul(nat_bitwise(op, aa, b), 2n), d),
            bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(Nat.double(b), 2n)), 0n,
            Equal.trans(Nat, bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(Nat.double(b), 2n)),
              bit_digit(op, 0n, 0n), 0n,
              Equal.trans(Nat, bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(Nat.double(b), 2n)),
                bit_digit(op, 0n, Nat.mod(Nat.double(b), 2n)), bit_digit(op, 0n, 0n),
                Equal.cong(Nat, Nat, x => bit_digit(op, x, Nat.mod(Nat.double(b), 2n)), Nat.mod(Nat.double(aa), 2n), 0n, e_ma),
                Equal.cong(Nat, Nat, y => bit_digit(op, 0n, y), Nat.mod(Nat.double(b), 2n), 0n, e_mb)),
              bit_digit_00(op)))),
        Equal.trans(Nat, Nat.add(Nat.mul(nat_bitwise(op, aa, b), 2n), 0n), Nat.mul(nat_bitwise(op, aa, b), 2n), Nat.double(nat_bitwise(op, aa, b)),
          nat_add_zero(Nat.mul(nat_bitwise(op, aa, b), 2n)), nat_mul_two(nat_bitwise(op, aa, b))))
      Equal.trans(Nat, nat_bitwise(op, Nat.double(aa), Nat.double(b)),
        Nat.add(Nat.mul(nat_bitwise(op, Nat.div(Nat.double(aa), 2n), Nat.div(Nat.double(b), 2n)), 2n),
          bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(Nat.double(b), 2n))),
        Nat.double(nat_bitwise(op, aa, b)), e_step, e_r)

law nat_bitwise_double_01:
  for +op: BitOp
  for +a: Nat
  for +b: Nat
  {nat_bitwise(op, Nat.double(a), 1n+Nat.double(b)) ==
   Nat.add(bool_nat(bool_bitop(op, False{}, True{})), Nat.double(nat_bitwise(op, a, b))) : Nat}
def nat_bitwise_double_01(op, a, b):
  match a:
    case 0n: bit_zero_01(op, b)
    case 1n+ap:
      +aa = {1n+ap : Nat}
      e_step = nat_bitwise_step(op, 1n+Nat.double(ap), 1n+Nat.double(b))
      e_da = nat_div2_double(aa)
      e_ma = nat_mod2_double(aa)
      e_db = nat_div2_succ_double(b)
      e_mb = nat_mod2_succ_double(b)
      +d = bool_nat(bool_bitop(op, False{}, True{}))
      e_r = Equal.trans(Nat,
        Nat.add(Nat.mul(nat_bitwise(op, Nat.div(Nat.double(aa), 2n), Nat.div(1n+Nat.double(b), 2n)), 2n),
          bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(1n+Nat.double(b), 2n))),
        Nat.add(Nat.double(nat_bitwise(op, aa, b)), d),
        Nat.add(d, Nat.double(nat_bitwise(op, aa, b))),
        Equal.trans(Nat,
          Nat.add(Nat.mul(nat_bitwise(op, Nat.div(Nat.double(aa), 2n), Nat.div(1n+Nat.double(b), 2n)), 2n),
            bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(1n+Nat.double(b), 2n))),
          Nat.add(Nat.double(nat_bitwise(op, aa, b)), bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(1n+Nat.double(b), 2n))),
          Nat.add(Nat.double(nat_bitwise(op, aa, b)), d),
          Equal.cong(Nat, Nat, x => Nat.add(x, bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(1n+Nat.double(b), 2n))),
            Nat.mul(nat_bitwise(op, Nat.div(Nat.double(aa), 2n), Nat.div(1n+Nat.double(b), 2n)), 2n), Nat.double(nat_bitwise(op, aa, b)),
            Equal.trans(Nat, Nat.mul(nat_bitwise(op, Nat.div(Nat.double(aa), 2n), Nat.div(1n+Nat.double(b), 2n)), 2n),
              Nat.mul(nat_bitwise(op, aa, b), 2n), Nat.double(nat_bitwise(op, aa, b)),
              Equal.cong(Nat, Nat, x => Nat.mul(x, 2n),
                nat_bitwise(op, Nat.div(Nat.double(aa), 2n), Nat.div(1n+Nat.double(b), 2n)), nat_bitwise(op, aa, b),
                Equal.trans(Nat, nat_bitwise(op, Nat.div(Nat.double(aa), 2n), Nat.div(1n+Nat.double(b), 2n)),
                  nat_bitwise(op, aa, Nat.div(1n+Nat.double(b), 2n)), nat_bitwise(op, aa, b),
                  Equal.cong(Nat, Nat, x => nat_bitwise(op, x, Nat.div(1n+Nat.double(b), 2n)), Nat.div(Nat.double(aa), 2n), aa, e_da),
                  Equal.cong(Nat, Nat, y => nat_bitwise(op, aa, y), Nat.div(1n+Nat.double(b), 2n), b, e_db))),
              nat_mul_two(nat_bitwise(op, aa, b)))),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.double(nat_bitwise(op, aa, b)), z),
            bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(1n+Nat.double(b), 2n)), d,
            Equal.trans(Nat, bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(1n+Nat.double(b), 2n)),
              bit_digit(op, 0n, 1n), d,
              Equal.trans(Nat, bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(1n+Nat.double(b), 2n)),
                bit_digit(op, 0n, Nat.mod(1n+Nat.double(b), 2n)), bit_digit(op, 0n, 1n),
                Equal.cong(Nat, Nat, x => bit_digit(op, x, Nat.mod(1n+Nat.double(b), 2n)), Nat.mod(Nat.double(aa), 2n), 0n, e_ma),
                Equal.cong(Nat, Nat, y => bit_digit(op, 0n, y), Nat.mod(1n+Nat.double(b), 2n), 1n, e_mb)),
              bit_digit_bool(op, False{}, True{})))),
        nat_add_comm(Nat.double(nat_bitwise(op, aa, b)), d))
      Equal.trans(Nat, nat_bitwise(op, Nat.double(aa), 1n+Nat.double(b)),
        Nat.add(Nat.mul(nat_bitwise(op, Nat.div(Nat.double(aa), 2n), Nat.div(1n+Nat.double(b), 2n)), 2n),
          bit_digit(op, Nat.mod(Nat.double(aa), 2n), Nat.mod(1n+Nat.double(b), 2n))),
        Nat.add(d, Nat.double(nat_bitwise(op, aa, b))), e_step, e_r)

law nat_bitwise_double_10:
  for +op: BitOp
  for +a: Nat
  for +b: Nat
  {nat_bitwise(op, 1n+Nat.double(a), Nat.double(b)) ==
   Nat.add(bool_nat(bool_bitop(op, True{}, False{})), Nat.double(nat_bitwise(op, a, b))) : Nat}
def nat_bitwise_double_10(op, a, b):
  e_step = nat_bitwise_step(op, Nat.double(a), Nat.double(b))
  e_da = nat_div2_succ_double(a)
  e_ma = nat_mod2_succ_double(a)
  e_db = nat_div2_double(b)
  e_mb = nat_mod2_double(b)
  +d = bool_nat(bool_bitop(op, True{}, False{}))
  e_r = Equal.trans(Nat,
    Nat.add(Nat.mul(nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(Nat.double(b), 2n)), 2n),
      bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(Nat.double(b), 2n))),
    Nat.add(Nat.double(nat_bitwise(op, a, b)), d),
    Nat.add(d, Nat.double(nat_bitwise(op, a, b))),
    Equal.trans(Nat,
      Nat.add(Nat.mul(nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(Nat.double(b), 2n)), 2n),
        bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(Nat.double(b), 2n))),
      Nat.add(Nat.double(nat_bitwise(op, a, b)), bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(Nat.double(b), 2n))),
      Nat.add(Nat.double(nat_bitwise(op, a, b)), d),
      Equal.cong(Nat, Nat, x => Nat.add(x, bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(Nat.double(b), 2n))),
        Nat.mul(nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(Nat.double(b), 2n)), 2n), Nat.double(nat_bitwise(op, a, b)),
        Equal.trans(Nat, Nat.mul(nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(Nat.double(b), 2n)), 2n),
          Nat.mul(nat_bitwise(op, a, b), 2n), Nat.double(nat_bitwise(op, a, b)),
          Equal.cong(Nat, Nat, x => Nat.mul(x, 2n),
            nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(Nat.double(b), 2n)), nat_bitwise(op, a, b),
            Equal.trans(Nat, nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(Nat.double(b), 2n)),
              nat_bitwise(op, a, Nat.div(Nat.double(b), 2n)), nat_bitwise(op, a, b),
              Equal.cong(Nat, Nat, x => nat_bitwise(op, x, Nat.div(Nat.double(b), 2n)), Nat.div(1n+Nat.double(a), 2n), a, e_da),
              Equal.cong(Nat, Nat, y => nat_bitwise(op, a, y), Nat.div(Nat.double(b), 2n), b, e_db))),
          nat_mul_two(nat_bitwise(op, a, b)))),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.double(nat_bitwise(op, a, b)), z),
        bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(Nat.double(b), 2n)), d,
        Equal.trans(Nat, bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(Nat.double(b), 2n)),
          bit_digit(op, 1n, 0n), d,
          Equal.trans(Nat, bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(Nat.double(b), 2n)),
            bit_digit(op, 1n, Nat.mod(Nat.double(b), 2n)), bit_digit(op, 1n, 0n),
            Equal.cong(Nat, Nat, x => bit_digit(op, x, Nat.mod(Nat.double(b), 2n)), Nat.mod(1n+Nat.double(a), 2n), 1n, e_ma),
            Equal.cong(Nat, Nat, y => bit_digit(op, 1n, y), Nat.mod(Nat.double(b), 2n), 0n, e_mb)),
          bit_digit_bool(op, True{}, False{})))),
    nat_add_comm(Nat.double(nat_bitwise(op, a, b)), d))
  Equal.trans(Nat, nat_bitwise(op, 1n+Nat.double(a), Nat.double(b)),
    Nat.add(Nat.mul(nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(Nat.double(b), 2n)), 2n),
      bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(Nat.double(b), 2n))),
    Nat.add(d, Nat.double(nat_bitwise(op, a, b))), e_step, e_r)

law nat_bitwise_double_11:
  for +op: BitOp
  for +a: Nat
  for +b: Nat
  {nat_bitwise(op, 1n+Nat.double(a), 1n+Nat.double(b)) ==
   Nat.add(bool_nat(bool_bitop(op, True{}, True{})), Nat.double(nat_bitwise(op, a, b))) : Nat}
def nat_bitwise_double_11(op, a, b):
  e_step = nat_bitwise_step(op, Nat.double(a), 1n+Nat.double(b))
  e_da = nat_div2_succ_double(a)
  e_ma = nat_mod2_succ_double(a)
  e_db = nat_div2_succ_double(b)
  e_mb = nat_mod2_succ_double(b)
  +d = bool_nat(bool_bitop(op, True{}, True{}))
  e_r = Equal.trans(Nat,
    Nat.add(Nat.mul(nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(1n+Nat.double(b), 2n)), 2n),
      bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(1n+Nat.double(b), 2n))),
    Nat.add(Nat.double(nat_bitwise(op, a, b)), d),
    Nat.add(d, Nat.double(nat_bitwise(op, a, b))),
    Equal.trans(Nat,
      Nat.add(Nat.mul(nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(1n+Nat.double(b), 2n)), 2n),
        bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(1n+Nat.double(b), 2n))),
      Nat.add(Nat.double(nat_bitwise(op, a, b)), bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(1n+Nat.double(b), 2n))),
      Nat.add(Nat.double(nat_bitwise(op, a, b)), d),
      Equal.cong(Nat, Nat, x => Nat.add(x, bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(1n+Nat.double(b), 2n))),
        Nat.mul(nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(1n+Nat.double(b), 2n)), 2n), Nat.double(nat_bitwise(op, a, b)),
        Equal.trans(Nat, Nat.mul(nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(1n+Nat.double(b), 2n)), 2n),
          Nat.mul(nat_bitwise(op, a, b), 2n), Nat.double(nat_bitwise(op, a, b)),
          Equal.cong(Nat, Nat, x => Nat.mul(x, 2n),
            nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(1n+Nat.double(b), 2n)), nat_bitwise(op, a, b),
            Equal.trans(Nat, nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(1n+Nat.double(b), 2n)),
              nat_bitwise(op, a, Nat.div(1n+Nat.double(b), 2n)), nat_bitwise(op, a, b),
              Equal.cong(Nat, Nat, x => nat_bitwise(op, x, Nat.div(1n+Nat.double(b), 2n)), Nat.div(1n+Nat.double(a), 2n), a, e_da),
              Equal.cong(Nat, Nat, y => nat_bitwise(op, a, y), Nat.div(1n+Nat.double(b), 2n), b, e_db))),
          nat_mul_two(nat_bitwise(op, a, b)))),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.double(nat_bitwise(op, a, b)), z),
        bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(1n+Nat.double(b), 2n)), d,
        Equal.trans(Nat, bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(1n+Nat.double(b), 2n)),
          bit_digit(op, 1n, 1n), d,
          Equal.trans(Nat, bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(1n+Nat.double(b), 2n)),
            bit_digit(op, 1n, Nat.mod(1n+Nat.double(b), 2n)), bit_digit(op, 1n, 1n),
            Equal.cong(Nat, Nat, x => bit_digit(op, x, Nat.mod(1n+Nat.double(b), 2n)), Nat.mod(1n+Nat.double(a), 2n), 1n, e_ma),
            Equal.cong(Nat, Nat, y => bit_digit(op, 1n, y), Nat.mod(1n+Nat.double(b), 2n), 1n, e_mb)),
          bit_digit_bool(op, True{}, True{})))),
    nat_add_comm(Nat.double(nat_bitwise(op, a, b)), d))
  Equal.trans(Nat, nat_bitwise(op, 1n+Nat.double(a), 1n+Nat.double(b)),
    Nat.add(Nat.mul(nat_bitwise(op, Nat.div(1n+Nat.double(a), 2n), Nat.div(1n+Nat.double(b), 2n)), 2n),
      bit_digit(op, Nat.mod(1n+Nat.double(a), 2n), Nat.mod(1n+Nat.double(b), 2n))),
    Nat.add(d, Nat.double(nat_bitwise(op, a, b))), e_step, e_r)

law nat_bitwise_zero_r_go:
  for +op: BitOp
  for +a: B.Bin
  {nat_bitwise(op, B.bin_to_nat(a), 0n) == bit_zero(op, B.bin_to_nat(a)) : Nat}
def nat_bitwise_zero_r_go(op, a):
  match a:
    case B.BNil{}: {==}
    case B.BCon{False{}, at}:
      Equal.trans(Nat, nat_bitwise(op, Nat.double(B.bin_to_nat(at)), 0n), Nat.double(nat_bitwise(op, B.bin_to_nat(at), 0n)),
        bit_zero(op, Nat.double(B.bin_to_nat(at))),
        nat_bitwise_double_00(op, B.bin_to_nat(at), 0n),
        Equal.trans(Nat, Nat.double(nat_bitwise(op, B.bin_to_nat(at), 0n)), Nat.double(bit_zero(op, B.bin_to_nat(at))),
          bit_zero(op, Nat.double(B.bin_to_nat(at))),
          Equal.cong(Nat, Nat, x => Nat.double(x), nat_bitwise(op, B.bin_to_nat(at), 0n), bit_zero(op, B.bin_to_nat(at)), nat_bitwise_zero_r_go(op, at)),
          bit_zero_double(op, B.bin_to_nat(at))))
    case B.BCon{True{}, at}:
      Equal.trans(Nat, nat_bitwise(op, 1n+Nat.double(B.bin_to_nat(at)), 0n),
        Nat.add(bool_nat(bool_bitop(op, True{}, False{})), Nat.double(nat_bitwise(op, B.bin_to_nat(at), 0n))),
        bit_zero(op, 1n+Nat.double(B.bin_to_nat(at))),
        nat_bitwise_double_10(op, B.bin_to_nat(at), 0n),
        Equal.trans(Nat, Nat.add(bool_nat(bool_bitop(op, True{}, False{})), Nat.double(nat_bitwise(op, B.bin_to_nat(at), 0n))),
          Nat.add(bool_nat(bool_bitop(op, True{}, False{})), Nat.double(bit_zero(op, B.bin_to_nat(at)))),
          bit_zero(op, 1n+Nat.double(B.bin_to_nat(at))),
          Equal.cong(Nat, Nat, x => Nat.add(bool_nat(bool_bitop(op, True{}, False{})), Nat.double(x)),
            nat_bitwise(op, B.bin_to_nat(at), 0n), bit_zero(op, B.bin_to_nat(at)), nat_bitwise_zero_r_go(op, at)),
          bit_zero_succ_double(op, B.bin_to_nat(at))))

law nat_bitwise_double_bits:
  for +op: BitOp
  for ab: Bool
  for bb: Bool
  for +a: Nat
  for +b: Nat
  {Nat.add(bool_nat(bool_bitop(op, ab, bb)), Nat.double(nat_bitwise(op, a, b))) ==
   nat_bitwise(op, Nat.add(bool_nat(ab), Nat.double(a)), Nat.add(bool_nat(bb), Nat.double(b))) : Nat}
def nat_bitwise_double_bits(op, ab, bb, a, b):
  match ab bb:
    case False{} False{}:
      Equal.trans(Nat, Nat.add(bool_nat(bool_bitop(op, False{}, False{})), Nat.double(nat_bitwise(op, a, b))),
        Nat.double(nat_bitwise(op, a, b)), nat_bitwise(op, Nat.double(a), Nat.double(b)),
        Equal.cong(Nat, Nat, x => Nat.add(x, Nat.double(nat_bitwise(op, a, b))), bool_nat(bool_bitop(op, False{}, False{})), 0n, bool_bitop_ff(op)),
        Equal.sym(Nat, nat_bitwise(op, Nat.double(a), Nat.double(b)), Nat.double(nat_bitwise(op, a, b)), nat_bitwise_double_00(op, a, b)))
    case False{} True{}:
      Equal.sym(Nat, nat_bitwise(op, Nat.double(a), 1n+Nat.double(b)),
        Nat.add(bool_nat(bool_bitop(op, False{}, True{})), Nat.double(nat_bitwise(op, a, b))),
        nat_bitwise_double_01(op, a, b))
    case True{} False{}:
      Equal.sym(Nat, nat_bitwise(op, 1n+Nat.double(a), Nat.double(b)),
        Nat.add(bool_nat(bool_bitop(op, True{}, False{})), Nat.double(nat_bitwise(op, a, b))),
        nat_bitwise_double_10(op, a, b))
    case True{} True{}:
      Equal.sym(Nat, nat_bitwise(op, 1n+Nat.double(a), 1n+Nat.double(b)),
        Nat.add(bool_nat(bool_bitop(op, True{}, True{})), Nat.double(nat_bitwise(op, a, b))),
        nat_bitwise_double_11(op, a, b))

law bin_to_nat_bitop:
  for +op: BitOp
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(bin_bitop(op, a, b)) == nat_bitwise(op, B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def bin_to_nat_bitop(op, a, b):
  match a b:
    case B.BNil{} _: bin_bitop_nil_l_to_nat(op, b)
    case B.BCon{ab, at} B.BNil{}:
      Equal.trans(Nat, B.bin_to_nat(bin_bitop(op, B.BCon{ab, at}, B.BNil{})), bit_zero(op, B.bin_to_nat(B.BCon{ab, at})),
        nat_bitwise(op, B.bin_to_nat(B.BCon{ab, at}), 0n),
        bin_bitop_nil_r_to_nat(op, B.BCon{ab, at}),
        Equal.sym(Nat, nat_bitwise(op, B.bin_to_nat(B.BCon{ab, at}), 0n), bit_zero(op, B.bin_to_nat(B.BCon{ab, at})),
          nat_bitwise_zero_r_go(op, B.BCon{ab, at})))
    case B.BCon{ab, at} B.BCon{bb, bt}:
      +e_cons = Equal.trans(Nat, B.bin_to_nat(bin_bitop(op, B.BCon{ab, at}, B.BCon{bb, bt})),
        B.bin_to_nat(B.bin_cons(bool_bitop(op, ab, bb), bin_bitop(op, at, bt))),
        Nat.add(bool_nat(bool_bitop(op, ab, bb)), Nat.double(B.bin_to_nat(bin_bitop(op, at, bt)))),
        Equal.cong(B.Bin, Nat, x => B.bin_to_nat(x), bin_bitop(op, B.BCon{ab, at}, B.BCon{bb, bt}),
          B.bin_cons(bool_bitop(op, ab, bb), bin_bitop(op, at, bt)), bin_bitop_bcon_eq(op, ab, at, bb, bt)),
        Equal.trans(Nat, B.bin_to_nat(B.bin_cons(bool_bitop(op, ab, bb), bin_bitop(op, at, bt))),
          Bool.pick(Nat, bool_bitop(op, ab, bb), 1n+Nat.double(B.bin_to_nat(bin_bitop(op, at, bt))), Nat.double(B.bin_to_nat(bin_bitop(op, at, bt)))),
          Nat.add(bool_nat(bool_bitop(op, ab, bb)), Nat.double(B.bin_to_nat(bin_bitop(op, at, bt)))),
          bin_to_nat_cons(bool_bitop(op, ab, bb), bin_bitop(op, at, bt)),
          bool_pick_to_add_double(bool_bitop(op, ab, bb), B.bin_to_nat(bin_bitop(op, at, bt)))))
      +e_ih = Equal.cong(Nat, Nat, x => Nat.add(bool_nat(bool_bitop(op, ab, bb)), Nat.double(x)),
        B.bin_to_nat(bin_bitop(op, at, bt)), nat_bitwise(op, B.bin_to_nat(at), B.bin_to_nat(bt)),
        bin_to_nat_bitop(op, at, bt))
      +e_dbl = Equal.trans(Nat,
        Nat.add(bool_nat(bool_bitop(op, ab, bb)), Nat.double(nat_bitwise(op, B.bin_to_nat(at), B.bin_to_nat(bt)))),
        nat_bitwise(op, Nat.add(bool_nat(ab), Nat.double(B.bin_to_nat(at))), Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt)))),
        nat_bitwise(op, B.bin_to_nat(B.BCon{ab, at}), B.bin_to_nat(B.BCon{bb, bt})),
        nat_bitwise_double_bits(op, ab, bb, B.bin_to_nat(at), B.bin_to_nat(bt)),
        Equal.trans(Nat,
          nat_bitwise(op, Nat.add(bool_nat(ab), Nat.double(B.bin_to_nat(at))), Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt)))),
          nat_bitwise(op, B.bin_to_nat(B.BCon{ab, at}), Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt)))),
          nat_bitwise(op, B.bin_to_nat(B.BCon{ab, at}), B.bin_to_nat(B.BCon{bb, bt})),
          Equal.cong(Nat, Nat, x => nat_bitwise(op, x, Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt)))),
            Nat.add(bool_nat(ab), Nat.double(B.bin_to_nat(at))), B.bin_to_nat(B.BCon{ab, at}),
            Equal.sym(Nat, B.bin_to_nat(B.BCon{ab, at}), Nat.add(bool_nat(ab), Nat.double(B.bin_to_nat(at))), bin_to_nat_bcon(ab, at))),
          Equal.cong(Nat, Nat, y => nat_bitwise(op, B.bin_to_nat(B.BCon{ab, at}), y),
            Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt))), B.bin_to_nat(B.BCon{bb, bt}),
            Equal.sym(Nat, B.bin_to_nat(B.BCon{bb, bt}), Nat.add(bool_nat(bb), Nat.double(B.bin_to_nat(bt))), bin_to_nat_bcon(bb, bt)))))
      Equal.trans(Nat, B.bin_to_nat(bin_bitop(op, B.BCon{ab, at}, B.BCon{bb, bt})),
        Nat.add(bool_nat(bool_bitop(op, ab, bb)), Nat.double(B.bin_to_nat(bin_bitop(op, at, bt)))),
        nat_bitwise(op, B.bin_to_nat(B.BCon{ab, at}), B.bin_to_nat(B.BCon{bb, bt})),
        e_cons,
        Equal.trans(Nat, Nat.add(bool_nat(bool_bitop(op, ab, bb)), Nat.double(B.bin_to_nat(bin_bitop(op, at, bt)))),
          Nat.add(bool_nat(bool_bitop(op, ab, bb)), Nat.double(nat_bitwise(op, B.bin_to_nat(at), B.bin_to_nat(bt)))),
          nat_bitwise(op, B.bin_to_nat(B.BCon{ab, at}), B.bin_to_nat(B.BCon{bb, bt})),
          e_ih, e_dbl))

law bin_to_nat_and:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_and(a, b)) == nat_bit_and(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def bin_to_nat_and(a, b):
  bin_to_nat_bitop(OpAnd{}, a, b)

law bin_to_nat_or:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_or(a, b)) == nat_bit_or(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def bin_to_nat_or(a, b):
  bin_to_nat_bitop(OpOr{}, a, b)

law bin_to_nat_xor:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_to_nat(B.bin_xor(a, b)) == nat_bit_xor(B.bin_to_nat(a), B.bin_to_nat(b)) : Nat}
def bin_to_nat_xor(a, b):
  bin_to_nat_bitop(OpXor{}, a, b)

law bin_and_nat:
  for +a: Nat
  for +b: Nat
  {B.nat_to_bin(nat_bit_and(a, b)) == B.bin_and(B.nat_to_bin(a), B.nat_to_bin(b)) : B.Bin}
def bin_and_nat(a, b):
  +x = B.nat_to_bin(a)
  +y = B.nat_to_bin(b)
  bin_eq_of_to_nat(B.nat_to_bin(nat_bit_and(a, b)), B.bin_and(x, y),
    nat_to_bin_canon(nat_bit_and(a, b)), bin_and_canon(x, y),
    Equal.trans(Nat, B.bin_to_nat(B.nat_to_bin(nat_bit_and(a, b))), nat_bit_and(a, b), B.bin_to_nat(B.bin_and(x, y)),
      bin_to_nat_nat_to_bin(nat_bit_and(a, b)),
      Equal.trans(Nat, nat_bit_and(a, b), nat_bit_and(B.bin_to_nat(x), B.bin_to_nat(y)), B.bin_to_nat(B.bin_and(x, y)),
        Equal.trans(Nat, nat_bit_and(a, b), nat_bit_and(B.bin_to_nat(x), b), nat_bit_and(B.bin_to_nat(x), B.bin_to_nat(y)),
          Equal.cong(Nat, Nat, k => nat_bit_and(k, b), a, B.bin_to_nat(x), Equal.sym(Nat, B.bin_to_nat(x), a, bin_to_nat_nat_to_bin(a))),
          Equal.cong(Nat, Nat, k => nat_bit_and(B.bin_to_nat(x), k), b, B.bin_to_nat(y), Equal.sym(Nat, B.bin_to_nat(y), b, bin_to_nat_nat_to_bin(b)))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_and(x, y)), nat_bit_and(B.bin_to_nat(x), B.bin_to_nat(y)), bin_to_nat_and(x, y)))))

law bin_or_nat:
  for +a: Nat
  for +b: Nat
  {B.nat_to_bin(nat_bit_or(a, b)) == B.bin_or(B.nat_to_bin(a), B.nat_to_bin(b)) : B.Bin}
def bin_or_nat(a, b):
  +x = B.nat_to_bin(a)
  +y = B.nat_to_bin(b)
  bin_eq_of_to_nat(B.nat_to_bin(nat_bit_or(a, b)), B.bin_or(x, y),
    nat_to_bin_canon(nat_bit_or(a, b)), bin_or_canon(x, y, nat_to_bin_canon(a), nat_to_bin_canon(b)),
    Equal.trans(Nat, B.bin_to_nat(B.nat_to_bin(nat_bit_or(a, b))), nat_bit_or(a, b), B.bin_to_nat(B.bin_or(x, y)),
      bin_to_nat_nat_to_bin(nat_bit_or(a, b)),
      Equal.trans(Nat, nat_bit_or(a, b), nat_bit_or(B.bin_to_nat(x), B.bin_to_nat(y)), B.bin_to_nat(B.bin_or(x, y)),
        Equal.trans(Nat, nat_bit_or(a, b), nat_bit_or(B.bin_to_nat(x), b), nat_bit_or(B.bin_to_nat(x), B.bin_to_nat(y)),
          Equal.cong(Nat, Nat, k => nat_bit_or(k, b), a, B.bin_to_nat(x), Equal.sym(Nat, B.bin_to_nat(x), a, bin_to_nat_nat_to_bin(a))),
          Equal.cong(Nat, Nat, k => nat_bit_or(B.bin_to_nat(x), k), b, B.bin_to_nat(y), Equal.sym(Nat, B.bin_to_nat(y), b, bin_to_nat_nat_to_bin(b)))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_or(x, y)), nat_bit_or(B.bin_to_nat(x), B.bin_to_nat(y)), bin_to_nat_or(x, y)))))

law bin_xor_nat:
  for +a: Nat
  for +b: Nat
  {B.nat_to_bin(nat_bit_xor(a, b)) == B.bin_xor(B.nat_to_bin(a), B.nat_to_bin(b)) : B.Bin}
def bin_xor_nat(a, b):
  +x = B.nat_to_bin(a)
  +y = B.nat_to_bin(b)
  bin_eq_of_to_nat(B.nat_to_bin(nat_bit_xor(a, b)), B.bin_xor(x, y),
    nat_to_bin_canon(nat_bit_xor(a, b)), bin_xor_canon(x, y, nat_to_bin_canon(a), nat_to_bin_canon(b)),
    Equal.trans(Nat, B.bin_to_nat(B.nat_to_bin(nat_bit_xor(a, b))), nat_bit_xor(a, b), B.bin_to_nat(B.bin_xor(x, y)),
      bin_to_nat_nat_to_bin(nat_bit_xor(a, b)),
      Equal.trans(Nat, nat_bit_xor(a, b), nat_bit_xor(B.bin_to_nat(x), B.bin_to_nat(y)), B.bin_to_nat(B.bin_xor(x, y)),
        Equal.trans(Nat, nat_bit_xor(a, b), nat_bit_xor(B.bin_to_nat(x), b), nat_bit_xor(B.bin_to_nat(x), B.bin_to_nat(y)),
          Equal.cong(Nat, Nat, k => nat_bit_xor(k, b), a, B.bin_to_nat(x), Equal.sym(Nat, B.bin_to_nat(x), a, bin_to_nat_nat_to_bin(a))),
          Equal.cong(Nat, Nat, k => nat_bit_xor(B.bin_to_nat(x), k), b, B.bin_to_nat(y), Equal.sym(Nat, B.bin_to_nat(y), b, bin_to_nat_nat_to_bin(b)))),
        Equal.sym(Nat, B.bin_to_nat(B.bin_xor(x, y)), nat_bit_xor(B.bin_to_nat(x), B.bin_to_nat(y)), bin_to_nat_xor(x, y)))))

# ============================================================
# 8. fits_u64 monotonicity and step lemmas
# ============================================================

law fits_u64_zero:
  {B.fits_u64(0n) == True{} : Bool}
def fits_u64_zero():
  {==}

law fits_u64_bin_zero:
  {B.fits_u64_bin(B.bin_zero()) == True{} : Bool}
def fits_u64_bin_zero():
  {==}

law bin_lt_mono_le:
  for +a: B.Bin
  for +b: B.Bin
  for +m: B.Bin
  for hle: {B.bin_is_le(a, b) == True{} : Bool}
  for hlt: {B.bin_is_lt(b, m) == True{} : Bool}
  {B.bin_is_lt(a, m) == True{} : Bool}
def bin_lt_mono_le(a, b, m, hle, hlt):
  hle_n = Equal.trans(Bool, Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_is_le(a, b), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)), B.bin_cmp(a, b),
      Equal.sym(Cmp, B.bin_cmp(a, b), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)), bin_cmp_to_nat(a, b))), hle)
  hlt_n = Equal.trans(Bool, Nat.is_lt(B.bin_to_nat(b), B.bin_to_nat(m)), B.bin_is_lt(b, m), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(B.bin_to_nat(b), B.bin_to_nat(m)), B.bin_cmp(b, m),
      Equal.sym(Cmp, B.bin_cmp(b, m), Nat.cmp(B.bin_to_nat(b), B.bin_to_nat(m)), bin_cmp_to_nat(b, m))), hlt)
  Equal.trans(Bool, B.bin_is_lt(a, m), Nat.is_lt(B.bin_to_nat(a), B.bin_to_nat(m)), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), B.bin_cmp(a, m), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(m)), bin_cmp_to_nat(a, m)),
    nat_lt_of_le_lt(B.bin_to_nat(a), B.bin_to_nat(b), B.bin_to_nat(m), hle_n, hlt_n))

law fits_u64_bin_mono_le:
  for +a: B.Bin
  for +b: B.Bin
  for hle: {B.bin_is_le(a, b) == True{} : Bool}
  for hfit: {B.fits_u64_bin(b) == True{} : Bool}
  {B.fits_u64_bin(a) == True{} : Bool}
def fits_u64_bin_mono_le(a, b, hle, hfit):
  bin_lt_mono_le(a, b, B.bin_pow2(64n), hle, hfit)

law fits_u64_mono_le:
  for +a: Nat
  for +b: Nat
  for hle: {Nat.is_le(a, b) == True{} : Bool}
  for hfit: {B.fits_u64(b) == True{} : Bool}
  {B.fits_u64(a) == True{} : Bool}
def fits_u64_mono_le(a, b, hle, hfit):
  fits_u64_bin_mono_le(B.nat_to_bin(a), B.nat_to_bin(b),
    Equal.trans(Bool, B.bin_is_le(B.nat_to_bin(a), B.nat_to_bin(b)), Nat.is_le(a, b), True{}, bin_is_le_nat(a, b), hle), hfit)

law bin_le_inc:
  for +a: B.Bin
  {B.bin_is_le(a, B.bin_inc(a)) == True{} : Bool}
def bin_le_inc(a):
  Equal.trans(Bool, B.bin_is_le(a, B.bin_inc(a)), Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(B.bin_inc(a))), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), B.bin_cmp(a, B.bin_inc(a)), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(B.bin_inc(a))), bin_cmp_to_nat(a, B.bin_inc(a))),
    Equal.trans(Bool, Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(B.bin_inc(a))), Nat.is_le(B.bin_to_nat(a), 1n+B.bin_to_nat(a)), True{},
      Equal.cong(Nat, Bool, x => Nat.is_le(B.bin_to_nat(a), x), B.bin_to_nat(B.bin_inc(a)), 1n+B.bin_to_nat(a), bin_to_nat_inc(a)),
      nat_le_succ_r(B.bin_to_nat(a), B.bin_to_nat(a), nat_le_refl(B.bin_to_nat(a)))))

law fits_u64_bin_step:
  for +a: B.Bin
  {Bool.and(B.fits_u64_bin(a), B.fits_u64_bin(B.bin_inc(a))) == B.fits_u64_bin(B.bin_inc(a)) : Bool}
def fits_u64_bin_step(a):
  bool_split_eq(B.fits_u64_bin(B.bin_inc(a)),
    c => {Bool.and(B.fits_u64_bin(a), c) == c : Bool},
    ht => Equal.trans(Bool, Bool.and(B.fits_u64_bin(a), True{}), B.fits_u64_bin(a), True{},
      bool_and_true_r(B.fits_u64_bin(a)), fits_u64_bin_mono_le(a, B.bin_inc(a), bin_le_inc(a), ht)),
    hf => bool_and_false_r(B.fits_u64_bin(a)))

law fits_u64_step:
  for +n: Nat
  {Bool.and(B.fits_u64(n), B.fits_u64(1n+n)) == B.fits_u64(1n+n) : Bool}
def fits_u64_step(n):
  fits_u64_bin_step(B.nat_to_bin(n))

law fits_u64_add_l:
  for +a: Nat
  for +b: Nat
  for h: {B.fits_u64(Nat.add(a, b)) == True{} : Bool}
  {B.fits_u64(a) == True{} : Bool}
def fits_u64_add_l(a, b, h):
  fits_u64_mono_le(a, Nat.add(a, b), nat_le_add_r(a, b), h)

law fits_u64_add_r:
  for +a: Nat
  for +b: Nat
  for h: {B.fits_u64(Nat.add(a, b)) == True{} : Bool}
  {B.fits_u64(b) == True{} : Bool}
def fits_u64_add_r(a, b, h):
  fits_u64_mono_le(b, Nat.add(a, b), nat_le_add_l(a, b, b, nat_le_refl(b)), h)
