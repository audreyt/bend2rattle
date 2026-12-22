# PROOF.bend — proofs of every law in LAWS.bend.
#
# `bend PROOF.bend` is the gate: it fails while any law is open or false.
# Proof style: normalize the goal by case analysis on the datatype
# parameters, rewrite hypotheses with %sym(e) (a hypothesis e : {x == True}
# rewrites True -> x in the goal), and discharge stuck Boolean subterms
# with helper lemmas quantified over the stuck bit.

import Base
import ./LAWS.bend as L
import ./press_kernel.bend as K

# ---------------------------------------------------------------------------
# Helper lemmas — small Bool/Cmp/Nat facts used across the proofs.
# ---------------------------------------------------------------------------

law implies_self:
  for b: Bool
  {K.implies(b, b) == True{} : Bool}

def implies_self(b):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

law implies_true:
  for b: Bool
  {K.implies(b, True{}) == True{} : Bool}

def implies_true(b):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

law implies_false:
  for b: Bool
  {K.implies(False{}, b) == True{} : Bool}

def implies_false(b):
  {==}

law implies_and_r:
  for x: Bool
  for y: Bool
  {K.implies(Bool.and(x, y), y) == True{} : Bool}

def implies_and_r(x, y):
  match x y:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

law implies_and_l:
  for x: Bool
  for y: Bool
  {K.implies(Bool.and(x, y), x) == True{} : Bool}

def implies_and_l(x, y):
  match x y:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

law and_true_l:
  for y: Bool
  {Bool.and(True{}, y) == y : Bool}

def and_true_l(y):
  {==}

law and_false_r:
  for x: Bool
  {Bool.and(x, False{}) == False{} : Bool}

def and_false_r(x):
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

law and_true:
  for x: Bool
  for y: Bool
  for ex: {x == True{} : Bool}
  for ey: {y == True{} : Bool}
  {Bool.and(x, y) == True{} : Bool}

def and_true(x, y, ex, ey):
  %Equal.sym(Bool, x, True{}, ex) : {Bool.and(_, y) == True{} : Bool}
  %Equal.sym(Bool, y, True{}, ey) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

law not_not:
  for b: Bool
  {Bool.not(Bool.not(b)) == b : Bool}

def not_not(b):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

law or_true_r:
  for x: Bool
  {Bool.or(x, True{}) == True{} : Bool}

def or_true_r(x):
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

# Cmp facts — ge and lt are complementary on the three-way comparison.
law cmp_ge_not_lt:
  for c: Cmp
  {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}

def cmp_ge_not_lt(c):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

law cmp_ge_lt:
  for c: Cmp
  {K.implies(Bool.not(Cmp.is_ge(c)), Cmp.is_lt(c)) == True{} : Bool}

def cmp_ge_lt(c):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}


law absurd_bool:
  for e: {True{} == False{} : Bool}
  Empty

def absurd_bool(e):
  %e : {K.Bool.disc(_) : Type}
  Unit{}

law absurd_bool2:
  for e: {False{} == True{} : Bool}
  Empty

def absurd_bool2(e):
  %Equal.sym(Bool, False{}, True{}, e) : {K.Bool.disc(_) : Type}
  Unit{}

law absurd_cmp:
  for e: {LT{} == EQ{} : Cmp}
  Empty

def absurd_cmp(e):
  %Equal.sym(Cmp, LT{}, EQ{}, e) : {K.Cmp.disc(_) : Type}
  Unit{}

law nat_ge_refl:
  for a: Nat
  {Nat.is_ge(a, a) == True{} : Bool}

def nat_ge_refl(a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      nat_ge_refl(p)

law nat_lt_not_ge:
  for a: Nat
  for m: Nat
  for e: {Nat.is_lt(a, m) == True{} : Bool}
  {Nat.is_ge(a, m) == False{} : Bool}

def nat_lt_not_ge(a, m, e):
  match a m:
    case 0n 0n:
      Empty.absurd({Nat.is_ge(a, m) == False{} : Bool},
        absurd_bool2(e))
    case 0n 1n+mp:
      {==}
    case 1n+ap 0n:
      Empty.absurd({Nat.is_ge(a, m) == False{} : Bool},
        absurd_bool2(e))
    case 1n+ap 1n+mp:
      nat_lt_not_ge(ap, mp, e)

law implies_nge_lt:
  for a: Nat
  for m: Nat
  {K.implies(Bool.not(Nat.is_ge(a, m)), Nat.is_lt(a, m)) == True{} : Bool}

def implies_nge_lt(a, m):
  match a m:
    case 0n 0n:
      {==}
    case 0n 1n+mp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+mp:
      implies_nge_lt(ap, mp)

law pick_is_repair_fr:
  for d: Bool
  {K.ReviewStep.is_repair(Bool.pick(K.ReviewStep, d, K.RSFail{}, K.RSRepair{}))
    == Bool.not(d) : Bool}

def pick_is_repair_fr(d):
  match d:
    case False{}:
      {==}
    case True{}:
      {==}

law repair_budget_ge:
  for a: Nat
  for m: Nat
  {K.implies(
    K.ReviewStep.is_repair(Bool.pick(K.ReviewStep,
      Cmp.is_ge(Nat.cmp(a, m)), K.RSFail{}, K.RSRepair{})),
    Cmp.is_lt(Nat.cmp(a, m))) == True{} : Bool}

def repair_budget_ge(a, m):
  match a m:
    case 0n 0n:
      {==}
    case 0n 1n+mp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+mp:
      repair_budget_ge(ap, mp)

law qa_repair_bounded_ge:
  for r: Nat
  for m: Nat
  {K.implies(
    K.QaStep.is_repair(Bool.pick(K.QaStep,
      Cmp.is_ge(Nat.cmp(r, m)), K.QSFail{}, K.QSRepair{})),
    Cmp.is_lt(Nat.cmp(r, m))) == True{} : Bool}

def qa_repair_bounded_ge(r, m):
  match r m:
    case 0n 0n:
      {==}
    case 0n 1n+mp:
      {==}
    case 1n+rp 0n:
      {==}
    case 1n+rp 1n+mp:
      qa_repair_bounded_ge(rp, mp)

law nat_cmp_refl:
  for a: Nat
  {Nat.cmp(a, a) == EQ{} : Cmp}

def nat_cmp_refl(a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      nat_cmp_refl(p)

# Bool.pick facts — a classifier applied to a pick reduces to the condition.
law pick_is_accept:
  for c: Bool
  {K.ReviewStep.is_accept(Bool.pick(K.ReviewStep, c, K.RSAccept{}, K.RSFail{}))
    == c : Bool}

def pick_is_accept(c):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

law pick_is_advisory:
  for c: Bool
  {K.ReviewStep.is_advisory(Bool.pick(K.ReviewStep, c, K.RSAdvisory{}, K.RSFail{}))
    == c : Bool}

def pick_is_advisory(c):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

law pick_is_advisory2:
  for c: Bool
  for g: Bool
  {K.ReviewStep.is_advisory(Bool.pick(K.ReviewStep, c, K.RSAdvisory{},
      Bool.pick(K.ReviewStep, g, K.RSFail{}, K.RSRepair{})))
    == Bool.and(c, True{}) : Bool}
law pick_is_advisory_fr:
  for g: Bool
  {K.ReviewStep.is_advisory(Bool.pick(K.ReviewStep, g, K.RSFail{}, K.RSRepair{}))
    == False{} : Bool}

def pick_is_advisory_fr(g):
  match g:
    case False{}:
      {==}
    case True{}:
      {==}
def pick_is_advisory2(c, g):
  match c:
    case False{}:
      pick_is_advisory_fr(g)
    case True{}:
      {==}


law pick_is_fail_ge:
  for g: Bool
  {K.ReviewStep.is_fail(Bool.pick(K.ReviewStep, g, K.RSFail{}, K.RSRepair{}))
    == g : Bool}

def pick_is_fail_ge(g):
  match g:
    case False{}:
      {==}
    case True{}:
      {==}

law pick_is_repair_ge:
  for g: Bool
  {K.ReviewStep.is_repair(Bool.pick(K.ReviewStep, g, K.RSFail{}, K.RSRepair{}))
    == Bool.not(g) : Bool}

def pick_is_repair_ge(g):
  match g:
    case False{}:
      {==}
    case True{}:
      {==}

law pick_is_repair_af:
  for c: Bool
  {K.ReviewStep.is_repair(Bool.pick(K.ReviewStep, c, K.RSAccept{}, K.RSFail{}))
    == False{} : Bool}

def pick_is_repair_af(c):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

law pick_is_repair_advf:
  for c: Bool
  {K.ReviewStep.is_repair(Bool.pick(K.ReviewStep, c, K.RSAdvisory{}, K.RSFail{}))
    == False{} : Bool}

def pick_is_repair_advf(c):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

law pick_is_repair_advfr:
  for c: Bool
  for g: Bool
  {K.ReviewStep.is_repair(Bool.pick(K.ReviewStep, c, K.RSAdvisory{},
      Bool.pick(K.ReviewStep, g, K.RSFail{}, K.RSRepair{})))
    == Bool.and(Bool.not(c), Bool.not(g)) : Bool}

def pick_is_repair_advfr(c, g):
  match c g:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} _:
      {==}

law pick_is_decided:
  for c: Bool
  for x: K.ReviewStep
  for y: K.ReviewStep
  {K.ReviewStep.is_decided(Bool.pick(K.ReviewStep, c, x, y)) == True{} : Bool}

def pick_is_decided(c, x, y):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

law pick_is_run:
  for c: Bool
  {K.FinalCheck.is_run(Bool.pick(K.FinalCheck, c, K.FCRun{}, K.FCFail{}))
    == c : Bool}

def pick_is_run(c):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

# is_accept of a pick between fail and repair is always False.
law pick_is_accept_fr:
  for g: Bool
  {K.ReviewStep.is_accept(Bool.pick(K.ReviewStep, g, K.RSFail{}, K.RSRepair{}))
    == False{} : Bool}

def pick_is_accept_fr(g):
  match g:
    case False{}:
      {==}
    case True{}:
      {==}

# not(is_accept(pick(g, fail, repair))) holds for any g.
law not_accept_fr:
  for g: Bool
  {Bool.not(K.ReviewStep.is_accept(Bool.pick(K.ReviewStep, g,
      K.RSFail{}, K.RSRepair{}))) == True{} : Bool}

def not_accept_fr(g):
  match g:
    case False{}:
      {==}
    case True{}:
      {==}

# A pick between fail and repair is always repair or fail.
law or_repair_fail_fr:
  for g: Bool
  {Bool.or(K.ReviewStep.is_repair(Bool.pick(K.ReviewStep, g,
      K.RSFail{}, K.RSRepair{})),
    K.ReviewStep.is_fail(Bool.pick(K.ReviewStep, g,
      K.RSFail{}, K.RSRepair{}))) == True{} : Bool}

def or_repair_fail_fr(g):
  match g:
    case False{}:
      {==}
    case True{}:
      {==}

# implies over a right-nested and: the middle/right conjuncts follow.
law implies_and_lr:
  for x: Bool
  for y: Bool
  for z: Bool
  {K.implies(Bool.and(x, Bool.and(y, z)), y) == True{} : Bool}

def implies_and_lr(x, y, z):
  match x:
    case False{}:
      {==}
    case True{}:
      implies_and_l(y, z)

law implies_and_rr:
  for x: Bool
  for y: Bool
  for z: Bool
  {K.implies(Bool.and(x, Bool.and(y, z)), z) == True{} : Bool}

def implies_and_rr(x, y, z):
  match x:
    case False{}:
      {==}
    case True{}:
      implies_and_r(y, z)

# and(x, and(False, z)) is always False.
law and3_false_l:
  for x: Bool
  for z: Bool
  {Bool.and(x, Bool.and(False{}, z)) == False{} : Bool}

def and3_false_l(x, z):
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

# and(x, and(y, False)) is always False.
law and3_false_r:
  for x: Bool
  for y: Bool
  {Bool.and(x, Bool.and(y, False{})) == False{} : Bool}

def and3_false_r(x, y):
  match x:
    case False{}:
      {==}
    case True{}:
      and_false_r(y)

# and(g, and(q, True)) holds when both bits are True.
law and3_intro:
  for g: Bool
  for q: Bool
  for eg: {g == True{} : Bool}
  for qe: {q == True{} : Bool}
  {Bool.and(g, Bool.and(q, True{})) == True{} : Bool}

def and3_intro(g, q, eg, qe):
  match g:
    case True{}:
      match q:
        case True{}:
          {==}
        case False{}:
          Empty.absurd({Bool.and(g, Bool.and(q, True{})) == True{} : Bool},
            absurd_bool2(qe))
    case False{}:
      Empty.absurd({Bool.and(g, Bool.and(q, True{})) == True{} : Bool},
        absurd_bool2(eg))

# Nat equality is reflexive.
law nat_eq_refl:
  for a: Nat
  {Nat.is_eq(a, a) == True{} : Bool}

def nat_eq_refl(a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      nat_eq_refl(p)

# A Nat at least 1 is never equal to 0.
law nat_ge1_ne0:
  for u: Nat
  for h: {Nat.is_ge(u, 1n) == True{} : Bool}
  {Nat.is_eq(u, 0n) == False{} : Bool}

def nat_ge1_ne0(u, h):
  match u:
    case 0n:
      Empty.absurd({Nat.is_eq(u, 0n) == False{} : Bool}, absurd_bool2(h))
    case 1n+up:
      {==}

# The hard-blocker pick repairs when the budget is not exhausted. Typed
# helper: a and m appear in the goal type AND in the evidence call, so
# they are declared reusable (+) — L.* defs cannot take +params.
def hard_repair_go(
  +a: Nat,
  +m: Nat,
  e2: {Nat.is_lt(a, m) == True{} : Bool}
) -> {K.ReviewStep.is_repair(Bool.pick(K.ReviewStep, Nat.is_ge(a, m),
    K.RSFail{}, K.RSRepair{})) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_ge(a, m), False{}, nat_lt_not_ge(a, m, e2))
    : {K.ReviewStep.is_repair(Bool.pick(K.ReviewStep, _, K.RSFail{},
        K.RSRepair{})) == True{} : Bool}
  {==}

law pick_qs_is_repair:
  for c: Bool
  {K.QaStep.is_repair(Bool.pick(K.QaStep, c, K.QSFail{}, K.QSRepair{}))
    == Bool.not(c) : Bool}

def pick_qs_is_repair(c):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

# implies applied to a pick: the whole conditional reduces to the bit.
law implies_pick_fail:
  for g: Bool
  {K.implies(g,
    K.ReviewStep.is_fail(Bool.pick(K.ReviewStep, g, K.RSFail{}, K.RSRepair{})))
    == True{} : Bool}

def implies_pick_fail(g):
  match g:
    case False{}:
      {==}
    case True{}:
      {==}

law implies_not_ge_lt:
  for g: Bool
  for c: Cmp
  for e: {g == Cmp.is_ge(c) : Bool}
  {K.implies(Bool.not(g), Cmp.is_lt(c)) == True{} : Bool}

def implies_not_ge_lt(g, c, e):
  %Equal.sym(Bool, g, Cmp.is_ge(c), e)
    : {K.implies(Bool.not(_), Cmp.is_lt(c)) == True{} : Bool}
  cmp_ge_lt(c)

# ---------------------------------------------------------------------------
# Codec proofs.
# ---------------------------------------------------------------------------

def L.route_text_read(r):
  match r:
    case K.RPass{}:
      {==}
    case K.RRewrite{}:
      {==}
    case K.RRepair{}:
      {==}
    case K.RStop{}:
      {==}
    case K.RRevise{}:
      {==}
    case K.RUnknown{}:
      {==}

def rrk_revise(
  +s: String,
  +b: Bool,
  eb: {b == String.eq(s, "revise_assignment") : Bool},
  e: {K.Route.is_known(Bool.pick(K.Route, b, K.RRevise{}, K.RUnknown{}))
      == True{} : Bool}
) -> {String.eq(s, "revise_assignment") == True{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, b, String.eq(s, "revise_assignment"), eb)
    case False{}:
      Empty.absurd({String.eq(s, "revise_assignment") == True{} : Bool},
        absurd_bool2(e))

def rrk_stop(
  +s: String,
  +b: Bool,
  eb: {b == String.eq(s, "stop") : Bool},
  e: {K.Route.is_known(Bool.pick(K.Route, b, K.RStop{},
      Bool.pick(K.Route, String.eq(s, "revise_assignment"), K.RRevise{},
        K.RUnknown{}))) == True{} : Bool}
) -> Or({String.eq(s, "stop") == True{} : Bool},
    {String.eq(s, "revise_assignment") == True{} : Bool}):
  match b:
    case True{}:
      Inl{Equal.sym(Bool, b, String.eq(s, "stop"), eb)}
    case False{}:
      Inr{rrk_revise(s, String.eq(s, "revise_assignment"), {==}, e)}

def rrk_repair(
  +s: String,
  +b: Bool,
  eb: {b == String.eq(s, "repair") : Bool},
  e: {K.Route.is_known(Bool.pick(K.Route, b, K.RRepair{},
      Bool.pick(K.Route, String.eq(s, "stop"), K.RStop{},
        Bool.pick(K.Route, String.eq(s, "revise_assignment"), K.RRevise{},
          K.RUnknown{})))) == True{} : Bool}
) -> Or({String.eq(s, "repair") == True{} : Bool},
    Or({String.eq(s, "stop") == True{} : Bool},
      {String.eq(s, "revise_assignment") == True{} : Bool})):
  match b:
    case True{}:
      Inl{Equal.sym(Bool, b, String.eq(s, "repair"), eb)}
    case False{}:
      Inr{rrk_stop(s, String.eq(s, "stop"), {==}, e)}

def rrk_rewrite(
  +s: String,
  +b: Bool,
  eb: {b == String.eq(s, "rewrite") : Bool},
  e: {K.Route.is_known(Bool.pick(K.Route, b, K.RRewrite{},
      Bool.pick(K.Route, String.eq(s, "repair"), K.RRepair{},
        Bool.pick(K.Route, String.eq(s, "stop"), K.RStop{},
          Bool.pick(K.Route, String.eq(s, "revise_assignment"), K.RRevise{},
            K.RUnknown{}))))) == True{} : Bool}
) -> Or({String.eq(s, "rewrite") == True{} : Bool},
    Or({String.eq(s, "repair") == True{} : Bool},
      Or({String.eq(s, "stop") == True{} : Bool},
        {String.eq(s, "revise_assignment") == True{} : Bool}))):
  match b:
    case True{}:
      Inl{Equal.sym(Bool, b, String.eq(s, "rewrite"), eb)}
    case False{}:
      Inr{rrk_repair(s, String.eq(s, "repair"), {==}, e)}

def rrk_pass(
  +s: String,
  +b: Bool,
  eb: {b == String.eq(s, "pass") : Bool},
  e: {K.Route.is_known(Bool.pick(K.Route, b, K.RPass{},
      Bool.pick(K.Route, String.eq(s, "rewrite"), K.RRewrite{},
        Bool.pick(K.Route, String.eq(s, "repair"), K.RRepair{},
          Bool.pick(K.Route, String.eq(s, "stop"), K.RStop{},
            Bool.pick(K.Route, String.eq(s, "revise_assignment"), K.RRevise{},
              K.RUnknown{})))))) == True{} : Bool}
) -> Or({String.eq(s, "pass") == True{} : Bool},
    Or({String.eq(s, "rewrite") == True{} : Bool},
      Or({String.eq(s, "repair") == True{} : Bool},
        Or({String.eq(s, "stop") == True{} : Bool},
          {String.eq(s, "revise_assignment") == True{} : Bool})))):
  match b:
    case True{}:
      Inl{Equal.sym(Bool, b, String.eq(s, "pass"), eb)}
    case False{}:
      Inr{rrk_rewrite(s, String.eq(s, "rewrite"), {==}, e)}

def rrk_top(
  +s: String,
  e: {K.Route.is_known(K.Route.read(s)) == True{} : Bool}
) -> Or({String.eq(s, "pass") == True{} : Bool},
    Or({String.eq(s, "rewrite") == True{} : Bool},
      Or({String.eq(s, "repair") == True{} : Bool},
        Or({String.eq(s, "stop") == True{} : Bool},
          {String.eq(s, "revise_assignment") == True{} : Bool})))):
  rrk_pass(s, String.eq(s, "pass"), {==}, e)


def L.route_read_known(s, e):
  rrk_top(s, e)



def L.route_unknown_not_known():
  {==}

def L.is_known_route_spec(s):
  {==}

def L.review_unknown_fails(f, v, b, a, m, h):
  {==}

def L.verdict_read_pass():
  {==}

def L.verdict_read_other(s, e):
  %Equal.sym(Bool, String.eq(s, "PASS"), False{}, e)
    : {Bool.pick(K.Verdict, _, K.VPass{}, K.VOther{}) == K.VOther{} : K.Verdict}
  {==}

def L.fverdict_read_pass():
  {==}

def L.fverdict_read_fail():
  {==}

def L.fverdict_read_other(s, e1, e2):
  %Equal.sym(Bool, String.eq(s, "PASS"), False{}, e1)
    : {Bool.pick(K.FVerdict, _, K.FVPass{},
        Bool.pick(K.FVerdict, String.eq(s, "FAIL"), K.FVFail{}, K.FVOther{}))
        == K.FVOther{} : K.FVerdict}
  %Equal.sym(Bool, String.eq(s, "FAIL"), False{}, e2)
    : {Bool.pick(K.FVerdict, _, K.FVFail{}, K.FVOther{}) == K.FVOther{} : K.FVerdict}
  {==}

def L.qaaction_read_sanitize():
  {==}

def L.qaaction_read_other(s, e):
  %Equal.sym(Bool, String.eq(s, "sanitize"), False{}, e)
    : {Bool.pick(K.QaAction, _, K.QASanitize{}, K.QAOther{}) == K.QAOther{} : K.QaAction}
  {==}

# ---------------------------------------------------------------------------
# Budget proofs.
# ---------------------------------------------------------------------------

def L.exhausted_spec(a, m):
  {==}

def L.exhausted_zero_max(a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def L.exhausted_at_max(a):
  nat_ge_refl(a)

def L.valid_budget_spec(n):
  {==}

def L.not_exhausted_below(a, m, e):
  nat_lt_not_ge(a, m, e)

def L.exhausted_mono(a, m, k):
  match a:
    case 0n:
      match m:
        case 0n:
          match k:
            case 0n:
              {==}
            case 1n+kp:
              {==}
        case 1n+mp:
          {==}
    case 1n+ap:
      match m:
        case 0n:
          {==}
        case 1n+mp:
          L.exhausted_mono(ap, mp, k)

# ---------------------------------------------------------------------------
# decideReviewStep proofs.
# ---------------------------------------------------------------------------

def L.review_accept_iff(f, v, b, a, m, h):
  match v b h:
    case K.VPass{} 0n 0n:
      {==}
    case K.VPass{} 0n 1n+hp:
      pick_is_accept_fr(Nat.is_ge(a, m))
    case K.VPass{} 1n+bp 0n:
      {==}
    case K.VPass{} 1n+bp 1n+hp:
      pick_is_accept_fr(Nat.is_ge(a, m))
    case K.VOther{} _ 0n:
      {==}
    case K.VOther{} _ 1n+hp:
      pick_is_accept_fr(Nat.is_ge(a, m))

def L.review_advisory(r, f, v, b, a, m):
  match r f v b:
    case K.RPass{} _ _ _:
      {==}
    case K.RUnknown{} _ _ _:
      {==}
    case K.RRevise{} False{} _ _:
      {==}
    case K.RRevise{} True{} K.VPass{} 0n:
      {==}
    case K.RRevise{} True{} K.VPass{} 1n+bp:
      {==}
    case K.RRevise{} True{} K.VOther{} _:
      {==}
    case K.RStop{} False{} _ _:
      {==}
    case K.RStop{} True{} K.VPass{} 0n:
      {==}
    case K.RStop{} True{} K.VPass{} 1n+bp:
      {==}
    case K.RStop{} True{} K.VOther{} _:
      {==}
    case K.RRewrite{} False{} _ _:
      {==}
    case K.RRewrite{} True{} K.VPass{} 0n:
      {==}
    case K.RRewrite{} True{} K.VPass{} 1n+bp:
      {==}
    case K.RRewrite{} True{} K.VOther{} _:
      {==}
    case K.RRepair{} False{} _ _:
      {==}
    case K.RRepair{} True{} K.VPass{} 0n:
      {==}
    case K.RRepair{} True{} K.VPass{} 1n+bp:
      {==}
    case K.RRepair{} True{} K.VOther{} _:
      {==}

def L.review_fail_conditions(r, f, v, b, a, m):
  match r f v b:
    case K.RPass{} _ _ _:
      {==}
    case K.RUnknown{} _ _ _:
      {==}
    case K.RRevise{} False{} _ _:
      {==}
    case K.RRevise{} True{} K.VPass{} 0n:
      {==}
    case K.RRevise{} True{} K.VPass{} 1n+bp:
      {==}
    case K.RRevise{} True{} K.VOther{} _:
      {==}
    case K.RStop{} False{} _ _:
      {==}
    case K.RStop{} True{} K.VPass{} 0n:
      {==}
    case K.RStop{} True{} K.VPass{} 1n+bp:
      implies_pick_fail(Nat.is_ge(a, m))
    case K.RStop{} True{} K.VOther{} _:
      implies_pick_fail(Nat.is_ge(a, m))
    case K.RRewrite{} False{} _ _:
      implies_pick_fail(Nat.is_ge(a, m))
    case K.RRewrite{} True{} K.VPass{} 0n:
      {==}
    case K.RRewrite{} True{} K.VPass{} 1n+bp:
      implies_pick_fail(Nat.is_ge(a, m))
    case K.RRewrite{} True{} K.VOther{} _:
      implies_pick_fail(Nat.is_ge(a, m))
    case K.RRepair{} False{} _ _:
      implies_pick_fail(Nat.is_ge(a, m))
    case K.RRepair{} True{} K.VPass{} 0n:
      {==}
    case K.RRepair{} True{} K.VPass{} 1n+bp:
      implies_pick_fail(Nat.is_ge(a, m))
    case K.RRepair{} True{} K.VOther{} _:
      implies_pick_fail(Nat.is_ge(a, m))


def L.review_revise_fails(f, v, b, a, m):
  match f v b:
    case True{} K.VPass{} 0n:
      {==}
    case False{} _ 1n+bp:
      {==}
    case True{} K.VPass{} 1n+bp:
      {==}
    case True{} K.VOther{} 1n+bp:
      {==}
    case False{} _ 0n:
      {==}
    case True{} K.VOther{} 0n:
      {==}

def L.review_stop_no_failsafe(v, b, a, m):
  {==}

def L.review_repair_budget(r, f, v, b, a, m, h):
  match r f v b:
    case K.RPass{} _ K.VPass{} 0n:
      match h:
        case 0n:
          {==}
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RPass{} _ K.VPass{} 1n+bp:
      match h:
        case 0n:
          {==}
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RPass{} _ K.VOther{} _:
      match h:
        case 0n:
          {==}
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RUnknown{} _ _ _:
      {==}
    case K.RRevise{} False{} _ _:
      match h:
        case 0n:
          {==}
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RRevise{} True{} K.VPass{} 0n:
      match h:
        case 0n:
          {==}
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RRevise{} True{} K.VPass{} 1n+bp:
      match h:
        case 0n:
          {==}
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RRevise{} True{} K.VOther{} _:
      match h:
        case 0n:
          {==}
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RStop{} False{} _ _:
      match h:
        case 0n:
          {==}
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RStop{} True{} K.VPass{} 0n:
      match h:
        case 0n:
          {==}
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RStop{} True{} K.VPass{} 1n+bp:
      match h:
        case 0n:
          repair_budget_ge(a, m)
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RStop{} True{} K.VOther{} _:
      match h:
        case 0n:
          repair_budget_ge(a, m)
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RRewrite{} False{} _ _:
      match h:
        case 0n:
          repair_budget_ge(a, m)
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RRewrite{} True{} K.VPass{} 0n:
      match h:
        case 0n:
          {==}
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RRewrite{} True{} K.VPass{} 1n+bp:
      match h:
        case 0n:
          repair_budget_ge(a, m)
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RRewrite{} True{} K.VOther{} _:
      match h:
        case 0n:
          repair_budget_ge(a, m)
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RRepair{} False{} _ _:
      match h:
        case 0n:
          repair_budget_ge(a, m)
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RRepair{} True{} K.VPass{} 0n:
      match h:
        case 0n:
          {==}
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RRepair{} True{} K.VPass{} 1n+bp:
      match h:
        case 0n:
          repair_budget_ge(a, m)
        case 1n+hp:
          repair_budget_ge(a, m)
    case K.RRepair{} True{} K.VOther{} _:
      match h:
        case 0n:
          repair_budget_ge(a, m)
        case 1n+hp:
          repair_budget_ge(a, m)

def L.review_repair_route(r, f, v, b, a, m):
  match r f v b:
    case K.RPass{} _ K.VPass{} 0n:
      {==}
    case K.RPass{} _ K.VPass{} 1n+bp:
      {==}
    case K.RPass{} _ K.VOther{} _:
      {==}
    case K.RUnknown{} _ _ _:
      {==}
    case K.RRevise{} False{} _ _:
      {==}
    case K.RRevise{} True{} K.VPass{} 0n:
      {==}
    case K.RRevise{} True{} K.VPass{} 1n+bp:
      {==}
    case K.RRevise{} True{} K.VOther{} _:
      {==}
    case K.RStop{} _ _ _:
      implies_true(K.ReviewStep.is_repair(
        K.decideReviewStep(K.RStop{}, f, v, b, a, m, 0n)))
    case K.RRewrite{} _ _ _:
      implies_true(K.ReviewStep.is_repair(
        K.decideReviewStep(K.RRewrite{}, f, v, b, a, m, 0n)))
    case K.RRepair{} _ _ _:
      implies_true(K.ReviewStep.is_repair(
        K.decideReviewStep(K.RRepair{}, f, v, b, a, m, 0n)))
def L.review_step_decided(r, f, v, b, a, m, h):
  {==}

# ---------------------------------------------------------------------------
# repairLoopStatus proofs.
# ---------------------------------------------------------------------------

def L.loop_empty_progress(c):
  {==}

def L.loop_last_eq_no_progress(l, seen, cur, e):
  %Equal.sym(Bool, String.eq(l, cur), True{}, e)
    : {Bool.pick(K.LoopStatus, _, K.LSNoProgress{},
      Bool.pick(K.LoopStatus, List.contains(~String, ~String.eq, seen, cur),
        K.LSOscillation{}, K.LSProgress{}))
      == K.LSNoProgress{} : K.LoopStatus}
  {==}

def L.loop_earlier_oscillation(l, seen, cur, e1, e2):
  %Equal.sym(Bool, String.eq(l, cur), False{}, e1)
    : {Bool.pick(K.LoopStatus, _, K.LSNoProgress{},
      Bool.pick(K.LoopStatus, List.contains(~String, ~String.eq, seen, cur),
        K.LSOscillation{}, K.LSProgress{}))
      == K.LSOscillation{} : K.LoopStatus}
  %Equal.sym(Bool, List.contains(~String, ~String.eq, seen, cur), True{}, e2)
    : {Bool.pick(K.LoopStatus, _, K.LSOscillation{}, K.LSProgress{})
      == K.LSOscillation{} : K.LoopStatus}
  {==}
def L.loop_fresh_progress(l, seen, cur, e1, e2):
  %Equal.sym(Bool, String.eq(l, cur), False{}, e1)
    : {Bool.pick(K.LoopStatus, _, K.LSNoProgress{},
      Bool.pick(K.LoopStatus, List.contains(~String, ~String.eq, seen, cur),
        K.LSOscillation{}, K.LSProgress{}))
      == K.LSProgress{} : K.LoopStatus}
  %Equal.sym(Bool, List.contains(~String, ~String.eq, seen, cur), False{}, e2)
    : {Bool.pick(K.LoopStatus, _, K.LSOscillation{}, K.LSProgress{})
      == K.LSProgress{} : K.LoopStatus}
  {==}

def L.loop_singleton_same(l, cur, e):
  %Equal.sym(Bool, String.eq(l, cur), True{}, e)
    : {Bool.pick(K.LoopStatus, _, K.LSNoProgress{},
      Bool.pick(K.LoopStatus, List.any.if(u => False{}, _),
        K.LSOscillation{}, K.LSProgress{}))
      == K.LSNoProgress{} : K.LoopStatus}
  {==}

def L.loop_singleton_fresh(l, cur, e):
  %Equal.sym(Bool, String.eq(l, cur), False{}, e)
    : {Bool.pick(K.LoopStatus, _, K.LSNoProgress{},
      Bool.pick(K.LoopStatus, List.any.if(u => False{}, _),
        K.LSOscillation{}, K.LSProgress{}))
      == K.LSProgress{} : K.LoopStatus}
  {==}

def L.loop_status_decided(seen, cur):
  {==}

# ---------------------------------------------------------------------------
# decideQaRound proofs.
# ---------------------------------------------------------------------------

def L.qa_passed_passes(s, c, r, m):
  {==}

def L.qa_no_progress_fails(c, r, m):
  {==}

def L.qa_oscillation_fails(c, r, m):
  {==}

def L.qa_sanitize_continues(r, m):
  {==}

def L.qa_last_round_fails(r, m, e):
  %Equal.sym(Bool, Nat.is_ge(r, m), True{}, e)
    : {Bool.pick(K.QaStep, _, K.QSFail{}, K.QSRepair{}) == K.QSFail{} : K.QaStep}
  {==}

def L.qa_repair_bounded(p, s, c, r, m):
  match p s c:
    case False{} K.LSProgress{} False{}:
      qa_repair_bounded_ge(r, m)
    case False{} K.LSProgress{} True{}:
      {==}
    case False{} K.LSNoProgress{} _:
      {==}
    case False{} K.LSOscillation{} _:
      {==}
    case True{} _ _:
      {==}

law implies_pick_qs:
  for g: Bool
  {K.implies(K.QaStep.is_repair(Bool.pick(K.QaStep, g, K.QSFail{}, K.QSRepair{})),
    True{}) == True{} : Bool}

def implies_pick_qs(g):
  match g:
    case False{}:
      {==}
    case True{}:
      {==}

law pick_is_run_rf:
  for d: Bool
  {K.FinalCheck.is_run(Bool.pick(K.FinalCheck, d, K.FCRun{}, K.FCFail{}))
    == d : Bool}

def pick_is_run_rf(d):
  match d:
    case False{}:
      {==}
    case True{}:
      {==}


def L.qa_repair_conditions(p, s, c, r, m):
  match p s c:
    case False{} K.LSProgress{} False{}:
      implies_pick_qs(Nat.is_ge(r, m))
    case False{} K.LSProgress{} True{}:
      {==}
    case False{} K.LSNoProgress{} _:
      {==}
    case False{} K.LSOscillation{} _:
      {==}
    case True{} _ _:
      {==}

def L.qa_step_decided(p, s, c, r, m):
  {==}


# ---------------------------------------------------------------------------
# decideFinalCheck proofs.
# ---------------------------------------------------------------------------

def L.final_check_incomplete_passes(a, q, m):
  {==}

def L.final_check_sanitize_reruns(q, m, e):
  %Equal.sym(Bool, Nat.is_le(q, m), True{}, e)
    : {Bool.pick(K.FinalCheck, _, K.FCRun{}, K.FCFail{}) == K.FCRun{} : K.FinalCheck}
  {==}

def L.final_check_non_sanitize_fails(a, q, m, e):
  match a:
    case K.QASanitize{}:
      Empty.absurd(
        {K.decideFinalCheck(True{}, a, q, m) == K.FCFail{} : K.FinalCheck},
        absurd_bool(e))
    case K.QAOther{}:
      {==}


def L.final_check_bounded(l, a, q, m):
  match l a:
    case False{} _:
      {==}
    case True{} K.QASanitize{}:
      match q m:
        case 0n 0n:
          {==}
        case 0n 1n+mp:
          {==}
        case 1n+qp 0n:
          {==}
        case 1n+qp 1n+mp:
          L.final_check_bounded(True{}, K.QASanitize{}, qp, mp)
    case True{} K.QAOther{}:
      {==}

def L.final_check_budget(a, q, m, e):
  match a:
    case K.QASanitize{}:
      %Equal.sym(Bool, Nat.is_le(q, m), False{}, e)
        : {Bool.pick(K.FinalCheck, _, K.FCRun{}, K.FCFail{}) == K.FCFail{} : K.FinalCheck}
      {==}
    case K.QAOther{}:
      {==}

def L.final_check_decided(l, a, q, m):
  {==}

# ---------------------------------------------------------------------------
# decideFinalReview proofs.
# ---------------------------------------------------------------------------

def L.final_review_pass_finishes():
  {==}

def L.final_review_fail_fails():
  {==}

def L.final_review_other_fails():
  {==}

def L.final_review_only_pass_finishes(v):
  match v:
    case K.FVPass{}:
      {==}
    case K.FVFail{}:
      {==}
    case K.FVOther{}:
      {==}

def L.final_review_decided(v):
  {==}

# ---------------------------------------------------------------------------
# Artifact identity + finalization proofs.
# ---------------------------------------------------------------------------

def L.identity_spec(e, a):
  {==}

# ---------------------------------------------------------------------------
# Hard-blocker review proofs — helpers for the stuck is_advisory subterms.
# ---------------------------------------------------------------------------


# is_advisory of a pick between fail and repair is always False.
law not_advisory_fr:
  for g: Bool
  {Bool.not(K.ReviewStep.is_advisory(Bool.pick(K.ReviewStep, g,
      K.RSFail{}, K.RSRepair{}))) == True{} : Bool}

def not_advisory_fr(g):
  match g:
    case False{}:
      {==}
    case True{}:
      {==}


# implies(is_advisory(pick(g, fail, repair)), False) holds for any g.
law implies_advisory_fr_false:
  for g: Bool
  {K.implies(K.ReviewStep.is_advisory(Bool.pick(K.ReviewStep, g,
      K.RSFail{}, K.RSRepair{})), False{}) == True{} : Bool}

def implies_advisory_fr_false(g):
  match g:
    case False{}:
      {==}
    case True{}:
      {==}

# Bool.and over a concrete first arg and a stuck second is decided.
law bool_and_decided:
  for p: Bool
  for e: Bool
  Or({Bool.and(p, e) == True{} : Bool}, {Bool.and(p, e) == False{} : Bool})

def bool_and_decided(p, e):
  match p e:
    case True{} True{}:
      Inl{{==}}
    case True{} False{}:
      Inr{{==}}
    case False{} _:
      Inr{{==}}

def L.review_hard_blocker_never_advisory(r, f, v, b, a, m, h):
  match r h:
    case K.RPass{} 0n:
      {==}
    case K.RPass{} 1n+hp:
      match hp:
        case 0n:
          not_advisory_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          not_advisory_fr(Nat.is_ge(a, m))
    case K.RUnknown{} 0n:
      {==}
    case K.RUnknown{} 1n+hp:
      match hp:
        case 0n:
          {==}
        case 1n+hpp:
          {==}
    case K.RRevise{} 0n:
      {==}
    case K.RRevise{} 1n+hp:
      match hp:
        case 0n:
          not_advisory_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          not_advisory_fr(Nat.is_ge(a, m))
    case K.RStop{} 0n:
      {==}
    case K.RStop{} 1n+hp:
      match hp:
        case 0n:
          not_advisory_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          not_advisory_fr(Nat.is_ge(a, m))
    case K.RRewrite{} 0n:
      {==}
    case K.RRewrite{} 1n+hp:
      match hp:
        case 0n:
          not_advisory_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          not_advisory_fr(Nat.is_ge(a, m))
    case K.RRepair{} 0n:
      {==}
    case K.RRepair{} 1n+hp:
      match hp:
        case 0n:
          not_advisory_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          not_advisory_fr(Nat.is_ge(a, m))

def L.review_hard_blocker_fails_when_exhausted(r, f, v, b, a, m, h):
  match r h:
    case K.RPass{} 0n:
      {==}
    case K.RPass{} 1n+hp:
      match hp:
        case 0n:
          implies_pick_fail(Nat.is_ge(a, m))
        case 1n+hpp:
          implies_pick_fail(Nat.is_ge(a, m))
    case K.RUnknown{} 0n:
      {==}
    case K.RUnknown{} 1n+hp:
      match hp:
        case 0n:
          implies_true(Nat.is_ge(a, m))
        case 1n+hpp:
          implies_true(Nat.is_ge(a, m))
    case K.RRevise{} 0n:
      {==}
    case K.RRevise{} 1n+hp:
      match hp:
        case 0n:
          implies_pick_fail(Nat.is_ge(a, m))
        case 1n+hpp:
          implies_pick_fail(Nat.is_ge(a, m))
    case K.RStop{} 0n:
      {==}
    case K.RStop{} 1n+hp:
      match hp:
        case 0n:
          implies_pick_fail(Nat.is_ge(a, m))
        case 1n+hpp:
          implies_pick_fail(Nat.is_ge(a, m))
    case K.RRewrite{} 0n:
      {==}
    case K.RRewrite{} 1n+hp:
      match hp:
        case 0n:
          implies_pick_fail(Nat.is_ge(a, m))
        case 1n+hpp:
          implies_pick_fail(Nat.is_ge(a, m))
    case K.RRepair{} 0n:
      {==}
    case K.RRepair{} 1n+hp:
      match hp:
        case 0n:
          implies_pick_fail(Nat.is_ge(a, m))
        case 1n+hpp:
          implies_pick_fail(Nat.is_ge(a, m))

def L.review_advisory_requires_no_hard_blocker(r, f, v, b, a, m, h):
  match r:
    case K.RPass{}:
      match h:
        case 0n:
          implies_true(K.ReviewStep.is_advisory(
            K.decideReviewStep(K.RPass{}, f, v, b, a, m, 0n)))
        case 1n+hp:
          implies_advisory_fr_false(Nat.is_ge(a, m))
    case K.RUnknown{}:
      {==}
    case K.RRevise{}:
      match h:
        case 0n:
          implies_true(K.ReviewStep.is_advisory(
            K.decideReviewStep(K.RRevise{}, f, v, b, a, m, 0n)))
        case 1n+hp:
          implies_advisory_fr_false(Nat.is_ge(a, m))
    case K.RStop{}:
      match h:
        case 0n:
          implies_true(K.ReviewStep.is_advisory(
            K.decideReviewStep(K.RStop{}, f, v, b, a, m, 0n)))
        case 1n+hp:
          implies_advisory_fr_false(Nat.is_ge(a, m))
    case K.RRewrite{}:
      match h:
        case 0n:
          implies_true(K.ReviewStep.is_advisory(
            K.decideReviewStep(K.RRewrite{}, f, v, b, a, m, 0n)))
        case 1n+hp:
          implies_advisory_fr_false(Nat.is_ge(a, m))
    case K.RRepair{}:
      match h:
        case 0n:
          implies_true(K.ReviewStep.is_advisory(
            K.decideReviewStep(K.RRepair{}, f, v, b, a, m, 0n)))
        case 1n+hp:
          implies_advisory_fr_false(Nat.is_ge(a, m))

# A hard blocker prevents accept on every route — including pass.
def L.review_hard_blocker_never_accept(r, f, v, b, a, m, h):
  match r h:
    case K.RPass{} 0n:
      {==}
    case K.RPass{} 1n+hp:
      match hp:
        case 0n:
          not_accept_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          not_accept_fr(Nat.is_ge(a, m))
    case K.RUnknown{} 0n:
      {==}
    case K.RUnknown{} 1n+hp:
      match hp:
        case 0n:
          {==}
        case 1n+hpp:
          {==}
    case K.RRevise{} 0n:
      {==}
    case K.RRevise{} 1n+hp:
      match hp:
        case 0n:
          not_accept_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          not_accept_fr(Nat.is_ge(a, m))
    case K.RStop{} 0n:
      {==}
    case K.RStop{} 1n+hp:
      match hp:
        case 0n:
          not_accept_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          not_accept_fr(Nat.is_ge(a, m))
    case K.RRewrite{} 0n:
      {==}
    case K.RRewrite{} 1n+hp:
      match hp:
        case 0n:
          not_accept_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          not_accept_fr(Nat.is_ge(a, m))
    case K.RRepair{} 0n:
      {==}
    case K.RRepair{} 1n+hp:
      match hp:
        case 0n:
          not_accept_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          not_accept_fr(Nat.is_ge(a, m))

# A hard blocker always yields repair or fail — never accept or advisory.
def L.review_hard_blocker_repair_or_fail(r, f, v, b, a, m, h):
  match r h:
    case K.RPass{} 0n:
      {==}
    case K.RPass{} 1n+hp:
      match hp:
        case 0n:
          or_repair_fail_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          or_repair_fail_fr(Nat.is_ge(a, m))
    case K.RUnknown{} 0n:
      {==}
    case K.RUnknown{} 1n+hp:
      match hp:
        case 0n:
          {==}
        case 1n+hpp:
          {==}
    case K.RRevise{} 0n:
      {==}
    case K.RRevise{} 1n+hp:
      match hp:
        case 0n:
          or_repair_fail_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          or_repair_fail_fr(Nat.is_ge(a, m))
    case K.RStop{} 0n:
      {==}
    case K.RStop{} 1n+hp:
      match hp:
        case 0n:
          or_repair_fail_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          or_repair_fail_fr(Nat.is_ge(a, m))
    case K.RRewrite{} 0n:
      {==}
    case K.RRewrite{} 1n+hp:
      match hp:
        case 0n:
          or_repair_fail_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          or_repair_fail_fr(Nat.is_ge(a, m))
    case K.RRepair{} 0n:
      {==}
    case K.RRepair{} 1n+hp:
      match hp:
        case 0n:
          or_repair_fail_fr(Nat.is_ge(a, m))
        case 1n+hpp:
          or_repair_fail_fr(Nat.is_ge(a, m))

# A hard blocker on a known route repairs while the attempt budget remains.
def L.review_hard_blocker_repairs_with_budget(r, f, v, b, a, m, h, e1, e2):
  match r:
    case K.RPass{}:
      match h:
        case 0n:
          Empty.absurd(
            {K.implies(K.Route.is_known(r),
              K.ReviewStep.is_repair(
                K.decideReviewStep(r, f, v, b, a, m, h))) == True{} : Bool},
            absurd_bool2(e1))
        case 1n+hp:
          hard_repair_go(a, m, e2)
    case K.RUnknown{}:
      {==}
    case K.RRevise{}:
      match h:
        case 0n:
          Empty.absurd(
            {K.implies(K.Route.is_known(r),
              K.ReviewStep.is_repair(
                K.decideReviewStep(r, f, v, b, a, m, h))) == True{} : Bool},
            absurd_bool2(e1))
        case 1n+hp:
          hard_repair_go(a, m, e2)
    case K.RStop{}:
      match h:
        case 0n:
          Empty.absurd(
            {K.implies(K.Route.is_known(r),
              K.ReviewStep.is_repair(
                K.decideReviewStep(r, f, v, b, a, m, h))) == True{} : Bool},
            absurd_bool2(e1))
        case 1n+hp:
          hard_repair_go(a, m, e2)
    case K.RRewrite{}:
      match h:
        case 0n:
          Empty.absurd(
            {K.implies(K.Route.is_known(r),
              K.ReviewStep.is_repair(
                K.decideReviewStep(r, f, v, b, a, m, h))) == True{} : Bool},
            absurd_bool2(e1))
        case 1n+hp:
          hard_repair_go(a, m, e2)
    case K.RRepair{}:
      match h:
        case 0n:
          Empty.absurd(
            {K.implies(K.Route.is_known(r),
              K.ReviewStep.is_repair(
                K.decideReviewStep(r, f, v, b, a, m, h))) == True{} : Bool},
            absurd_bool2(e1))
        case 1n+hp:
          hard_repair_go(a, m, e2)

# ---------------------------------------------------------------------------
# hardBlockerCount proofs.
# ---------------------------------------------------------------------------

def L.hard_count_zero_when_clean(b):
  {==}

def L.hard_count_at_least_one_when_failed(b):
  match b:
    case 0n:
      {==}
    case 1n+bp:
      match bp:
        case 0n:
          {==}
        case 1n+bpp:
          {==}

def L.hard_count_preserves_blockers(b, e):
  match b:
    case 0n:
      Empty.absurd({K.hardBlockerCount(True{}, b) == b : Nat},
        absurd_bool2(e))
    case 1n+bp:
      match bp:
        case 0n:
          {==}
        case 1n+bpp:
          {==}

def L.hard_count_decided(f, b):
  match f:
    case False{}:
      Inl{{==}}
    case True{}:
      Inr{L.hard_count_at_least_one_when_failed(b)}

# ---------------------------------------------------------------------------
# decideRepairMode proofs.
# ---------------------------------------------------------------------------

def L.repair_mode_decided(s, d, l):
  {==}

def L.deterministic_fix_never_refused(s, l):
  {==}

def L.repeat_diagnostic_stops_model_calls(s, l, e):
  match s:
    case 0n:
      Empty.absurd(
        {K.decideRepairMode(s, False{}, l) == K.RMRefuse{} : K.RepairMode},
        absurd_bool2(e))
    case 1n+sp:
      match sp:
        case 0n:
          Empty.absurd(
            {K.decideRepairMode(s, False{}, l) == K.RMRefuse{} : K.RepairMode},
            absurd_bool2(e))
        case 1n+spp:
          match spp:
            case 0n:
              {==}
            case 1n+sppp:
              {==}

def L.repair_mode_needs_budget(s, d, l):
  match s:
    case 0n:
      match d:
        case True{}:
          {==}
        case False{}:
          match l:
            case 0n:
              {==}
            case 1n+lp:
              match lp:
                case 0n:
                  {==}
                case 1n+lpp:
                  {==}
    case 1n+sp:
      match sp:
        case 0n:
          match d:
            case True{}:
              {==}
            case False{}:
              match l:
                case 0n:
                  {==}
                case 1n+lp:
                  match lp:
                    case 0n:
                      {==}
                    case 1n+lpp:
                      {==}
        case 1n+spp:
          match spp:
            case 0n:
              match d:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case 1n+sppp:
              match d:
                case True{}:
                  {==}
                case False{}:
                  {==}
# ---------------------------------------------------------------------------

def L.absent_path_never_usable(d, c):
  {==}

def L.stale_revision_never_usable(p, d, c, e):
  match p:
    case True{}:
      e
    case False{}:
      {==}

def L.fresh_present_path_usable(d, c, e):
  e

def L.repair_path_decided(p, d, c):
  bool_and_decided(p, Nat.is_eq(d, c))

def L.identity_match(e, a, h):
  h

def L.identity_mismatch(e, a, h):
  h

def L.identity_empty_actual(e, h):
  match e:
    case SNil{}:
      Empty.absurd(
        {K.identityMatches(e, "") == False{} : Bool},
        absurd_bool(h))
    case SCon{eh, et}:
      {==}

def L.may_finalize_spec(s, e, a):
  {==}

def L.finalize_complete_and_matching(e, a, h):
  %Equal.sym(Bool, String.eq(a, e), True{}, h)
    : {_ == True{} : Bool}
  {==}

def L.finalize_stale_rejected(e, a, h):
  %Equal.sym(Bool, String.eq(a, e), False{}, h)
    : {_ == False{} : Bool}
  {==}

def finalize_mismatch_go(
  c: Bool,
  a: String,
  e: String,
  h: {String.eq(a, e) == False{} : Bool}
) -> {Bool.and(c, String.eq(a, e)) == False{} : Bool}:
  match c:
    case True{}:
      h
    case False{}:
      {==}

def L.finalize_mismatch_rejected(s, e, a, h):
  finalize_mismatch_go(K.PressStages.complete(s), a, e, h)

def L.finalize_needs_stages(s, e, a, h):
  %Equal.sym(Bool, K.PressStages.complete(s), False{}, h)
    : {Bool.and(_, String.eq(a, e)) == False{} : Bool}
  {==}

def L.finalize_all_stages(s, e, a):
  implies_and_l(K.PressStages.complete(s), String.eq(a, e))

def L.finalize_attested(s, e, a):
  implies_and_r(K.PressStages.complete(s), String.eq(a, e))

def L.finalize_empty_attested(s, e, h):
  match e:
    case SNil{}:
      Empty.absurd(
        {K.mayFinalize(s, e, "") == False{} : Bool},
        absurd_bool(h))
    case SCon{eh, et}:
      and_false_r(K.PressStages.complete(s))
# ---------------------------------------------------------------------------
# Evidence-completeness proofs. Params that appear in a goal type AND in a
# call/% evidence argument are reusable (+) inside typed helpers — L.* defs
# cannot take +params, so each non-trivial proof delegates to one.
# ---------------------------------------------------------------------------
def L.quality_complete_spec(e, c, u):
  {==}


def quality_pos_go(
  +e: Nat,
  +c: Nat,
  +u: Nat
) -> {K.implies(K.qualityEvidenceComplete(e, c, u), Nat.is_ge(e, 1n))
    == True{} : Bool}:
  implies_and_l(Nat.is_ge(e, 1n),
    Bool.and(Nat.is_eq(c, e), Nat.is_eq(u, 0n)))

def L.quality_complete_positive(e, c, u):
  quality_pos_go(e, c, u)

def quality_covers_go(
  +e: Nat,
  +c: Nat,
  +u: Nat
) -> {K.implies(K.qualityEvidenceComplete(e, c, u), Nat.is_eq(c, e))
    == True{} : Bool}:
  implies_and_lr(Nat.is_ge(e, 1n), Nat.is_eq(c, e), Nat.is_eq(u, 0n))

def L.quality_complete_covers(e, c, u):
  quality_covers_go(e, c, u)

def quality_nounres_go(
  +e: Nat,
  +c: Nat,
  +u: Nat
) -> {K.implies(K.qualityEvidenceComplete(e, c, u), Nat.is_eq(u, 0n))
    == True{} : Bool}:
  implies_and_rr(Nat.is_ge(e, 1n), Nat.is_eq(c, e), Nat.is_eq(u, 0n))

def L.quality_complete_no_unresolved(e, c, u):
  quality_nounres_go(e, c, u)


def L.quality_incomplete_no_expected(c, u):
  {==}

def quality_gap_go(
  +e: Nat,
  +c: Nat,
  +u: Nat,
  h: {Nat.is_eq(c, e) == False{} : Bool}
) -> {K.qualityEvidenceComplete(e, c, u) == False{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(c, e), False{}, h)
    : {Bool.and(Nat.is_ge(e, 1n),
        Bool.and(_, Nat.is_eq(u, 0n))) == False{} : Bool}
  and3_false_l(Nat.is_ge(e, 1n), Nat.is_eq(u, 0n))

def L.quality_incomplete_gap(e, c, u, h):
  quality_gap_go(e, c, u, h)

def quality_unres_go(
  +e: Nat,
  +c: Nat,
  +u: Nat,
  h: {Nat.is_ge(u, 1n) == True{} : Bool}
) -> {K.qualityEvidenceComplete(e, c, u) == False{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(u, 0n), False{}, nat_ge1_ne0(u, h))
    : {Bool.and(Nat.is_ge(e, 1n),
        Bool.and(Nat.is_eq(c, e), _)) == False{} : Bool}
  and3_false_r(Nat.is_ge(e, 1n), Nat.is_eq(c, e))

def L.quality_incomplete_unresolved(e, c, u, h):
  quality_unres_go(e, c, u, h)

# Shared accept proof: quality and vision completeness have the same shape
# and(ge(e,1), and(eq(e,e), True)) == True.
def qec_accept_go(
  +e: Nat,
  h: {Nat.is_ge(e, 1n) == True{} : Bool}
) -> {Bool.and(Nat.is_ge(e, 1n),
    Bool.and(Nat.is_eq(e, e), True{})) == True{} : Bool}:
  and3_intro(Nat.is_ge(e, 1n), Nat.is_eq(e, e), h, nat_eq_refl(e))

def L.quality_complete_accepts(e, h):
  qec_accept_go(e, h)

def L.vision_complete_spec(e, c, k):
  {==}

def vision_pos_go(
  +e: Nat,
  +c: Nat,
  +k: Bool
) -> {K.implies(K.visionEvidenceComplete(e, c, k), Nat.is_ge(e, 1n))
    == True{} : Bool}:
  implies_and_l(Nat.is_ge(e, 1n), Bool.and(Nat.is_eq(c, e), k))

def L.vision_complete_positive(e, c, k):
  vision_pos_go(e, c, k)

def vision_covers_go(
  +e: Nat,
  +c: Nat,
  +k: Bool
) -> {K.implies(K.visionEvidenceComplete(e, c, k), Nat.is_eq(c, e))
    == True{} : Bool}:
  implies_and_lr(Nat.is_ge(e, 1n), Nat.is_eq(c, e), k)

def L.vision_complete_covers(e, c, k):
  vision_covers_go(e, c, k)

def vision_conf_go(
  +e: Nat,
  +c: Nat,
  +k: Bool
) -> {K.implies(K.visionEvidenceComplete(e, c, k), k) == True{} : Bool}:
  implies_and_rr(Nat.is_ge(e, 1n), Nat.is_eq(c, e), k)

def L.vision_complete_conformance(e, c, k):
  vision_conf_go(e, c, k)


def L.vision_incomplete_no_expected(c, k):
  {==}

def vision_gap_go(
  +e: Nat,
  +c: Nat,
  +k: Bool,
  h: {Nat.is_eq(c, e) == False{} : Bool}
) -> {K.visionEvidenceComplete(e, c, k) == False{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(c, e), False{}, h)
    : {Bool.and(Nat.is_ge(e, 1n), Bool.and(_, k)) == False{} : Bool}
  and3_false_l(Nat.is_ge(e, 1n), k)

def L.vision_incomplete_gap(e, c, k, h):
  vision_gap_go(e, c, k, h)

def vision_noconf_go(
  +e: Nat,
  +c: Nat
) -> {K.visionEvidenceComplete(e, c, False{}) == False{} : Bool}:
  and3_false_r(Nat.is_ge(e, 1n), Nat.is_eq(c, e))

def L.vision_incomplete_no_conformance(e, c):
  vision_noconf_go(e, c)

def L.vision_complete_accepts(e, h):
  qec_accept_go(e, h)
