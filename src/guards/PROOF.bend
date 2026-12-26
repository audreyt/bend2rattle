import Base
import ./preconditions.bend as P
import ./LAWS.bend as L

# Machine-checked proofs of every law in src/guards/LAWS.bend.
# Zero @unsafe, zero sorry, zero axioms, zero holes.


# ===========================================================================
# Section 0: Simple list-based reference pass (for refinement proofs)
# ===========================================================================

type RStepState is Data:
  RStepState{needed: List<&2, Nat>, changed: Bool}

type RGuardStep is Data:
  RGuardStep{item: Maybe<&2, P.GuardDef>, taken: List<&2, String>}

def r_nat_in.go(xs: List<&2, Nat>, hit: Bool, +x: Nat) -> Bool:
  match xs hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case h <> t False{}:
      r_nat_in.go(t, Nat.is_eq(h, x), x)

def r_nat_in(xs: List<&2, Nat>, x: Nat) -> Bool:
  r_nat_in.go(xs, False{}, x)

def r_all_arms_true(arms: P.Expr) -> Bool:
  match arms:
    case P.ArmNil{}:
      True{}
    case P.ArmCons{_, _, body, rest}:
      Bool.and(P.is_true(body), r_all_arms_true(rest))
    case _:
      False{}

def r_all_arms_zero(arms: P.Expr) -> Bool:
  match arms:
    case P.ArmNil{}:
      True{}
    case P.ArmCons{_, _, body, rest}:
      Bool.and(P.is_zero(body), r_all_arms_zero(rest))
    case _:
      False{}

def r_expr_needs(e: P.Expr, +needed: List<&2, Nat>) -> Bool:
  match e:
    case P.BoolVal{_}:
      False{}
    case P.NatVal{_}:
      False{}
    case P.Pow2{_}:
      False{}
    case P.Leaf{_}:
      False{}
    case P.Add{_, _, _}:
      True{}
    case P.Mul{_, _, _}:
      True{}
    case P.Lt{a, b}:
      Bool.or(r_expr_needs(a, needed), r_expr_needs(b, needed))
    case P.And{a, b}:
      Bool.or(r_expr_needs(a, needed), r_expr_needs(b, needed))
    case P.OpApp{_, args}:
      r_expr_needs(args, needed)
    case P.Call{_, fn, args}:
      Bool.or(r_nat_in(needed, fn), r_expr_needs(args, needed))
    case P.DerivedCall{_, _, args}:
      r_expr_needs(args, needed)
    case P.Impossible{_}:
      True{}
    case P.If{_, cond, yes, no}:
      Bool.or(r_expr_needs(cond, needed), Bool.or(r_expr_needs(yes, needed), r_expr_needs(no, needed)))
    case P.Let{_, _, val, body}:
      Bool.or(r_expr_needs(val, needed), r_expr_needs(body, needed))
    case P.ParLet{_, binds, body}:
      Bool.or(r_expr_needs(binds, needed), r_expr_needs(body, needed))
    case P.Match{_, scrut, arms}:
      Bool.or(r_expr_needs(scrut, needed), r_expr_needs(arms, needed))
    case P.SeqNil{}:
      False{}
    case P.SeqCons{h, t}:
      Bool.or(r_expr_needs(h, needed), r_expr_needs(t, needed))
    case P.BindNil{}:
      False{}
    case P.BindCons{_, _, val, rest}:
      Bool.or(r_expr_needs(val, needed), r_expr_needs(rest, needed))
    case P.ArmNil{}:
      False{}
    case P.ArmCons{_, _, body, rest}:
      Bool.or(r_expr_needs(body, needed), r_expr_needs(rest, needed))

def r_needed_step.one(already: Bool, fn: Nat, body: P.Expr, +cur: List<&2, Nat>, changed: Bool) -> RStepState:
  match already:
    case True{}:
      RStepState{cur, changed}
    case False{}:
      Bool.pick(RStepState, r_expr_needs(body, cur), RStepState{fn <> cur, True{}}, RStepState{cur, changed})

def r_needed_step(defs: List<&2, P.Def>, st: RStepState) -> RStepState:
  match defs st:
    case Nil{} s:
      s
    case P.Def{+fn, _, body} <> rest RStepState{+cur, changed}:
      r_needed_step(rest, r_needed_step.one(r_nat_in(cur, fn), fn, body, cur, changed))

def r_needed_go(fuel: List<&2, P.Def>, st: RStepState, +defs: List<&2, P.Def>) -> List<&2, Nat>:
  match fuel st:
    case Nil{} RStepState{cur, _}:
      cur
    case _ <> _ RStepState{cur, False{}}:
      cur
    case _ <> rest RStepState{cur, True{}}:
      r_needed_go(rest, r_needed_step(defs, RStepState{cur, False{}}), defs)

def r_compute_needed(+defs: List<&2, P.Def>) -> List<&2, Nat>:
  r_needed_go(defs, RStepState{[], True{}}, defs)

def r_fits_go(e: P.Expr, +needed: List<&2, Nat>, +tail: P.Expr) -> P.Expr:
  match e:
    case P.BoolVal{_}:
      tail
    case P.NatVal{_}:
      tail
    case P.Pow2{_}:
      tail
    case P.Leaf{_}:
      tail
    case P.Add{id, +a, +b}:
      P.combine_and(r_fits_go(a, needed, P.BoolVal{True{}}),
        P.combine_and(r_fits_go(b, needed, P.BoolVal{True{}}),
          P.combine_and(P.Lt{P.Add{id, a, b}, P.Pow2{64n}}, tail)))
    case P.Mul{id, +a, +b}:
      P.combine_and(r_fits_go(a, needed, P.BoolVal{True{}}),
        P.combine_and(r_fits_go(b, needed, P.BoolVal{True{}}),
          P.combine_and(P.Lt{P.Mul{id, a, b}, P.Pow2{64n}}, tail)))
    case P.Lt{a, b}:
      P.combine_and(r_fits_go(a, needed, P.BoolVal{True{}}), P.combine_and(r_fits_go(b, needed, P.BoolVal{True{}}), tail))
    case P.And{a, b}:
      P.combine_and(r_fits_go(a, needed, P.BoolVal{True{}}), P.combine_and(r_fits_go(b, needed, P.BoolVal{True{}}), tail))
    case P.OpApp{_, args}:
      r_fits_go(args, needed, tail)
    case P.Call{id, +fn, +args}:
      r_fits_go(args, needed, P.combine_and(Bool.pick(P.Expr, r_nat_in(needed, fn), P.DerivedCall{id, fn, args}, P.BoolVal{True{}}), tail))
    case P.DerivedCall{_, _, args}:
      r_fits_go(args, needed, tail)
    case P.Impossible{_}:
      P.combine_and(P.BoolVal{False{}}, tail)
    case P.If{id, +cond, yes, no}:
      +fy = r_fits_go(yes, needed, P.BoolVal{True{}})
      +fn_br = r_fits_go(no, needed, P.BoolVal{True{}})
      P.combine_and(r_fits_go(cond, needed, P.BoolVal{True{}}),
        P.combine_and(Bool.pick(P.Expr, Bool.and(P.is_true(fy), P.is_true(fn_br)), P.BoolVal{True{}}, P.If{id, cond, fy, fn_br}), tail))
    case P.Let{id, var_id, +val, body}:
      +fb = r_fits_go(body, needed, P.BoolVal{True{}})
      P.combine_and(r_fits_go(val, needed, P.BoolVal{True{}}),
        P.combine_and(Bool.pick(P.Expr, P.is_true(fb), P.BoolVal{True{}}, P.Let{id, var_id, val, fb}), tail))
    case P.ParLet{id, +binds, body}:
      +fb = r_fits_go(body, needed, P.BoolVal{True{}})
      r_fits_go(binds, needed, P.combine_and(Bool.pick(P.Expr, P.is_true(fb), P.BoolVal{True{}}, P.ParLet{id, binds, fb}), tail))
    case P.Match{id, +scrut, arms}:
      +farms = r_fits_go(arms, needed, P.BoolVal{True{}})
      P.combine_and(r_fits_go(scrut, needed, P.BoolVal{True{}}),
        P.combine_and(Bool.pick(P.Expr, r_all_arms_true(farms), P.BoolVal{True{}}, P.Match{id, scrut, farms}), tail))
    case P.SeqNil{}:
      tail
    case P.SeqCons{h, t}:
      P.combine_and(r_fits_go(h, needed, P.BoolVal{True{}}), r_fits_go(t, needed, tail))
    case P.BindNil{}:
      tail
    case P.BindCons{_, _, val, rest}:
      P.combine_and(r_fits_go(val, needed, P.BoolVal{True{}}), r_fits_go(rest, needed, tail))
    case P.ArmNil{}:
      P.ArmNil{}
    case P.ArmCons{arm_id, tag, body, rest}:
      P.ArmCons{arm_id, tag, r_fits_go(body, needed, P.BoolVal{True{}}), r_fits_go(rest, needed, P.BoolVal{True{}})}

def r_fits_expr(e: P.Expr, needed: List<&2, Nat>) -> P.Expr:
  r_fits_go(e, needed, P.BoolVal{True{}})

def r_count_go(e: P.Expr, +target: Nat, +tail: P.Expr) -> P.Expr:
  match e:
    case P.BoolVal{_}:
      tail
    case P.NatVal{_}:
      tail
    case P.Pow2{_}:
      tail
    case P.Leaf{_}:
      tail
    case P.Add{_, a, b}:
      P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(r_count_go(b, target, P.NatVal{0n}), tail))
    case P.Mul{_, a, b}:
      P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(r_count_go(b, target, P.NatVal{0n}), tail))
    case P.Lt{a, b}:
      P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(r_count_go(b, target, P.NatVal{0n}), tail))
    case P.And{a, b}:
      P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(r_count_go(b, target, P.NatVal{0n}), tail))
    case P.OpApp{_, args}:
      r_count_go(args, target, tail)
    case P.Call{id, +fn, +args}:
      r_count_go(args, target, P.combine_add(Bool.pick(P.Expr, Nat.is_eq(fn, target), P.DerivedCall{id, fn, args}, P.NatVal{0n}), tail))
    case P.DerivedCall{_, _, args}:
      r_count_go(args, target, tail)
    case P.Impossible{_}:
      tail
    case P.If{id, +cond, yes, no}:
      +cy = r_count_go(yes, target, P.NatVal{0n})
      +cn = r_count_go(no, target, P.NatVal{0n})
      P.combine_add(r_count_go(cond, target, P.NatVal{0n}),
        P.combine_add(Bool.pick(P.Expr, Bool.and(P.is_zero(cy), P.is_zero(cn)), P.NatVal{0n}, P.If{id, cond, cy, cn}), tail))
    case P.Let{id, var_id, +val, body}:
      +cb = r_count_go(body, target, P.NatVal{0n})
      P.combine_add(r_count_go(val, target, P.NatVal{0n}),
        P.combine_add(Bool.pick(P.Expr, P.is_zero(cb), P.NatVal{0n}, P.Let{id, var_id, val, cb}), tail))
    case P.ParLet{id, +binds, body}:
      +cb = r_count_go(body, target, P.NatVal{0n})
      r_count_go(binds, target, P.combine_add(Bool.pick(P.Expr, P.is_zero(cb), P.NatVal{0n}, P.ParLet{id, binds, cb}), tail))
    case P.Match{id, +scrut, arms}:
      +carms = r_count_go(arms, target, P.NatVal{0n})
      P.combine_add(r_count_go(scrut, target, P.NatVal{0n}),
        P.combine_add(Bool.pick(P.Expr, r_all_arms_zero(carms), P.NatVal{0n}, P.Match{id, scrut, carms}), tail))
    case P.SeqNil{}:
      tail
    case P.SeqCons{h, t}:
      P.combine_add(r_count_go(h, target, P.NatVal{0n}), r_count_go(t, target, tail))
    case P.BindNil{}:
      tail
    case P.BindCons{_, _, val, rest}:
      P.combine_add(r_count_go(val, target, P.NatVal{0n}), r_count_go(rest, target, tail))
    case P.ArmNil{}:
      P.ArmNil{}
    case P.ArmCons{arm_id, tag, body, rest}:
      P.ArmCons{arm_id, tag, r_count_go(body, target, P.NatVal{0n}), r_count_go(rest, target, P.NatVal{0n})}

def r_count_expr(e: P.Expr, target: Nat) -> P.Expr:
  r_count_go(e, target, P.NatVal{0n})

def r_call_count_body(body: P.Expr, target: Nat) -> P.Expr:
  P.Add{0n, P.NatVal{1n}, r_count_expr(body, target)}

def r_fits_try(fuel: List<&2, String>, hit: Bool, +taken: List<&2, String>, +cand: String) -> String:
  match fuel hit:
    case _ False{}:
      cand
    case Nil{} True{}:
      cand
    case _ <> rest True{}:
      +next = String.append(cand, "_here")
      r_fits_try(rest, P.str_in(taken, next), taken, next)

def r_fresh_fits_name(+taken: List<&2, String>, base: String) -> String:
  +cand = String.append(base, "_fits")
  r_fits_try(taken, P.str_in(taken, cand), taken, cand)

def r_build_guards.one(keep: Bool, fn: Nat, antt_name: String, body: P.Expr, needed: List<&2, Nat>, +taken: List<&2, String>) -> RGuardStep:
  match keep:
    case True{}:
      +gname = r_fresh_fits_name(taken, antt_name)
      RGuardStep{Some{P.GuardDef{fn, gname, r_fits_expr(body, needed)}}, gname <> taken}
    case False{}:
      RGuardStep{None{}, taken}

def r_prepend_guard(item: Maybe<&2, P.GuardDef>, rest: List<&2, P.GuardDef>) -> List<&2, P.GuardDef>:
  match item:
    case None{}:
      rest
    case Some{g}:
      g <> rest

def r_build_guards.go(defs: List<&2, P.Def>, step: RGuardStep, +needed: List<&2, Nat>) -> List<&2, P.GuardDef>:
  match defs step:
    case Nil{} RGuardStep{item, _}:
      r_prepend_guard(item, Nil{})
    case P.Def{+fn, antt_name, body} <> rest RGuardStep{item, taken}:
      r_prepend_guard(item, r_build_guards.go(rest, r_build_guards.one(r_nat_in(needed, fn), fn, antt_name, body, needed, taken), needed))

def r_build_guards(defs: List<&2, P.Def>, needed: List<&2, Nat>, taken: List<&2, String>) -> List<&2, P.GuardDef>:
  r_build_guards.go(defs, RGuardStep{None{}, taken}, needed)

def r_derive_preconditions(+defs: List<&2, P.Def>, taken: List<&2, String>) -> List<&2, P.GuardDef>:
  r_build_guards(defs, r_compute_needed(defs), taken)

# ===========================================================================
# Section 1: Basic Bool, Nat, List, String, and membership lemmas
# ===========================================================================

def rewrite(-A: Type, -a: A, -b: A, -F: A -> Type, e: {a == b : A}, x: F(a)) -> F(b):
  %e : F(_)
  x

law bool_absurd:
  for -A: Type
  for e: {True{} == False{} : Bool}
  A

def bool_absurd(A, e):
  Empty.absurd(A, rewrite(Bool, True{}, False{}, b => Bool.pick(Type, b, Unit, Empty), e, Unit{}))

law bool_absurd_ft:
  for -A: Type
  for e: {False{} == True{} : Bool}
  A

def bool_absurd_ft(A, e):
  bool_absurd(A, Equal.sym(Bool, False{}, True{}, e))

law bool_not_true:
  for b: Bool
  for e: {Bool.not(b) == True{} : Bool}
  {b == False{} : Bool}

def bool_not_true(b, e):
  match b:
    case False{}:
      {==}
    case True{}:
      bool_absurd_ft({True{} == False{} : Bool}, e)

law and_true_r:
  for x: Bool
  {Bool.and(x, True{}) == x : Bool}

def and_true_r(x):
  match x:
    case False{}:
      {==}
    case True{}:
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

law and_assoc:
  for a: Bool
  for b: Bool
  for c: Bool
  {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}

def and_assoc(a, b, c):
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

law and_fst:
  for a: Bool
  for b: Bool
  for e: {Bool.and(a, b) == True{} : Bool}
  {a == True{} : Bool}

def and_fst(a, b, e):
  match a:
    case False{}:
      e
    case True{}:
      {==}

law and_snd:
  for a: Bool
  for b: Bool
  for e: {Bool.and(a, b) == True{} : Bool}
  {b == True{} : Bool}

def and_snd(a, b, e):
  match a:
    case False{}:
      bool_absurd_ft({b == True{} : Bool}, e)
    case True{}:
      e

law and_both:
  for a: Bool
  for b: Bool
  for ea: {a == True{} : Bool}
  for eb: {b == True{} : Bool}
  {Bool.and(a, b) == True{} : Bool}

def and_both(a, b, ea, eb):
  %Equal.sym(Bool, a, True{}, ea) : {Bool.and(_, b) == True{} : Bool}
  eb

law or_false_r:
  for a: Bool
  {Bool.or(a, False{}) == a : Bool}

def or_false_r(a):
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

law or_true_r:
  for a: Bool
  {Bool.or(a, True{}) == True{} : Bool}

def or_true_r(a):
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

law or_fst_false:
  for a: Bool
  for b: Bool
  for e: {Bool.or(a, b) == False{} : Bool}
  {a == False{} : Bool}

def or_fst_false(a, b, e):
  match a:
    case False{}:
      {==}
    case True{}:
      e

law or_snd_false:
  for a: Bool
  for b: Bool
  for e: {Bool.or(a, b) == False{} : Bool}
  {b == False{} : Bool}

def or_snd_false(a, b, e):
  match a:
    case False{}:
      e
    case True{}:
      bool_absurd({b == False{} : Bool}, e)

law pick_same:
  for -A: Type
  for b: Bool
  for -x: A
  {Bool.pick(A, b, x, x) == x : A}

def pick_same(A, b, x):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

law nat_add_zero_r:
  for +n: Nat
  {Nat.add(n, 0n) == n : Nat}

def nat_add_zero_r(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, nat_add_zero_r(p))

law nat_add_succ_r:
  for +a: Nat
  for +b: Nat
  {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}

def nat_add_succ_r(a, b):
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+b), 1n+Nat.add(p, b), nat_add_succ_r(p, b))

law nat_add_assoc:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}

def nat_add_assoc(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), nat_add_assoc(p, b, c))

law nat_eq_refl:
  for +n: Nat
  {Nat.is_eq(n, n) == True{} : Bool}

def nat_eq_refl(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_eq_refl(p)

law nat_eq_to_eq:
  for +a: Nat
  for +b: Nat
  for e: {Nat.is_eq(a, b) == True{} : Bool}
  {a == b : Nat}

def nat_eq_to_eq(a, b, e):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      bool_absurd_ft({0n == 1n+q : Nat}, e)
    case 1n+p 0n:
      bool_absurd_ft({1n+p == 0n : Nat}, e)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, x => 1n+x, p, q, nat_eq_to_eq(p, q, e))

law nat_le_refl:
  for +n: Nat
  {Nat.is_le(n, n) == True{} : Bool}

def nat_le_refl(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_le_refl(p)

law nat_le_zero_l:
  for +n: Nat
  {Nat.is_le(0n, n) == True{} : Bool}

def nat_le_zero_l(n):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

law nat_le_zero_eq:
  for +n: Nat
  for e: {Nat.is_le(n, 0n) == True{} : Bool}
  {n == 0n : Nat}

def nat_le_zero_eq(n, e):
  match n:
    case 0n:
      {==}
    case 1n+p:
      bool_absurd_ft({1n+p == 0n : Nat}, e)

law nat_le_succ_r:
  for +a: Nat
  for +b: Nat
  for e: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(a, 1n+b) == True{} : Bool}

def nat_le_succ_r(a, b, e):
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      bool_absurd_ft({Nat.is_le(p, 0n) == True{} : Bool}, e)
    case 1n+p 1n+q:
      nat_le_succ_r(p, q, e)

law nat_le_trans:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for e1: {Nat.is_le(a, b) == True{} : Bool}
  for e2: {Nat.is_le(b, c) == True{} : Bool}
  {Nat.is_le(a, c) == True{} : Bool}

def nat_le_trans(a, b, c, e1, e2):
  match a b c:
    case 0n _ _:
      nat_le_zero_l(c)
    case 1n+p 0n _:
      bool_absurd_ft({Nat.is_le(1n+p, c) == True{} : Bool}, e1)
    case 1n+p 1n+q 0n:
      bool_absurd_ft({Nat.is_le(1n+p, 0n) == True{} : Bool}, e2)
    case 1n+p 1n+q 1n+r:
      nat_le_trans(p, q, r, e1, e2)

law nat_le_add_5_false:
  for +n: Nat
  {Nat.is_le(Nat.add(n, 5n), n) == False{} : Bool}

def nat_le_add_5_false(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_le_add_5_false(p)

law nat_le_add_5_r:
  for +n: Nat
  {Nat.is_le(n, Nat.add(n, 5n)) == True{} : Bool}

def nat_le_add_5_r(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_le_add_5_r(p)

law nat_in_go_true:
  for xs: List<&2, Nat>
  for +x: Nat
  {r_nat_in.go(xs, True{}, x) == True{} : Bool}

def nat_in_go_true(xs, x):
  match xs:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

law nat_in_cons.go:
  for b: Bool
  for +t: List<&2, Nat>
  for +x: Nat
  {r_nat_in.go(t, b, x) == Bool.or(b, r_nat_in(t, x)) : Bool}

def nat_in_cons.go(b, t, x):
  match b:
    case True{}:
      nat_in_go_true(t, x)
    case False{}:
      {==}

law nat_in_cons:
  for +h: Nat
  for +t: List<&2, Nat>
  for +x: Nat
  {r_nat_in(h <> t, x) == Bool.or(Nat.is_eq(h, x), r_nat_in(t, x)) : Bool}

def nat_in_cons(h, t, x):
  nat_in_cons.go(Nat.is_eq(h, x), t, x)

law str_in_go_true:
  for xs: List<&2, String>
  for +s: String
  {P.str_in.go(xs, True{}, s) == True{} : Bool}

def str_in_go_true(xs, s):
  match xs:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

law str_in_cons.go:
  for b: Bool
  for +t: List<&2, String>
  for +s: String
  {P.str_in.go(t, b, s) == Bool.or(b, P.str_in(t, s)) : Bool}

def str_in_cons.go(b, t, s):
  match b:
    case True{}:
      str_in_go_true(t, s)
    case False{}:
      {==}

law str_in_cons:
  for +h: String
  for +t: List<&2, String>
  for +s: String
  {P.str_in(h <> t, s) == Bool.or(String.eq(h, s), P.str_in(t, s)) : Bool}

def str_in_cons(h, t, s):
  str_in_cons.go(String.eq(h, s), t, s)

# ===========================================================================
# Section 5: Guard naming disjointness and uniqueness
# ===========================================================================

law bool_cmp_refl:
  for b: Bool
  {Bool.cmp(b, b) == EQ{} : Cmp}

def bool_cmp_refl(b):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

law word_cmp_refl:
  for +n: Nat
  for +w: Word(n)
  {Word.cmp(n, w, w) == EQ{} : Cmp}

def word_cmp_refl(n, w):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{b, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, word_cmp_refl(p, t)) : {Word.cmp.fin(b, b, _) == EQ{} : Cmp}
      bool_cmp_refl(b)

law u32_eq_refl:
  for +u: U32
  {U32.is_eq(u, u) == True{} : Bool}

def u32_eq_refl(u):
  match u:
    case U32{w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, word_cmp_refl(32n, w))

law char_eq_refl:
  for +c: Char
  {Char.is_eq(c, c) == True{} : Bool}

def char_eq_refl(c):
  match c:
    case Chr{u}:
      u32_eq_refl(u)

law str_eq_refl:
  for +s: String
  {String.eq(s, s) == True{} : Bool}

def str_eq_refl(s):
  match s:
    case SNil{}:
      {==}
    case SCon{c, r}:
      %Equal.sym(Bool, Char.is_eq(c, c), True{}, char_eq_refl(c)) : {String.eq.go(r, r, _) == True{} : Bool}
      str_eq_refl(r)

law cmp_eq_is_eq:
  for c: Cmp
  for e: {Cmp.is_eq(c) == True{} : Bool}
  {c == EQ{} : Cmp}

def cmp_eq_is_eq(c, e):
  match c:
    case LT{}:
      bool_absurd_ft({LT{} == EQ{} : Cmp}, e)
    case EQ{}:
      {==}
    case GT{}:
      bool_absurd_ft({GT{} == EQ{} : Cmp}, e)

law bool_cmp_eq:
  for a: Bool
  for b: Bool
  for e: {Bool.cmp(a, b) == EQ{} : Cmp}
  {a == b : Bool}

def bool_cmp_eq(a, b, e):
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      bool_absurd_ft({False{} == True{} : Bool}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), LT{}, EQ{}, e))
    case True{} False{}:
      bool_absurd_ft({True{} == False{} : Bool}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), GT{}, EQ{}, e))
    case True{} True{}:
      {==}

law word_cmp_fin_t:
  for ab: Bool
  for bb: Bool
  for t: Cmp
  for e: {Word.cmp.fin(ab, bb, t) == EQ{} : Cmp}
  {t == EQ{} : Cmp}

def word_cmp_fin_t(ab, bb, t, e):
  match t:
    case LT{}:
      e
    case EQ{}:
      {==}
    case GT{}:
      e

law word_cmp_fin_b:
  for ab: Bool
  for bb: Bool
  for t: Cmp
  for e: {Word.cmp.fin(ab, bb, t) == EQ{} : Cmp}
  {Bool.cmp(ab, bb) == EQ{} : Cmp}

def word_cmp_fin_b(ab, bb, t, e):
  match t:
    case LT{}:
      bool_absurd_ft({Bool.cmp(ab, bb) == EQ{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), LT{}, EQ{}, e))
    case EQ{}:
      e
    case GT{}:
      bool_absurd_ft({Bool.cmp(ab, bb) == EQ{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), GT{}, EQ{}, e))

law word_cmp_to_eq:
  for +n: Nat
  for +w1: Word(n)
  for +w2: Word(n)
  for +eq: {Word.cmp(n, w1, w2) == EQ{} : Cmp}
  {w1 == w2 : Word(n)}

def word_cmp_to_eq(n, w1, w2, eq):
  match n w1 w2:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+p WCon{b1, t1} WCon{b2, t2}:
      %Equal.sym(Bool, b1, b2, bool_cmp_eq(b1, b2, word_cmp_fin_b(b1, b2, Word.cmp(p, t1, t2), eq))) : {WCon{_, t1} == WCon{b2, t2} : Word(1n+p)}
      %Equal.sym(Word(p), t1, t2, word_cmp_to_eq(p, t1, t2, word_cmp_fin_t(b1, b2, Word.cmp(p, t1, t2), eq))) : {WCon{b2, _} == WCon{b2, t2} : Word(1n+p)}
      {==}

law u32_eq_to_eq:
  for +a: U32
  for +b: U32
  for eq: {U32.is_eq(a, b) == True{} : Bool}
  {a == b : U32}

def u32_eq_to_eq(a, b, eq):
  match a b:
    case U32{w1} U32{w2}:
      Equal.cong(Word(32n), U32, w => U32{w}, w1, w2, word_cmp_to_eq(32n, w1, w2, cmp_eq_is_eq(Word.cmp(32n, w1, w2), eq)))

law char_eq_to_eq:
  for +a: Char
  for +b: Char
  for eq: {Char.is_eq(a, b) == True{} : Bool}
  {a == b : Char}

def char_eq_to_eq(a, b, eq):
  match a b:
    case Chr{u1} Chr{u2}:
      Equal.cong(U32, Char, u => Chr{u}, u1, u2, u32_eq_to_eq(u1, u2, eq))

law str_eq_go_fst:
  for t1: String
  for t2: String
  for same: Bool
  for eq: {String.eq.go(t1, t2, same) == True{} : Bool}
  {same == True{} : Bool}

def str_eq_go_fst(t1, t2, same, eq):
  match same:
    case False{}:
      eq
    case True{}:
      {==}

law str_eq_go_snd:
  for t1: String
  for t2: String
  for same: Bool
  for eq: {String.eq.go(t1, t2, same) == True{} : Bool}
  {String.eq(t1, t2) == True{} : Bool}

def str_eq_go_snd(t1, t2, same, eq):
  match same:
    case False{}:
      bool_absurd_ft({String.eq(t1, t2) == True{} : Bool}, eq)
    case True{}:
      eq

law str_eq_to_eq:
  for +a: String
  for +b: String
  for +eq: {String.eq(a, b) == True{} : Bool}
  {a == b : String}

def str_eq_to_eq(a, b, eq):
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{c, r}:
      bool_absurd_ft({SNil{} == SCon{c, r} : String}, eq)
    case SCon{c, r} SNil{}:
      bool_absurd_ft({SCon{c, r} == SNil{} : String}, eq)
    case SCon{c1, r1} SCon{c2, r2}:
      %Equal.sym(Char, c1, c2, char_eq_to_eq(c1, c2, str_eq_go_fst(r1, r2, Char.is_eq(c1, c2), eq))) : {SCon{_, r1} == SCon{c2, r2} : String}
      %Equal.sym(String, r1, r2, str_eq_to_eq(r1, r2, str_eq_go_snd(r1, r2, Char.is_eq(c1, c2), eq))) : {SCon{c2, _} == SCon{c2, r2} : String}
      {==}

law str_eq_len:
  for +a: String
  for +b: String
  for e: {String.eq(a, b) == True{} : Bool}
  {String.length(a) == String.length(b) : Nat}

def str_eq_len(a, b, e):
  Equal.cong(String, Nat, s => String.length(s), a, b, str_eq_to_eq(a, b, e))

law str_append_len:
  for +a: String
  for +b: String
  {String.length(String.append(a, b)) == Nat.add(String.length(a), String.length(b)) : Nat}

def str_append_len(a, b):
  match a:
    case SNil{}:
      {==}
    case SCon{_, r}:
      Equal.cong(Nat, Nat, x => 1n+x, String.length(String.append(r, b)), Nat.add(String.length(r), String.length(b)), str_append_len(r, b))

def long_count(xs: List<&2, String>, +min_len: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case h <> +t:
      Bool.pick(Nat, Nat.is_le(min_len, String.length(h)), 1n+long_count(t, min_len), long_count(t, min_len))

law long_count_le_len.step:
  for b: Bool
  for +a: Nat
  for +m: Nat
  for e: {Nat.is_le(a, m) == True{} : Bool}
  {Nat.is_le(Bool.pick(Nat, b, 1n+a, a), 1n+m) == True{} : Bool}

def long_count_le_len.step(b, a, m, e):
  match b:
    case True{}:
      e
    case False{}:
      nat_le_succ_r(a, m, e)

law long_count_le_len:
  for +xs: List<&2, String>
  for +n: Nat
  {Nat.is_le(long_count(xs, n), List.length(&2, String, xs)) == True{} : Bool}

def long_count_le_len(xs, n):
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      long_count_le_len.step(Nat.is_le(n, String.length(h)), long_count(t, n), List.length(&2, String, t), long_count_le_len(t, n))

law long_count_mono.step:
  for fb: Bool
  for fa: Bool
  for imp: {fb == True{} : Bool} -> {fa == True{} : Bool}
  for +x: Nat
  for +y: Nat
  for hxy: {Nat.is_le(x, y) == True{} : Bool}
  {Nat.is_le(Bool.pick(Nat, fb, 1n+x, x), Bool.pick(Nat, fa, 1n+y, y)) == True{} : Bool}

def long_count_mono.step(fb, fa, imp, x, y, hxy):
  match fb fa:
    case True{} True{}:
      hxy
    case True{} False{}:
      bool_absurd_ft({Nat.is_le(1n+x, y) == True{} : Bool}, imp({==}))
    case False{} True{}:
      nat_le_succ_r(x, y, hxy)
    case False{} False{}:
      hxy

law long_count_mono:
  for +xs: List<&2, String>
  for +a: Nat
  for +b: Nat
  for +e: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(long_count(xs, b), long_count(xs, a)) == True{} : Bool}

def long_count_mono(xs, a, b, e):
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      long_count_mono.step(
        Nat.is_le(b, String.length(h)),
        Nat.is_le(a, String.length(h)),
        eb => nat_le_trans(a, b, String.length(h), e, eb),
        long_count(t, b),
        long_count(t, a),
        long_count_mono(t, a, b, e))

law long_count_zero_not_in.step:
  for +h: String
  for +t: List<&2, String>
  for +s: String
  for eqb: Bool
  for leb: Bool
  for +heq: {String.eq(h, s) == eqb : Bool}
  for +hle: {Nat.is_le(String.length(s), String.length(h)) == leb : Bool}
  for +hz: {Bool.pick(Nat, Nat.is_le(String.length(s), String.length(h)), 1n+long_count(t, String.length(s)), long_count(t, String.length(s))) == 0n : Nat}
  for ih: {long_count(t, String.length(s)) == 0n : Nat} -> {P.str_in(t, s) == False{} : Bool}
  {Bool.or(String.eq(h, s), P.str_in(t, s)) == False{} : Bool}

def long_count_zero_not_in.step(h, t, s, eqb, leb, heq, hle, hz, ih):
  match eqb leb:
    case True{} True{}:
      %Equal.sym(Bool, String.eq(h, s), True{}, heq) : {Bool.or(_, P.str_in(t, s)) == False{} : Bool}
      bool_absurd_ft({True{} == False{} : Bool},
        rewrite(Nat, 0n, 1n+long_count(t, String.length(s)), n => {Nat.is_eq(n, 0n) == True{} : Bool},
          Equal.sym(Nat, 1n+long_count(t, String.length(s)), 0n,
            rewrite(Bool, Nat.is_le(String.length(s), String.length(h)), True{},
              b => {Bool.pick(Nat, b, 1n+long_count(t, String.length(s)), long_count(t, String.length(s))) == 0n : Nat},
              hle, hz)),
          {==}))
    case True{} False{}:
      %Equal.sym(Bool, String.eq(h, s), True{}, heq) : {Bool.or(_, P.str_in(t, s)) == False{} : Bool}
      bool_absurd({True{} == False{} : Bool},
        Equal.trans(Bool, True{}, Nat.is_le(String.length(s), String.length(h)), False{},
          rewrite(Nat, String.length(s), String.length(h),
            n => {True{} == Nat.is_le(String.length(s), n) : Bool},
            Equal.sym(Nat, String.length(h), String.length(s), str_eq_len(h, s, heq)),
            Equal.sym(Bool, Nat.is_le(String.length(s), String.length(s)), True{}, nat_le_refl(String.length(s)))),
          hle))
    case False{} True{}:
      %Equal.sym(Bool, String.eq(h, s), False{}, heq) : {Bool.or(_, P.str_in(t, s)) == False{} : Bool}
      bool_absurd_ft({P.str_in(t, s) == False{} : Bool},
        rewrite(Nat, 0n, 1n+long_count(t, String.length(s)), n => {Nat.is_eq(n, 0n) == True{} : Bool},
          Equal.sym(Nat, 1n+long_count(t, String.length(s)), 0n,
            rewrite(Bool, Nat.is_le(String.length(s), String.length(h)), True{},
              b => {Bool.pick(Nat, b, 1n+long_count(t, String.length(s)), long_count(t, String.length(s))) == 0n : Nat},
              hle, hz)),
          {==}))
    case False{} False{}:
      %Equal.sym(Bool, String.eq(h, s), False{}, heq) : {Bool.or(_, P.str_in(t, s)) == False{} : Bool}
      ih(rewrite(Bool, Nat.is_le(String.length(s), String.length(h)), False{},
        b => {Bool.pick(Nat, b, 1n+long_count(t, String.length(s)), long_count(t, String.length(s))) == 0n : Nat},
        hle, hz))

law long_count_zero_not_in:
  for +xs: List<&2, String>
  for +s: String
  for hz: {long_count(xs, String.length(s)) == 0n : Nat}
  {P.str_in(xs, s) == False{} : Bool}

def long_count_zero_not_in(xs, s, hz):
  match xs:
    case Nil{}:
      {==}
    case +h <> +t:
      %Equal.sym(Bool, P.str_in(h <> t, s), Bool.or(String.eq(h, s), P.str_in(t, s)), str_in_cons(h, t, s)) : {_ == False{} : Bool}
      long_count_zero_not_in.step(
        h, t, s,
        String.eq(h, s),
        Nat.is_le(String.length(s), String.length(h)),
        {==},
        {==},
        hz,
        hz2 => long_count_zero_not_in(t, s, hz2))

law long_count_drop.step:
  for +h: String
  for +t: List<&2, String>
  for +s: String
  for eqb: Bool
  for lb: Bool
  for la: Bool
  for +heq: {String.eq(h, s) == eqb : Bool}
  for +hlb: {Nat.is_le(Nat.add(String.length(s), 5n), String.length(h)) == lb : Bool}
  for +hla: {Nat.is_le(String.length(s), String.length(h)) == la : Bool}
  for +hor: {Bool.or(String.eq(h, s), P.str_in(t, s)) == True{} : Bool}
  for ih: {P.str_in(t, s) == True{} : Bool} -> {Nat.is_le(1n+long_count(t, Nat.add(String.length(s), 5n)), long_count(t, String.length(s))) == True{} : Bool}
  {Nat.is_le(
    1n+Bool.pick(Nat, Nat.is_le(Nat.add(String.length(s), 5n), String.length(h)), 1n+long_count(t, Nat.add(String.length(s), 5n)), long_count(t, Nat.add(String.length(s), 5n))),
    Bool.pick(Nat, Nat.is_le(String.length(s), String.length(h)), 1n+long_count(t, String.length(s)), long_count(t, String.length(s)))) == True{} : Bool}

def long_count_drop.step(h, t, s, eqb, lb, la, heq, hlb, hla, hor, ih):
  match eqb lb la:
    case True{} False{} True{}:
      %Equal.sym(Bool, Nat.is_le(Nat.add(String.length(s), 5n), String.length(h)), False{}, hlb) : {Nat.is_le(1n+Bool.pick(Nat, _, 1n+long_count(t, Nat.add(String.length(s), 5n)), long_count(t, Nat.add(String.length(s), 5n))), Bool.pick(Nat, Nat.is_le(String.length(s), String.length(h)), 1n+long_count(t, String.length(s)), long_count(t, String.length(s)))) == True{} : Bool}
      %Equal.sym(Bool, Nat.is_le(String.length(s), String.length(h)), True{}, hla) : {Nat.is_le(1n+long_count(t, Nat.add(String.length(s), 5n)), Bool.pick(Nat, _, 1n+long_count(t, String.length(s)), long_count(t, String.length(s)))) == True{} : Bool}
      long_count_mono(t, String.length(s), Nat.add(String.length(s), 5n), nat_le_add_5_r(String.length(s)))
    case True{} True{} _:
      bool_absurd({Nat.is_le(1n+Bool.pick(Nat, Nat.is_le(Nat.add(String.length(s), 5n), String.length(h)), 1n+long_count(t, Nat.add(String.length(s), 5n)), long_count(t, Nat.add(String.length(s), 5n))), Bool.pick(Nat, Nat.is_le(String.length(s), String.length(h)), 1n+long_count(t, String.length(s)), long_count(t, String.length(s)))) == True{} : Bool},
        Equal.trans(Bool, True{}, Nat.is_le(Nat.add(String.length(s), 5n), String.length(h)), False{},
          Equal.sym(Bool, Nat.is_le(Nat.add(String.length(s), 5n), String.length(h)), True{}, hlb),
          rewrite(Nat, String.length(s), String.length(h),
            n => {Nat.is_le(Nat.add(String.length(s), 5n), n) == False{} : Bool},
            Equal.sym(Nat, String.length(h), String.length(s), str_eq_len(h, s, heq)),
            nat_le_add_5_false(String.length(s)))))
    case True{} False{} False{}:
      bool_absurd({Nat.is_le(1n+Bool.pick(Nat, Nat.is_le(Nat.add(String.length(s), 5n), String.length(h)), 1n+long_count(t, Nat.add(String.length(s), 5n)), long_count(t, Nat.add(String.length(s), 5n))), Bool.pick(Nat, Nat.is_le(String.length(s), String.length(h)), 1n+long_count(t, String.length(s)), long_count(t, String.length(s)))) == True{} : Bool},
        Equal.trans(Bool, True{}, Nat.is_le(String.length(s), String.length(h)), False{},
          rewrite(Nat, String.length(s), String.length(h),
            n => {True{} == Nat.is_le(String.length(s), n) : Bool},
            Equal.sym(Nat, String.length(h), String.length(s), str_eq_len(h, s, heq)),
            Equal.sym(Bool, Nat.is_le(String.length(s), String.length(s)), True{}, nat_le_refl(String.length(s)))),
          hla))
    case False{} True{} True{}:
      %Equal.sym(Bool, Nat.is_le(Nat.add(String.length(s), 5n), String.length(h)), True{}, hlb) : {Nat.is_le(1n+Bool.pick(Nat, _, 1n+long_count(t, Nat.add(String.length(s), 5n)), long_count(t, Nat.add(String.length(s), 5n))), Bool.pick(Nat, Nat.is_le(String.length(s), String.length(h)), 1n+long_count(t, String.length(s)), long_count(t, String.length(s)))) == True{} : Bool}
      %Equal.sym(Bool, Nat.is_le(String.length(s), String.length(h)), True{}, hla) : {Nat.is_le(1n+1n+long_count(t, Nat.add(String.length(s), 5n)), Bool.pick(Nat, _, 1n+long_count(t, String.length(s)), long_count(t, String.length(s)))) == True{} : Bool}
      ih(rewrite(Bool, String.eq(h, s), False{}, b => {Bool.or(b, P.str_in(t, s)) == True{} : Bool}, heq, hor))
    case False{} True{} False{}:
      bool_absurd({Nat.is_le(1n+Bool.pick(Nat, Nat.is_le(Nat.add(String.length(s), 5n), String.length(h)), 1n+long_count(t, Nat.add(String.length(s), 5n)), long_count(t, Nat.add(String.length(s), 5n))), Bool.pick(Nat, Nat.is_le(String.length(s), String.length(h)), 1n+long_count(t, String.length(s)), long_count(t, String.length(s)))) == True{} : Bool},
        Equal.trans(Bool, True{}, Nat.is_le(String.length(s), String.length(h)), False{},
          Equal.sym(Bool, Nat.is_le(String.length(s), String.length(h)), True{},
            nat_le_trans(String.length(s), Nat.add(String.length(s), 5n), String.length(h), nat_le_add_5_r(String.length(s)), hlb)),
          hla))
    case False{} False{} True{}:
      %Equal.sym(Bool, Nat.is_le(Nat.add(String.length(s), 5n), String.length(h)), False{}, hlb) : {Nat.is_le(1n+Bool.pick(Nat, _, 1n+long_count(t, Nat.add(String.length(s), 5n)), long_count(t, Nat.add(String.length(s), 5n))), Bool.pick(Nat, Nat.is_le(String.length(s), String.length(h)), 1n+long_count(t, String.length(s)), long_count(t, String.length(s)))) == True{} : Bool}
      %Equal.sym(Bool, Nat.is_le(String.length(s), String.length(h)), True{}, hla) : {Nat.is_le(1n+long_count(t, Nat.add(String.length(s), 5n)), Bool.pick(Nat, _, 1n+long_count(t, String.length(s)), long_count(t, String.length(s)))) == True{} : Bool}
      nat_le_succ_r(1n+long_count(t, Nat.add(String.length(s), 5n)), long_count(t, String.length(s)),
        ih(rewrite(Bool, String.eq(h, s), False{}, b => {Bool.or(b, P.str_in(t, s)) == True{} : Bool}, heq, hor)))
    case False{} False{} False{}:
      %Equal.sym(Bool, Nat.is_le(Nat.add(String.length(s), 5n), String.length(h)), False{}, hlb) : {Nat.is_le(1n+Bool.pick(Nat, _, 1n+long_count(t, Nat.add(String.length(s), 5n)), long_count(t, Nat.add(String.length(s), 5n))), Bool.pick(Nat, Nat.is_le(String.length(s), String.length(h)), 1n+long_count(t, String.length(s)), long_count(t, String.length(s)))) == True{} : Bool}
      %Equal.sym(Bool, Nat.is_le(String.length(s), String.length(h)), False{}, hla) : {Nat.is_le(1n+long_count(t, Nat.add(String.length(s), 5n)), Bool.pick(Nat, _, 1n+long_count(t, String.length(s)), long_count(t, String.length(s)))) == True{} : Bool}
      ih(rewrite(Bool, String.eq(h, s), False{}, b => {Bool.or(b, P.str_in(t, s)) == True{} : Bool}, heq, hor))

law long_count_drop:
  for +xs: List<&2, String>
  for +s: String
  for hin: {P.str_in(xs, s) == True{} : Bool}
  {Nat.is_le(1n+long_count(xs, Nat.add(String.length(s), 5n)), long_count(xs, String.length(s))) == True{} : Bool}

def long_count_drop(xs, s, hin):
  match xs:
    case Nil{}:
      bool_absurd_ft({False{} == True{} : Bool}, hin)
    case +h <> +t:
      long_count_drop.step(
        h, t, s,
        String.eq(h, s),
        Nat.is_le(Nat.add(String.length(s), 5n), String.length(h)),
        Nat.is_le(String.length(s), String.length(h)),
        {==}, {==}, {==},
        Equal.trans(Bool, Bool.or(String.eq(h, s), P.str_in(t, s)), P.str_in(h <> t, s), True{},
          Equal.sym(Bool, P.str_in(h <> t, s), Bool.or(String.eq(h, s), P.str_in(t, s)), str_in_cons(h, t, s)),
          hin),
        h2 => long_count_drop(t, s, h2))

law fits_try_disjoint:
  for +fuel: List<&2, String>
  for hit: Bool
  for +taken: List<&2, String>
  for +cand: String
  for hhit: {P.str_in(taken, cand) == hit : Bool}
  for hbound: {Nat.is_le(long_count(taken, String.length(cand)), List.length(&2, String, fuel)) == True{} : Bool}
  {P.str_in(taken, r_fits_try(fuel, hit, taken, cand)) == False{} : Bool}

def fits_try_disjoint(fuel, hit, taken, cand, hhit, hbound):
  match fuel hit:
    case _ False{}:
      hhit
    case Nil{} True{}:
      Equal.trans(Bool, P.str_in(taken, cand), False{}, False{},
        long_count_zero_not_in(taken, cand, nat_le_zero_eq(long_count(taken, String.length(cand)), hbound)),
        {==})
    case _ <> rest True{}:
      +next = String.append(cand, "_here")
      fits_try_disjoint(
        rest,
        P.str_in(taken, next),
        taken,
        next,
        {==},
        rewrite(Nat, Nat.add(String.length(cand), 5n), String.length(next),
          n => {Nat.is_le(long_count(taken, n), List.length(&2, String, rest)) == True{} : Bool},
          Equal.sym(Nat, String.length(next), Nat.add(String.length(cand), 5n), str_append_len(cand, "_here")),
          nat_le_trans(
            1n+long_count(taken, Nat.add(String.length(cand), 5n)),
            long_count(taken, String.length(cand)),
            1n+List.length(&2, String, rest),
            long_count_drop(taken, cand, hhit),
            hbound)))

law r_fresh_fits_name_disjoint:
  for +taken: List<&2, String>
  for +base: String
  {P.str_in(taken, r_fresh_fits_name(taken, base)) == False{} : Bool}

def r_fresh_fits_name_disjoint(taken, base):
  +cand = String.append(base, "_fits")
  fits_try_disjoint(taken, P.str_in(taken, cand), taken, cand, {==}, long_count_le_len(taken, String.length(cand)))

# --- Disjointness and uniqueness of derive_preconditions names ---

law str_in_not_cons_r:
  for +h: String
  for +t: List<&2, String>
  for +s: String
  for e: {P.str_in(h <> t, s) == False{} : Bool}
  {P.str_in(t, s) == False{} : Bool}

def str_in_not_cons_r(h, t, s, e):
  or_snd_false(String.eq(h, s), P.str_in(t, s),
    Equal.trans(Bool, Bool.or(String.eq(h, s), P.str_in(t, s)), P.str_in(h <> t, s), False{},
      Equal.sym(Bool, P.str_in(h <> t, s), Bool.or(String.eq(h, s), P.str_in(t, s)), str_in_cons(h, t, s)),
      e))

law all_disjoint_cons:
  for +xs: List<&2, String>
  for +g: String
  for +taken: List<&2, String>
  for +hd: {L.all_disjoint(xs, g <> taken) == True{} : Bool}
  {L.all_disjoint(xs, taken) == True{} : Bool}

def all_disjoint_cons(xs, g, taken, hd):
  match xs:
    case Nil{}:
      {==}
    case +h <> +t:
      and_both(Bool.not(P.str_in(taken, h)), L.all_disjoint(t, taken),
        rewrite(Bool, False{}, P.str_in(taken, h), x => {Bool.not(x) == True{} : Bool},
          Equal.sym(Bool, P.str_in(taken, h), False{},
            str_in_not_cons_r(g, taken, h, bool_not_true(P.str_in(g <> taken, h), and_fst(Bool.not(P.str_in(g <> taken, h)), L.all_disjoint(t, g <> taken), hd)))),
          {==}),
        all_disjoint_cons(t, g, taken, and_snd(Bool.not(P.str_in(g <> taken, h)), L.all_disjoint(t, g <> taken), hd)))

law all_disjoint_not_in.step:
  for +h: String
  for +t: List<&2, String>
  for +taken: List<&2, String>
  for +s: String
  for eqb: Bool
  for +heq: {String.eq(h, s) == eqb : Bool}
  for +hd: {L.all_disjoint(h <> t, taken) == True{} : Bool}
  for +hin: {P.str_in(taken, s) == True{} : Bool}
  for ih: {L.all_disjoint(t, taken) == True{} : Bool} -> {P.str_in(t, s) == False{} : Bool}
  {Bool.or(String.eq(h, s), P.str_in(t, s)) == False{} : Bool}

def all_disjoint_not_in.step(h, t, taken, s, eqb, heq, hd, hin, ih):
  match eqb:
    case True{}:
      %Equal.sym(Bool, String.eq(h, s), True{}, heq) : {Bool.or(_, P.str_in(t, s)) == False{} : Bool}
      bool_absurd({True{} == False{} : Bool},
        Equal.trans(Bool, True{}, P.str_in(taken, h), False{},
          Equal.sym(Bool, P.str_in(taken, h), True{},
            rewrite(String, s, h, x => {P.str_in(taken, x) == True{} : Bool},
              Equal.sym(String, h, s, str_eq_to_eq(h, s, heq)), hin)),
          bool_not_true(P.str_in(taken, h), and_fst(Bool.not(P.str_in(taken, h)), L.all_disjoint(t, taken), hd))))
    case False{}:
      %Equal.sym(Bool, String.eq(h, s), False{}, heq) : {Bool.or(_, P.str_in(t, s)) == False{} : Bool}
      ih(and_snd(Bool.not(P.str_in(taken, h)), L.all_disjoint(t, taken), hd))

law all_disjoint_not_in:
  for +xs: List<&2, String>
  for +taken: List<&2, String>
  for +s: String
  for +hd: {L.all_disjoint(xs, taken) == True{} : Bool}
  for +hin: {P.str_in(taken, s) == True{} : Bool}
  {P.str_in(xs, s) == False{} : Bool}

def all_disjoint_not_in(xs, taken, s, hd, hin):
  match xs:
    case Nil{}:
      {==}
    case +h <> +t:
      %Equal.sym(Bool, P.str_in(h <> t, s), Bool.or(String.eq(h, s), P.str_in(t, s)), str_in_cons(h, t, s)) : {_ == False{} : Bool}
      all_disjoint_not_in.step(h, t, taken, s, String.eq(h, s), {==}, hd, hin,
        hd2 => all_disjoint_not_in(t, taken, s, hd2, hin))

law str_in_head:
  for +h: String
  for +t: List<&2, String>
  {P.str_in(h <> t, h) == True{} : Bool}

def str_in_head(h, t):
  %Equal.sym(Bool, P.str_in(h <> t, h), Bool.or(String.eq(h, h), P.str_in(t, h)), str_in_cons(h, t, h)) : {_ == True{} : Bool}
  %Equal.sym(Bool, String.eq(h, h), True{}, str_eq_refl(h)) : {Bool.or(_, P.str_in(t, h)) == True{} : Bool}
  {==}

law build_guards_go_prepend:
  for defs: List<&2, P.Def>
  for item: Maybe<&2, P.GuardDef>
  for taken: List<&2, String>
  for needed: List<&2, Nat>
  {r_build_guards.go(defs, RGuardStep{item, taken}, needed)
    == r_prepend_guard(item, r_build_guards.go(defs, RGuardStep{None{}, taken}, needed)) : List<&2, P.GuardDef>}

def build_guards_go_prepend(defs, item, taken, needed):
  match defs:
    case Nil{}:
      {==}
    case P.Def{_, _, _} <> _:
      {==}

law build_guards_cons.step:
  for keep: Bool
  for +fn: Nat
  for +name: String
  for +body: P.Expr
  for +rest: List<&2, P.Def>
  for +needed: List<&2, Nat>
  for +taken: List<&2, String>
  {r_build_guards.go(rest, r_build_guards.one(keep, fn, name, body, needed, taken), needed)
    == Bool.pick(List<&2, P.GuardDef>, keep,
         P.GuardDef{fn, r_fresh_fits_name(taken, name), r_fits_expr(body, needed)}
           <> r_build_guards(rest, needed, r_fresh_fits_name(taken, name) <> taken),
         r_build_guards(rest, needed, taken)) : List<&2, P.GuardDef>}

def build_guards_cons.step(keep, fn, name, body, rest, needed, taken):
  match keep:
    case True{}:
      +gname = r_fresh_fits_name(taken, name)
      build_guards_go_prepend(rest, Some{P.GuardDef{fn, gname, r_fits_expr(body, needed)}}, gname <> taken, needed)
    case False{}:
      {==}

law build_guards_cons:
  for +fn: Nat
  for +name: String
  for +body: P.Expr
  for +rest: List<&2, P.Def>
  for +needed: List<&2, Nat>
  for +taken: List<&2, String>
  {r_build_guards(P.Def{fn, name, body} <> rest, needed, taken)
    == Bool.pick(List<&2, P.GuardDef>, r_nat_in(needed, fn),
         P.GuardDef{fn, r_fresh_fits_name(taken, name), r_fits_expr(body, needed)}
           <> r_build_guards(rest, needed, r_fresh_fits_name(taken, name) <> taken),
         r_build_guards(rest, needed, taken)) : List<&2, P.GuardDef>}

def build_guards_cons(fn, name, body, rest, needed, taken):
  build_guards_cons.step(r_nat_in(needed, fn), fn, name, body, rest, needed, taken)

law build_guards_disjoint.step:
  for keep: Bool
  for +fn: Nat
  for +name: String
  for +body: P.Expr
  for +rest: List<&2, P.Def>
  for +needed: List<&2, Nat>
  for +taken: List<&2, String>
  for ih_same: {L.all_disjoint(L.guard_names(r_build_guards(rest, needed, taken)), taken) == True{} : Bool}
  for ih_ext: {L.all_disjoint(L.guard_names(r_build_guards(rest, needed, r_fresh_fits_name(taken, name) <> taken)), r_fresh_fits_name(taken, name) <> taken) == True{} : Bool}
  {L.all_disjoint(L.guard_names(Bool.pick(List<&2, P.GuardDef>, keep,
     P.GuardDef{fn, r_fresh_fits_name(taken, name), r_fits_expr(body, needed)}
       <> r_build_guards(rest, needed, r_fresh_fits_name(taken, name) <> taken),
     r_build_guards(rest, needed, taken))), taken) == True{} : Bool}

def build_guards_disjoint.step(keep, fn, name, body, rest, needed, taken, ih_same, ih_ext):
  match keep:
    case False{}:
      ih_same
    case True{}:
      +gname = r_fresh_fits_name(taken, name)
      and_both(
        Bool.not(P.str_in(taken, gname)),
        L.all_disjoint(L.guard_names(r_build_guards(rest, needed, gname <> taken)), taken),
        rewrite(Bool, False{}, P.str_in(taken, gname), b => {Bool.not(b) == True{} : Bool},
          Equal.sym(Bool, P.str_in(taken, gname), False{}, r_fresh_fits_name_disjoint(taken, name)),
          {==}),
        all_disjoint_cons(
          L.guard_names(r_build_guards(rest, needed, gname <> taken)),
          gname,
          taken,
          ih_ext))

law build_guards_disjoint:
  for +defs: List<&2, P.Def>
  for +needed: List<&2, Nat>
  for +taken: List<&2, String>
  {L.all_disjoint(L.guard_names(r_build_guards(defs, needed, taken)), taken) == True{} : Bool}

def build_guards_disjoint(defs, needed, taken):
  match defs:
    case Nil{}:
      {==}
    case P.Def{+fn, +name, +body} <> +rest:
      %Equal.sym(List<&2, P.GuardDef>, r_build_guards(P.Def{fn, name, body} <> rest, needed, taken), Bool.pick(List<&2, P.GuardDef>, r_nat_in(needed, fn), P.GuardDef{fn, r_fresh_fits_name(taken, name), r_fits_expr(body, needed)} <> r_build_guards(rest, needed, r_fresh_fits_name(taken, name) <> taken), r_build_guards(rest, needed, taken)), build_guards_cons(fn, name, body, rest, needed, taken)) : {L.all_disjoint(L.guard_names(_), taken) == True{} : Bool}
      build_guards_disjoint.step(r_nat_in(needed, fn), fn, name, body, rest, needed, taken,
        build_guards_disjoint(rest, needed, taken),
        build_guards_disjoint(rest, needed, r_fresh_fits_name(taken, name) <> taken))

law r_derive_names_disjoint:
  for +defs: List<&2, P.Def>
  for +taken: List<&2, String>
  {L.all_disjoint(L.guard_names(r_derive_preconditions(defs, taken)), taken) == True{} : Bool}

def r_derive_names_disjoint(defs, taken):
  build_guards_disjoint(defs, r_compute_needed(defs), taken)

law build_guards_unique.step:
  for keep: Bool
  for +fn: Nat
  for +name: String
  for +body: P.Expr
  for +rest: List<&2, P.Def>
  for +needed: List<&2, Nat>
  for +taken: List<&2, String>
  for ih_same: {L.no_dups(L.guard_names(r_build_guards(rest, needed, taken))) == True{} : Bool}
  for ih_ext: {L.no_dups(L.guard_names(r_build_guards(rest, needed, r_fresh_fits_name(taken, name) <> taken))) == True{} : Bool}
  {L.no_dups(L.guard_names(Bool.pick(List<&2, P.GuardDef>, keep,
     P.GuardDef{fn, r_fresh_fits_name(taken, name), r_fits_expr(body, needed)}
       <> r_build_guards(rest, needed, r_fresh_fits_name(taken, name) <> taken),
     r_build_guards(rest, needed, taken)))) == True{} : Bool}

def build_guards_unique.step(keep, fn, name, body, rest, needed, taken, ih_same, ih_ext):
  match keep:
    case False{}:
      ih_same
    case True{}:
      +gname = r_fresh_fits_name(taken, name)
      +tail_names = L.guard_names(r_build_guards(rest, needed, gname <> taken))
      and_both(
        Bool.not(P.str_in(tail_names, gname)),
        L.no_dups(tail_names),
        rewrite(Bool, False{}, P.str_in(tail_names, gname), b => {Bool.not(b) == True{} : Bool},
          Equal.sym(Bool, P.str_in(tail_names, gname), False{},
            all_disjoint_not_in(tail_names, gname <> taken, gname,
              build_guards_disjoint(rest, needed, gname <> taken),
              str_in_head(gname, taken))),
          {==}),
        ih_ext)

law build_guards_unique:
  for +defs: List<&2, P.Def>
  for +needed: List<&2, Nat>
  for +taken: List<&2, String>
  {L.no_dups(L.guard_names(r_build_guards(defs, needed, taken))) == True{} : Bool}

def build_guards_unique(defs, needed, taken):
  match defs:
    case Nil{}:
      {==}
    case P.Def{+fn, +name, +body} <> +rest:
      %Equal.sym(List<&2, P.GuardDef>, r_build_guards(P.Def{fn, name, body} <> rest, needed, taken), Bool.pick(List<&2, P.GuardDef>, r_nat_in(needed, fn), P.GuardDef{fn, r_fresh_fits_name(taken, name), r_fits_expr(body, needed)} <> r_build_guards(rest, needed, r_fresh_fits_name(taken, name) <> taken), r_build_guards(rest, needed, taken)), build_guards_cons(fn, name, body, rest, needed, taken)) : {L.no_dups(L.guard_names(_)) == True{} : Bool}
      build_guards_unique.step(r_nat_in(needed, fn), fn, name, body, rest, needed, taken,
        build_guards_unique(rest, needed, taken),
        build_guards_unique(rest, needed, r_fresh_fits_name(taken, name) <> taken))

law r_derive_names_unique:
  for +defs: List<&2, P.Def>
  for +taken: List<&2, String>
  {L.no_dups(L.guard_names(r_derive_preconditions(defs, taken))) == True{} : Bool}

def r_derive_names_unique(defs, taken):
  build_guards_unique(defs, r_compute_needed(defs), taken)

# ===========================================================================
# Section 2: Fixed-point closure (needed_closed) and unneeded_always_safe
# ===========================================================================

def missing(defs: List<&2, P.Def>, +cur: List<&2, Nat>) -> Nat:
  match defs:
    case Nil{}:
      0n
    case P.Def{fn, _, _} <> +rest:
      Bool.pick(Nat, r_nat_in(cur, fn), missing(rest, cur), 1n+missing(rest, cur))

def def_in(defs: List<&2, P.Def>, +fn: Nat) -> Bool:
  match defs:
    case Nil{}:
      False{}
    case P.Def{f, _, _} <> rest:
      Bool.or(Nat.is_eq(f, fn), def_in(rest, fn))

def all_defs_in(ds: List<&2, P.Def>, +all: List<&2, P.Def>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case P.Def{fn, _, _} <> rest:
      Bool.and(def_in(all, fn), all_defs_in(rest, all))

def sub_list(xs: List<&2, Nat>, +ys: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case h <> t:
      Bool.and(r_nat_in(ys, h), sub_list(t, ys))

def state_needed(st: RStepState) -> List<&2, Nat>:
  match st:
    case RStepState{n, _}:
      n

def state_changed(st: RStepState) -> Bool:
  match st:
    case RStepState{_, c}:
      c

def Maybe.match_type(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

law maybe_none_some_absurd:
  for -A: Data
  for -B: Type
  for -x: A
  for e: {None{} == Some{x} : Maybe<&2, A>}
  B

def maybe_none_some_absurd(A, B, x, e):
  Empty.absurd(B, rewrite(Maybe<&2, A>, None{}, Some{x}, m => Maybe.match_type(A, m), e, Unit{}))

def def_get_body(d: P.Def) -> P.Expr:
  match d:
    case P.Def{_, _, b}:
      b

law some_inj_def:
  for +a: P.Def
  for +b: P.Def
  for e: {Some{a} == Some{b} : Maybe<&2, P.Def>}
  {a == b : P.Def}

def some_inj_def(a, b, e):
  Equal.cong(Maybe<&2, P.Def>, P.Def, m => Maybe.default(&2, P.Def, m, a), Some{a}, Some{b}, e)

law def_body_eq:
  for +f1: Nat
  for +n1: String
  for +b1: P.Expr
  for +f2: Nat
  for +n2: String
  for +b2: P.Expr
  for e: {P.Def{f1, n1, b1} == P.Def{f2, n2, b2} : P.Def}
  {b1 == b2 : P.Expr}

def def_body_eq(f1, n1, b1, f2, n2, b2, e):
  Equal.cong(P.Def, P.Expr, d => def_get_body(d), P.Def{f1, n1, b1}, P.Def{f2, n2, b2}, e)

law def_in_cons_r:
  for +h: P.Def
  for +t: List<&2, P.Def>
  for +fn: Nat
  for e: {def_in(t, fn) == True{} : Bool}
  {def_in(h <> t, fn) == True{} : Bool}

def def_in_cons_r(h, t, fn, e):
  match h:
    case P.Def{f, _, _}:
      %Equal.sym(Bool, def_in(t, fn), True{}, e) : {Bool.or(Nat.is_eq(f, fn), _) == True{} : Bool}
      or_true_r(Nat.is_eq(f, fn))

law all_defs_in_cons_r:
  for +ds: List<&2, P.Def>
  for +h: P.Def
  for +t: List<&2, P.Def>
  for +e: {all_defs_in(ds, t) == True{} : Bool}
  {all_defs_in(ds, h <> t) == True{} : Bool}

def all_defs_in_cons_r(ds, h, t, e):
  match ds:
    case Nil{}:
      {==}
    case P.Def{+fn, _, _} <> +rest:
      and_both(def_in(h <> t, fn), all_defs_in(rest, h <> t),
        def_in_cons_r(h, t, fn, and_fst(def_in(t, fn), all_defs_in(rest, t), e)),
        all_defs_in_cons_r(rest, h, t, and_snd(def_in(t, fn), all_defs_in(rest, t), e)))

law all_defs_in_refl:
  for +ds: List<&2, P.Def>
  {all_defs_in(ds, ds) == True{} : Bool}

def all_defs_in_refl(ds):
  match ds:
    case Nil{}:
      {==}
    case P.Def{+fn, +nm, +bd} <> +rest:
      and_both(
        Bool.or(Nat.is_eq(fn, fn), def_in(rest, fn)),
        all_defs_in(rest, P.Def{fn, nm, bd} <> rest),
        rewrite(Bool, True{}, Nat.is_eq(fn, fn), b => {Bool.or(b, def_in(rest, fn)) == True{} : Bool},
          Equal.sym(Bool, Nat.is_eq(fn, fn), True{}, nat_eq_refl(fn)), {==}),
        all_defs_in_cons_r(rest, P.Def{fn, nm, bd}, rest, all_defs_in_refl(rest)))

law def_lookup_in.step:
  for eqb: Bool
  for +f: Nat
  for +name: String
  for +body: P.Expr
  for +rest: List<&2, P.Def>
  for +fn: Nat
  for +nm: String
  for +bd: P.Expr
  for +heq: {Nat.is_eq(f, fn) == eqb : Bool}
  for hlk: {Bool.pick(Maybe<&2, P.Def>, Nat.is_eq(f, fn), Some{P.Def{f, name, body}}, L.def_lookup(rest, fn)) == Some{P.Def{fn, nm, bd}} : Maybe<&2, P.Def>}
  for ih: {L.def_lookup(rest, fn) == Some{P.Def{fn, nm, bd}} : Maybe<&2, P.Def>} -> {def_in(rest, fn) == True{} : Bool}
  {Bool.or(Nat.is_eq(f, fn), def_in(rest, fn)) == True{} : Bool}

def def_lookup_in.step(eqb, f, name, body, rest, fn, nm, bd, heq, hlk, ih):
  match eqb:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(f, fn), True{}, heq) : {Bool.or(_, def_in(rest, fn)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(f, fn), False{}, heq) : {Bool.or(_, def_in(rest, fn)) == True{} : Bool}
      ih(rewrite(Bool, Nat.is_eq(f, fn), False{},
        b => {Bool.pick(Maybe<&2, P.Def>, b, Some{P.Def{f, name, body}}, L.def_lookup(rest, fn)) == Some{P.Def{fn, nm, bd}} : Maybe<&2, P.Def>},
        heq, hlk))

law def_lookup_in:
  for +defs: List<&2, P.Def>
  for +fn: Nat
  for +name: String
  for +body: P.Expr
  for hlk: {L.def_lookup(defs, fn) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>}
  {def_in(defs, fn) == True{} : Bool}

def def_lookup_in(defs, fn, name, body, hlk):
  match defs:
    case Nil{}:
      maybe_none_some_absurd(P.Def, {False{} == True{} : Bool}, P.Def{fn, name, body}, hlk)
    case P.Def{+f, +nm, +bd} <> +rest:
      def_lookup_in.step(Nat.is_eq(f, fn), f, nm, bd, rest, fn, name, body, {==}, hlk,
        h2 => def_lookup_in(rest, fn, name, body, h2))

law nat_in_head:
  for +h: Nat
  for +t: List<&2, Nat>
  {r_nat_in(h <> t, h) == True{} : Bool}

def nat_in_head(h, t):
  %Equal.sym(Bool, r_nat_in(h <> t, h), Bool.or(Nat.is_eq(h, h), r_nat_in(t, h)), nat_in_cons(h, t, h)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Nat.is_eq(h, h), True{}, nat_eq_refl(h)) : {Bool.or(_, r_nat_in(t, h)) == True{} : Bool}
  {==}

law nat_in_tail:
  for +h: Nat
  for +t: List<&2, Nat>
  for +x: Nat
  for e: {r_nat_in(t, x) == True{} : Bool}
  {r_nat_in(h <> t, x) == True{} : Bool}

def nat_in_tail(h, t, x, e):
  %Equal.sym(Bool, r_nat_in(h <> t, x), Bool.or(Nat.is_eq(h, x), r_nat_in(t, x)), nat_in_cons(h, t, x)) : {_ == True{} : Bool}
  %Equal.sym(Bool, r_nat_in(t, x), True{}, e) : {Bool.or(Nat.is_eq(h, x), _) == True{} : Bool}
  or_true_r(Nat.is_eq(h, x))

law sub_list_cons_r:
  for +xs: List<&2, Nat>
  for +h: Nat
  for +ys: List<&2, Nat>
  for +e: {sub_list(xs, ys) == True{} : Bool}
  {sub_list(xs, h <> ys) == True{} : Bool}

def sub_list_cons_r(xs, h, ys, e):
  match xs:
    case Nil{}:
      {==}
    case +x <> +t:
      and_both(r_nat_in(h <> ys, x), sub_list(t, h <> ys),
        nat_in_tail(h, ys, x, and_fst(r_nat_in(ys, x), sub_list(t, ys), e)),
        sub_list_cons_r(t, h, ys, and_snd(r_nat_in(ys, x), sub_list(t, ys), e)))

law sub_list_refl:
  for +xs: List<&2, Nat>
  {sub_list(xs, xs) == True{} : Bool}

def sub_list_refl(xs):
  match xs:
    case Nil{}:
      {==}
    case +h <> +t:
      and_both(r_nat_in(h <> t, h), sub_list(t, h <> t),
        nat_in_head(h, t),
        sub_list_cons_r(t, h, t, sub_list_refl(t)))

law sub_list_in.step:
  for eqb: Bool
  for +h: Nat
  for +t: List<&2, Nat>
  for +ys: List<&2, Nat>
  for +x: Nat
  for +heq: {Nat.is_eq(h, x) == eqb : Bool}
  for +hsub: {sub_list(h <> t, ys) == True{} : Bool}
  for hor: {Bool.or(Nat.is_eq(h, x), r_nat_in(t, x)) == True{} : Bool}
  for ih: {sub_list(t, ys) == True{} : Bool} -> {r_nat_in(t, x) == True{} : Bool} -> {r_nat_in(ys, x) == True{} : Bool}
  {r_nat_in(ys, x) == True{} : Bool}

def sub_list_in.step(eqb, h, t, ys, x, heq, hsub, hor, ih):
  match eqb:
    case True{}:
      rewrite(Nat, h, x, n => {r_nat_in(ys, n) == True{} : Bool},
        nat_eq_to_eq(h, x, heq),
        and_fst(r_nat_in(ys, h), sub_list(t, ys), hsub))
    case False{}:
      ih(
        and_snd(r_nat_in(ys, h), sub_list(t, ys), hsub),
        rewrite(Bool, Nat.is_eq(h, x), False{}, b => {Bool.or(b, r_nat_in(t, x)) == True{} : Bool}, heq, hor))

law sub_list_in:
  for +xs: List<&2, Nat>
  for +ys: List<&2, Nat>
  for +x: Nat
  for +hsub: {sub_list(xs, ys) == True{} : Bool}
  for hin: {r_nat_in(xs, x) == True{} : Bool}
  {r_nat_in(ys, x) == True{} : Bool}

def sub_list_in(xs, ys, x, hsub, hin):
  match xs:
    case Nil{}:
      bool_absurd_ft({r_nat_in(ys, x) == True{} : Bool}, hin)
    case +h <> +t:
      sub_list_in.step(Nat.is_eq(h, x), h, t, ys, x, {==}, hsub,
        Equal.trans(Bool, Bool.or(Nat.is_eq(h, x), r_nat_in(t, x)), r_nat_in(h <> t, x), True{},
          Equal.sym(Bool, r_nat_in(h <> t, x), Bool.or(Nat.is_eq(h, x), r_nat_in(t, x)), nat_in_cons(h, t, x)),
          hin),
        hs2 => hi2 => sub_list_in(t, ys, x, hs2, hi2))

law sub_list_trans:
  for +a: List<&2, Nat>
  for +b: List<&2, Nat>
  for +c: List<&2, Nat>
  for +hab: {sub_list(a, b) == True{} : Bool}
  for +hbc: {sub_list(b, c) == True{} : Bool}
  {sub_list(a, c) == True{} : Bool}

def sub_list_trans(a, b, c, hab, hbc):
  match a:
    case Nil{}:
      {==}
    case +h <> +t:
      and_both(r_nat_in(c, h), sub_list(t, c),
        sub_list_in(b, c, h, hbc, and_fst(r_nat_in(b, h), sub_list(t, b), hab)),
        sub_list_trans(t, b, c, and_snd(r_nat_in(b, h), sub_list(t, b), hab), hbc))

law missing_le_len.step:
  for b: Bool
  for +m: Nat
  for +l: Nat
  for e: {Nat.is_le(m, l) == True{} : Bool}
  {Nat.is_le(Bool.pick(Nat, b, m, 1n+m), 1n+l) == True{} : Bool}

def missing_le_len.step(b, m, l, e):
  match b:
    case True{}:
      nat_le_succ_r(m, l, e)
    case False{}:
      e

law missing_le_len:
  for +defs: List<&2, P.Def>
  for +cur: List<&2, Nat>
  {Nat.is_le(missing(defs, cur), List.length(&2, P.Def, defs)) == True{} : Bool}

def missing_le_len(defs, cur):
  match defs:
    case Nil{}:
      {==}
    case P.Def{fn, _, _} <> +rest:
      missing_le_len.step(r_nat_in(cur, fn), missing(rest, cur), List.length(&2, P.Def, rest), missing_le_len(rest, cur))

law missing_zero_in.step:
  for eqb: Bool
  for inb: Bool
  for +f: Nat
  for +rest: List<&2, P.Def>
  for +cur: List<&2, Nat>
  for +fn: Nat
  for +heq: {Nat.is_eq(f, fn) == eqb : Bool}
  for +hin: {r_nat_in(cur, f) == inb : Bool}
  for +hz: {Bool.pick(Nat, r_nat_in(cur, f), missing(rest, cur), 1n+missing(rest, cur)) == 0n : Nat}
  for +hor: {Bool.or(Nat.is_eq(f, fn), def_in(rest, fn)) == True{} : Bool}
  for ih: {missing(rest, cur) == 0n : Nat} -> {def_in(rest, fn) == True{} : Bool} -> {r_nat_in(cur, fn) == True{} : Bool}
  {r_nat_in(cur, fn) == True{} : Bool}

def missing_zero_in.step(eqb, inb, f, rest, cur, fn, heq, hin, hz, hor, ih):
  match eqb inb:
    case True{} True{}:
      rewrite(Nat, f, fn, n => {r_nat_in(cur, n) == True{} : Bool}, nat_eq_to_eq(f, fn, heq), hin)
    case _ False{}:
      bool_absurd_ft({r_nat_in(cur, fn) == True{} : Bool},
        rewrite(Nat, 0n, 1n+missing(rest, cur), n => {Nat.is_eq(n, 0n) == True{} : Bool},
          Equal.sym(Nat, 1n+missing(rest, cur), 0n,
            rewrite(Bool, r_nat_in(cur, f), False{}, b => {Bool.pick(Nat, b, missing(rest, cur), 1n+missing(rest, cur)) == 0n : Nat}, hin, hz)),
          {==}))
    case False{} True{}:
      ih(
        rewrite(Bool, r_nat_in(cur, f), True{}, b => {Bool.pick(Nat, b, missing(rest, cur), 1n+missing(rest, cur)) == 0n : Nat}, hin, hz),
        rewrite(Bool, Nat.is_eq(f, fn), False{}, b => {Bool.or(b, def_in(rest, fn)) == True{} : Bool}, heq, hor))

law missing_zero_in:
  for +defs: List<&2, P.Def>
  for +cur: List<&2, Nat>
  for +fn: Nat
  for hz: {missing(defs, cur) == 0n : Nat}
  for hd: {def_in(defs, fn) == True{} : Bool}
  {r_nat_in(cur, fn) == True{} : Bool}

def missing_zero_in(defs, cur, fn, hz, hd):
  match defs:
    case Nil{}:
      bool_absurd_ft({r_nat_in(cur, fn) == True{} : Bool}, hd)
    case P.Def{+f, _, _} <> +rest:
      missing_zero_in.step(Nat.is_eq(f, fn), r_nat_in(cur, f), f, rest, cur, fn, {==}, {==}, hz, hd,
        hz2 => hd2 => missing_zero_in(rest, cur, fn, hz2, hd2))

law missing_mono.step:
  for ba: Bool
  for bb: Bool
  for imp: {ba == True{} : Bool} -> {bb == True{} : Bool}
  for +mb: Nat
  for +ma: Nat
  for hm: {Nat.is_le(mb, ma) == True{} : Bool}
  {Nat.is_le(Bool.pick(Nat, bb, mb, 1n+mb), Bool.pick(Nat, ba, ma, 1n+ma)) == True{} : Bool}

def missing_mono.step(ba, bb, imp, mb, ma, hm):
  match ba bb:
    case True{} True{}:
      hm
    case True{} False{}:
      bool_absurd_ft({Nat.is_le(1n+mb, ma) == True{} : Bool}, imp({==}))
    case False{} True{}:
      nat_le_succ_r(mb, ma, hm)
    case False{} False{}:
      hm

law missing_mono:
  for +defs: List<&2, P.Def>
  for +a: List<&2, Nat>
  for +b: List<&2, Nat>
  for +hsub: {sub_list(a, b) == True{} : Bool}
  {Nat.is_le(missing(defs, b), missing(defs, a)) == True{} : Bool}

def missing_mono(defs, a, b, hsub):
  match defs:
    case Nil{}:
      {==}
    case P.Def{+f, _, _} <> +rest:
      missing_mono.step(
        r_nat_in(a, f), r_nat_in(b, f),
        ha => sub_list_in(a, b, f, hsub, ha),
        missing(rest, b), missing(rest, a),
        missing_mono(rest, a, b, hsub))

law missing_strict.step:
  for eqb: Bool
  for ba: Bool
  for bb: Bool
  for +f: Nat
  for +rest: List<&2, P.Def>
  for +fn: Nat
  for +a: List<&2, Nat>
  for +b: List<&2, Nat>
  for +heq: {Nat.is_eq(f, fn) == eqb : Bool}
  for +hba: {r_nat_in(a, f) == ba : Bool}
  for +hbb: {r_nat_in(b, f) == bb : Bool}
  for +hsub: {sub_list(a, b) == True{} : Bool}
  for +hor: {Bool.or(Nat.is_eq(f, fn), def_in(rest, fn)) == True{} : Bool}
  for +hna: {r_nat_in(a, fn) == False{} : Bool}
  for +hnb: {r_nat_in(b, fn) == True{} : Bool}
  for ih: {def_in(rest, fn) == True{} : Bool} -> {Nat.is_le(1n+missing(rest, b), missing(rest, a)) == True{} : Bool}
  {Nat.is_le(1n+Bool.pick(Nat, r_nat_in(b, f), missing(rest, b), 1n+missing(rest, b)), Bool.pick(Nat, r_nat_in(a, f), missing(rest, a), 1n+missing(rest, a))) == True{} : Bool}

def missing_strict.step(eqb, ba, bb, f, rest, fn, a, b, heq, hba, hbb, hsub, hor, hna, hnb, ih):
  match eqb ba bb:
    case True{} False{} True{}:
      %Equal.sym(Bool, r_nat_in(b, f), True{}, hbb) : {Nat.is_le(1n+Bool.pick(Nat, _, missing(rest, b), 1n+missing(rest, b)), Bool.pick(Nat, r_nat_in(a, f), missing(rest, a), 1n+missing(rest, a))) == True{} : Bool}
      %Equal.sym(Bool, r_nat_in(a, f), False{}, hba) : {Nat.is_le(1n+missing(rest, b), Bool.pick(Nat, _, missing(rest, a), 1n+missing(rest, a))) == True{} : Bool}
      missing_mono(rest, a, b, hsub)
    case True{} True{} _:
      bool_absurd({Nat.is_le(1n+Bool.pick(Nat, r_nat_in(b, f), missing(rest, b), 1n+missing(rest, b)), Bool.pick(Nat, r_nat_in(a, f), missing(rest, a), 1n+missing(rest, a))) == True{} : Bool},
        Equal.trans(Bool, True{}, r_nat_in(a, fn), False{},
          Equal.sym(Bool, r_nat_in(a, fn), True{}, rewrite(Nat, f, fn, n => {r_nat_in(a, n) == True{} : Bool}, nat_eq_to_eq(f, fn, heq), hba)),
          hna))
    case True{} False{} False{}:
      bool_absurd({Nat.is_le(1n+Bool.pick(Nat, r_nat_in(b, f), missing(rest, b), 1n+missing(rest, b)), Bool.pick(Nat, r_nat_in(a, f), missing(rest, a), 1n+missing(rest, a))) == True{} : Bool},
        Equal.trans(Bool, True{}, r_nat_in(b, fn), False{},
          Equal.sym(Bool, r_nat_in(b, fn), True{}, hnb),
          rewrite(Nat, f, fn, n => {r_nat_in(b, n) == False{} : Bool}, nat_eq_to_eq(f, fn, heq), hbb)))
    case False{} True{} True{}:
      %Equal.sym(Bool, r_nat_in(b, f), True{}, hbb) : {Nat.is_le(1n+Bool.pick(Nat, _, missing(rest, b), 1n+missing(rest, b)), Bool.pick(Nat, r_nat_in(a, f), missing(rest, a), 1n+missing(rest, a))) == True{} : Bool}
      %Equal.sym(Bool, r_nat_in(a, f), True{}, hba) : {Nat.is_le(1n+missing(rest, b), Bool.pick(Nat, _, missing(rest, a), 1n+missing(rest, a))) == True{} : Bool}
      ih(rewrite(Bool, Nat.is_eq(f, fn), False{}, x => {Bool.or(x, def_in(rest, fn)) == True{} : Bool}, heq, hor))
    case False{} True{} False{}:
      bool_absurd({Nat.is_le(1n+Bool.pick(Nat, r_nat_in(b, f), missing(rest, b), 1n+missing(rest, b)), Bool.pick(Nat, r_nat_in(a, f), missing(rest, a), 1n+missing(rest, a))) == True{} : Bool},
        Equal.trans(Bool, True{}, r_nat_in(b, f), False{},
          Equal.sym(Bool, r_nat_in(b, f), True{}, sub_list_in(a, b, f, hsub, hba)),
          hbb))
    case False{} False{} True{}:
      %Equal.sym(Bool, r_nat_in(b, f), True{}, hbb) : {Nat.is_le(1n+Bool.pick(Nat, _, missing(rest, b), 1n+missing(rest, b)), Bool.pick(Nat, r_nat_in(a, f), missing(rest, a), 1n+missing(rest, a))) == True{} : Bool}
      %Equal.sym(Bool, r_nat_in(a, f), False{}, hba) : {Nat.is_le(1n+missing(rest, b), Bool.pick(Nat, _, missing(rest, a), 1n+missing(rest, a))) == True{} : Bool}
      nat_le_succ_r(1n+missing(rest, b), missing(rest, a),
        ih(rewrite(Bool, Nat.is_eq(f, fn), False{}, x => {Bool.or(x, def_in(rest, fn)) == True{} : Bool}, heq, hor)))
    case False{} False{} False{}:
      %Equal.sym(Bool, r_nat_in(b, f), False{}, hbb) : {Nat.is_le(1n+Bool.pick(Nat, _, missing(rest, b), 1n+missing(rest, b)), Bool.pick(Nat, r_nat_in(a, f), missing(rest, a), 1n+missing(rest, a))) == True{} : Bool}
      %Equal.sym(Bool, r_nat_in(a, f), False{}, hba) : {Nat.is_le(1n+1n+missing(rest, b), Bool.pick(Nat, _, missing(rest, a), 1n+missing(rest, a))) == True{} : Bool}
      ih(rewrite(Bool, Nat.is_eq(f, fn), False{}, x => {Bool.or(x, def_in(rest, fn)) == True{} : Bool}, heq, hor))

law missing_strict:
  for +defs: List<&2, P.Def>
  for +fn: Nat
  for +a: List<&2, Nat>
  for +b: List<&2, Nat>
  for +hsub: {sub_list(a, b) == True{} : Bool}
  for +hd: {def_in(defs, fn) == True{} : Bool}
  for +hna: {r_nat_in(a, fn) == False{} : Bool}
  for +hnb: {r_nat_in(b, fn) == True{} : Bool}
  {Nat.is_le(1n+missing(defs, b), missing(defs, a)) == True{} : Bool}

def missing_strict(defs, fn, a, b, hsub, hd, hna, hnb):
  match defs:
    case Nil{}:
      bool_absurd_ft({False{} == True{} : Bool}, hd)
    case P.Def{+f, _, _} <> +rest:
      missing_strict.step(Nat.is_eq(f, fn), r_nat_in(a, f), r_nat_in(b, f), f, rest, fn, a, b, {==}, {==}, {==}, hsub, hd, hna, hnb,
        hd2 => missing_strict(rest, fn, a, b, hsub, hd2, hna, hnb))

law state_eta:
  for st: RStepState
  {RStepState{state_needed(st), state_changed(st)} == st : RStepState}

def state_eta(st):
  match st:
    case RStepState{_, _}:
      {==}

law needed_step_one_keeps_true.go:
  for b: Bool
  for +a: List<&2, Nat>
  for +c: List<&2, Nat>
  {state_changed(Bool.pick(RStepState, b, RStepState{a, True{}}, RStepState{c, True{}})) == True{} : Bool}

def needed_step_one_keeps_true.go(b, a, c):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

law needed_step_one_keeps_true:
  for already: Bool
  for +fn: Nat
  for +body: P.Expr
  for +cur: List<&2, Nat>
  {state_changed(r_needed_step.one(already, fn, body, cur, True{})) == True{} : Bool}

def needed_step_one_keeps_true(already, fn, body, cur):
  match already:
    case True{}:
      {==}
    case False{}:
      needed_step_one_keeps_true.go(r_expr_needs(body, cur), fn <> cur, cur)

law needed_step_keeps_true:
  for +ds: List<&2, P.Def>
  for +cur: List<&2, Nat>
  {state_changed(r_needed_step(ds, RStepState{cur, True{}})) == True{} : Bool}

def needed_step_keeps_true(ds, cur):
  match ds:
    case Nil{}:
      {==}
    case P.Def{+fn, _, +body} <> +rest:
      +st1 = r_needed_step.one(r_nat_in(cur, fn), fn, body, cur, True{})
      %state_eta(st1) : {state_changed(r_needed_step(rest, _)) == True{} : Bool}
      %Equal.sym(Bool, state_changed(st1), True{}, needed_step_one_keeps_true(r_nat_in(cur, fn), fn, body, cur)) : {state_changed(r_needed_step(rest, RStepState{state_needed(st1), _})) == True{} : Bool}
      needed_step_keeps_true(rest, state_needed(st1))

law needed_step_one_sub.go:
  for b: Bool
  for +fn: Nat
  for +cur: List<&2, Nat>
  for ch: Bool
  {sub_list(cur, state_needed(Bool.pick(RStepState, b, RStepState{fn <> cur, True{}}, RStepState{cur, ch}))) == True{} : Bool}

def needed_step_one_sub.go(b, fn, cur, ch):
  match b:
    case True{}:
      sub_list_cons_r(cur, fn, cur, sub_list_refl(cur))
    case False{}:
      sub_list_refl(cur)

law needed_step_one_sub:
  for already: Bool
  for +fn: Nat
  for +body: P.Expr
  for +cur: List<&2, Nat>
  for ch: Bool
  {sub_list(cur, state_needed(r_needed_step.one(already, fn, body, cur, ch))) == True{} : Bool}

def needed_step_one_sub(already, fn, body, cur, ch):
  match already:
    case True{}:
      sub_list_refl(cur)
    case False{}:
      needed_step_one_sub.go(r_expr_needs(body, cur), fn, cur, ch)

law needed_step_sub:
  for +ds: List<&2, P.Def>
  for +cur: List<&2, Nat>
  for +ch: Bool
  {sub_list(cur, state_needed(r_needed_step(ds, RStepState{cur, ch}))) == True{} : Bool}

def needed_step_sub(ds, cur, ch):
  match ds:
    case Nil{}:
      sub_list_refl(cur)
    case P.Def{+fn, _, +body} <> +rest:
      +st1 = r_needed_step.one(r_nat_in(cur, fn), fn, body, cur, ch)
      sub_list_trans(cur, state_needed(st1), state_needed(r_needed_step(rest, st1)),
        needed_step_one_sub(r_nat_in(cur, fn), fn, body, cur, ch),
        rewrite(RStepState, RStepState{state_needed(st1), state_changed(st1)}, st1,
          s => {sub_list(state_needed(st1), state_needed(r_needed_step(rest, s))) == True{} : Bool},
          state_eta(st1),
          needed_step_sub(rest, state_needed(st1), state_changed(st1))))

law needed_step_false_eq.step:
  for already: Bool
  for needs: Bool
  for +fn: Nat
  for +body: P.Expr
  for +rest: List<&2, P.Def>
  for +cur: List<&2, Nat>
  for +ha: {r_nat_in(cur, fn) == already : Bool}
  for +hn: {r_expr_needs(body, cur) == needs : Bool}
  for +hch: {state_changed(r_needed_step(rest, r_needed_step.one(already, fn, body, cur, False{}))) == False{} : Bool}
  for ih: {state_changed(r_needed_step(rest, RStepState{cur, False{}})) == False{} : Bool} -> {state_needed(r_needed_step(rest, RStepState{cur, False{}})) == cur : List<&2, Nat>}
  {state_needed(r_needed_step(rest, r_needed_step.one(already, fn, body, cur, False{}))) == cur : List<&2, Nat>}

def needed_step_false_eq.step(already, needs, fn, body, rest, cur, ha, hn, hch, ih):
  match already needs:
    case True{} _:
      ih(hch)
    case False{} True{}:
      bool_absurd({state_needed(r_needed_step(rest, r_needed_step.one(False{}, fn, body, cur, False{}))) == cur : List<&2, Nat>},
        Equal.trans(Bool, True{}, state_changed(r_needed_step(rest, RStepState{fn <> cur, True{}})), False{},
          Equal.sym(Bool, state_changed(r_needed_step(rest, RStepState{fn <> cur, True{}})), True{}, needed_step_keeps_true(rest, fn <> cur)),
          rewrite(Bool, r_expr_needs(body, cur), True{},
            b => {state_changed(r_needed_step(rest, Bool.pick(RStepState, b, RStepState{fn <> cur, True{}}, RStepState{cur, False{}}))) == False{} : Bool},
            hn, hch)))
    case False{} False{}:
      %Equal.sym(Bool, r_expr_needs(body, cur), False{}, hn) : {state_needed(r_needed_step(rest, Bool.pick(RStepState, _, RStepState{fn <> cur, True{}}, RStepState{cur, False{}}))) == cur : List<&2, Nat>}
      ih(rewrite(Bool, r_expr_needs(body, cur), False{},
        b => {state_changed(r_needed_step(rest, Bool.pick(RStepState, b, RStepState{fn <> cur, True{}}, RStepState{cur, False{}}))) == False{} : Bool},
        hn, hch))

law needed_step_false_eq:
  for +ds: List<&2, P.Def>
  for +cur: List<&2, Nat>
  for +hch: {state_changed(r_needed_step(ds, RStepState{cur, False{}})) == False{} : Bool}
  {state_needed(r_needed_step(ds, RStepState{cur, False{}})) == cur : List<&2, Nat>}

def needed_step_false_eq(ds, cur, hch):
  match ds:
    case Nil{}:
      {==}
    case P.Def{+fn, _, +body} <> +rest:
      needed_step_false_eq.step(r_nat_in(cur, fn), r_expr_needs(body, cur), fn, body, rest, cur, {==}, {==}, hch,
        h2 => needed_step_false_eq(rest, cur, h2))

law needed_step_false_closed.step:
  for eqb: Bool
  for already: Bool
  for needs: Bool
  for +f: Nat
  for +nm: String
  for +bd: P.Expr
  for +rest: List<&2, P.Def>
  for +cur: List<&2, Nat>
  for +fn: Nat
  for +name: String
  for +body: P.Expr
  for +heq: {Nat.is_eq(f, fn) == eqb : Bool}
  for +ha: {r_nat_in(cur, f) == already : Bool}
  for +hn: {r_expr_needs(bd, cur) == needs : Bool}
  for +hch: {state_changed(r_needed_step(rest, r_needed_step.one(already, f, bd, cur, False{}))) == False{} : Bool}
  for +hlk: {Bool.pick(Maybe<&2, P.Def>, Nat.is_eq(f, fn), Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>}
  for +hneed: {r_expr_needs(body, cur) == True{} : Bool}
  for ih: {state_changed(r_needed_step(rest, RStepState{cur, False{}})) == False{} : Bool} -> {L.def_lookup(rest, fn) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>} -> {r_nat_in(cur, fn) == True{} : Bool}
  {r_nat_in(cur, fn) == True{} : Bool}

def needed_step_false_closed.step(eqb, already, needs, f, nm, bd, rest, cur, fn, name, body, heq, ha, hn, hch, hlk, hneed, ih):
  match eqb already needs:
    case True{} True{} _:
      rewrite(Nat, f, fn, n => {r_nat_in(cur, n) == True{} : Bool}, nat_eq_to_eq(f, fn, heq), ha)
    case _ False{} True{}:
      bool_absurd({r_nat_in(cur, fn) == True{} : Bool},
        Equal.trans(Bool, True{}, state_changed(r_needed_step(rest, RStepState{f <> cur, True{}})), False{},
          Equal.sym(Bool, state_changed(r_needed_step(rest, RStepState{f <> cur, True{}})), True{}, needed_step_keeps_true(rest, f <> cur)),
          rewrite(Bool, r_expr_needs(bd, cur), True{},
            b => {state_changed(r_needed_step(rest, Bool.pick(RStepState, b, RStepState{f <> cur, True{}}, RStepState{cur, False{}}))) == False{} : Bool},
            hn, hch)))
    case True{} False{} False{}:
      bool_absurd({r_nat_in(cur, fn) == True{} : Bool},
        Equal.trans(Bool, True{}, r_expr_needs(bd, cur), False{},
          Equal.sym(Bool, r_expr_needs(bd, cur), True{},
            rewrite(P.Expr, body, bd, e => {r_expr_needs(e, cur) == True{} : Bool},
              Equal.sym(P.Expr, bd, body,
                def_body_eq(f, nm, bd, fn, name, body,
                  some_inj_def(P.Def{f, nm, bd}, P.Def{fn, name, body},
                    rewrite(Bool, Nat.is_eq(f, fn), True{},
                      b => {Bool.pick(Maybe<&2, P.Def>, b, Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>},
                      heq, hlk)))),
              hneed)),
          hn))
    case False{} True{} _:
      ih(hch,
        rewrite(Bool, Nat.is_eq(f, fn), False{},
          b => {Bool.pick(Maybe<&2, P.Def>, b, Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>},
          heq, hlk))
    case False{} False{} False{}:
      ih(
        rewrite(Bool, r_expr_needs(bd, cur), False{},
          b => {state_changed(r_needed_step(rest, Bool.pick(RStepState, b, RStepState{f <> cur, True{}}, RStepState{cur, False{}}))) == False{} : Bool},
          hn, hch),
        rewrite(Bool, Nat.is_eq(f, fn), False{},
          b => {Bool.pick(Maybe<&2, P.Def>, b, Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>},
          heq, hlk))

law needed_step_false_closed:
  for +ds: List<&2, P.Def>
  for +cur: List<&2, Nat>
  for +fn: Nat
  for +name: String
  for +body: P.Expr
  for +hch: {state_changed(r_needed_step(ds, RStepState{cur, False{}})) == False{} : Bool}
  for +hlk: {L.def_lookup(ds, fn) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>}
  for +hneed: {r_expr_needs(body, cur) == True{} : Bool}
  {r_nat_in(cur, fn) == True{} : Bool}

def needed_step_false_closed(ds, cur, fn, name, body, hch, hlk, hneed):
  match ds:
    case Nil{}:
      maybe_none_some_absurd(P.Def, {r_nat_in(cur, fn) == True{} : Bool}, P.Def{fn, name, body}, hlk)
    case P.Def{+f, +nm, +bd} <> +rest:
      needed_step_false_closed.step(Nat.is_eq(f, fn), r_nat_in(cur, f), r_expr_needs(bd, cur), f, nm, bd, rest, cur, fn, name, body,
        {==}, {==}, {==}, hch, hlk, hneed,
        hc2 => hl2 => needed_step_false_closed(rest, cur, fn, name, body, hc2, hl2, hneed))

law needed_step_true_drop.step:
  for already: Bool
  for needs: Bool
  for +f: Nat
  for +bd: P.Expr
  for +rest: List<&2, P.Def>
  for +all: List<&2, P.Def>
  for +cur: List<&2, Nat>
  for +ha: {r_nat_in(cur, f) == already : Bool}
  for +hn: {r_expr_needs(bd, cur) == needs : Bool}
  for +hall: {all_defs_in(P.Def{f, "", bd} <> rest, all) == True{} : Bool}
  for +hch: {state_changed(r_needed_step(rest, r_needed_step.one(already, f, bd, cur, False{}))) == True{} : Bool}
  for ih: {all_defs_in(rest, all) == True{} : Bool} -> {state_changed(r_needed_step(rest, RStepState{cur, False{}})) == True{} : Bool} -> {Nat.is_le(1n+missing(all, state_needed(r_needed_step(rest, RStepState{cur, False{}}))), missing(all, cur)) == True{} : Bool}
  {Nat.is_le(1n+missing(all, state_needed(r_needed_step(rest, r_needed_step.one(already, f, bd, cur, False{})))), missing(all, cur)) == True{} : Bool}

def needed_step_true_drop.step(already, needs, f, bd, rest, all, cur, ha, hn, hall, hch, ih):
  match already needs:
    case True{} _:
      ih(and_snd(def_in(all, f), all_defs_in(rest, all), hall), hch)
    case False{} True{}:
      %Equal.sym(Bool, r_expr_needs(bd, cur), True{}, hn) : {Nat.is_le(1n+missing(all, state_needed(r_needed_step(rest, Bool.pick(RStepState, _, RStepState{f <> cur, True{}}, RStepState{cur, False{}})))), missing(all, cur)) == True{} : Bool}
      +final = state_needed(r_needed_step(rest, RStepState{f <> cur, True{}}))
      +hsub1 = sub_list_cons_r(cur, f, cur, sub_list_refl(cur))
      +hsub2 = needed_step_sub(rest, f <> cur, True{})
      missing_strict(all, f, cur, final,
        sub_list_trans(cur, f <> cur, final, hsub1, hsub2),
        and_fst(def_in(all, f), all_defs_in(rest, all), hall),
        ha,
        sub_list_in(f <> cur, final, f, hsub2, nat_in_head(f, cur)))
    case False{} False{}:
      %Equal.sym(Bool, r_expr_needs(bd, cur), False{}, hn) : {Nat.is_le(1n+missing(all, state_needed(r_needed_step(rest, Bool.pick(RStepState, _, RStepState{f <> cur, True{}}, RStepState{cur, False{}})))), missing(all, cur)) == True{} : Bool}
      ih(
        and_snd(def_in(all, f), all_defs_in(rest, all), hall),
        rewrite(Bool, r_expr_needs(bd, cur), False{},
          b => {state_changed(r_needed_step(rest, Bool.pick(RStepState, b, RStepState{f <> cur, True{}}, RStepState{cur, False{}}))) == True{} : Bool},
          hn, hch))

law needed_step_true_drop:
  for +ds: List<&2, P.Def>
  for +all: List<&2, P.Def>
  for +cur: List<&2, Nat>
  for +hall: {all_defs_in(ds, all) == True{} : Bool}
  for +hch: {state_changed(r_needed_step(ds, RStepState{cur, False{}})) == True{} : Bool}
  {Nat.is_le(1n+missing(all, state_needed(r_needed_step(ds, RStepState{cur, False{}}))), missing(all, cur)) == True{} : Bool}

def needed_step_true_drop(ds, all, cur, hall, hch):
  match ds:
    case Nil{}:
      bool_absurd_ft({Nat.is_le(1n+missing(all, cur), missing(all, cur)) == True{} : Bool}, hch)
    case P.Def{+f, _, +bd} <> +rest:
      needed_step_true_drop.step(r_nat_in(cur, f), r_expr_needs(bd, cur), f, bd, rest, all, cur, {==}, {==}, hall, hch,
        ha2 => hc2 => needed_step_true_drop(rest, all, cur, ha2, hc2))

law needed_go_false:
  for fuel: List<&2, P.Def>
  for cur: List<&2, Nat>
  for defs: List<&2, P.Def>
  {r_needed_go(fuel, RStepState{cur, False{}}, defs) == cur : List<&2, Nat>}

def needed_go_false(fuel, cur, defs):
  match fuel:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

law needed_go_closed.step:
  for ch2: Bool
  for +rest: List<&2, P.Def>
  for +defs: List<&2, P.Def>
  for +cur: List<&2, Nat>
  for +next: List<&2, Nat>
  for +fn: Nat
  for +name: String
  for +body: P.Expr
  for +hst: {r_needed_step(defs, RStepState{cur, False{}}) == RStepState{next, ch2} : RStepState}
  for +hbound: {Nat.is_le(missing(defs, cur), 1n+List.length(&2, P.Def, rest)) == True{} : Bool}
  for +hlk: {L.def_lookup(defs, fn) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>}
  for +hneed: {r_expr_needs(body, r_needed_go(rest, RStepState{next, ch2}, defs)) == True{} : Bool}
  for ih: {Nat.is_le(missing(defs, next), List.length(&2, P.Def, rest)) == True{} : Bool} -> {r_expr_needs(body, r_needed_go(rest, RStepState{next, True{}}, defs)) == True{} : Bool} -> {r_nat_in(r_needed_go(rest, RStepState{next, True{}}, defs), fn) == True{} : Bool}
  {r_nat_in(r_needed_go(rest, RStepState{next, ch2}, defs), fn) == True{} : Bool}

def needed_go_closed.step(ch2, rest, defs, cur, next, fn, name, body, hst, hbound, hlk, hneed, ih):
  match ch2:
    case False{}:
      +hch = Equal.cong(RStepState, Bool, s => state_changed(s), r_needed_step(defs, RStepState{cur, False{}}), RStepState{next, False{}}, hst)
      +heq = Equal.trans(List<&2, Nat>, next, state_needed(r_needed_step(defs, RStepState{cur, False{}})), cur,
        Equal.sym(List<&2, Nat>, state_needed(r_needed_step(defs, RStepState{cur, False{}})), next,
          Equal.cong(RStepState, List<&2, Nat>, s => state_needed(s), r_needed_step(defs, RStepState{cur, False{}}), RStepState{next, False{}}, hst)),
        needed_step_false_eq(defs, cur, hch))
      +hgo = needed_go_false(rest, next, defs)
      rewrite(List<&2, Nat>, next, r_needed_go(rest, RStepState{next, False{}}, defs),
        xs => {r_nat_in(xs, fn) == True{} : Bool},
        Equal.sym(List<&2, Nat>, r_needed_go(rest, RStepState{next, False{}}, defs), next, hgo),
        rewrite(List<&2, Nat>, cur, next, xs => {r_nat_in(xs, fn) == True{} : Bool},
          Equal.sym(List<&2, Nat>, next, cur, heq),
          needed_step_false_closed(defs, cur, fn, name, body, hch, hlk,
            rewrite(List<&2, Nat>, next, cur, xs => {r_expr_needs(body, xs) == True{} : Bool}, heq,
              rewrite(List<&2, Nat>, r_needed_go(rest, RStepState{next, False{}}, defs), next,
                xs => {r_expr_needs(body, xs) == True{} : Bool}, hgo, hneed)))))
    case True{}:
      +hch = Equal.cong(RStepState, Bool, s => state_changed(s), r_needed_step(defs, RStepState{cur, False{}}), RStepState{next, True{}}, hst)
      +hnd = Equal.cong(RStepState, List<&2, Nat>, s => state_needed(s), r_needed_step(defs, RStepState{cur, False{}}), RStepState{next, True{}}, hst)
      +hdrop = rewrite(List<&2, Nat>, state_needed(r_needed_step(defs, RStepState{cur, False{}})), next,
        xs => {Nat.is_le(1n+missing(defs, xs), missing(defs, cur)) == True{} : Bool},
        hnd, needed_step_true_drop(defs, defs, cur, all_defs_in_refl(defs), hch))
      ih(nat_le_trans(1n+missing(defs, next), missing(defs, cur), 1n+List.length(&2, P.Def, rest), hdrop, hbound), hneed)

law needed_go_closed:
  for +fuel: List<&2, P.Def>
  for +cur: List<&2, Nat>
  for +defs: List<&2, P.Def>
  for +fn: Nat
  for +name: String
  for +body: P.Expr
  for +hbound: {Nat.is_le(missing(defs, cur), List.length(&2, P.Def, fuel)) == True{} : Bool}
  for +hlk: {L.def_lookup(defs, fn) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>}
  for +hneed: {r_expr_needs(body, r_needed_go(fuel, RStepState{cur, True{}}, defs)) == True{} : Bool}
  {r_nat_in(r_needed_go(fuel, RStepState{cur, True{}}, defs), fn) == True{} : Bool}

def needed_go_closed(fuel, cur, defs, fn, name, body, hbound, hlk, hneed):
  match fuel:
    case Nil{}:
      missing_zero_in(defs, cur, fn, nat_le_zero_eq(missing(defs, cur), hbound), def_lookup_in(defs, fn, name, body, hlk))
    case _ <> +rest:
      +st = r_needed_step(defs, RStepState{cur, False{}})
      +eta = Equal.sym(RStepState, RStepState{state_needed(st), state_changed(st)}, st, state_eta(st))
      rewrite(RStepState, RStepState{state_needed(st), state_changed(st)}, st,
        s => {r_nat_in(r_needed_go(rest, s, defs), fn) == True{} : Bool},
        state_eta(st),
        needed_go_closed.step(state_changed(st), rest, defs, cur, state_needed(st), fn, name, body,
          eta, hbound, hlk,
          rewrite(RStepState, st, RStepState{state_needed(st), state_changed(st)},
            s => {r_expr_needs(body, r_needed_go(rest, s, defs)) == True{} : Bool},
            eta, hneed),
          hb2 => hn2 => needed_go_closed(rest, state_needed(st), defs, fn, name, body, hb2, hlk, hn2)))

law r_needed_closed:
  for +prog: List<&2, P.Def>
  for +fn: Nat
  for name: String
  for +body: P.Expr
  for eq: {L.def_lookup(prog, fn) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>}
  for needs: {r_expr_needs(body, r_compute_needed(prog)) == True{} : Bool}
  {r_nat_in(r_compute_needed(prog), fn) == True{} : Bool}

def r_needed_closed(prog, fn, name, body, eq, needs):
  needed_go_closed(prog, [], prog, fn, name, body, missing_le_len(prog, []), eq, needs)

# --- Soundness of omitting guards (L.unneeded_always_safe) ---

law expr_needs_false_safe.not_needed:
  for +prog: List<&2, P.Def>
  for +fn: Nat
  for +name: String
  for +body: P.Expr
  for +hlk: {L.def_lookup(prog, fn) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>}
  for +homit: {r_nat_in(r_compute_needed(prog), fn) == False{} : Bool}
  {r_expr_needs(body, r_compute_needed(prog)) == False{} : Bool}

def expr_needs_false_safe.not_needed.go(b: Bool, +prog: List<&2, P.Def>, +fn: Nat, +name: String, +body: P.Expr, +hb: {r_expr_needs(body, r_compute_needed(prog)) == b : Bool}, +hlk: {L.def_lookup(prog, fn) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>}, +homit: {r_nat_in(r_compute_needed(prog), fn) == False{} : Bool}) -> {r_expr_needs(body, r_compute_needed(prog)) == False{} : Bool}:
  match b:
    case False{}:
      hb
    case True{}:
      bool_absurd({r_expr_needs(body, r_compute_needed(prog)) == False{} : Bool},
        Equal.trans(Bool, True{}, r_nat_in(r_compute_needed(prog), fn), False{},
          Equal.sym(Bool, r_nat_in(r_compute_needed(prog), fn), True{}, r_needed_closed(prog, fn, name, body, hlk, hb)),
          homit))

def expr_needs_false_safe.not_needed(prog, fn, name, body, hlk, homit):
  expr_needs_false_safe.not_needed.go(r_expr_needs(body, r_compute_needed(prog)), prog, fn, name, body, {==}, hlk, homit)

def def_get_fn(d: P.Def) -> Nat:
  match d:
    case P.Def{f, _, _}:
      f

law def_lookup_fn_eq.step:
  for eqb: Bool
  for +f: Nat
  for +nm: String
  for +bd: P.Expr
  for +rest: List<&2, P.Def>
  for +fn: Nat
  for +f2: Nat
  for +nm2: String
  for +bd2: P.Expr
  for +heq: {Nat.is_eq(f, fn) == eqb : Bool}
  for hlk: {Bool.pick(Maybe<&2, P.Def>, Nat.is_eq(f, fn), Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)) == Some{P.Def{f2, nm2, bd2}} : Maybe<&2, P.Def>}
  for ih: {L.def_lookup(rest, fn) == Some{P.Def{f2, nm2, bd2}} : Maybe<&2, P.Def>} -> {f2 == fn : Nat}
  {f2 == fn : Nat}

def def_lookup_fn_eq.step(eqb, f, nm, bd, rest, fn, f2, nm2, bd2, heq, hlk, ih):
  match eqb:
    case True{}:
      Equal.trans(Nat, f2, f, fn,
        Equal.sym(Nat, f, f2,
          Equal.cong(P.Def, Nat, d => def_get_fn(d), P.Def{f, nm, bd}, P.Def{f2, nm2, bd2},
            some_inj_def(P.Def{f, nm, bd}, P.Def{f2, nm2, bd2},
              rewrite(Bool, Nat.is_eq(f, fn), True{},
                b => {Bool.pick(Maybe<&2, P.Def>, b, Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)) == Some{P.Def{f2, nm2, bd2}} : Maybe<&2, P.Def>},
                heq, hlk)))),
        nat_eq_to_eq(f, fn, heq))
    case False{}:
      ih(rewrite(Bool, Nat.is_eq(f, fn), False{},
        b => {Bool.pick(Maybe<&2, P.Def>, b, Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)) == Some{P.Def{f2, nm2, bd2}} : Maybe<&2, P.Def>},
        heq, hlk))

law def_lookup_fn_eq:
  for +prog: List<&2, P.Def>
  for +fn: Nat
  for +f2: Nat
  for +nm2: String
  for +bd2: P.Expr
  for hlk: {L.def_lookup(prog, fn) == Some{P.Def{f2, nm2, bd2}} : Maybe<&2, P.Def>}
  {f2 == fn : Nat}

def def_lookup_fn_eq(prog, fn, f2, nm2, bd2, hlk):
  match prog:
    case Nil{}:
      maybe_none_some_absurd(P.Def, {f2 == fn : Nat}, P.Def{f2, nm2, bd2}, hlk)
    case P.Def{+f, +nm, +bd} <> +rest:
      def_lookup_fn_eq.step(Nat.is_eq(f, fn), f, nm, bd, rest, fn, f2, nm2, bd2, {==}, hlk,
        h2 => def_lookup_fn_eq(rest, fn, f2, nm2, bd2, h2))

law expr_needs_false_safe.call:
  for +p: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +fn: Nat
  for +vs: L.Val
  for m: Maybe<&2, P.Def>
  for +hm: {L.def_lookup(prog, fn) == m : Maybe<&2, P.Def>}
  for homit: {r_nat_in(r_compute_needed(prog), fn) == False{} : Bool}
  for ih: @+body: P.Expr -> {r_expr_needs(body, r_compute_needed(prog)) == False{} : Bool} -> {L.exec_safe_go(p, body, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}) == True{} : Bool}
  {L.maybe_def_safe(m, sem, fn, vs, body => ce => L.exec_safe_go(p, body, prog, sem, ce, L.VNil{})) == True{} : Bool}

def expr_needs_false_safe.call(p, prog, sem, fn, vs, m, hm, homit, ih):
  match m:
    case None{}:
      {==}
    case Some{P.Def{+f2, +nm2, +bd2}}:
      +heqf = def_lookup_fn_eq(prog, fn, f2, nm2, bd2, hm)
      +hlk2 = rewrite(Nat, f2, fn, n => {L.def_lookup(prog, fn) == Some{P.Def{n, nm2, bd2}} : Maybe<&2, P.Def>}, heqf, hm)
      ih(bd2, expr_needs_false_safe.not_needed(prog, fn, nm2, bd2, hlk2, homit))

law expr_needs_false_safe:
  for +fuel: Nat
  for +e: P.Expr
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hn: {r_expr_needs(e, r_compute_needed(prog)) == False{} : Bool}
  {L.exec_safe_go(fuel, e, prog, sem, env, scrut) == True{} : Bool}

def expr_needs_false_safe(fuel, e, prog, sem, env, scrut, hn):
  match fuel e:
    case _ P.BoolVal{_}:
      {==}
    case _ P.NatVal{_}:
      {==}
    case _ P.Pow2{_}:
      {==}
    case _ P.Leaf{_}:
      {==}
    case _ P.Add{_, _, _}:
      bool_absurd({L.exec_safe_go(fuel, e, prog, sem, env, scrut) == True{} : Bool}, hn)
    case _ P.Mul{_, _, _}:
      bool_absurd({L.exec_safe_go(fuel, e, prog, sem, env, scrut) == True{} : Bool}, hn)
    case _ P.Lt{+a, +b}:
      and_both(
        L.exec_safe_go(fuel, a, prog, sem, env, scrut),
        L.exec_safe_go(fuel, b, prog, sem, env, scrut),
        expr_needs_false_safe(fuel, a, prog, sem, env, scrut, or_fst_false(r_expr_needs(a, r_compute_needed(prog)), r_expr_needs(b, r_compute_needed(prog)), hn)),
        expr_needs_false_safe(fuel, b, prog, sem, env, scrut, or_snd_false(r_expr_needs(a, r_compute_needed(prog)), r_expr_needs(b, r_compute_needed(prog)), hn)))
    case _ P.And{+a, +b}:
      and_both(
        L.exec_safe_go(fuel, a, prog, sem, env, scrut),
        L.exec_safe_go(fuel, b, prog, sem, env, scrut),
        expr_needs_false_safe(fuel, a, prog, sem, env, scrut, or_fst_false(r_expr_needs(a, r_compute_needed(prog)), r_expr_needs(b, r_compute_needed(prog)), hn)),
        expr_needs_false_safe(fuel, b, prog, sem, env, scrut, or_snd_false(r_expr_needs(a, r_compute_needed(prog)), r_expr_needs(b, r_compute_needed(prog)), hn)))
    case _ P.OpApp{_, args}:
      expr_needs_false_safe(fuel, args, prog, sem, env, scrut, hn)
    case 0n P.Call{_, +fn, +args}:
      expr_needs_false_safe(0n, args, prog, sem, env, scrut,
        or_snd_false(r_nat_in(r_compute_needed(prog), fn), r_expr_needs(args, r_compute_needed(prog)), hn))
    case 1n+p P.Call{_, +fn, +args}:
      +vs = L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))
      and_both(
        L.exec_safe_go(1n+p, args, prog, sem, env, scrut),
        L.maybe_def_safe(L.def_lookup(prog, fn), sem, fn, vs, body => ce => L.exec_safe_go(p, body, prog, sem, ce, L.VNil{})),
        expr_needs_false_safe(1n+p, args, prog, sem, env, scrut,
          or_snd_false(r_nat_in(r_compute_needed(prog), fn), r_expr_needs(args, r_compute_needed(prog)), hn)),
        expr_needs_false_safe.call(p, prog, sem, fn, vs, L.def_lookup(prog, fn), {==},
          or_fst_false(r_nat_in(r_compute_needed(prog), fn), r_expr_needs(args, r_compute_needed(prog)), hn),
          body => hbn => expr_needs_false_safe(p, body, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}, hbn)))
    case _ P.DerivedCall{_, _, args}:
      expr_needs_false_safe(fuel, args, prog, sem, env, scrut, hn)
    case _ P.Impossible{_}:
      bool_absurd({False{} == True{} : Bool}, hn)
    case _ P.If{_, +cond, +yes, +no}:
      +hc = or_fst_false(r_expr_needs(cond, r_compute_needed(prog)), Bool.or(r_expr_needs(yes, r_compute_needed(prog)), r_expr_needs(no, r_compute_needed(prog))), hn)
      +hyn = or_snd_false(r_expr_needs(cond, r_compute_needed(prog)), Bool.or(r_expr_needs(yes, r_compute_needed(prog)), r_expr_needs(no, r_compute_needed(prog))), hn)
      +hy = or_fst_false(r_expr_needs(yes, r_compute_needed(prog)), r_expr_needs(no, r_compute_needed(prog)), hyn)
      +hno = or_snd_false(r_expr_needs(yes, r_compute_needed(prog)), r_expr_needs(no, r_compute_needed(prog)), hyn)
      +c = L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut)))
      and_both(
        L.exec_safe_go(fuel, cond, prog, sem, env, scrut),
        Bool.pick(Bool, c, L.exec_safe_go(fuel, yes, prog, sem, env, scrut), L.exec_safe_go(fuel, no, prog, sem, env, scrut)),
        expr_needs_false_safe(fuel, cond, prog, sem, env, scrut, hc),
        Equal.trans(Bool,
          Bool.pick(Bool, c, L.exec_safe_go(fuel, yes, prog, sem, env, scrut), L.exec_safe_go(fuel, no, prog, sem, env, scrut)),
          Bool.pick(Bool, c, True{}, True{}),
          True{},
          Equal.trans(Bool,
            Bool.pick(Bool, c, L.exec_safe_go(fuel, yes, prog, sem, env, scrut), L.exec_safe_go(fuel, no, prog, sem, env, scrut)),
            Bool.pick(Bool, c, True{}, L.exec_safe_go(fuel, no, prog, sem, env, scrut)),
            Bool.pick(Bool, c, True{}, True{}),
            Equal.cong(Bool, Bool, x => Bool.pick(Bool, c, x, L.exec_safe_go(fuel, no, prog, sem, env, scrut)),
              L.exec_safe_go(fuel, yes, prog, sem, env, scrut), True{},
              expr_needs_false_safe(fuel, yes, prog, sem, env, scrut, hy)),
            Equal.cong(Bool, Bool, x => Bool.pick(Bool, c, True{}, x),
              L.exec_safe_go(fuel, no, prog, sem, env, scrut), True{},
              expr_needs_false_safe(fuel, no, prog, sem, env, scrut, hno))),
          pick_same(Bool, c, True{})))
    case _ P.Let{_, var_id, +val, +body}:
      +v = L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut))
      and_both(
        L.exec_safe_go(fuel, val, prog, sem, env, scrut),
        L.exec_safe_go(fuel, body, prog, sem, L.EnvCons{var_id, v, env}, scrut),
        expr_needs_false_safe(fuel, val, prog, sem, env, scrut, or_fst_false(r_expr_needs(val, r_compute_needed(prog)), r_expr_needs(body, r_compute_needed(prog)), hn)),
        expr_needs_false_safe(fuel, body, prog, sem, L.EnvCons{var_id, v, env}, scrut, or_snd_false(r_expr_needs(val, r_compute_needed(prog)), r_expr_needs(body, r_compute_needed(prog)), hn)))
    case _ P.ParLet{_, +binds, +body}:
      +env2 = L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut))
      and_both(
        L.exec_safe_go(fuel, binds, prog, sem, env, scrut),
        L.exec_safe_go(fuel, body, prog, sem, env2, scrut),
        expr_needs_false_safe(fuel, binds, prog, sem, env, scrut, or_fst_false(r_expr_needs(binds, r_compute_needed(prog)), r_expr_needs(body, r_compute_needed(prog)), hn)),
        expr_needs_false_safe(fuel, body, prog, sem, env2, scrut, or_snd_false(r_expr_needs(binds, r_compute_needed(prog)), r_expr_needs(body, r_compute_needed(prog)), hn)))
    case _ P.Match{_, +s, +arms}:
      +sv = L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))
      and_both(
        L.exec_safe_go(fuel, s, prog, sem, env, scrut),
        L.exec_safe_go(fuel, arms, prog, sem, env, sv),
        expr_needs_false_safe(fuel, s, prog, sem, env, scrut, or_fst_false(r_expr_needs(s, r_compute_needed(prog)), r_expr_needs(arms, r_compute_needed(prog)), hn)),
        expr_needs_false_safe(fuel, arms, prog, sem, env, sv, or_snd_false(r_expr_needs(s, r_compute_needed(prog)), r_expr_needs(arms, r_compute_needed(prog)), hn)))
    case _ P.SeqNil{}:
      {==}
    case _ P.SeqCons{+h, +t}:
      and_both(
        L.exec_safe_go(fuel, h, prog, sem, env, scrut),
        L.exec_safe_go(fuel, t, prog, sem, env, scrut),
        expr_needs_false_safe(fuel, h, prog, sem, env, scrut, or_fst_false(r_expr_needs(h, r_compute_needed(prog)), r_expr_needs(t, r_compute_needed(prog)), hn)),
        expr_needs_false_safe(fuel, t, prog, sem, env, scrut, or_snd_false(r_expr_needs(h, r_compute_needed(prog)), r_expr_needs(t, r_compute_needed(prog)), hn)))
    case _ P.BindNil{}:
      {==}
    case _ P.BindCons{_, _, +val, +rest}:
      and_both(
        L.exec_safe_go(fuel, val, prog, sem, env, scrut),
        L.exec_safe_go(fuel, rest, prog, sem, env, scrut),
        expr_needs_false_safe(fuel, val, prog, sem, env, scrut, or_fst_false(r_expr_needs(val, r_compute_needed(prog)), r_expr_needs(rest, r_compute_needed(prog)), hn)),
        expr_needs_false_safe(fuel, rest, prog, sem, env, scrut, or_snd_false(r_expr_needs(val, r_compute_needed(prog)), r_expr_needs(rest, r_compute_needed(prog)), hn)))
    case _ P.ArmNil{}:
      {==}
    case _ P.ArmCons{+arm_id, +tag, +body, +rest}:
      +hb = or_fst_false(r_expr_needs(body, r_compute_needed(prog)), r_expr_needs(rest, r_compute_needed(prog)), hn)
      +hr = or_snd_false(r_expr_needs(body, r_compute_needed(prog)), r_expr_needs(rest, r_compute_needed(prog)), hn)
      +m = L.arm_matches(tag, scrut)
      Equal.trans(Bool,
        Bool.pick(Bool, m, L.exec_safe_go(fuel, body, prog, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), L.exec_safe_go(fuel, rest, prog, sem, env, scrut)),
        Bool.pick(Bool, m, True{}, True{}),
        True{},
        Equal.trans(Bool,
          Bool.pick(Bool, m, L.exec_safe_go(fuel, body, prog, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), L.exec_safe_go(fuel, rest, prog, sem, env, scrut)),
          Bool.pick(Bool, m, True{}, L.exec_safe_go(fuel, rest, prog, sem, env, scrut)),
          Bool.pick(Bool, m, True{}, True{}),
          Equal.cong(Bool, Bool, x => Bool.pick(Bool, m, x, L.exec_safe_go(fuel, rest, prog, sem, env, scrut)),
            L.exec_safe_go(fuel, body, prog, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), True{},
            expr_needs_false_safe(fuel, body, prog, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut, hb)),
          Equal.cong(Bool, Bool, x => Bool.pick(Bool, m, True{}, x),
            L.exec_safe_go(fuel, rest, prog, sem, env, scrut), True{},
            expr_needs_false_safe(fuel, rest, prog, sem, env, scrut, hr))),
        pick_same(Bool, m, True{}))

law r_unneeded_always_safe:
  for +fuel: Nat
  for +prog: List<&2, P.Def>
  for psrc: {L.prog_is_source(prog) == True{} : Bool}
  for +sem: L.Sem
  for +env: L.Env
  for +fn: Nat
  for name: String
  for +body: P.Expr
  for eq: {L.def_lookup(prog, fn) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>}
  for omitted: {r_nat_in(r_compute_needed(prog), fn) == False{} : Bool}
  {L.exec_safe(fuel, body, prog, sem, env) == True{} : Bool}

def r_unneeded_always_safe(fuel, prog, psrc, sem, env, fn, name, body, eq, omitted):
  expr_needs_false_safe(fuel, body, prog, sem, env, L.VNil{},
    expr_needs_false_safe.not_needed(prog, fn, name, body, eq, omitted))


# ===========================================================================
# Section 3: Exact semantic equivalence of derived `_fits` guards (fits_exact)
# ===========================================================================

def is_arm(e: P.Expr) -> Bool:
  match e:
    case P.ArmNil{}:
      True{}
    case P.ArmCons{_, _, _, _}:
      True{}
    case _:
      False{}

law is_true_eq:
  for +e: P.Expr
  for h: {P.is_true(e) == True{} : Bool}
  {e == P.BoolVal{True{}} : P.Expr}

def is_true_eq(e, h):
  match e:
    case P.BoolVal{b}:
      match b:
        case True{}:
          {==}
        case False{}:
          bool_absurd_ft({P.BoolVal{False{}} == P.BoolVal{True{}} : P.Expr}, h)
    case P.NatVal{n}:
      bool_absurd_ft({P.NatVal{n} == P.BoolVal{True{}} : P.Expr}, h)
    case P.Pow2{k}:
      bool_absurd_ft({P.Pow2{k} == P.BoolVal{True{}} : P.Expr}, h)
    case P.Leaf{id}:
      bool_absurd_ft({P.Leaf{id} == P.BoolVal{True{}} : P.Expr}, h)
    case P.Add{id, a, b}:
      bool_absurd_ft({P.Add{id, a, b} == P.BoolVal{True{}} : P.Expr}, h)
    case P.Mul{id, a, b}:
      bool_absurd_ft({P.Mul{id, a, b} == P.BoolVal{True{}} : P.Expr}, h)
    case P.Lt{a, b}:
      bool_absurd_ft({P.Lt{a, b} == P.BoolVal{True{}} : P.Expr}, h)
    case P.And{a, b}:
      bool_absurd_ft({P.And{a, b} == P.BoolVal{True{}} : P.Expr}, h)
    case P.OpApp{id, args}:
      bool_absurd_ft({P.OpApp{id, args} == P.BoolVal{True{}} : P.Expr}, h)
    case P.Call{id, fn, args}:
      bool_absurd_ft({P.Call{id, fn, args} == P.BoolVal{True{}} : P.Expr}, h)
    case P.DerivedCall{id, fn, args}:
      bool_absurd_ft({P.DerivedCall{id, fn, args} == P.BoolVal{True{}} : P.Expr}, h)
    case P.Impossible{id}:
      bool_absurd_ft({P.Impossible{id} == P.BoolVal{True{}} : P.Expr}, h)
    case P.If{id, c, t, f}:
      bool_absurd_ft({P.If{id, c, t, f} == P.BoolVal{True{}} : P.Expr}, h)
    case P.Let{id, v, val, b}:
      bool_absurd_ft({P.Let{id, v, val, b} == P.BoolVal{True{}} : P.Expr}, h)
    case P.ParLet{id, bs, b}:
      bool_absurd_ft({P.ParLet{id, bs, b} == P.BoolVal{True{}} : P.Expr}, h)
    case P.Match{id, s, arms}:
      bool_absurd_ft({P.Match{id, s, arms} == P.BoolVal{True{}} : P.Expr}, h)
    case P.SeqNil{}:
      bool_absurd_ft({P.SeqNil{} == P.BoolVal{True{}} : P.Expr}, h)
    case P.SeqCons{hd, tl}:
      bool_absurd_ft({P.SeqCons{hd, tl} == P.BoolVal{True{}} : P.Expr}, h)
    case P.BindNil{}:
      bool_absurd_ft({P.BindNil{} == P.BoolVal{True{}} : P.Expr}, h)
    case P.BindCons{bid, v, val, r}:
      bool_absurd_ft({P.BindCons{bid, v, val, r} == P.BoolVal{True{}} : P.Expr}, h)
    case P.ArmNil{}:
      bool_absurd_ft({P.ArmNil{} == P.BoolVal{True{}} : P.Expr}, h)
    case P.ArmCons{aid, tag, b, r}:
      bool_absurd_ft({P.ArmCons{aid, tag, b, r} == P.BoolVal{True{}} : P.Expr}, h)

law eval_bool_eq:
  for fuel: Nat
  for +b: Bool
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_go(fuel, P.BoolVal{b}, prog, guards, sem, env, scrut) == L.RVal{L.VBool{b}} : L.EvalRes}

def eval_bool_eq(fuel, b, prog, guards, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_and_eq:
  for fuel: Nat
  for +a: P.Expr
  for +b: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_go(fuel, P.And{a, b}, prog, guards, sem, env, scrut)
    == L.RVal{L.VBool{Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))),
                               L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut))))}} : L.EvalRes}

def eval_and_eq(fuel, a, b, prog, guards, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_if_eq:
  for fuel: Nat
  for +id: Nat
  for +c: P.Expr
  for +t: P.Expr
  for +f: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_go(fuel, P.If{id, c, t, f}, prog, guards, sem, env, scrut)
    == Bool.pick(L.EvalRes, L.as_bool(L.res_val(L.eval_go(fuel, c, prog, guards, sem, env, scrut))),
         L.eval_go(fuel, t, prog, guards, sem, env, scrut),
         L.eval_go(fuel, f, prog, guards, sem, env, scrut)) : L.EvalRes}

def eval_if_eq(fuel, id, c, t, f, prog, guards, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_let_eq:
  for fuel: Nat
  for +id: Nat
  for +var_id: Nat
  for +val: P.Expr
  for +body: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_go(fuel, P.Let{id, var_id, val, body}, prog, guards, sem, env, scrut)
    == L.eval_go(fuel, body, prog, guards, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, guards, sem, env, scrut)), env}, scrut) : L.EvalRes}

def eval_let_eq(fuel, id, var_id, val, body, prog, guards, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_parlet_eq:
  for fuel: Nat
  for +id: Nat
  for +binds: P.Expr
  for +body: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_go(fuel, P.ParLet{id, binds, body}, prog, guards, sem, env, scrut)
    == L.eval_go(fuel, body, prog, guards, sem, L.res_env(L.eval_go(fuel, binds, prog, guards, sem, env, scrut)), scrut) : L.EvalRes}

def eval_parlet_eq(fuel, id, binds, body, prog, guards, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_match_eq:
  for fuel: Nat
  for +id: Nat
  for +s: P.Expr
  for +arms: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_go(fuel, P.Match{id, s, arms}, prog, guards, sem, env, scrut)
    == L.eval_go(fuel, arms, prog, guards, sem, env, L.res_val(L.eval_go(fuel, s, prog, guards, sem, env, scrut))) : L.EvalRes}

def eval_match_eq(fuel, id, s, arms, prog, guards, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_armnil_eq:
  for fuel: Nat
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_go(fuel, P.ArmNil{}, prog, guards, sem, env, scrut) == L.RVal{L.VBool{True{}}} : L.EvalRes}

def eval_armnil_eq(fuel, prog, guards, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_armcons_eq:
  for fuel: Nat
  for +arm_id: Nat
  for +tag: Nat
  for +body: P.Expr
  for +rest: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_go(fuel, P.ArmCons{arm_id, tag, body, rest}, prog, guards, sem, env, scrut)
    == Bool.pick(L.EvalRes, L.arm_matches(tag, scrut),
         L.eval_go(fuel, body, prog, guards, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut),
         L.eval_go(fuel, rest, prog, guards, sem, env, scrut)) : L.EvalRes}

def eval_armcons_eq(fuel, arm_id, tag, body, rest, prog, guards, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law combine_and_eval.step:
  for ta: Bool
  for tb: Bool
  for +fuel: Nat
  for +a: P.Expr
  for +b: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hta: {P.is_true(a) == ta : Bool}
  for +htb: {P.is_true(b) == tb : Bool}
  {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, P.is_true(a), b, Bool.pick(P.Expr, P.is_true(b), a, P.And{a, b})), prog, guards, sem, env, scrut)))
    == Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))),
                L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut)))) : Bool}

def combine_and_eval.step(ta, tb, fuel, a, b, prog, guards, sem, env, scrut, hta, htb):
  match ta tb:
    case True{} _:
      %Equal.sym(Bool, P.is_true(a), True{}, hta) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, b, Bool.pick(P.Expr, P.is_true(b), a, P.And{a, b})), prog, guards, sem, env, scrut))) == Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(P.Expr, a, P.BoolVal{True{}}, is_true_eq(a, hta)) : {L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut))) == Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, _, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, env, scrut), L.RVal{L.VBool{True{}}}, eval_bool_eq(fuel, True{}, prog, guards, sem, env, scrut)) : {L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut))) == Bool.and(L.as_bool(L.res_val(_)), L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut)))) : Bool}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, P.is_true(a), False{}, hta) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, b, Bool.pick(P.Expr, P.is_true(b), a, P.And{a, b})), prog, guards, sem, env, scrut))) == Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(Bool, P.is_true(b), True{}, htb) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, a, P.And{a, b}), prog, guards, sem, env, scrut))) == Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(P.Expr, b, P.BoolVal{True{}}, is_true_eq(b, htb)) : {L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))) == Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, _, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, env, scrut), L.RVal{L.VBool{True{}}}, eval_bool_eq(fuel, True{}, prog, guards, sem, env, scrut)) : {L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))) == Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(_))) : Bool}
      Equal.sym(Bool, Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))), True{}), L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))),
        and_true_r(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut)))))
    case False{} False{}:
      %Equal.sym(Bool, P.is_true(a), False{}, hta) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, b, Bool.pick(P.Expr, P.is_true(b), a, P.And{a, b})), prog, guards, sem, env, scrut))) == Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(Bool, P.is_true(b), False{}, htb) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, a, P.And{a, b}), prog, guards, sem, env, scrut))) == Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.And{a, b}, prog, guards, sem, env, scrut), L.RVal{L.VBool{Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut))))}}, eval_and_eq(fuel, a, b, prog, guards, sem, env, scrut)) : {L.as_bool(L.res_val(_)) == Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut)))) : Bool}
      {==}

law combine_and_eval:
  for +fuel: Nat
  for +a: P.Expr
  for +b: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(a, b), prog, guards, sem, env, scrut)))
    == Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, guards, sem, env, scrut))),
                L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut)))) : Bool}

def combine_and_eval(fuel, a, b, prog, guards, sem, env, scrut):
  combine_and_eval.step(P.is_true(a), P.is_true(b), fuel, a, b, prog, guards, sem, env, scrut, {==}, {==})

law as_bool_pick:
  for c: Bool
  for +x: L.EvalRes
  for +y: L.EvalRes
  {L.as_bool(L.res_val(Bool.pick(L.EvalRes, c, x, y)))
    == Bool.pick(Bool, c, L.as_bool(L.res_val(x)), L.as_bool(L.res_val(y))) : Bool}

def as_bool_pick(c, x, y):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

law all_arms_true_eval:
  for +fuel: Nat
  for +arms: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hall: {r_all_arms_true(arms) == True{} : Bool}
  {L.as_bool(L.res_val(L.eval_go(fuel, arms, prog, guards, sem, env, scrut))) == True{} : Bool}

def all_arms_true_eval(fuel, arms, prog, guards, sem, env, scrut, hall):
  match arms:
    case P.ArmNil{}:
      Equal.cong(L.EvalRes, Bool, r => L.as_bool(L.res_val(r)),
        L.eval_go(fuel, P.ArmNil{}, prog, guards, sem, env, scrut),
        L.RVal{L.VBool{True{}}},
        eval_armnil_eq(fuel, prog, guards, sem, env, scrut))
    case P.ArmCons{+arm_id, +tag, +body, +rest}:
      +hb = is_true_eq(body, and_fst(P.is_true(body), r_all_arms_true(rest), hall))
      +hr = all_arms_true_eval(fuel, rest, prog, guards, sem, env, scrut, and_snd(P.is_true(body), r_all_arms_true(rest), hall))
      +m = L.arm_matches(tag, scrut)
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.ArmCons{arm_id, tag, body, rest}, prog, guards, sem, env, scrut), Bool.pick(L.EvalRes, m, L.eval_go(fuel, body, prog, guards, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), L.eval_go(fuel, rest, prog, guards, sem, env, scrut)), eval_armcons_eq(fuel, arm_id, tag, body, rest, prog, guards, sem, env, scrut)) : {L.as_bool(L.res_val(_)) == True{} : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(Bool.pick(L.EvalRes, m, L.eval_go(fuel, body, prog, guards, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), L.eval_go(fuel, rest, prog, guards, sem, env, scrut)))),
        Bool.pick(Bool, m, L.as_bool(L.res_val(L.eval_go(fuel, body, prog, guards, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut))), L.as_bool(L.res_val(L.eval_go(fuel, rest, prog, guards, sem, env, scrut)))),
        as_bool_pick(m, L.eval_go(fuel, body, prog, guards, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), L.eval_go(fuel, rest, prog, guards, sem, env, scrut))) : {_ == True{} : Bool}
      %Equal.sym(P.Expr, body, P.BoolVal{True{}}, hb) : {Bool.pick(Bool, m, L.as_bool(L.res_val(L.eval_go(fuel, _, prog, guards, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut))), L.as_bool(L.res_val(L.eval_go(fuel, rest, prog, guards, sem, env, scrut)))) == True{} : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), L.RVal{L.VBool{True{}}}, eval_bool_eq(fuel, True{}, prog, guards, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut)) : {Bool.pick(Bool, m, L.as_bool(L.res_val(_)), L.as_bool(L.res_val(L.eval_go(fuel, rest, prog, guards, sem, env, scrut)))) == True{} : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, rest, prog, guards, sem, env, scrut))), True{}, hr) : {Bool.pick(Bool, m, True{}, _) == True{} : Bool}
      pick_same(Bool, m, True{})
    case P.BoolVal{v}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.BoolVal{v}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.NatVal{n}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.NatVal{n}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.Pow2{k}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.Pow2{k}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.Leaf{id}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.Leaf{id}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.Add{id, a, b}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.Add{id, a, b}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.Mul{id, a, b}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.Mul{id, a, b}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.Lt{a, b}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.Lt{a, b}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.And{a, b}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.And{a, b}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.OpApp{id, args}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.OpApp{id, args}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.Call{id, fn, args}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.Call{id, fn, args}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.DerivedCall{id, fn, args}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.DerivedCall{id, fn, args}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.Impossible{id}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.Impossible{id}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.If{id, c, t, f}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.If{id, c, t, f}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.Let{id, v, val, b}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.Let{id, v, val, b}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.ParLet{id, bs, b}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.ParLet{id, bs, b}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.Match{id, s, a2}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.Match{id, s, a2}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.SeqNil{}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.SeqNil{}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.SeqCons{h, t}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.SeqCons{h, t}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.BindNil{}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.BindNil{}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)
    case P.BindCons{bid, v, val, r}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, P.BindCons{bid, v, val, r}, prog, guards, sem, env, scrut))) == True{} : Bool}, hall)

# Source expressions never contain DerivedCall, so eval_go ignores `guards`.

law def_lookup_is_source.step:
  for eqb: Bool
  for +f: Nat
  for +nm: String
  for +bd: P.Expr
  for +rest: List<&2, P.Def>
  for +fn: Nat
  for +f2: Nat
  for +nm2: String
  for +bd2: P.Expr
  for +heq: {Nat.is_eq(f, fn) == eqb : Bool}
  for +hpsrc: {L.prog_is_source(P.Def{f, nm, bd} <> rest) == True{} : Bool}
  for hlk: {Bool.pick(Maybe<&2, P.Def>, Nat.is_eq(f, fn), Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)) == Some{P.Def{f2, nm2, bd2}} : Maybe<&2, P.Def>}
  for ih: {L.prog_is_source(rest) == True{} : Bool} -> {L.def_lookup(rest, fn) == Some{P.Def{f2, nm2, bd2}} : Maybe<&2, P.Def>} -> {L.is_source(bd2) == True{} : Bool}
  {L.is_source(bd2) == True{} : Bool}

def def_lookup_is_source.step(eqb, f, nm, bd, rest, fn, f2, nm2, bd2, heq, hpsrc, hlk, ih):
  match eqb:
    case True{}:
      rewrite(P.Expr, bd, bd2, e => {L.is_source(e) == True{} : Bool},
        def_body_eq(f, nm, bd, f2, nm2, bd2,
          some_inj_def(P.Def{f, nm, bd}, P.Def{f2, nm2, bd2},
            rewrite(Bool, Nat.is_eq(f, fn), True{},
              b => {Bool.pick(Maybe<&2, P.Def>, b, Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)) == Some{P.Def{f2, nm2, bd2}} : Maybe<&2, P.Def>},
              heq, hlk))),
        and_fst(L.is_source(bd), L.prog_is_source(rest), hpsrc))
    case False{}:
      ih(
        and_snd(L.is_source(bd), L.prog_is_source(rest), hpsrc),
        rewrite(Bool, Nat.is_eq(f, fn), False{},
          b => {Bool.pick(Maybe<&2, P.Def>, b, Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)) == Some{P.Def{f2, nm2, bd2}} : Maybe<&2, P.Def>},
          heq, hlk))

law def_lookup_is_source:
  for +prog: List<&2, P.Def>
  for +fn: Nat
  for +f2: Nat
  for +nm2: String
  for +bd2: P.Expr
  for +hpsrc: {L.prog_is_source(prog) == True{} : Bool}
  for hlk: {L.def_lookup(prog, fn) == Some{P.Def{f2, nm2, bd2}} : Maybe<&2, P.Def>}
  {L.is_source(bd2) == True{} : Bool}

def def_lookup_is_source(prog, fn, f2, nm2, bd2, hpsrc, hlk):
  match prog:
    case Nil{}:
      maybe_none_some_absurd(P.Def, {L.is_source(bd2) == True{} : Bool}, P.Def{f2, nm2, bd2}, hlk)
    case P.Def{+f, +nm, +bd} <> +rest:
      def_lookup_is_source.step(Nat.is_eq(f, fn), f, nm, bd, rest, fn, f2, nm2, bd2, {==}, hpsrc, hlk,
        hp2 => hl2 => def_lookup_is_source(rest, fn, f2, nm2, bd2, hp2, hl2))

law eval_go_ignores_guards.call:
  for +p: Nat
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +fn: Nat
  for +vs: L.Val
  for m: Maybe<&2, P.Def>
  for +hm: {L.def_lookup(prog, fn) == m : Maybe<&2, P.Def>}
  for +hpsrc: {L.prog_is_source(prog) == True{} : Bool}
  for ih: @+body: P.Expr -> {L.is_source(body) == True{} : Bool} -> {L.eval_go(p, body, prog, guards, sem, L.sem_call_env(sem, fn, vs), L.VNil{}) == L.eval_go(p, body, prog, Nil{}, sem, L.sem_call_env(sem, fn, vs), L.VNil{}) : L.EvalRes}
  {L.maybe_def_eval(m, sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))
    == L.maybe_def_eval(m, sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, Nil{}, sem, ce, L.VNil{}))) : L.Val}

def eval_go_ignores_guards.call(p, prog, guards, sem, fn, vs, m, hm, hpsrc, ih):
  match m:
    case None{}:
      {==}
    case Some{P.Def{+f2, +nm2, +bd2}}:
      Equal.cong(L.EvalRes, L.Val, r => L.res_val(r),
        L.eval_go(p, bd2, prog, guards, sem, L.sem_call_env(sem, fn, vs), L.VNil{}),
        L.eval_go(p, bd2, prog, Nil{}, sem, L.sem_call_env(sem, fn, vs), L.VNil{}),
        ih(bd2, def_lookup_is_source(prog, fn, f2, nm2, bd2, hpsrc, hm)))

law eval_go_ignores_guards:
  for +fuel: Nat
  for +e: P.Expr
  for +k: L.NodeKind
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hpsrc: {L.prog_is_source(prog) == True{} : Bool}
  for +hesrc: {L.is_source_kind(e, k) == True{} : Bool}
  {L.eval_go(fuel, e, prog, guards, sem, env, scrut) == L.eval_go(fuel, e, prog, Nil{}, sem, env, scrut) : L.EvalRes}

def eval_go_ignores_guards(fuel, e, k, prog, guards, sem, env, scrut, hpsrc, hesrc):
  match fuel e k:
    case _ P.BoolVal{_} L.KExpr{}:
      {==}
    case _ P.NatVal{_} L.KExpr{}:
      {==}
    case _ P.Pow2{_} L.KExpr{}:
      {==}
    case _ P.Leaf{_} L.KExpr{}:
      {==}
    case _ P.Add{_, +a, +b} L.KExpr{}:
      +ha = eval_go_ignores_guards(fuel, a, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      +hb = eval_go_ignores_guards(fuel, b, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      %Equal.sym(L.EvalRes, L.eval_go(fuel, a, prog, guards, sem, env, scrut), L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut), ha) : {L.RVal{L.VNat{L.bin_add(L.as_nat(L.res_val(_)), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut))))}} == L.RVal{L.VNat{L.bin_add(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut))))}} : L.EvalRes}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, b, prog, guards, sem, env, scrut), L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut), hb) : {L.RVal{L.VNat{L.bin_add(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(_)))}} == L.RVal{L.VNat{L.bin_add(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut))))}} : L.EvalRes}
      {==}
    case _ P.Mul{_, +a, +b} L.KExpr{}:
      +ha = eval_go_ignores_guards(fuel, a, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      +hb = eval_go_ignores_guards(fuel, b, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      %Equal.sym(L.EvalRes, L.eval_go(fuel, a, prog, guards, sem, env, scrut), L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut), ha) : {L.RVal{L.VNat{L.bin_mul(L.as_nat(L.res_val(_)), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut))))}} == L.RVal{L.VNat{L.bin_mul(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut))))}} : L.EvalRes}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, b, prog, guards, sem, env, scrut), L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut), hb) : {L.RVal{L.VNat{L.bin_mul(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(_)))}} == L.RVal{L.VNat{L.bin_mul(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut))))}} : L.EvalRes}
      {==}
    case _ P.Lt{+a, +b} L.KExpr{}:
      +ha = eval_go_ignores_guards(fuel, a, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      +hb = eval_go_ignores_guards(fuel, b, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      %Equal.sym(L.EvalRes, L.eval_go(fuel, a, prog, guards, sem, env, scrut), L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut), ha) : {L.RVal{L.VBool{L.bin_lt(L.as_nat(L.res_val(_)), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut))))}} == L.RVal{L.VBool{L.bin_lt(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut))))}} : L.EvalRes}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, b, prog, guards, sem, env, scrut), L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut), hb) : {L.RVal{L.VBool{L.bin_lt(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(_)))}} == L.RVal{L.VBool{L.bin_lt(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut))))}} : L.EvalRes}
      {==}
    case _ P.And{+a, +b} L.KExpr{}:
      +ha = eval_go_ignores_guards(fuel, a, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      +hb = eval_go_ignores_guards(fuel, b, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      %Equal.sym(L.EvalRes, L.eval_go(fuel, a, prog, guards, sem, env, scrut), L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut), ha) : {L.RVal{L.VBool{Bool.and(L.as_bool(L.res_val(_)), L.as_bool(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut))))}} == L.RVal{L.VBool{Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut))))}} : L.EvalRes}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, b, prog, guards, sem, env, scrut), L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut), hb) : {L.RVal{L.VBool{Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_bool(L.res_val(_)))}} == L.RVal{L.VBool{Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut))))}} : L.EvalRes}
      {==}
    case _ P.OpApp{+id, +args} L.KExpr{}:
      Equal.cong(L.EvalRes, L.EvalRes, r => L.RVal{L.sem_op(sem, id, L.res_val(r))},
        L.eval_go(fuel, args, prog, guards, sem, env, scrut),
        L.eval_go(fuel, args, prog, Nil{}, sem, env, scrut),
        eval_go_ignores_guards(fuel, args, L.KSeq{}, prog, guards, sem, env, scrut, hpsrc, hesrc))
    case 0n P.Call{_, _, _} L.KExpr{}:
      {==}
    case 1n+p P.Call{_, +fn, +args} L.KExpr{}:
      +ha = eval_go_ignores_guards(1n+p, args, L.KSeq{}, prog, guards, sem, env, scrut, hpsrc, hesrc)
      +hvs = Equal.cong(L.EvalRes, L.Val, r => L.res_val(r), L.eval_go(1n+p, args, prog, guards, sem, env, scrut), L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut), ha)
      +vs2 = L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))
      %Equal.sym(L.Val, L.res_val(L.eval_go(1n+p, args, prog, guards, sem, env, scrut)), vs2, hvs) : {L.RVal{L.maybe_def_eval(L.def_lookup(prog, fn), sem, fn, _, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))} == L.RVal{L.maybe_def_eval(L.def_lookup(prog, fn), sem, fn, vs2, body => ce => L.res_val(L.eval_go(p, body, prog, Nil{}, sem, ce, L.VNil{})))} : L.EvalRes}
      Equal.cong(L.Val, L.EvalRes, v => L.RVal{v},
        L.maybe_def_eval(L.def_lookup(prog, fn), sem, fn, vs2, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{}))),
        L.maybe_def_eval(L.def_lookup(prog, fn), sem, fn, vs2, body => ce => L.res_val(L.eval_go(p, body, prog, Nil{}, sem, ce, L.VNil{}))),
        eval_go_ignores_guards.call(p, prog, guards, sem, fn, vs2, L.def_lookup(prog, fn), {==}, hpsrc,
          body => hb => eval_go_ignores_guards(p, body, L.KExpr{}, prog, guards, sem, L.sem_call_env(sem, fn, vs2), L.VNil{}, hpsrc, hb)))
    case _ P.Impossible{_} L.KExpr{}:
      {==}
    case _ P.If{_, +cond, +yes, +no} L.KExpr{}:
      +hc = eval_go_ignores_guards(fuel, cond, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_fst(L.is_source_kind(cond, L.KExpr{}), Bool.and(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{})), hesrc))
      +hyn = and_snd(L.is_source_kind(cond, L.KExpr{}), Bool.and(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{})), hesrc)
      +hy = eval_go_ignores_guards(fuel, yes, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_fst(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{}), hyn))
      +hn = eval_go_ignores_guards(fuel, no, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_snd(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{}), hyn))
      %Equal.sym(L.EvalRes, L.eval_go(fuel, cond, prog, guards, sem, env, scrut), L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut), hc) : {Bool.pick(L.EvalRes, L.as_bool(L.res_val(_)), L.eval_go(fuel, yes, prog, guards, sem, env, scrut), L.eval_go(fuel, no, prog, guards, sem, env, scrut)) == Bool.pick(L.EvalRes, L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut))), L.eval_go(fuel, yes, prog, Nil{}, sem, env, scrut), L.eval_go(fuel, no, prog, Nil{}, sem, env, scrut)) : L.EvalRes}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, yes, prog, guards, sem, env, scrut), L.eval_go(fuel, yes, prog, Nil{}, sem, env, scrut), hy) : {Bool.pick(L.EvalRes, L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut))), _, L.eval_go(fuel, no, prog, guards, sem, env, scrut)) == Bool.pick(L.EvalRes, L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut))), L.eval_go(fuel, yes, prog, Nil{}, sem, env, scrut), L.eval_go(fuel, no, prog, Nil{}, sem, env, scrut)) : L.EvalRes}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, no, prog, guards, sem, env, scrut), L.eval_go(fuel, no, prog, Nil{}, sem, env, scrut), hn) : {Bool.pick(L.EvalRes, L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut))), L.eval_go(fuel, yes, prog, Nil{}, sem, env, scrut), _) == Bool.pick(L.EvalRes, L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut))), L.eval_go(fuel, yes, prog, Nil{}, sem, env, scrut), L.eval_go(fuel, no, prog, Nil{}, sem, env, scrut)) : L.EvalRes}
      {==}
    case _ P.Let{_, +var_id, +val, +body} L.KExpr{}:
      +hv = eval_go_ignores_guards(fuel, val, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_fst(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(body, L.KExpr{}), hesrc))
      +v2 = L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut))
      %Equal.sym(L.EvalRes, L.eval_go(fuel, val, prog, guards, sem, env, scrut), L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut), hv) : {L.eval_go(fuel, body, prog, guards, sem, L.EnvCons{var_id, L.res_val(_), env}, scrut) == L.eval_go(fuel, body, prog, Nil{}, sem, L.EnvCons{var_id, v2, env}, scrut) : L.EvalRes}
      eval_go_ignores_guards(fuel, body, L.KExpr{}, prog, guards, sem, L.EnvCons{var_id, v2, env}, scrut, hpsrc, and_snd(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(body, L.KExpr{}), hesrc))
    case _ P.ParLet{_, +binds, +body} L.KExpr{}:
      +hbs = eval_go_ignores_guards(fuel, binds, L.KBind{}, prog, guards, sem, env, scrut, hpsrc, and_fst(L.is_source_kind(binds, L.KBind{}), L.is_source_kind(body, L.KExpr{}), hesrc))
      +env2 = L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut))
      %Equal.sym(L.EvalRes, L.eval_go(fuel, binds, prog, guards, sem, env, scrut), L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut), hbs) : {L.eval_go(fuel, body, prog, guards, sem, L.res_env(_), scrut) == L.eval_go(fuel, body, prog, Nil{}, sem, env2, scrut) : L.EvalRes}
      eval_go_ignores_guards(fuel, body, L.KExpr{}, prog, guards, sem, env2, scrut, hpsrc, and_snd(L.is_source_kind(binds, L.KBind{}), L.is_source_kind(body, L.KExpr{}), hesrc))
    case _ P.Match{_, +s, +arms} L.KExpr{}:
      +hs = eval_go_ignores_guards(fuel, s, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_fst(L.is_source_kind(s, L.KExpr{}), L.is_source_kind(arms, L.KArm{}), hesrc))
      +sv2 = L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))
      %Equal.sym(L.EvalRes, L.eval_go(fuel, s, prog, guards, sem, env, scrut), L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut), hs) : {L.eval_go(fuel, arms, prog, guards, sem, env, L.res_val(_)) == L.eval_go(fuel, arms, prog, Nil{}, sem, env, sv2) : L.EvalRes}
      eval_go_ignores_guards(fuel, arms, L.KArm{}, prog, guards, sem, env, sv2, hpsrc, and_snd(L.is_source_kind(s, L.KExpr{}), L.is_source_kind(arms, L.KArm{}), hesrc))
    case _ P.SeqNil{} L.KSeq{}:
      {==}
    case _ P.SeqCons{+h, +t} L.KSeq{}:
      +hh = eval_go_ignores_guards(fuel, h, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_fst(L.is_source_kind(h, L.KExpr{}), L.is_source_kind(t, L.KSeq{}), hesrc))
      +ht = eval_go_ignores_guards(fuel, t, L.KSeq{}, prog, guards, sem, env, scrut, hpsrc, and_snd(L.is_source_kind(h, L.KExpr{}), L.is_source_kind(t, L.KSeq{}), hesrc))
      %Equal.sym(L.EvalRes, L.eval_go(fuel, h, prog, guards, sem, env, scrut), L.eval_go(fuel, h, prog, Nil{}, sem, env, scrut), hh) : {L.RVal{L.VCons{L.res_val(_), L.res_val(L.eval_go(fuel, t, prog, guards, sem, env, scrut))}} == L.RVal{L.VCons{L.res_val(L.eval_go(fuel, h, prog, Nil{}, sem, env, scrut)), L.res_val(L.eval_go(fuel, t, prog, Nil{}, sem, env, scrut))}} : L.EvalRes}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, t, prog, guards, sem, env, scrut), L.eval_go(fuel, t, prog, Nil{}, sem, env, scrut), ht) : {L.RVal{L.VCons{L.res_val(L.eval_go(fuel, h, prog, Nil{}, sem, env, scrut)), L.res_val(_)}} == L.RVal{L.VCons{L.res_val(L.eval_go(fuel, h, prog, Nil{}, sem, env, scrut)), L.res_val(L.eval_go(fuel, t, prog, Nil{}, sem, env, scrut))}} : L.EvalRes}
      {==}
    case _ P.BindNil{} L.KBind{}:
      {==}
    case _ P.BindCons{_, +var_id, +val, +rest} L.KBind{}:
      +hv = eval_go_ignores_guards(fuel, val, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, and_fst(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(rest, L.KBind{}), hesrc))
      +hr = eval_go_ignores_guards(fuel, rest, L.KBind{}, prog, guards, sem, env, scrut, hpsrc, and_snd(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(rest, L.KBind{}), hesrc))
      %Equal.sym(L.EvalRes, L.eval_go(fuel, val, prog, guards, sem, env, scrut), L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut), hv) : {L.REnv{L.EnvCons{var_id, L.res_val(_), L.res_env(L.eval_go(fuel, rest, prog, guards, sem, env, scrut))}} == L.REnv{L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), L.res_env(L.eval_go(fuel, rest, prog, Nil{}, sem, env, scrut))}} : L.EvalRes}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, rest, prog, guards, sem, env, scrut), L.eval_go(fuel, rest, prog, Nil{}, sem, env, scrut), hr) : {L.REnv{L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), L.res_env(_)}} == L.REnv{L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), L.res_env(L.eval_go(fuel, rest, prog, Nil{}, sem, env, scrut))}} : L.EvalRes}
      {==}
    case _ P.ArmNil{} L.KArm{}:
      {==}
    case _ P.ArmCons{+arm_id, +tag, +body, +rest} L.KArm{}:
      +hb = eval_go_ignores_guards(fuel, body, L.KExpr{}, prog, guards, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut, hpsrc, and_fst(L.is_source_kind(body, L.KExpr{}), L.is_source_kind(rest, L.KArm{}), hesrc))
      +hr = eval_go_ignores_guards(fuel, rest, L.KArm{}, prog, guards, sem, env, scrut, hpsrc, and_snd(L.is_source_kind(body, L.KExpr{}), L.is_source_kind(rest, L.KArm{}), hesrc))
      +m = L.arm_matches(tag, scrut)
      %Equal.sym(L.EvalRes, L.eval_go(fuel, body, prog, guards, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), L.eval_go(fuel, body, prog, Nil{}, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), hb) : {Bool.pick(L.EvalRes, m, _, L.eval_go(fuel, rest, prog, guards, sem, env, scrut)) == Bool.pick(L.EvalRes, m, L.eval_go(fuel, body, prog, Nil{}, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), L.eval_go(fuel, rest, prog, Nil{}, sem, env, scrut)) : L.EvalRes}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, rest, prog, guards, sem, env, scrut), L.eval_go(fuel, rest, prog, Nil{}, sem, env, scrut), hr) : {Bool.pick(L.EvalRes, m, L.eval_go(fuel, body, prog, Nil{}, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), _) == Bool.pick(L.EvalRes, m, L.eval_go(fuel, body, prog, Nil{}, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), L.eval_go(fuel, rest, prog, Nil{}, sem, env, scrut)) : L.EvalRes}
      {==}
    case _ P.DerivedCall{id, fn, args} _:
      bool_absurd_ft({L.eval_go(fuel, P.DerivedCall{id, fn, args}, prog, guards, sem, env, scrut) == L.eval_go(fuel, P.DerivedCall{id, fn, args}, prog, Nil{}, sem, env, scrut) : L.EvalRes}, hesrc)
    case _ _ L.KExpr{}:
      bool_absurd_ft({L.eval_go(fuel, e, prog, guards, sem, env, scrut) == L.eval_go(fuel, e, prog, Nil{}, sem, env, scrut) : L.EvalRes}, hesrc)
    case _ _ L.KSeq{}:
      bool_absurd_ft({L.eval_go(fuel, e, prog, guards, sem, env, scrut) == L.eval_go(fuel, e, prog, Nil{}, sem, env, scrut) : L.EvalRes}, hesrc)
    case _ _ L.KBind{}:
      bool_absurd_ft({L.eval_go(fuel, e, prog, guards, sem, env, scrut) == L.eval_go(fuel, e, prog, Nil{}, sem, env, scrut) : L.EvalRes}, hesrc)
    case _ _ L.KArm{}:
      bool_absurd_ft({L.eval_go(fuel, e, prog, guards, sem, env, scrut) == L.eval_go(fuel, e, prog, Nil{}, sem, env, scrut) : L.EvalRes}, hesrc)

# Lookup in build_guards matches lookup in defs whenever fn is in needed.

law build_guards_lookup.step:
  for eqb: Bool
  for keep: Bool
  for +f: Nat
  for +nm: String
  for +bd: P.Expr
  for +rest: List<&2, P.Def>
  for +needed: List<&2, Nat>
  for +taken: List<&2, String>
  for +fn: Nat
  for +sem: L.Sem
  for +vs: L.Val
  for +p: Nat
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +heq: {Nat.is_eq(f, fn) == eqb : Bool}
  for +hkeep: {r_nat_in(needed, f) == keep : Bool}
  for +hin: {r_nat_in(needed, fn) == True{} : Bool}
  for ih_same: {L.as_bool(L.maybe_guard_eval(L.guard_lookup(r_build_guards(rest, needed, taken), fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))) == L.as_bool(L.maybe_def_eval(L.def_lookup(rest, fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, ce, L.VNil{})))) : Bool}
  for ih_ext: {L.as_bool(L.maybe_guard_eval(L.guard_lookup(r_build_guards(rest, needed, r_fresh_fits_name(taken, nm) <> taken), fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))) == L.as_bool(L.maybe_def_eval(L.def_lookup(rest, fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, ce, L.VNil{})))) : Bool}
  {L.as_bool(L.maybe_guard_eval(L.guard_lookup(Bool.pick(List<&2, P.GuardDef>, r_nat_in(needed, f), P.GuardDef{f, r_fresh_fits_name(taken, nm), r_fits_expr(bd, needed)} <> r_build_guards(rest, needed, r_fresh_fits_name(taken, nm) <> taken), r_build_guards(rest, needed, taken)), fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{}))))
    == L.as_bool(L.maybe_def_eval(Bool.pick(Maybe<&2, P.Def>, Nat.is_eq(f, fn), Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, ce, L.VNil{})))) : Bool}

def build_guards_lookup.step(eqb, keep, f, nm, bd, rest, needed, taken, fn, sem, vs, p, prog, guards, heq, hkeep, hin, ih_same, ih_ext):
  match eqb keep:
    case True{} True{}:
      %Equal.sym(Bool, r_nat_in(needed, f), True{}, hkeep) : {L.as_bool(L.maybe_guard_eval(L.guard_lookup(Bool.pick(List<&2, P.GuardDef>, _, P.GuardDef{f, r_fresh_fits_name(taken, nm), r_fits_expr(bd, needed)} <> r_build_guards(rest, needed, r_fresh_fits_name(taken, nm) <> taken), r_build_guards(rest, needed, taken)), fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))) == L.as_bool(L.maybe_def_eval(Bool.pick(Maybe<&2, P.Def>, Nat.is_eq(f, fn), Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, ce, L.VNil{})))) : Bool}
      %Equal.sym(Bool, Nat.is_eq(f, fn), True{}, heq) : {L.as_bool(L.maybe_guard_eval(Bool.pick(Maybe<&2, P.GuardDef>, _, Some{P.GuardDef{f, r_fresh_fits_name(taken, nm), r_fits_expr(bd, needed)}}, L.guard_lookup(r_build_guards(rest, needed, r_fresh_fits_name(taken, nm) <> taken), fn)), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))) == L.as_bool(L.maybe_def_eval(Bool.pick(Maybe<&2, P.Def>, _, Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, ce, L.VNil{})))) : Bool}
      {==}
    case True{} False{}:
      bool_absurd({L.as_bool(L.maybe_guard_eval(L.guard_lookup(Bool.pick(List<&2, P.GuardDef>, r_nat_in(needed, f), P.GuardDef{f, r_fresh_fits_name(taken, nm), r_fits_expr(bd, needed)} <> r_build_guards(rest, needed, r_fresh_fits_name(taken, nm) <> taken), r_build_guards(rest, needed, taken)), fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))) == L.as_bool(L.maybe_def_eval(Bool.pick(Maybe<&2, P.Def>, Nat.is_eq(f, fn), Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, ce, L.VNil{})))) : Bool},
        Equal.trans(Bool, True{}, r_nat_in(needed, f), False{},
          Equal.sym(Bool, r_nat_in(needed, f), True{},
            rewrite(Nat, fn, f, n => {r_nat_in(needed, n) == True{} : Bool}, Equal.sym(Nat, f, fn, nat_eq_to_eq(f, fn, heq)), hin)),
          hkeep))
    case False{} True{}:
      %Equal.sym(Bool, r_nat_in(needed, f), True{}, hkeep) : {L.as_bool(L.maybe_guard_eval(L.guard_lookup(Bool.pick(List<&2, P.GuardDef>, _, P.GuardDef{f, r_fresh_fits_name(taken, nm), r_fits_expr(bd, needed)} <> r_build_guards(rest, needed, r_fresh_fits_name(taken, nm) <> taken), r_build_guards(rest, needed, taken)), fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))) == L.as_bool(L.maybe_def_eval(Bool.pick(Maybe<&2, P.Def>, Nat.is_eq(f, fn), Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, ce, L.VNil{})))) : Bool}
      %Equal.sym(Bool, Nat.is_eq(f, fn), False{}, heq) : {L.as_bool(L.maybe_guard_eval(Bool.pick(Maybe<&2, P.GuardDef>, _, Some{P.GuardDef{f, r_fresh_fits_name(taken, nm), r_fits_expr(bd, needed)}}, L.guard_lookup(r_build_guards(rest, needed, r_fresh_fits_name(taken, nm) <> taken), fn)), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))) == L.as_bool(L.maybe_def_eval(Bool.pick(Maybe<&2, P.Def>, _, Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, ce, L.VNil{})))) : Bool}
      ih_ext
    case False{} False{}:
      %Equal.sym(Bool, r_nat_in(needed, f), False{}, hkeep) : {L.as_bool(L.maybe_guard_eval(L.guard_lookup(Bool.pick(List<&2, P.GuardDef>, _, P.GuardDef{f, r_fresh_fits_name(taken, nm), r_fits_expr(bd, needed)} <> r_build_guards(rest, needed, r_fresh_fits_name(taken, nm) <> taken), r_build_guards(rest, needed, taken)), fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))) == L.as_bool(L.maybe_def_eval(Bool.pick(Maybe<&2, P.Def>, Nat.is_eq(f, fn), Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, ce, L.VNil{})))) : Bool}
      %Equal.sym(Bool, Nat.is_eq(f, fn), False{}, heq) : {L.as_bool(L.maybe_guard_eval(L.guard_lookup(r_build_guards(rest, needed, taken), fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))) == L.as_bool(L.maybe_def_eval(Bool.pick(Maybe<&2, P.Def>, _, Some{P.Def{f, nm, bd}}, L.def_lookup(rest, fn)), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, ce, L.VNil{})))) : Bool}
      ih_same

law build_guards_lookup:
  for +ds: List<&2, P.Def>
  for +needed: List<&2, Nat>
  for +taken: List<&2, String>
  for +fn: Nat
  for +sem: L.Sem
  for +vs: L.Val
  for +p: Nat
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +hin: {r_nat_in(needed, fn) == True{} : Bool}
  {L.as_bool(L.maybe_guard_eval(L.guard_lookup(r_build_guards(ds, needed, taken), fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{}))))
    == L.as_bool(L.maybe_def_eval(L.def_lookup(ds, fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, ce, L.VNil{})))) : Bool}

def build_guards_lookup(ds, needed, taken, fn, sem, vs, p, prog, guards, hin):
  match ds:
    case Nil{}:
      {==}
    case P.Def{+f, +nm, +bd} <> +rest:
      %Equal.sym(List<&2, P.GuardDef>, r_build_guards(P.Def{f, nm, bd} <> rest, needed, taken), Bool.pick(List<&2, P.GuardDef>, r_nat_in(needed, f), P.GuardDef{f, r_fresh_fits_name(taken, nm), r_fits_expr(bd, needed)} <> r_build_guards(rest, needed, r_fresh_fits_name(taken, nm) <> taken), r_build_guards(rest, needed, taken)), build_guards_cons(f, nm, bd, rest, needed, taken)) : {L.as_bool(L.maybe_guard_eval(L.guard_lookup(_, fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))) == L.as_bool(L.maybe_def_eval(L.def_lookup(P.Def{f, nm, bd} <> rest, fn), sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, ce, L.VNil{})))) : Bool}
      build_guards_lookup.step(Nat.is_eq(f, fn), r_nat_in(needed, f), f, nm, bd, rest, needed, taken, fn, sem, vs, p, prog, guards, {==}, {==}, hin,
        build_guards_lookup(rest, needed, taken, fn, sem, vs, p, prog, guards, hin),
        build_guards_lookup(rest, needed, r_fresh_fits_name(taken, nm) <> taken, fn, sem, vs, p, prog, guards, hin))

law maybe_def_eval_safe:
  for m: Maybe<&2, P.Def>
  for +p: Nat
  for +prog: List<&2, P.Def>
  for +taken: List<&2, String>
  for +sem: L.Sem
  for +fn: Nat
  for +vs: L.Val
  for +hm: {L.def_lookup(prog, fn) == m : Maybe<&2, P.Def>}
  for +hpsrc: {L.prog_is_source(prog) == True{} : Bool}
  for ih: @+body: P.Expr -> {L.is_source(body) == True{} : Bool} -> {L.as_bool(L.res_val(L.eval_go(p, r_fits_expr(body, r_compute_needed(prog)), prog, r_derive_preconditions(prog, taken), sem, L.sem_call_env(sem, fn, vs), L.VNil{}))) == L.exec_safe_go(p, body, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}) : Bool}
  {L.as_bool(L.maybe_def_eval(m, sem, fn, vs, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, r_compute_needed(prog)), prog, r_derive_preconditions(prog, taken), sem, ce, L.VNil{}))))
    == L.maybe_def_safe(m, sem, fn, vs, body => ce => L.exec_safe_go(p, body, prog, sem, ce, L.VNil{})) : Bool}

def maybe_def_eval_safe(m, p, prog, taken, sem, fn, vs, hm, hpsrc, ih):
  match m:
    case None{}:
      {==}
    case Some{P.Def{+f2, +nm2, +bd2}}:
      ih(bd2, def_lookup_is_source(prog, fn, f2, nm2, bd2, hpsrc, hm))

law fits_go_exact.call:
  for hit: Bool
  for +p: Nat
  for +id: Nat
  for +fn: Nat
  for +args: P.Expr
  for +prog: List<&2, P.Def>
  for +taken: List<&2, String>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hhit: {r_nat_in(r_compute_needed(prog), fn) == hit : Bool}
  for +hpsrc: {L.prog_is_source(prog) == True{} : Bool}
  for +hargs_src: {L.is_source_kind(args, L.KSeq{}) == True{} : Bool}
  for ih: @+body: P.Expr -> {L.is_source(body) == True{} : Bool} -> {L.as_bool(L.res_val(L.eval_go(p, r_fits_expr(body, r_compute_needed(prog)), prog, r_derive_preconditions(prog, taken), sem, L.sem_call_env(sem, fn, L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))), L.VNil{}))) == L.exec_safe_go(p, body, prog, sem, L.sem_call_env(sem, fn, L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))), L.VNil{}) : Bool}
  {L.as_bool(L.res_val(L.eval_go(1n+p, Bool.pick(P.Expr, r_nat_in(r_compute_needed(prog), fn), P.DerivedCall{id, fn, args}, P.BoolVal{True{}}), prog, r_derive_preconditions(prog, taken), sem, env, scrut)))
    == L.maybe_def_safe(L.def_lookup(prog, fn), sem, fn, L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut)), body => ce => L.exec_safe_go(p, body, prog, sem, ce, L.VNil{})) : Bool}

def fits_go_exact.call(hit, p, id, fn, args, prog, taken, sem, env, scrut, hhit, hpsrc, hargs_src, ih):
  match hit:
    case True{}:
      +guards = r_derive_preconditions(prog, taken)
      +vs2 = L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))
      +ha = eval_go_ignores_guards(1n+p, args, L.KSeq{}, prog, guards, sem, env, scrut, hpsrc, hargs_src)
      +hvs = Equal.cong(L.EvalRes, L.Val, r => L.res_val(r), L.eval_go(1n+p, args, prog, guards, sem, env, scrut), L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut), ha)
      %Equal.sym(Bool, r_nat_in(r_compute_needed(prog), fn), True{}, hhit) : {L.as_bool(L.res_val(L.eval_go(1n+p, Bool.pick(P.Expr, _, P.DerivedCall{id, fn, args}, P.BoolVal{True{}}), prog, guards, sem, env, scrut))) == L.maybe_def_safe(L.def_lookup(prog, fn), sem, fn, vs2, body => ce => L.exec_safe_go(p, body, prog, sem, ce, L.VNil{})) : Bool}
      %Equal.sym(L.Val, L.res_val(L.eval_go(1n+p, args, prog, guards, sem, env, scrut)), vs2, hvs) : {L.as_bool(L.maybe_guard_eval(L.guard_lookup(guards, fn), sem, fn, _, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))) == L.maybe_def_safe(L.def_lookup(prog, fn), sem, fn, vs2, body => ce => L.exec_safe_go(p, body, prog, sem, ce, L.VNil{})) : Bool}
      Equal.trans(Bool,
        L.as_bool(L.maybe_guard_eval(L.guard_lookup(guards, fn), sem, fn, vs2, body => ce => L.res_val(L.eval_go(p, body, prog, guards, sem, ce, L.VNil{})))),
        L.as_bool(L.maybe_def_eval(L.def_lookup(prog, fn), sem, fn, vs2, body => ce => L.res_val(L.eval_go(p, r_fits_expr(body, r_compute_needed(prog)), prog, guards, sem, ce, L.VNil{})))),
        L.maybe_def_safe(L.def_lookup(prog, fn), sem, fn, vs2, body => ce => L.exec_safe_go(p, body, prog, sem, ce, L.VNil{})),
        build_guards_lookup(prog, r_compute_needed(prog), taken, fn, sem, vs2, p, prog, guards, hhit),
        maybe_def_eval_safe(L.def_lookup(prog, fn), p, prog, taken, sem, fn, vs2, {==}, hpsrc, ih))
    case False{}:
      +guards = r_derive_preconditions(prog, taken)
      +vs2 = L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))
      %Equal.sym(Bool, r_nat_in(r_compute_needed(prog), fn), False{}, hhit) : {L.as_bool(L.res_val(L.eval_go(1n+p, Bool.pick(P.Expr, _, P.DerivedCall{id, fn, args}, P.BoolVal{True{}}), prog, guards, sem, env, scrut))) == L.maybe_def_safe(L.def_lookup(prog, fn), sem, fn, vs2, body => ce => L.exec_safe_go(p, body, prog, sem, ce, L.VNil{})) : Bool}
      Equal.sym(Bool,
        L.maybe_def_safe(L.def_lookup(prog, fn), sem, fn, vs2, body => ce => L.exec_safe_go(p, body, prog, sem, ce, L.VNil{})),
        True{},
        expr_needs_false_safe.call(p, prog, sem, fn, vs2, L.def_lookup(prog, fn), {==}, hhit,
          body => hbn => expr_needs_false_safe(p, body, prog, sem, L.sem_call_env(sem, fn, vs2), L.VNil{}, hbn)))

law fits_go_exact.call0:
  for hit: Bool
  for +id: Nat
  for +fn: Nat
  for +args: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.as_bool(L.res_val(L.eval_go(0n, Bool.pick(P.Expr, hit, P.DerivedCall{id, fn, args}, P.BoolVal{True{}}), prog, guards, sem, env, scrut))) == True{} : Bool}

def fits_go_exact.call0(hit, id, fn, args, prog, guards, sem, env, scrut):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

law fits_go_exact.if:
  for both_true: Bool
  for +fuel: Nat
  for +id: Nat
  for +cond: P.Expr
  for +fy: P.Expr
  for +fn_br: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hbt: {Bool.and(P.is_true(fy), P.is_true(fn_br)) == both_true : Bool}
  for +hc: {L.eval_go(fuel, cond, prog, guards, sem, env, scrut) == L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut) : L.EvalRes}
  {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, Bool.and(P.is_true(fy), P.is_true(fn_br)), P.BoolVal{True{}}, P.If{id, cond, fy, fn_br}), prog, guards, sem, env, scrut)))
    == Bool.pick(Bool, L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut))),
         L.as_bool(L.res_val(L.eval_go(fuel, fy, prog, guards, sem, env, scrut))),
         L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))) : Bool}

def fits_go_exact.if(both_true, fuel, id, cond, fy, fn_br, prog, guards, sem, env, scrut, hbt, hc):
  match both_true:
    case True{}:
      +c = L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut)))
      +hy = is_true_eq(fy, and_fst(P.is_true(fy), P.is_true(fn_br), hbt))
      +hn = is_true_eq(fn_br, and_snd(P.is_true(fy), P.is_true(fn_br), hbt))
      %Equal.sym(Bool, Bool.and(P.is_true(fy), P.is_true(fn_br)), True{}, hbt) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, P.BoolVal{True{}}, P.If{id, cond, fy, fn_br}), prog, guards, sem, env, scrut))) == Bool.pick(Bool, c, L.as_bool(L.res_val(L.eval_go(fuel, fy, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, env, scrut), L.RVal{L.VBool{True{}}}, eval_bool_eq(fuel, True{}, prog, guards, sem, env, scrut)) : {L.as_bool(L.res_val(_)) == Bool.pick(Bool, c, L.as_bool(L.res_val(L.eval_go(fuel, fy, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(P.Expr, fy, P.BoolVal{True{}}, hy) : {True{} == Bool.pick(Bool, c, L.as_bool(L.res_val(L.eval_go(fuel, _, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, env, scrut), L.RVal{L.VBool{True{}}}, eval_bool_eq(fuel, True{}, prog, guards, sem, env, scrut)) : {True{} == Bool.pick(Bool, c, L.as_bool(L.res_val(_)), L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(P.Expr, fn_br, P.BoolVal{True{}}, hn) : {True{} == Bool.pick(Bool, c, True{}, L.as_bool(L.res_val(L.eval_go(fuel, _, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, env, scrut), L.RVal{L.VBool{True{}}}, eval_bool_eq(fuel, True{}, prog, guards, sem, env, scrut)) : {True{} == Bool.pick(Bool, c, True{}, L.as_bool(L.res_val(_))) : Bool}
      Equal.sym(Bool, Bool.pick(Bool, c, True{}, True{}), True{}, pick_same(Bool, c, True{}))
    case False{}:
      +c = L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut)))
      %Equal.sym(Bool, Bool.and(P.is_true(fy), P.is_true(fn_br)), False{}, hbt) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, P.BoolVal{True{}}, P.If{id, cond, fy, fn_br}), prog, guards, sem, env, scrut))) == Bool.pick(Bool, c, L.as_bool(L.res_val(L.eval_go(fuel, fy, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.If{id, cond, fy, fn_br}, prog, guards, sem, env, scrut), Bool.pick(L.EvalRes, L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, guards, sem, env, scrut))), L.eval_go(fuel, fy, prog, guards, sem, env, scrut), L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)), eval_if_eq(fuel, id, cond, fy, fn_br, prog, guards, sem, env, scrut)) : {L.as_bool(L.res_val(_)) == Bool.pick(Bool, c, L.as_bool(L.res_val(L.eval_go(fuel, fy, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, cond, prog, guards, sem, env, scrut), L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut), hc) : {L.as_bool(L.res_val(Bool.pick(L.EvalRes, L.as_bool(L.res_val(_)), L.eval_go(fuel, fy, prog, guards, sem, env, scrut), L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))) == Bool.pick(Bool, c, L.as_bool(L.res_val(L.eval_go(fuel, fy, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))) : Bool}
      as_bool_pick(c, L.eval_go(fuel, fy, prog, guards, sem, env, scrut), L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut))

law fits_go_exact.let:
  for bt: Bool
  for +fuel: Nat
  for +id: Nat
  for +var_id: Nat
  for +val: P.Expr
  for +fb: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hbt: {P.is_true(fb) == bt : Bool}
  for +hv: {L.eval_go(fuel, val, prog, guards, sem, env, scrut) == L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut) : L.EvalRes}
  {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, P.is_true(fb), P.BoolVal{True{}}, P.Let{id, var_id, val, fb}), prog, guards, sem, env, scrut)))
    == L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut))) : Bool}

def fits_go_exact.let(bt, fuel, id, var_id, val, fb, prog, guards, sem, env, scrut, hbt, hv):
  match bt:
    case True{}:
      %Equal.sym(Bool, P.is_true(fb), True{}, hbt) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, P.BoolVal{True{}}, P.Let{id, var_id, val, fb}), prog, guards, sem, env, scrut))) == L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, env, scrut), L.RVal{L.VBool{True{}}}, eval_bool_eq(fuel, True{}, prog, guards, sem, env, scrut)) : {L.as_bool(L.res_val(_)) == L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut))) : Bool}
      %Equal.sym(P.Expr, fb, P.BoolVal{True{}}, is_true_eq(fb, hbt)) : {True{} == L.as_bool(L.res_val(L.eval_go(fuel, _, prog, guards, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut), L.RVal{L.VBool{True{}}}, eval_bool_eq(fuel, True{}, prog, guards, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut)) : {True{} == L.as_bool(L.res_val(_)) : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, P.is_true(fb), False{}, hbt) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, P.BoolVal{True{}}, P.Let{id, var_id, val, fb}), prog, guards, sem, env, scrut))) == L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.Let{id, var_id, val, fb}, prog, guards, sem, env, scrut), L.eval_go(fuel, fb, prog, guards, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, guards, sem, env, scrut)), env}, scrut), eval_let_eq(fuel, id, var_id, val, fb, prog, guards, sem, env, scrut)) : {L.as_bool(L.res_val(_)) == L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, val, prog, guards, sem, env, scrut), L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut), hv) : {L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.EnvCons{var_id, L.res_val(_), env}, scrut))) == L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut))) : Bool}
      {==}

law fits_go_exact.parlet:
  for bt: Bool
  for +fuel: Nat
  for +id: Nat
  for +binds: P.Expr
  for +fb: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hbt: {P.is_true(fb) == bt : Bool}
  for +hbs: {L.eval_go(fuel, binds, prog, guards, sem, env, scrut) == L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut) : L.EvalRes}
  {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, P.is_true(fb), P.BoolVal{True{}}, P.ParLet{id, binds, fb}), prog, guards, sem, env, scrut)))
    == L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut))) : Bool}

def fits_go_exact.parlet(bt, fuel, id, binds, fb, prog, guards, sem, env, scrut, hbt, hbs):
  match bt:
    case True{}:
      %Equal.sym(Bool, P.is_true(fb), True{}, hbt) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, P.BoolVal{True{}}, P.ParLet{id, binds, fb}), prog, guards, sem, env, scrut))) == L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, env, scrut), L.RVal{L.VBool{True{}}}, eval_bool_eq(fuel, True{}, prog, guards, sem, env, scrut)) : {L.as_bool(L.res_val(_)) == L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut))) : Bool}
      %Equal.sym(P.Expr, fb, P.BoolVal{True{}}, is_true_eq(fb, hbt)) : {True{} == L.as_bool(L.res_val(L.eval_go(fuel, _, prog, guards, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut), L.RVal{L.VBool{True{}}}, eval_bool_eq(fuel, True{}, prog, guards, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut)) : {True{} == L.as_bool(L.res_val(_)) : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, P.is_true(fb), False{}, hbt) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, P.BoolVal{True{}}, P.ParLet{id, binds, fb}), prog, guards, sem, env, scrut))) == L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.ParLet{id, binds, fb}, prog, guards, sem, env, scrut), L.eval_go(fuel, fb, prog, guards, sem, L.res_env(L.eval_go(fuel, binds, prog, guards, sem, env, scrut)), scrut), eval_parlet_eq(fuel, id, binds, fb, prog, guards, sem, env, scrut)) : {L.as_bool(L.res_val(_)) == L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, binds, prog, guards, sem, env, scrut), L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut), hbs) : {L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.res_env(_), scrut))) == L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut))) : Bool}
      {==}

law fits_go_exact.match:
  for at: Bool
  for +fuel: Nat
  for +id: Nat
  for +s: P.Expr
  for +farms: P.Expr
  for +prog: List<&2, P.Def>
  for +guards: List<&2, P.GuardDef>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hat: {r_all_arms_true(farms) == at : Bool}
  for +hs: {L.eval_go(fuel, s, prog, guards, sem, env, scrut) == L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut) : L.EvalRes}
  {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, r_all_arms_true(farms), P.BoolVal{True{}}, P.Match{id, s, farms}), prog, guards, sem, env, scrut)))
    == L.as_bool(L.res_val(L.eval_go(fuel, farms, prog, guards, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))))) : Bool}

def fits_go_exact.match(at, fuel, id, s, farms, prog, guards, sem, env, scrut, hat, hs):
  match at:
    case True{}:
      %Equal.sym(Bool, r_all_arms_true(farms), True{}, hat) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, P.BoolVal{True{}}, P.Match{id, s, farms}), prog, guards, sem, env, scrut))) == L.as_bool(L.res_val(L.eval_go(fuel, farms, prog, guards, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, env, scrut), L.RVal{L.VBool{True{}}}, eval_bool_eq(fuel, True{}, prog, guards, sem, env, scrut)) : {L.as_bool(L.res_val(_)) == L.as_bool(L.res_val(L.eval_go(fuel, farms, prog, guards, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))))) : Bool}
      Equal.sym(Bool,
        L.as_bool(L.res_val(L.eval_go(fuel, farms, prog, guards, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))))),
        True{},
        all_arms_true_eval(fuel, farms, prog, guards, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut)), hat))
    case False{}:
      %Equal.sym(Bool, r_all_arms_true(farms), False{}, hat) : {L.as_bool(L.res_val(L.eval_go(fuel, Bool.pick(P.Expr, _, P.BoolVal{True{}}, P.Match{id, s, farms}), prog, guards, sem, env, scrut))) == L.as_bool(L.res_val(L.eval_go(fuel, farms, prog, guards, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, P.Match{id, s, farms}, prog, guards, sem, env, scrut), L.eval_go(fuel, farms, prog, guards, sem, env, L.res_val(L.eval_go(fuel, s, prog, guards, sem, env, scrut))), eval_match_eq(fuel, id, s, farms, prog, guards, sem, env, scrut)) : {L.as_bool(L.res_val(_)) == L.as_bool(L.res_val(L.eval_go(fuel, farms, prog, guards, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))))) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, s, prog, guards, sem, env, scrut), L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut), hs) : {L.as_bool(L.res_val(L.eval_go(fuel, farms, prog, guards, sem, env, L.res_val(_)))) == L.as_bool(L.res_val(L.eval_go(fuel, farms, prog, guards, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))))) : Bool}
      {==}

def is_karm(k: L.NodeKind) -> Bool:
  match k:
    case L.KArm{}:
      True{}
    case _:
      False{}

def the_expr(e: P.Expr) -> P.Expr:
  e

law fits_go_exact.call_spec:
  for +p: Nat
  for +id: Nat
  for +fn: Nat
  for +args: P.Expr
  for +prog: List<&2, P.Def>
  for +taken: List<&2, String>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hpsrc: {L.prog_is_source(prog) == True{} : Bool}
  for +hargs_src: {L.is_source_kind(args, L.KSeq{}) == True{} : Bool}
  for ih: @+body: P.Expr -> {L.is_source(body) == True{} : Bool} -> {L.as_bool(L.res_val(L.eval_go(p, r_fits_expr(body, r_compute_needed(prog)), prog, r_derive_preconditions(prog, taken), sem, L.sem_call_env(sem, fn, L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))), L.VNil{}))) == L.exec_safe_go(p, body, prog, sem, L.sem_call_env(sem, fn, L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))), L.VNil{}) : Bool}
  {L.as_bool(L.res_val(L.eval_go(1n+p, Bool.pick(P.Expr, r_nat_in(r_compute_needed(prog), fn), P.DerivedCall{id, fn, args}, P.BoolVal{True{}}), prog, r_derive_preconditions(prog, taken), sem, env, scrut)))
    == L.maybe_def_safe(L.def_lookup(prog, fn), sem, fn, L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut)), body => ce => L.exec_safe_go(p, body, prog, sem, ce, L.VNil{})) : Bool}

def fits_go_exact.call_spec(p, id, fn, args, prog, taken, sem, env, scrut, hpsrc, hargs_src, ih):
  fits_go_exact.call(r_nat_in(r_compute_needed(prog), fn), p, id, fn, args, prog, taken, sem, env, scrut, {==}, hpsrc, hargs_src, ih)

law fits_go_exact:
  for +fuel: Nat
  for +e: P.Expr
  for +k: L.NodeKind
  for +prog: List<&2, P.Def>
  for +taken: List<&2, String>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +tail: P.Expr
  for +hpsrc: {L.prog_is_source(prog) == True{} : Bool}
  for +hesrc: {L.is_source_kind(e, k) == True{} : Bool}
  {L.as_bool(L.res_val(L.eval_go(fuel, r_fits_go(e, r_compute_needed(prog), tail), prog, r_derive_preconditions(prog, taken), sem, env, scrut)))
    == Bool.pick(Bool, is_karm(k),
         L.exec_safe_go(fuel, e, prog, sem, env, scrut),
         Bool.and(L.exec_safe_go(fuel, e, prog, sem, env, scrut),
                  L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, r_derive_preconditions(prog, taken), sem, env, scrut))))) : Bool}

def fits_go_exact(fuel, e, k, prog, taken, sem, env, scrut, tail, hpsrc, hesrc):
  match fuel e k:
    case _ P.BoolVal{_} L.KExpr{}:
      {==}
    case _ P.NatVal{_} L.KExpr{}:
      {==}
    case _ P.Pow2{_} L.KExpr{}:
      {==}
    case _ P.Leaf{_} L.KExpr{}:
      {==}
    case _ P.Add{+id, +a, +b} L.KExpr{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +tv = L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, guards, sem, env, scrut)))
      +ha_src = and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +hb_src = and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +fa = r_fits_go(a, needed, P.BoolVal{True{}})
      +fb = r_fits_go(b, needed, P.BoolVal{True{}})
      +own = the_expr(P.Lt{P.Add{id, a, b}, P.Pow2{64n}})
      +sa = L.exec_safe_go(fuel, a, prog, sem, env, scrut)
      +sb = L.exec_safe_go(fuel, b, prog, sem, env, scrut)
      +ha = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), Bool.and(sa, True{}), sa,
        fits_go_exact(fuel, a, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, ha_src), and_true_r(sa))
      +hb = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), Bool.and(sb, True{}), sb,
        fits_go_exact(fuel, b, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, hb_src), and_true_r(sb))
      +hia = eval_go_ignores_guards(fuel, a, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, ha_src)
      +hib = eval_go_ignores_guards(fuel, b, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, hb_src)
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fa, P.combine_and(fb, P.combine_and(own, tail))), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fb, P.combine_and(own, tail)), prog, guards, sem, env, scrut)))), combine_and_eval(fuel, fa, P.combine_and(fb, P.combine_and(own, tail)), prog, guards, sem, env, scrut)) : {_ == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_add(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fb, P.combine_and(own, tail)), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(own, tail), prog, guards, sem, env, scrut)))), combine_and_eval(fuel, fb, P.combine_and(own, tail), prog, guards, sem, env, scrut)) : {Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), _) == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_add(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(own, tail), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, own, prog, guards, sem, env, scrut))), tv), combine_and_eval(fuel, own, tail, prog, guards, sem, env, scrut)) : {Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), _)) == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_add(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), sa, ha) : {Bool.and(_, Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, own, prog, guards, sem, env, scrut))), tv))) == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_add(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), sb, hb) : {Bool.and(sa, Bool.and(_, Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, own, prog, guards, sem, env, scrut))), tv))) == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_add(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, a, prog, guards, sem, env, scrut), L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut), hia) : {Bool.and(sa, Bool.and(sb, Bool.and(L.bin_lt(L.bin_add(L.as_nat(L.res_val(_)), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut)))), L.U64_LIMIT()), tv))) == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_add(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, b, prog, guards, sem, env, scrut), L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut), hib) : {Bool.and(sa, Bool.and(sb, Bool.and(L.bin_lt(L.bin_add(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(_))), L.U64_LIMIT()), tv))) == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_add(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      +ltv = L.bin_lt(L.bin_add(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT())
      Equal.trans(Bool, Bool.and(sa, Bool.and(sb, Bool.and(ltv, tv))), Bool.and(sa, Bool.and(Bool.and(sb, ltv), tv)), Bool.and(Bool.and(sa, Bool.and(sb, ltv)), tv),
        Equal.cong(Bool, Bool, x => Bool.and(sa, x), Bool.and(sb, Bool.and(ltv, tv)), Bool.and(Bool.and(sb, ltv), tv), Equal.sym(Bool, Bool.and(Bool.and(sb, ltv), tv), Bool.and(sb, Bool.and(ltv, tv)), and_assoc(sb, ltv, tv))),
        Equal.sym(Bool, Bool.and(Bool.and(sa, Bool.and(sb, ltv)), tv), Bool.and(sa, Bool.and(Bool.and(sb, ltv), tv)), and_assoc(sa, Bool.and(sb, ltv), tv)))
    case _ P.Mul{+id, +a, +b} L.KExpr{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +tv = L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, guards, sem, env, scrut)))
      +ha_src = and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +hb_src = and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +fa = r_fits_go(a, needed, P.BoolVal{True{}})
      +fb = r_fits_go(b, needed, P.BoolVal{True{}})
      +own = the_expr(P.Lt{P.Mul{id, a, b}, P.Pow2{64n}})
      +sa = L.exec_safe_go(fuel, a, prog, sem, env, scrut)
      +sb = L.exec_safe_go(fuel, b, prog, sem, env, scrut)
      +ha = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), Bool.and(sa, True{}), sa,
        fits_go_exact(fuel, a, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, ha_src), and_true_r(sa))
      +hb = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), Bool.and(sb, True{}), sb,
        fits_go_exact(fuel, b, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, hb_src), and_true_r(sb))
      +hia = eval_go_ignores_guards(fuel, a, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, ha_src)
      +hib = eval_go_ignores_guards(fuel, b, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, hb_src)
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fa, P.combine_and(fb, P.combine_and(own, tail))), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fb, P.combine_and(own, tail)), prog, guards, sem, env, scrut)))), combine_and_eval(fuel, fa, P.combine_and(fb, P.combine_and(own, tail)), prog, guards, sem, env, scrut)) : {_ == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_mul(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fb, P.combine_and(own, tail)), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(own, tail), prog, guards, sem, env, scrut)))), combine_and_eval(fuel, fb, P.combine_and(own, tail), prog, guards, sem, env, scrut)) : {Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), _) == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_mul(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(own, tail), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, own, prog, guards, sem, env, scrut))), tv), combine_and_eval(fuel, own, tail, prog, guards, sem, env, scrut)) : {Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), _)) == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_mul(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), sa, ha) : {Bool.and(_, Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, own, prog, guards, sem, env, scrut))), tv))) == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_mul(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), sb, hb) : {Bool.and(sa, Bool.and(_, Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, own, prog, guards, sem, env, scrut))), tv))) == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_mul(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, a, prog, guards, sem, env, scrut), L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut), hia) : {Bool.and(sa, Bool.and(sb, Bool.and(L.bin_lt(L.bin_mul(L.as_nat(L.res_val(_)), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, guards, sem, env, scrut)))), L.U64_LIMIT()), tv))) == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_mul(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      %Equal.sym(L.EvalRes, L.eval_go(fuel, b, prog, guards, sem, env, scrut), L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut), hib) : {Bool.and(sa, Bool.and(sb, Bool.and(L.bin_lt(L.bin_mul(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(_))), L.U64_LIMIT()), tv))) == Bool.and(Bool.and(sa, Bool.and(sb, L.bin_lt(L.bin_mul(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT()))), tv) : Bool}
      +ltv = L.bin_lt(L.bin_mul(L.as_nat(L.res_val(L.eval_go(fuel, a, prog, Nil{}, sem, env, scrut))), L.as_nat(L.res_val(L.eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))), L.U64_LIMIT())
      Equal.trans(Bool, Bool.and(sa, Bool.and(sb, Bool.and(ltv, tv))), Bool.and(sa, Bool.and(Bool.and(sb, ltv), tv)), Bool.and(Bool.and(sa, Bool.and(sb, ltv)), tv),
        Equal.cong(Bool, Bool, x => Bool.and(sa, x), Bool.and(sb, Bool.and(ltv, tv)), Bool.and(Bool.and(sb, ltv), tv), Equal.sym(Bool, Bool.and(Bool.and(sb, ltv), tv), Bool.and(sb, Bool.and(ltv, tv)), and_assoc(sb, ltv, tv))),
        Equal.sym(Bool, Bool.and(Bool.and(sa, Bool.and(sb, ltv)), tv), Bool.and(sa, Bool.and(Bool.and(sb, ltv), tv)), and_assoc(sa, Bool.and(sb, ltv), tv)))
    case _ P.Lt{+a, +b} L.KExpr{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +tv = L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, guards, sem, env, scrut)))
      +ha_src = and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +hb_src = and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +fa = r_fits_go(a, needed, P.BoolVal{True{}})
      +fb = r_fits_go(b, needed, P.BoolVal{True{}})
      +sa = L.exec_safe_go(fuel, a, prog, sem, env, scrut)
      +sb = L.exec_safe_go(fuel, b, prog, sem, env, scrut)
      +ha = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), Bool.and(sa, True{}), sa,
        fits_go_exact(fuel, a, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, ha_src), and_true_r(sa))
      +hb = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), Bool.and(sb, True{}), sb,
        fits_go_exact(fuel, b, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, hb_src), and_true_r(sb))
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fa, P.combine_and(fb, tail)), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fb, tail), prog, guards, sem, env, scrut)))), combine_and_eval(fuel, fa, P.combine_and(fb, tail), prog, guards, sem, env, scrut)) : {_ == Bool.and(Bool.and(sa, sb), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fb, tail), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), tv), combine_and_eval(fuel, fb, tail, prog, guards, sem, env, scrut)) : {Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), _) == Bool.and(Bool.and(sa, sb), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), sa, ha) : {Bool.and(_, Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), tv)) == Bool.and(Bool.and(sa, sb), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), sb, hb) : {Bool.and(sa, Bool.and(_, tv)) == Bool.and(Bool.and(sa, sb), tv) : Bool}
      Equal.sym(Bool, Bool.and(Bool.and(sa, sb), tv), Bool.and(sa, Bool.and(sb, tv)), and_assoc(sa, sb, tv))
    case _ P.And{+a, +b} L.KExpr{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +tv = L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, guards, sem, env, scrut)))
      +ha_src = and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +hb_src = and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +fa = r_fits_go(a, needed, P.BoolVal{True{}})
      +fb = r_fits_go(b, needed, P.BoolVal{True{}})
      +sa = L.exec_safe_go(fuel, a, prog, sem, env, scrut)
      +sb = L.exec_safe_go(fuel, b, prog, sem, env, scrut)
      +ha = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), Bool.and(sa, True{}), sa,
        fits_go_exact(fuel, a, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, ha_src), and_true_r(sa))
      +hb = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), Bool.and(sb, True{}), sb,
        fits_go_exact(fuel, b, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, hb_src), and_true_r(sb))
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fa, P.combine_and(fb, tail)), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fb, tail), prog, guards, sem, env, scrut)))), combine_and_eval(fuel, fa, P.combine_and(fb, tail), prog, guards, sem, env, scrut)) : {_ == Bool.and(Bool.and(sa, sb), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fb, tail), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), tv), combine_and_eval(fuel, fb, tail, prog, guards, sem, env, scrut)) : {Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), _) == Bool.and(Bool.and(sa, sb), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fa, prog, guards, sem, env, scrut))), sa, ha) : {Bool.and(_, Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), tv)) == Bool.and(Bool.and(sa, sb), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env, scrut))), sb, hb) : {Bool.and(sa, Bool.and(_, tv)) == Bool.and(Bool.and(sa, sb), tv) : Bool}
      Equal.sym(Bool, Bool.and(Bool.and(sa, sb), tv), Bool.and(sa, Bool.and(sb, tv)), and_assoc(sa, sb, tv))
    case _ P.OpApp{_, +args} L.KExpr{}:
      fits_go_exact(fuel, args, L.KSeq{}, prog, taken, sem, env, scrut, tail, hpsrc, hesrc)
    case 0n P.Call{+id, +fn, +args} L.KExpr{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +tv = L.as_bool(L.res_val(L.eval_go(0n, tail, prog, guards, sem, env, scrut)))
      +own = Bool.pick(P.Expr, r_nat_in(needed, fn), P.DerivedCall{id, fn, args}, P.BoolVal{True{}})
      +sargs = L.exec_safe_go(0n, args, prog, sem, env, scrut)
      +hargs = fits_go_exact(0n, args, L.KSeq{}, prog, taken, sem, env, scrut, P.combine_and(own, tail), hpsrc, hesrc)
      +hcomb = combine_and_eval(0n, own, tail, prog, guards, sem, env, scrut)
      +hown = fits_go_exact.call0(r_nat_in(needed, fn), id, fn, args, prog, guards, sem, env, scrut)
      Equal.trans(Bool,
        L.as_bool(L.res_val(L.eval_go(0n, r_fits_go(args, needed, P.combine_and(own, tail)), prog, guards, sem, env, scrut))),
        Bool.and(sargs, L.as_bool(L.res_val(L.eval_go(0n, P.combine_and(own, tail), prog, guards, sem, env, scrut)))),
        Bool.and(sargs, tv),
        hargs,
        Equal.cong(Bool, Bool, x => Bool.and(sargs, x),
          L.as_bool(L.res_val(L.eval_go(0n, P.combine_and(own, tail), prog, guards, sem, env, scrut))), tv,
          Equal.trans(Bool,
            L.as_bool(L.res_val(L.eval_go(0n, P.combine_and(own, tail), prog, guards, sem, env, scrut))),
            Bool.and(L.as_bool(L.res_val(L.eval_go(0n, own, prog, guards, sem, env, scrut))), tv),
            tv,
            hcomb,
            Equal.cong(Bool, Bool, x => Bool.and(x, tv), L.as_bool(L.res_val(L.eval_go(0n, own, prog, guards, sem, env, scrut))), True{}, hown))))
    case 1n+p P.Call{+id, +fn, +args} L.KExpr{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +tv = L.as_bool(L.res_val(L.eval_go(1n+p, tail, prog, guards, sem, env, scrut)))
      +own = Bool.pick(P.Expr, r_nat_in(needed, fn), P.DerivedCall{id, fn, args}, P.BoolVal{True{}})
      +sargs = L.exec_safe_go(1n+p, args, prog, sem, env, scrut)
      +vs2 = L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))
      +sc = L.maybe_def_safe(L.def_lookup(prog, fn), sem, fn, vs2, body => ce => L.exec_safe_go(p, body, prog, sem, ce, L.VNil{}))
      +hargs = fits_go_exact(1n+p, args, L.KSeq{}, prog, taken, sem, env, scrut, P.combine_and(own, tail), hpsrc, hesrc)
      +hcomb = combine_and_eval(1n+p, own, tail, prog, guards, sem, env, scrut)
      +hown = fits_go_exact.call_spec(p, id, fn, args, prog, taken, sem, env, scrut, hpsrc, hesrc,
        body => hbs => Equal.trans(Bool,
          L.as_bool(L.res_val(L.eval_go(p, r_fits_expr(body, needed), prog, guards, sem, L.sem_call_env(sem, fn, vs2), L.VNil{}))),
          Bool.and(L.exec_safe_go(p, body, prog, sem, L.sem_call_env(sem, fn, vs2), L.VNil{}), L.as_bool(L.res_val(L.eval_go(p, P.BoolVal{True{}}, prog, guards, sem, L.sem_call_env(sem, fn, vs2), L.VNil{})))),
          L.exec_safe_go(p, body, prog, sem, L.sem_call_env(sem, fn, vs2), L.VNil{}),
          fits_go_exact(p, body, L.KExpr{}, prog, taken, sem, L.sem_call_env(sem, fn, vs2), L.VNil{}, P.BoolVal{True{}}, hpsrc, hbs),
          Equal.trans(Bool,
            Bool.and(L.exec_safe_go(p, body, prog, sem, L.sem_call_env(sem, fn, vs2), L.VNil{}), L.as_bool(L.res_val(L.eval_go(p, P.BoolVal{True{}}, prog, guards, sem, L.sem_call_env(sem, fn, vs2), L.VNil{})))),
            Bool.and(L.exec_safe_go(p, body, prog, sem, L.sem_call_env(sem, fn, vs2), L.VNil{}), True{}),
            L.exec_safe_go(p, body, prog, sem, L.sem_call_env(sem, fn, vs2), L.VNil{}),
            Equal.cong(L.EvalRes, Bool, r => Bool.and(L.exec_safe_go(p, body, prog, sem, L.sem_call_env(sem, fn, vs2), L.VNil{}), L.as_bool(L.res_val(r))),
              L.eval_go(p, P.BoolVal{True{}}, prog, guards, sem, L.sem_call_env(sem, fn, vs2), L.VNil{}),
              L.RVal{L.VBool{True{}}},
              eval_bool_eq(p, True{}, prog, guards, sem, L.sem_call_env(sem, fn, vs2), L.VNil{})),
            and_true_r(L.exec_safe_go(p, body, prog, sem, L.sem_call_env(sem, fn, vs2), L.VNil{})))))
      Equal.trans(Bool,
        L.as_bool(L.res_val(L.eval_go(1n+p, r_fits_go(args, needed, P.combine_and(own, tail)), prog, guards, sem, env, scrut))),
        Bool.and(sargs, Bool.and(sc, tv)),
        Bool.and(Bool.and(sargs, sc), tv),
        Equal.trans(Bool,
          L.as_bool(L.res_val(L.eval_go(1n+p, r_fits_go(args, needed, P.combine_and(own, tail)), prog, guards, sem, env, scrut))),
          Bool.and(sargs, L.as_bool(L.res_val(L.eval_go(1n+p, P.combine_and(own, tail), prog, guards, sem, env, scrut)))),
          Bool.and(sargs, Bool.and(sc, tv)),
          hargs,
          Equal.cong(Bool, Bool, x => Bool.and(sargs, x),
            L.as_bool(L.res_val(L.eval_go(1n+p, P.combine_and(own, tail), prog, guards, sem, env, scrut))),
            Bool.and(sc, tv),
            Equal.trans(Bool,
              L.as_bool(L.res_val(L.eval_go(1n+p, P.combine_and(own, tail), prog, guards, sem, env, scrut))),
              Bool.and(L.as_bool(L.res_val(L.eval_go(1n+p, own, prog, guards, sem, env, scrut))), tv),
              Bool.and(sc, tv),
              hcomb,
              Equal.cong(Bool, Bool, x => Bool.and(x, tv), L.as_bool(L.res_val(L.eval_go(1n+p, own, prog, guards, sem, env, scrut))), sc, hown)))),
        Equal.sym(Bool, Bool.and(Bool.and(sargs, sc), tv), Bool.and(sargs, Bool.and(sc, tv)), and_assoc(sargs, sc, tv)))
    case _ P.Impossible{_} L.KExpr{}:
      combine_and_eval(fuel, P.BoolVal{False{}}, tail, prog, r_derive_preconditions(prog, taken), sem, env, scrut)
    case _ P.If{+id, +cond, +yes, +no} L.KExpr{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +tv = L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, guards, sem, env, scrut)))
      +hc_src = and_fst(L.is_source_kind(cond, L.KExpr{}), Bool.and(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{})), hesrc)
      +hyn_src = and_snd(L.is_source_kind(cond, L.KExpr{}), Bool.and(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{})), hesrc)
      +hy_src = and_fst(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{}), hyn_src)
      +hn_src = and_snd(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{}), hyn_src)
      +fc = r_fits_go(cond, needed, P.BoolVal{True{}})
      +fy = r_fits_go(yes, needed, P.BoolVal{True{}})
      +fn_br = r_fits_go(no, needed, P.BoolVal{True{}})
      +br = Bool.pick(P.Expr, Bool.and(P.is_true(fy), P.is_true(fn_br)), P.BoolVal{True{}}, P.If{id, cond, fy, fn_br})
      +sc = L.exec_safe_go(fuel, cond, prog, sem, env, scrut)
      +sy = L.exec_safe_go(fuel, yes, prog, sem, env, scrut)
      +sn = L.exec_safe_go(fuel, no, prog, sem, env, scrut)
      +c = L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut)))
      +hfc = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fc, prog, guards, sem, env, scrut))), Bool.and(sc, True{}), sc,
        fits_go_exact(fuel, cond, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, hc_src), and_true_r(sc))
      +hfy = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fy, prog, guards, sem, env, scrut))), Bool.and(sy, True{}), sy,
        fits_go_exact(fuel, yes, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, hy_src), and_true_r(sy))
      +hfn = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut))), Bool.and(sn, True{}), sn,
        fits_go_exact(fuel, no, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, hn_src), and_true_r(sn))
      +hbr = Equal.trans(Bool,
        L.as_bool(L.res_val(L.eval_go(fuel, br, prog, guards, sem, env, scrut))),
        Bool.pick(Bool, c, L.as_bool(L.res_val(L.eval_go(fuel, fy, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))),
        Bool.pick(Bool, c, sy, sn),
        fits_go_exact.if(Bool.and(P.is_true(fy), P.is_true(fn_br)), fuel, id, cond, fy, fn_br, prog, guards, sem, env, scrut, {==},
          eval_go_ignores_guards(fuel, cond, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, hc_src)),
        Equal.trans(Bool,
          Bool.pick(Bool, c, L.as_bool(L.res_val(L.eval_go(fuel, fy, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))),
          Bool.pick(Bool, c, sy, L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))),
          Bool.pick(Bool, c, sy, sn),
          Equal.cong(Bool, Bool, x => Bool.pick(Bool, c, x, L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut)))),
            L.as_bool(L.res_val(L.eval_go(fuel, fy, prog, guards, sem, env, scrut))), sy, hfy),
          Equal.cong(Bool, Bool, x => Bool.pick(Bool, c, sy, x),
            L.as_bool(L.res_val(L.eval_go(fuel, fn_br, prog, guards, sem, env, scrut))), sn, hfn)))
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fc, P.combine_and(br, tail)), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fc, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(br, tail), prog, guards, sem, env, scrut)))), combine_and_eval(fuel, fc, P.combine_and(br, tail), prog, guards, sem, env, scrut)) : {_ == Bool.and(Bool.and(sc, Bool.pick(Bool, c, sy, sn)), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(br, tail), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, br, prog, guards, sem, env, scrut))), tv), combine_and_eval(fuel, br, tail, prog, guards, sem, env, scrut)) : {Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fc, prog, guards, sem, env, scrut))), _) == Bool.and(Bool.and(sc, Bool.pick(Bool, c, sy, sn)), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fc, prog, guards, sem, env, scrut))), sc, hfc) : {Bool.and(_, Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, br, prog, guards, sem, env, scrut))), tv)) == Bool.and(Bool.and(sc, Bool.pick(Bool, c, sy, sn)), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, br, prog, guards, sem, env, scrut))), Bool.pick(Bool, c, sy, sn), hbr) : {Bool.and(sc, Bool.and(_, tv)) == Bool.and(Bool.and(sc, Bool.pick(Bool, c, sy, sn)), tv) : Bool}
      Equal.sym(Bool, Bool.and(Bool.and(sc, Bool.pick(Bool, c, sy, sn)), tv), Bool.and(sc, Bool.and(Bool.pick(Bool, c, sy, sn), tv)), and_assoc(sc, Bool.pick(Bool, c, sy, sn), tv))
    case _ P.Let{+id, +var_id, +val, +body} L.KExpr{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +tv = L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, guards, sem, env, scrut)))
      +hv_src = and_fst(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(body, L.KExpr{}), hesrc)
      +hb_src = and_snd(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(body, L.KExpr{}), hesrc)
      +fv = r_fits_go(val, needed, P.BoolVal{True{}})
      +fb = r_fits_go(body, needed, P.BoolVal{True{}})
      +bp = Bool.pick(P.Expr, P.is_true(fb), P.BoolVal{True{}}, P.Let{id, var_id, val, fb})
      +v = L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut))
      +sv = L.exec_safe_go(fuel, val, prog, sem, env, scrut)
      +sb = L.exec_safe_go(fuel, body, prog, sem, L.EnvCons{var_id, v, env}, scrut)
      +hfv = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fv, prog, guards, sem, env, scrut))), Bool.and(sv, True{}), sv,
        fits_go_exact(fuel, val, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, hv_src), and_true_r(sv))
      +hfb = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.EnvCons{var_id, v, env}, scrut))), Bool.and(sb, True{}), sb,
        fits_go_exact(fuel, body, L.KExpr{}, prog, taken, sem, L.EnvCons{var_id, v, env}, scrut, P.BoolVal{True{}}, hpsrc, hb_src), and_true_r(sb))
      +hbp = Equal.trans(Bool,
        L.as_bool(L.res_val(L.eval_go(fuel, bp, prog, guards, sem, env, scrut))),
        L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, L.EnvCons{var_id, v, env}, scrut))),
        sb,
        fits_go_exact.let(P.is_true(fb), fuel, id, var_id, val, fb, prog, guards, sem, env, scrut, {==},
          eval_go_ignores_guards(fuel, val, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, hv_src)),
        hfb)
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fv, P.combine_and(bp, tail)), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fv, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(bp, tail), prog, guards, sem, env, scrut)))), combine_and_eval(fuel, fv, P.combine_and(bp, tail), prog, guards, sem, env, scrut)) : {_ == Bool.and(Bool.and(sv, sb), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(bp, tail), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, bp, prog, guards, sem, env, scrut))), tv), combine_and_eval(fuel, bp, tail, prog, guards, sem, env, scrut)) : {Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fv, prog, guards, sem, env, scrut))), _) == Bool.and(Bool.and(sv, sb), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fv, prog, guards, sem, env, scrut))), sv, hfv) : {Bool.and(_, Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, bp, prog, guards, sem, env, scrut))), tv)) == Bool.and(Bool.and(sv, sb), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, bp, prog, guards, sem, env, scrut))), sb, hbp) : {Bool.and(sv, Bool.and(_, tv)) == Bool.and(Bool.and(sv, sb), tv) : Bool}
      Equal.sym(Bool, Bool.and(Bool.and(sv, sb), tv), Bool.and(sv, Bool.and(sb, tv)), and_assoc(sv, sb, tv))
    case _ P.ParLet{+id, +binds, +body} L.KExpr{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +tv = L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, guards, sem, env, scrut)))
      +hbs_src = and_fst(L.is_source_kind(binds, L.KBind{}), L.is_source_kind(body, L.KExpr{}), hesrc)
      +hb_src = and_snd(L.is_source_kind(binds, L.KBind{}), L.is_source_kind(body, L.KExpr{}), hesrc)
      +fb = r_fits_go(body, needed, P.BoolVal{True{}})
      +bp = Bool.pick(P.Expr, P.is_true(fb), P.BoolVal{True{}}, P.ParLet{id, binds, fb})
      +env2 = L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut))
      +sbs = L.exec_safe_go(fuel, binds, prog, sem, env, scrut)
      +sb = L.exec_safe_go(fuel, body, prog, sem, env2, scrut)
      +hfb = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env2, scrut))), Bool.and(sb, True{}), sb,
        fits_go_exact(fuel, body, L.KExpr{}, prog, taken, sem, env2, scrut, P.BoolVal{True{}}, hpsrc, hb_src), and_true_r(sb))
      +hbp = Equal.trans(Bool,
        L.as_bool(L.res_val(L.eval_go(fuel, bp, prog, guards, sem, env, scrut))),
        L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, env2, scrut))),
        sb,
        fits_go_exact.parlet(P.is_true(fb), fuel, id, binds, fb, prog, guards, sem, env, scrut, {==},
          eval_go_ignores_guards(fuel, binds, L.KBind{}, prog, guards, sem, env, scrut, hpsrc, hbs_src)),
        hfb)
      +hbinds = fits_go_exact(fuel, binds, L.KBind{}, prog, taken, sem, env, scrut, P.combine_and(bp, tail), hpsrc, hbs_src)
      +hcomb = combine_and_eval(fuel, bp, tail, prog, guards, sem, env, scrut)
      Equal.trans(Bool,
        L.as_bool(L.res_val(L.eval_go(fuel, r_fits_go(binds, needed, P.combine_and(bp, tail)), prog, guards, sem, env, scrut))),
        Bool.and(sbs, Bool.and(sb, tv)),
        Bool.and(Bool.and(sbs, sb), tv),
        Equal.trans(Bool,
          L.as_bool(L.res_val(L.eval_go(fuel, r_fits_go(binds, needed, P.combine_and(bp, tail)), prog, guards, sem, env, scrut))),
          Bool.and(sbs, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(bp, tail), prog, guards, sem, env, scrut)))),
          Bool.and(sbs, Bool.and(sb, tv)),
          hbinds,
          Equal.cong(Bool, Bool, x => Bool.and(sbs, x),
            L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(bp, tail), prog, guards, sem, env, scrut))),
            Bool.and(sb, tv),
            Equal.trans(Bool,
              L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(bp, tail), prog, guards, sem, env, scrut))),
              Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, bp, prog, guards, sem, env, scrut))), tv),
              Bool.and(sb, tv),
              hcomb,
              Equal.cong(Bool, Bool, x => Bool.and(x, tv), L.as_bool(L.res_val(L.eval_go(fuel, bp, prog, guards, sem, env, scrut))), sb, hbp)))),
        Equal.sym(Bool, Bool.and(Bool.and(sbs, sb), tv), Bool.and(sbs, Bool.and(sb, tv)), and_assoc(sbs, sb, tv)))
    case _ P.Match{+id, +s, +arms} L.KExpr{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +tv = L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, guards, sem, env, scrut)))
      +hs_src = and_fst(L.is_source_kind(s, L.KExpr{}), L.is_source_kind(arms, L.KArm{}), hesrc)
      +ha_src = and_snd(L.is_source_kind(s, L.KExpr{}), L.is_source_kind(arms, L.KArm{}), hesrc)
      +fs = r_fits_go(s, needed, P.BoolVal{True{}})
      +farms = r_fits_go(arms, needed, P.BoolVal{True{}})
      +ap = Bool.pick(P.Expr, r_all_arms_true(farms), P.BoolVal{True{}}, P.Match{id, s, farms})
      +sv = L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))
      +ss = L.exec_safe_go(fuel, s, prog, sem, env, scrut)
      +sa = L.exec_safe_go(fuel, arms, prog, sem, env, sv)
      +hfs = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fs, prog, guards, sem, env, scrut))), Bool.and(ss, True{}), ss,
        fits_go_exact(fuel, s, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, hs_src), and_true_r(ss))
      +hfa = fits_go_exact(fuel, arms, L.KArm{}, prog, taken, sem, env, sv, P.BoolVal{True{}}, hpsrc, ha_src)
      +hap = Equal.trans(Bool,
        L.as_bool(L.res_val(L.eval_go(fuel, ap, prog, guards, sem, env, scrut))),
        L.as_bool(L.res_val(L.eval_go(fuel, farms, prog, guards, sem, env, sv))),
        sa,
        fits_go_exact.match(r_all_arms_true(farms), fuel, id, s, farms, prog, guards, sem, env, scrut, {==},
          eval_go_ignores_guards(fuel, s, L.KExpr{}, prog, guards, sem, env, scrut, hpsrc, hs_src)),
        hfa)
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fs, P.combine_and(ap, tail)), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fs, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(ap, tail), prog, guards, sem, env, scrut)))), combine_and_eval(fuel, fs, P.combine_and(ap, tail), prog, guards, sem, env, scrut)) : {_ == Bool.and(Bool.and(ss, sa), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(ap, tail), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, ap, prog, guards, sem, env, scrut))), tv), combine_and_eval(fuel, ap, tail, prog, guards, sem, env, scrut)) : {Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fs, prog, guards, sem, env, scrut))), _) == Bool.and(Bool.and(ss, sa), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fs, prog, guards, sem, env, scrut))), ss, hfs) : {Bool.and(_, Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, ap, prog, guards, sem, env, scrut))), tv)) == Bool.and(Bool.and(ss, sa), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, ap, prog, guards, sem, env, scrut))), sa, hap) : {Bool.and(ss, Bool.and(_, tv)) == Bool.and(Bool.and(ss, sa), tv) : Bool}
      Equal.sym(Bool, Bool.and(Bool.and(ss, sa), tv), Bool.and(ss, Bool.and(sa, tv)), and_assoc(ss, sa, tv))
    case _ P.SeqNil{} L.KSeq{}:
      {==}
    case _ P.SeqCons{+h, +t} L.KSeq{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +tv = L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, guards, sem, env, scrut)))
      +hh_src = and_fst(L.is_source_kind(h, L.KExpr{}), L.is_source_kind(t, L.KSeq{}), hesrc)
      +ht_src = and_snd(L.is_source_kind(h, L.KExpr{}), L.is_source_kind(t, L.KSeq{}), hesrc)
      +fh = r_fits_go(h, needed, P.BoolVal{True{}})
      +ft = r_fits_go(t, needed, tail)
      +sh = L.exec_safe_go(fuel, h, prog, sem, env, scrut)
      +st = L.exec_safe_go(fuel, t, prog, sem, env, scrut)
      +hfh = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fh, prog, guards, sem, env, scrut))), Bool.and(sh, True{}), sh,
        fits_go_exact(fuel, h, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, hh_src), and_true_r(sh))
      +hft = fits_go_exact(fuel, t, L.KSeq{}, prog, taken, sem, env, scrut, tail, hpsrc, ht_src)
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fh, ft), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fh, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, ft, prog, guards, sem, env, scrut)))), combine_and_eval(fuel, fh, ft, prog, guards, sem, env, scrut)) : {_ == Bool.and(Bool.and(sh, st), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fh, prog, guards, sem, env, scrut))), sh, hfh) : {Bool.and(_, L.as_bool(L.res_val(L.eval_go(fuel, ft, prog, guards, sem, env, scrut)))) == Bool.and(Bool.and(sh, st), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, ft, prog, guards, sem, env, scrut))), Bool.and(st, tv), hft) : {Bool.and(sh, _) == Bool.and(Bool.and(sh, st), tv) : Bool}
      Equal.sym(Bool, Bool.and(Bool.and(sh, st), tv), Bool.and(sh, Bool.and(st, tv)), and_assoc(sh, st, tv))
    case _ P.BindNil{} L.KBind{}:
      {==}
    case _ P.BindCons{_, _, +val, +rest} L.KBind{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +tv = L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, guards, sem, env, scrut)))
      +hv_src = and_fst(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(rest, L.KBind{}), hesrc)
      +hr_src = and_snd(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(rest, L.KBind{}), hesrc)
      +fv = r_fits_go(val, needed, P.BoolVal{True{}})
      +fr = r_fits_go(rest, needed, tail)
      +sv = L.exec_safe_go(fuel, val, prog, sem, env, scrut)
      +sr = L.exec_safe_go(fuel, rest, prog, sem, env, scrut)
      +hfv = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fv, prog, guards, sem, env, scrut))), Bool.and(sv, True{}), sv,
        fits_go_exact(fuel, val, L.KExpr{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, hv_src), and_true_r(sv))
      +hfr = fits_go_exact(fuel, rest, L.KBind{}, prog, taken, sem, env, scrut, tail, hpsrc, hr_src)
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, P.combine_and(fv, fr), prog, guards, sem, env, scrut))), Bool.and(L.as_bool(L.res_val(L.eval_go(fuel, fv, prog, guards, sem, env, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, fr, prog, guards, sem, env, scrut)))), combine_and_eval(fuel, fv, fr, prog, guards, sem, env, scrut)) : {_ == Bool.and(Bool.and(sv, sr), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fv, prog, guards, sem, env, scrut))), sv, hfv) : {Bool.and(_, L.as_bool(L.res_val(L.eval_go(fuel, fr, prog, guards, sem, env, scrut)))) == Bool.and(Bool.and(sv, sr), tv) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fr, prog, guards, sem, env, scrut))), Bool.and(sr, tv), hfr) : {Bool.and(sv, _) == Bool.and(Bool.and(sv, sr), tv) : Bool}
      Equal.sym(Bool, Bool.and(Bool.and(sv, sr), tv), Bool.and(sv, Bool.and(sr, tv)), and_assoc(sv, sr, tv))
    case _ P.ArmNil{} L.KArm{}:
      {==}
    case _ P.ArmCons{+arm_id, +tag, +body, +rest} L.KArm{}:
      +needed = r_compute_needed(prog)
      +guards = r_derive_preconditions(prog, taken)
      +hb_src = and_fst(L.is_source_kind(body, L.KExpr{}), L.is_source_kind(rest, L.KArm{}), hesrc)
      +hr_src = and_snd(L.is_source_kind(body, L.KExpr{}), L.is_source_kind(rest, L.KArm{}), hesrc)
      +fb = r_fits_go(body, needed, P.BoolVal{True{}})
      +fr = r_fits_go(rest, needed, P.BoolVal{True{}})
      +aenv = L.sem_arm_env(sem, arm_id, scrut, env)
      +sb = L.exec_safe_go(fuel, body, prog, sem, aenv, scrut)
      +sr = L.exec_safe_go(fuel, rest, prog, sem, env, scrut)
      +m = L.arm_matches(tag, scrut)
      +hfb = Equal.trans(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, aenv, scrut))), Bool.and(sb, True{}), sb,
        fits_go_exact(fuel, body, L.KExpr{}, prog, taken, sem, aenv, scrut, P.BoolVal{True{}}, hpsrc, hb_src), and_true_r(sb))
      +hfr = fits_go_exact(fuel, rest, L.KArm{}, prog, taken, sem, env, scrut, P.BoolVal{True{}}, hpsrc, hr_src)
      %Equal.sym(Bool, L.as_bool(L.res_val(Bool.pick(L.EvalRes, m, L.eval_go(fuel, fb, prog, guards, sem, aenv, scrut), L.eval_go(fuel, fr, prog, guards, sem, env, scrut)))), Bool.pick(Bool, m, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, aenv, scrut))), L.as_bool(L.res_val(L.eval_go(fuel, fr, prog, guards, sem, env, scrut)))), as_bool_pick(m, L.eval_go(fuel, fb, prog, guards, sem, aenv, scrut), L.eval_go(fuel, fr, prog, guards, sem, env, scrut))) : {_ == Bool.pick(Bool, m, sb, sr) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fb, prog, guards, sem, aenv, scrut))), sb, hfb) : {Bool.pick(Bool, m, _, L.as_bool(L.res_val(L.eval_go(fuel, fr, prog, guards, sem, env, scrut)))) == Bool.pick(Bool, m, sb, sr) : Bool}
      %Equal.sym(Bool, L.as_bool(L.res_val(L.eval_go(fuel, fr, prog, guards, sem, env, scrut))), sr, hfr) : {Bool.pick(Bool, m, sb, _) == Bool.pick(Bool, m, sb, sr) : Bool}
      {==}
    case _ P.DerivedCall{id, fn, args} _:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, r_fits_go(P.DerivedCall{id, fn, args}, r_compute_needed(prog), tail), prog, r_derive_preconditions(prog, taken), sem, env, scrut))) == Bool.pick(Bool, is_karm(k), L.exec_safe_go(fuel, P.DerivedCall{id, fn, args}, prog, sem, env, scrut), Bool.and(L.exec_safe_go(fuel, P.DerivedCall{id, fn, args}, prog, sem, env, scrut), L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, r_derive_preconditions(prog, taken), sem, env, scrut))))) : Bool}, hesrc)
    case _ _ L.KExpr{}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, r_fits_go(e, r_compute_needed(prog), tail), prog, r_derive_preconditions(prog, taken), sem, env, scrut))) == Bool.pick(Bool, is_karm(L.KExpr{}), L.exec_safe_go(fuel, e, prog, sem, env, scrut), Bool.and(L.exec_safe_go(fuel, e, prog, sem, env, scrut), L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, r_derive_preconditions(prog, taken), sem, env, scrut))))) : Bool}, hesrc)
    case _ _ L.KSeq{}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, r_fits_go(e, r_compute_needed(prog), tail), prog, r_derive_preconditions(prog, taken), sem, env, scrut))) == Bool.pick(Bool, is_karm(L.KSeq{}), L.exec_safe_go(fuel, e, prog, sem, env, scrut), Bool.and(L.exec_safe_go(fuel, e, prog, sem, env, scrut), L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, r_derive_preconditions(prog, taken), sem, env, scrut))))) : Bool}, hesrc)
    case _ _ L.KBind{}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, r_fits_go(e, r_compute_needed(prog), tail), prog, r_derive_preconditions(prog, taken), sem, env, scrut))) == Bool.pick(Bool, is_karm(L.KBind{}), L.exec_safe_go(fuel, e, prog, sem, env, scrut), Bool.and(L.exec_safe_go(fuel, e, prog, sem, env, scrut), L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, r_derive_preconditions(prog, taken), sem, env, scrut))))) : Bool}, hesrc)
    case _ _ L.KArm{}:
      bool_absurd_ft({L.as_bool(L.res_val(L.eval_go(fuel, r_fits_go(e, r_compute_needed(prog), tail), prog, r_derive_preconditions(prog, taken), sem, env, scrut))) == Bool.pick(Bool, is_karm(L.KArm{}), L.exec_safe_go(fuel, e, prog, sem, env, scrut), Bool.and(L.exec_safe_go(fuel, e, prog, sem, env, scrut), L.as_bool(L.res_val(L.eval_go(fuel, tail, prog, r_derive_preconditions(prog, taken), sem, env, scrut))))) : Bool}, hesrc)

law r_fits_exact:
  for +fuel: Nat
  for +prog: List<&2, P.Def>
  for psrc: {L.prog_is_source(prog) == True{} : Bool}
  for +taken: List<&2, String>
  for +sem: L.Sem
  for +env: L.Env
  for +e: P.Expr
  for esrc: {L.is_source(e) == True{} : Bool}
  {L.as_bool(L.eval_expr(fuel, r_fits_expr(e, r_compute_needed(prog)), prog, r_derive_preconditions(prog, taken), sem, env)) == L.exec_safe(fuel, e, prog, sem, env) : Bool}

def r_fits_exact(fuel, prog, psrc, taken, sem, env, e, esrc):
  +guards = r_derive_preconditions(prog, taken)
  +se = L.exec_safe(fuel, e, prog, sem, env)
  Equal.trans(Bool,
    L.as_bool(L.eval_expr(fuel, r_fits_expr(e, r_compute_needed(prog)), prog, guards, sem, env)),
    Bool.and(se, L.as_bool(L.res_val(L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, env, L.VNil{})))),
    se,
    fits_go_exact(fuel, e, L.KExpr{}, prog, taken, sem, env, L.VNil{}, P.BoolVal{True{}}, psrc, esrc),
    Equal.trans(Bool,
      Bool.and(se, L.as_bool(L.res_val(L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, env, L.VNil{})))),
      Bool.and(se, True{}),
      se,
      Equal.cong(L.EvalRes, Bool, r => Bool.and(se, L.as_bool(L.res_val(r))),
        L.eval_go(fuel, P.BoolVal{True{}}, prog, guards, sem, env, L.VNil{}),
        L.RVal{L.VBool{True{}}},
        eval_bool_eq(fuel, True{}, prog, guards, sem, env, L.VNil{})),
      and_true_r(se)))


# ===========================================================================
# Section 3.5: Refinement of all_arms_zero and count_go (tail-recursive -> reference)
# ===========================================================================

law all_arms_zero_go_refines:
  for +arms: P.Expr
  for ok: Bool
  {P.all_arms_zero.go(arms, ok) == Bool.and(ok, r_all_arms_zero(arms)) : Bool}

def all_arms_zero_go_refines(arms, ok):
  match arms ok:
    case _ False{}:
      {==}
    case P.ArmNil{} True{}:
      {==}
    case P.ArmCons{_, _, +body, +rest} True{}:
      all_arms_zero_go_refines(rest, P.is_zero(body))
    case P.BoolVal{_} True{}:
      {==}
    case P.NatVal{_} True{}:
      {==}
    case P.Pow2{_} True{}:
      {==}
    case P.Leaf{_} True{}:
      {==}
    case P.Add{_, _, _} True{}:
      {==}
    case P.Mul{_, _, _} True{}:
      {==}
    case P.Lt{_, _} True{}:
      {==}
    case P.And{_, _} True{}:
      {==}
    case P.OpApp{_, _} True{}:
      {==}
    case P.Call{_, _, _} True{}:
      {==}
    case P.DerivedCall{_, _, _} True{}:
      {==}
    case P.Impossible{_} True{}:
      {==}
    case P.If{_, _, _, _} True{}:
      {==}
    case P.Let{_, _, _, _} True{}:
      {==}
    case P.ParLet{_, _, _} True{}:
      {==}
    case P.Match{_, _, _} True{}:
      {==}
    case P.SeqNil{} True{}:
      {==}
    case P.SeqCons{_, _} True{}:
      {==}
    case P.BindNil{} True{}:
      {==}
    case P.BindCons{_, _, _, _} True{}:
      {==}

law all_arms_zero_refines:
  for +arms: P.Expr
  {P.all_arms_zero(arms) == r_all_arms_zero(arms) : Bool}

def all_arms_zero_refines(arms):
  all_arms_zero_go_refines(arms, True{})

def wrap_count(k: L.NodeKind, acc: P.Expr, res: P.Expr) -> P.Expr:
  match k:
    case L.KExpr{}:
      res
    case L.KSeq{}:
      P.fold_add(acc, res)
    case L.KBind{}:
      P.fold_add(acc, res)
    case L.KArm{}:
      P.rev_arms(acc, res)

law count_go_refines:
  for +e: P.Expr
  for +k: L.NodeKind
  for +target: Nat
  for +tail: P.Expr
  for +acc: P.Expr
  for +hesrc: {L.is_source_kind(e, k) == True{} : Bool}
  {P.count_go(e, target, tail, acc) == wrap_count(k, acc, r_count_go(e, target, tail)) : P.Expr}

def count_go_refines(e, k, target, tail, acc, hesrc):
  match e k:
    case P.BoolVal{_} L.KExpr{}:
      {==}
    case P.NatVal{_} L.KExpr{}:
      {==}
    case P.Pow2{_} L.KExpr{}:
      {==}
    case P.Leaf{_} L.KExpr{}:
      {==}
    case P.Impossible{_} L.KExpr{}:
      {==}
    case P.Add{_, +a, +b} L.KExpr{}:
      +ha = count_go_refines(a, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      +hb = count_go_refines(b, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      %Equal.sym(P.Expr, P.count_go(a, target, P.NatVal{0n}, P.SeqNil{}), r_count_go(a, target, P.NatVal{0n}), ha) : {P.combine_add(_, P.combine_add(P.count_go(b, target, P.NatVal{0n}, P.SeqNil{}), tail)) == P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(r_count_go(b, target, P.NatVal{0n}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.count_go(b, target, P.NatVal{0n}, P.SeqNil{}), r_count_go(b, target, P.NatVal{0n}), hb) : {P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(_, tail)) == P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(r_count_go(b, target, P.NatVal{0n}), tail)) : P.Expr}
      {==}
    case P.Mul{_, +a, +b} L.KExpr{}:
      +ha = count_go_refines(a, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      +hb = count_go_refines(b, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      %Equal.sym(P.Expr, P.count_go(a, target, P.NatVal{0n}, P.SeqNil{}), r_count_go(a, target, P.NatVal{0n}), ha) : {P.combine_add(_, P.combine_add(P.count_go(b, target, P.NatVal{0n}, P.SeqNil{}), tail)) == P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(r_count_go(b, target, P.NatVal{0n}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.count_go(b, target, P.NatVal{0n}, P.SeqNil{}), r_count_go(b, target, P.NatVal{0n}), hb) : {P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(_, tail)) == P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(r_count_go(b, target, P.NatVal{0n}), tail)) : P.Expr}
      {==}
    case P.Lt{+a, +b} L.KExpr{}:
      +ha = count_go_refines(a, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      +hb = count_go_refines(b, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      %Equal.sym(P.Expr, P.count_go(a, target, P.NatVal{0n}, P.SeqNil{}), r_count_go(a, target, P.NatVal{0n}), ha) : {P.combine_add(_, P.combine_add(P.count_go(b, target, P.NatVal{0n}, P.SeqNil{}), tail)) == P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(r_count_go(b, target, P.NatVal{0n}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.count_go(b, target, P.NatVal{0n}, P.SeqNil{}), r_count_go(b, target, P.NatVal{0n}), hb) : {P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(_, tail)) == P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(r_count_go(b, target, P.NatVal{0n}), tail)) : P.Expr}
      {==}
    case P.And{+a, +b} L.KExpr{}:
      +ha = count_go_refines(a, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      +hb = count_go_refines(b, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      %Equal.sym(P.Expr, P.count_go(a, target, P.NatVal{0n}, P.SeqNil{}), r_count_go(a, target, P.NatVal{0n}), ha) : {P.combine_add(_, P.combine_add(P.count_go(b, target, P.NatVal{0n}, P.SeqNil{}), tail)) == P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(r_count_go(b, target, P.NatVal{0n}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.count_go(b, target, P.NatVal{0n}, P.SeqNil{}), r_count_go(b, target, P.NatVal{0n}), hb) : {P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(_, tail)) == P.combine_add(r_count_go(a, target, P.NatVal{0n}), P.combine_add(r_count_go(b, target, P.NatVal{0n}), tail)) : P.Expr}
      {==}
    case P.OpApp{_, +args} L.KExpr{}:
      count_go_refines(args, L.KSeq{}, target, tail, P.SeqNil{}, hesrc)
    case P.Call{+id, +fn, +args} L.KExpr{}:
      count_go_refines(args, L.KSeq{}, target, P.combine_add(Bool.pick(P.Expr, Nat.is_eq(fn, target), P.DerivedCall{id, fn, args}, P.NatVal{0n}), tail), P.SeqNil{}, hesrc)
    case P.If{+id, +cond, +yes, +no} L.KExpr{}:
      +hc_src = and_fst(L.is_source_kind(cond, L.KExpr{}), Bool.and(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{})), hesrc)
      +hyn_src = and_snd(L.is_source_kind(cond, L.KExpr{}), Bool.and(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{})), hesrc)
      +hc = count_go_refines(cond, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, hc_src)
      +hy = count_go_refines(yes, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_fst(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{}), hyn_src))
      +hn = count_go_refines(no, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_snd(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{}), hyn_src))
      +ry = r_count_go(yes, target, P.NatVal{0n})
      +rn = r_count_go(no, target, P.NatVal{0n})
      %Equal.sym(P.Expr, P.count_go(cond, target, P.NatVal{0n}, P.SeqNil{}), r_count_go(cond, target, P.NatVal{0n}), hc) : {P.combine_add(_, P.combine_add(Bool.pick(P.Expr, Bool.and(P.is_zero(P.count_go(yes, target, P.NatVal{0n}, P.SeqNil{})), P.is_zero(P.count_go(no, target, P.NatVal{0n}, P.SeqNil{}))), P.NatVal{0n}, P.If{id, cond, P.count_go(yes, target, P.NatVal{0n}, P.SeqNil{}), P.count_go(no, target, P.NatVal{0n}, P.SeqNil{})}), tail)) == P.combine_add(r_count_go(cond, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, Bool.and(P.is_zero(ry), P.is_zero(rn)), P.NatVal{0n}, P.If{id, cond, ry, rn}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.count_go(yes, target, P.NatVal{0n}, P.SeqNil{}), ry, hy) : {P.combine_add(r_count_go(cond, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, Bool.and(P.is_zero(_), P.is_zero(P.count_go(no, target, P.NatVal{0n}, P.SeqNil{}))), P.NatVal{0n}, P.If{id, cond, _, P.count_go(no, target, P.NatVal{0n}, P.SeqNil{})}), tail)) == P.combine_add(r_count_go(cond, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, Bool.and(P.is_zero(ry), P.is_zero(rn)), P.NatVal{0n}, P.If{id, cond, ry, rn}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.count_go(no, target, P.NatVal{0n}, P.SeqNil{}), rn, hn) : {P.combine_add(r_count_go(cond, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, Bool.and(P.is_zero(ry), P.is_zero(_)), P.NatVal{0n}, P.If{id, cond, ry, _}), tail)) == P.combine_add(r_count_go(cond, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, Bool.and(P.is_zero(ry), P.is_zero(rn)), P.NatVal{0n}, P.If{id, cond, ry, rn}), tail)) : P.Expr}
      {==}
    case P.Let{+id, +var_id, +val, +body} L.KExpr{}:
      +hv = count_go_refines(val, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_fst(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(body, L.KExpr{}), hesrc))
      +hb = count_go_refines(body, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_snd(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(body, L.KExpr{}), hesrc))
      +rb = r_count_go(body, target, P.NatVal{0n})
      %Equal.sym(P.Expr, P.count_go(val, target, P.NatVal{0n}, P.SeqNil{}), r_count_go(val, target, P.NatVal{0n}), hv) : {P.combine_add(_, P.combine_add(Bool.pick(P.Expr, P.is_zero(P.count_go(body, target, P.NatVal{0n}, P.SeqNil{})), P.NatVal{0n}, P.Let{id, var_id, val, P.count_go(body, target, P.NatVal{0n}, P.SeqNil{})}), tail)) == P.combine_add(r_count_go(val, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, P.is_zero(rb), P.NatVal{0n}, P.Let{id, var_id, val, rb}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.count_go(body, target, P.NatVal{0n}, P.SeqNil{}), rb, hb) : {P.combine_add(r_count_go(val, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, P.is_zero(_), P.NatVal{0n}, P.Let{id, var_id, val, _}), tail)) == P.combine_add(r_count_go(val, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, P.is_zero(rb), P.NatVal{0n}, P.Let{id, var_id, val, rb}), tail)) : P.Expr}
      {==}
    case P.ParLet{+id, +binds, +body} L.KExpr{}:
      +hb = count_go_refines(body, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_snd(L.is_source_kind(binds, L.KBind{}), L.is_source_kind(body, L.KExpr{}), hesrc))
      +rb = r_count_go(body, target, P.NatVal{0n})
      %Equal.sym(P.Expr, P.count_go(body, target, P.NatVal{0n}, P.SeqNil{}), rb, hb) : {P.count_go(binds, target, P.combine_add(Bool.pick(P.Expr, P.is_zero(_), P.NatVal{0n}, P.ParLet{id, binds, _}), tail), P.SeqNil{}) == r_count_go(binds, target, P.combine_add(Bool.pick(P.Expr, P.is_zero(rb), P.NatVal{0n}, P.ParLet{id, binds, rb}), tail)) : P.Expr}
      count_go_refines(binds, L.KBind{}, target, P.combine_add(Bool.pick(P.Expr, P.is_zero(rb), P.NatVal{0n}, P.ParLet{id, binds, rb}), tail), P.SeqNil{}, and_fst(L.is_source_kind(binds, L.KBind{}), L.is_source_kind(body, L.KExpr{}), hesrc))
    case P.Match{+id, +s, +arms} L.KExpr{}:
      +hs = count_go_refines(s, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_fst(L.is_source_kind(s, L.KExpr{}), L.is_source_kind(arms, L.KArm{}), hesrc))
      +ha = count_go_refines(arms, L.KArm{}, target, P.NatVal{0n}, P.ArmNil{}, and_snd(L.is_source_kind(s, L.KExpr{}), L.is_source_kind(arms, L.KArm{}), hesrc))
      +ra = r_count_go(arms, target, P.NatVal{0n})
      %Equal.sym(P.Expr, P.count_go(s, target, P.NatVal{0n}, P.SeqNil{}), r_count_go(s, target, P.NatVal{0n}), hs) : {P.combine_add(_, P.combine_add(Bool.pick(P.Expr, P.all_arms_zero(P.count_go(arms, target, P.NatVal{0n}, P.ArmNil{})), P.NatVal{0n}, P.Match{id, s, P.count_go(arms, target, P.NatVal{0n}, P.ArmNil{})}), tail)) == P.combine_add(r_count_go(s, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, r_all_arms_zero(ra), P.NatVal{0n}, P.Match{id, s, ra}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.count_go(arms, target, P.NatVal{0n}, P.ArmNil{}), ra, ha) : {P.combine_add(r_count_go(s, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, P.all_arms_zero(_), P.NatVal{0n}, P.Match{id, s, _}), tail)) == P.combine_add(r_count_go(s, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, r_all_arms_zero(ra), P.NatVal{0n}, P.Match{id, s, ra}), tail)) : P.Expr}
      %Equal.sym(Bool, P.all_arms_zero(ra), r_all_arms_zero(ra), all_arms_zero_refines(ra)) : {P.combine_add(r_count_go(s, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, _, P.NatVal{0n}, P.Match{id, s, ra}), tail)) == P.combine_add(r_count_go(s, target, P.NatVal{0n}), P.combine_add(Bool.pick(P.Expr, r_all_arms_zero(ra), P.NatVal{0n}, P.Match{id, s, ra}), tail)) : P.Expr}
      {==}
    case P.SeqNil{} L.KSeq{}:
      {==}
    case P.SeqCons{+h, +t} L.KSeq{}:
      +hh = count_go_refines(h, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_fst(L.is_source_kind(h, L.KExpr{}), L.is_source_kind(t, L.KSeq{}), hesrc))
      +rh = r_count_go(h, target, P.NatVal{0n})
      %Equal.sym(P.Expr, P.count_go(h, target, P.NatVal{0n}, P.SeqNil{}), rh, hh) : {P.count_go(t, target, tail, P.SeqCons{_, acc}) == P.fold_add(acc, P.combine_add(rh, r_count_go(t, target, tail))) : P.Expr}
      count_go_refines(t, L.KSeq{}, target, tail, P.SeqCons{rh, acc}, and_snd(L.is_source_kind(h, L.KExpr{}), L.is_source_kind(t, L.KSeq{}), hesrc))
    case P.BindNil{} L.KBind{}:
      {==}
    case P.BindCons{_, _, +val, +rest} L.KBind{}:
      +hv = count_go_refines(val, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_fst(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(rest, L.KBind{}), hesrc))
      +rv = r_count_go(val, target, P.NatVal{0n})
      %Equal.sym(P.Expr, P.count_go(val, target, P.NatVal{0n}, P.SeqNil{}), rv, hv) : {P.count_go(rest, target, tail, P.SeqCons{_, acc}) == P.fold_add(acc, P.combine_add(rv, r_count_go(rest, target, tail))) : P.Expr}
      count_go_refines(rest, L.KBind{}, target, tail, P.SeqCons{rv, acc}, and_snd(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(rest, L.KBind{}), hesrc))
    case P.ArmNil{} L.KArm{}:
      {==}
    case P.ArmCons{+aid, +tag, +bd, +rest} L.KArm{}:
      +hb = count_go_refines(bd, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, and_fst(L.is_source_kind(bd, L.KExpr{}), L.is_source_kind(rest, L.KArm{}), hesrc))
      +rb = r_count_go(bd, target, P.NatVal{0n})
      %Equal.sym(P.Expr, P.count_go(bd, target, P.NatVal{0n}, P.SeqNil{}), rb, hb) : {P.count_go(rest, target, P.NatVal{0n}, P.ArmCons{aid, tag, _, acc}) == P.rev_arms(acc, P.ArmCons{aid, tag, rb, r_count_go(rest, target, P.NatVal{0n})}) : P.Expr}
      count_go_refines(rest, L.KArm{}, target, P.NatVal{0n}, P.ArmCons{aid, tag, rb, acc}, and_snd(L.is_source_kind(bd, L.KExpr{}), L.is_source_kind(rest, L.KArm{}), hesrc))
    case P.DerivedCall{id, fn, args} _:
      bool_absurd_ft({P.count_go(P.DerivedCall{id, fn, args}, target, tail, acc) == wrap_count(k, acc, r_count_go(P.DerivedCall{id, fn, args}, target, tail)) : P.Expr}, hesrc)
    case _ L.KExpr{}:
      bool_absurd_ft({P.count_go(e, target, tail, acc) == wrap_count(L.KExpr{}, acc, r_count_go(e, target, tail)) : P.Expr}, hesrc)
    case _ L.KSeq{}:
      bool_absurd_ft({P.count_go(e, target, tail, acc) == wrap_count(L.KSeq{}, acc, r_count_go(e, target, tail)) : P.Expr}, hesrc)
    case _ L.KBind{}:
      bool_absurd_ft({P.count_go(e, target, tail, acc) == wrap_count(L.KBind{}, acc, r_count_go(e, target, tail)) : P.Expr}, hesrc)
    case _ L.KArm{}:
      bool_absurd_ft({P.count_go(e, target, tail, acc) == wrap_count(L.KArm{}, acc, r_count_go(e, target, tail)) : P.Expr}, hesrc)

law count_expr_refines:
  for +e: P.Expr
  for +target: Nat
  for +hesrc: {L.is_source(e) == True{} : Bool}
  {P.count_expr(e, target) == r_count_expr(e, target) : P.Expr}

def count_expr_refines(e, target, hesrc):
  count_go_refines(e, L.KExpr{}, target, P.NatVal{0n}, P.SeqNil{}, hesrc)

# ===========================================================================
# Section 4: Exactness and positivity of callCount
# ===========================================================================

law is_zero_eq:
  for +e: P.Expr
  for h: {P.is_zero(e) == True{} : Bool}
  {e == P.NatVal{0n} : P.Expr}

def is_zero_eq(e, h):
  match e:
    case P.NatVal{n}:
      match n:
        case 0n:
          {==}
        case 1n+p:
          bool_absurd_ft({P.NatVal{1n+p} == P.NatVal{0n} : P.Expr}, h)
    case P.BoolVal{b}:
      bool_absurd_ft({P.BoolVal{b} == P.NatVal{0n} : P.Expr}, h)
    case P.Pow2{k}:
      bool_absurd_ft({P.Pow2{k} == P.NatVal{0n} : P.Expr}, h)
    case P.Leaf{id}:
      bool_absurd_ft({P.Leaf{id} == P.NatVal{0n} : P.Expr}, h)
    case P.Add{id, a, b}:
      bool_absurd_ft({P.Add{id, a, b} == P.NatVal{0n} : P.Expr}, h)
    case P.Mul{id, a, b}:
      bool_absurd_ft({P.Mul{id, a, b} == P.NatVal{0n} : P.Expr}, h)
    case P.Lt{a, b}:
      bool_absurd_ft({P.Lt{a, b} == P.NatVal{0n} : P.Expr}, h)
    case P.And{a, b}:
      bool_absurd_ft({P.And{a, b} == P.NatVal{0n} : P.Expr}, h)
    case P.OpApp{id, args}:
      bool_absurd_ft({P.OpApp{id, args} == P.NatVal{0n} : P.Expr}, h)
    case P.Call{id, fn, args}:
      bool_absurd_ft({P.Call{id, fn, args} == P.NatVal{0n} : P.Expr}, h)
    case P.DerivedCall{id, fn, args}:
      bool_absurd_ft({P.DerivedCall{id, fn, args} == P.NatVal{0n} : P.Expr}, h)
    case P.Impossible{id}:
      bool_absurd_ft({P.Impossible{id} == P.NatVal{0n} : P.Expr}, h)
    case P.If{id, c, t, f}:
      bool_absurd_ft({P.If{id, c, t, f} == P.NatVal{0n} : P.Expr}, h)
    case P.Let{id, v, val, b}:
      bool_absurd_ft({P.Let{id, v, val, b} == P.NatVal{0n} : P.Expr}, h)
    case P.ParLet{id, bs, b}:
      bool_absurd_ft({P.ParLet{id, bs, b} == P.NatVal{0n} : P.Expr}, h)
    case P.Match{id, s, arms}:
      bool_absurd_ft({P.Match{id, s, arms} == P.NatVal{0n} : P.Expr}, h)
    case P.SeqNil{}:
      bool_absurd_ft({P.SeqNil{} == P.NatVal{0n} : P.Expr}, h)
    case P.SeqCons{hd, tl}:
      bool_absurd_ft({P.SeqCons{hd, tl} == P.NatVal{0n} : P.Expr}, h)
    case P.BindNil{}:
      bool_absurd_ft({P.BindNil{} == P.NatVal{0n} : P.Expr}, h)
    case P.BindCons{bid, v, val, r}:
      bool_absurd_ft({P.BindCons{bid, v, val, r} == P.NatVal{0n} : P.Expr}, h)
    case P.ArmNil{}:
      bool_absurd_ft({P.ArmNil{} == P.NatVal{0n} : P.Expr}, h)
    case P.ArmCons{aid, tag, b, r}:
      bool_absurd_ft({P.ArmCons{aid, tag, b, r} == P.NatVal{0n} : P.Expr}, h)

law eval_count_nat_eq:
  for fuel: Nat
  for +n: Nat
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_count_go(fuel, P.NatVal{n}, target, prog, sem, env, scrut) == n : Nat}

def eval_count_nat_eq(fuel, n, target, prog, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_count_add_eq:
  for fuel: Nat
  for +id: Nat
  for +a: P.Expr
  for +b: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_count_go(fuel, P.Add{id, a, b}, target, prog, sem, env, scrut)
    == Nat.add(L.eval_count_go(fuel, a, target, prog, sem, env, scrut),
               L.eval_count_go(fuel, b, target, prog, sem, env, scrut)) : Nat}

def eval_count_add_eq(fuel, id, a, b, target, prog, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_count_if_eq:
  for fuel: Nat
  for +id: Nat
  for +c: P.Expr
  for +t: P.Expr
  for +f: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_count_go(fuel, P.If{id, c, t, f}, target, prog, sem, env, scrut)
    == Bool.pick(Nat, L.as_bool(L.res_val(L.eval_go(fuel, c, prog, Nil{}, sem, env, scrut))),
         L.eval_count_go(fuel, t, target, prog, sem, env, scrut),
         L.eval_count_go(fuel, f, target, prog, sem, env, scrut)) : Nat}

def eval_count_if_eq(fuel, id, c, t, f, target, prog, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_count_let_eq:
  for fuel: Nat
  for +id: Nat
  for +var_id: Nat
  for +val: P.Expr
  for +body: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_count_go(fuel, P.Let{id, var_id, val, body}, target, prog, sem, env, scrut)
    == L.eval_count_go(fuel, body, target, prog, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut) : Nat}

def eval_count_let_eq(fuel, id, var_id, val, body, target, prog, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_count_parlet_eq:
  for fuel: Nat
  for +id: Nat
  for +binds: P.Expr
  for +body: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_count_go(fuel, P.ParLet{id, binds, body}, target, prog, sem, env, scrut)
    == L.eval_count_go(fuel, body, target, prog, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut) : Nat}

def eval_count_parlet_eq(fuel, id, binds, body, target, prog, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_count_match_eq:
  for fuel: Nat
  for +id: Nat
  for +s: P.Expr
  for +arms: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_count_go(fuel, P.Match{id, s, arms}, target, prog, sem, env, scrut)
    == L.eval_count_go(fuel, arms, target, prog, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))) : Nat}

def eval_count_match_eq(fuel, id, s, arms, target, prog, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_count_armnil_eq:
  for fuel: Nat
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_count_go(fuel, P.ArmNil{}, target, prog, sem, env, scrut) == 0n : Nat}

def eval_count_armnil_eq(fuel, target, prog, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law eval_count_armcons_eq:
  for fuel: Nat
  for +arm_id: Nat
  for +tag: Nat
  for +body: P.Expr
  for +rest: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_count_go(fuel, P.ArmCons{arm_id, tag, body, rest}, target, prog, sem, env, scrut)
    == Bool.pick(Nat, L.arm_matches(tag, scrut),
         L.eval_count_go(fuel, body, target, prog, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut),
         L.eval_count_go(fuel, rest, target, prog, sem, env, scrut)) : Nat}

def eval_count_armcons_eq(fuel, arm_id, tag, body, rest, target, prog, sem, env, scrut):
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

law combine_add_eval.step:
  for za: Bool
  for zb: Bool
  for +fuel: Nat
  for +a: P.Expr
  for +b: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hza: {P.is_zero(a) == za : Bool}
  for +hzb: {P.is_zero(b) == zb : Bool}
  {L.eval_count_go(fuel, Bool.pick(P.Expr, P.is_zero(a), b, Bool.pick(P.Expr, P.is_zero(b), a, P.Add{0n, a, b})), target, prog, sem, env, scrut)
    == Nat.add(L.eval_count_go(fuel, a, target, prog, sem, env, scrut),
               L.eval_count_go(fuel, b, target, prog, sem, env, scrut)) : Nat}

def combine_add_eval.step(za, zb, fuel, a, b, target, prog, sem, env, scrut, hza, hzb):
  match za zb:
    case True{} _:
      %Equal.sym(Bool, P.is_zero(a), True{}, hza) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, b, Bool.pick(P.Expr, P.is_zero(b), a, P.Add{0n, a, b})), target, prog, sem, env, scrut) == Nat.add(L.eval_count_go(fuel, a, target, prog, sem, env, scrut), L.eval_count_go(fuel, b, target, prog, sem, env, scrut)) : Nat}
      %Equal.sym(P.Expr, a, P.NatVal{0n}, is_zero_eq(a, hza)) : {L.eval_count_go(fuel, b, target, prog, sem, env, scrut) == Nat.add(L.eval_count_go(fuel, _, target, prog, sem, env, scrut), L.eval_count_go(fuel, b, target, prog, sem, env, scrut)) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, env, scrut), 0n, eval_count_nat_eq(fuel, 0n, target, prog, sem, env, scrut)) : {L.eval_count_go(fuel, b, target, prog, sem, env, scrut) == Nat.add(_, L.eval_count_go(fuel, b, target, prog, sem, env, scrut)) : Nat}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, P.is_zero(a), False{}, hza) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, b, Bool.pick(P.Expr, P.is_zero(b), a, P.Add{0n, a, b})), target, prog, sem, env, scrut) == Nat.add(L.eval_count_go(fuel, a, target, prog, sem, env, scrut), L.eval_count_go(fuel, b, target, prog, sem, env, scrut)) : Nat}
      %Equal.sym(Bool, P.is_zero(b), True{}, hzb) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, a, P.Add{0n, a, b}), target, prog, sem, env, scrut) == Nat.add(L.eval_count_go(fuel, a, target, prog, sem, env, scrut), L.eval_count_go(fuel, b, target, prog, sem, env, scrut)) : Nat}
      %Equal.sym(P.Expr, b, P.NatVal{0n}, is_zero_eq(b, hzb)) : {L.eval_count_go(fuel, a, target, prog, sem, env, scrut) == Nat.add(L.eval_count_go(fuel, a, target, prog, sem, env, scrut), L.eval_count_go(fuel, _, target, prog, sem, env, scrut)) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, env, scrut), 0n, eval_count_nat_eq(fuel, 0n, target, prog, sem, env, scrut)) : {L.eval_count_go(fuel, a, target, prog, sem, env, scrut) == Nat.add(L.eval_count_go(fuel, a, target, prog, sem, env, scrut), _) : Nat}
      Equal.sym(Nat, Nat.add(L.eval_count_go(fuel, a, target, prog, sem, env, scrut), 0n), L.eval_count_go(fuel, a, target, prog, sem, env, scrut),
        nat_add_zero_r(L.eval_count_go(fuel, a, target, prog, sem, env, scrut)))
    case False{} False{}:
      %Equal.sym(Bool, P.is_zero(a), False{}, hza) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, b, Bool.pick(P.Expr, P.is_zero(b), a, P.Add{0n, a, b})), target, prog, sem, env, scrut) == Nat.add(L.eval_count_go(fuel, a, target, prog, sem, env, scrut), L.eval_count_go(fuel, b, target, prog, sem, env, scrut)) : Nat}
      %Equal.sym(Bool, P.is_zero(b), False{}, hzb) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, a, P.Add{0n, a, b}), target, prog, sem, env, scrut) == Nat.add(L.eval_count_go(fuel, a, target, prog, sem, env, scrut), L.eval_count_go(fuel, b, target, prog, sem, env, scrut)) : Nat}
      eval_count_add_eq(fuel, 0n, a, b, target, prog, sem, env, scrut)

law combine_add_eval:
  for +fuel: Nat
  for +a: P.Expr
  for +b: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_count_go(fuel, P.combine_add(a, b), target, prog, sem, env, scrut)
    == Nat.add(L.eval_count_go(fuel, a, target, prog, sem, env, scrut),
               L.eval_count_go(fuel, b, target, prog, sem, env, scrut)) : Nat}

def combine_add_eval(fuel, a, b, target, prog, sem, env, scrut):
  combine_add_eval.step(P.is_zero(a), P.is_zero(b), fuel, a, b, target, prog, sem, env, scrut, {==}, {==})

law all_arms_zero_eval:
  for +fuel: Nat
  for +arms: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hall: {r_all_arms_zero(arms) == True{} : Bool}
  {L.eval_count_go(fuel, arms, target, prog, sem, env, scrut) == 0n : Nat}

def all_arms_zero_eval(fuel, arms, target, prog, sem, env, scrut, hall):
  match arms:
    case P.ArmNil{}:
      eval_count_armnil_eq(fuel, target, prog, sem, env, scrut)
    case P.ArmCons{+arm_id, +tag, +body, +rest}:
      +hb = is_zero_eq(body, and_fst(P.is_zero(body), r_all_arms_zero(rest), hall))
      +hr = all_arms_zero_eval(fuel, rest, target, prog, sem, env, scrut, and_snd(P.is_zero(body), r_all_arms_zero(rest), hall))
      +m = L.arm_matches(tag, scrut)
      %Equal.sym(Nat, L.eval_count_go(fuel, P.ArmCons{arm_id, tag, body, rest}, target, prog, sem, env, scrut), Bool.pick(Nat, m, L.eval_count_go(fuel, body, target, prog, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), L.eval_count_go(fuel, rest, target, prog, sem, env, scrut)), eval_count_armcons_eq(fuel, arm_id, tag, body, rest, target, prog, sem, env, scrut)) : {_ == 0n : Nat}
      %Equal.sym(P.Expr, body, P.NatVal{0n}, hb) : {Bool.pick(Nat, m, L.eval_count_go(fuel, _, target, prog, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), L.eval_count_go(fuel, rest, target, prog, sem, env, scrut)) == 0n : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut), 0n, eval_count_nat_eq(fuel, 0n, target, prog, sem, L.sem_arm_env(sem, arm_id, scrut, env), scrut)) : {Bool.pick(Nat, m, _, L.eval_count_go(fuel, rest, target, prog, sem, env, scrut)) == 0n : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, rest, target, prog, sem, env, scrut), 0n, hr) : {Bool.pick(Nat, m, 0n, _) == 0n : Nat}
      pick_same(Nat, m, 0n)
    case P.BoolVal{v}:
      bool_absurd_ft({L.eval_count_go(fuel, P.BoolVal{v}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.NatVal{n}:
      bool_absurd_ft({L.eval_count_go(fuel, P.NatVal{n}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.Pow2{k}:
      bool_absurd_ft({L.eval_count_go(fuel, P.Pow2{k}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.Leaf{id}:
      bool_absurd_ft({L.eval_count_go(fuel, P.Leaf{id}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.Add{id, a, b}:
      bool_absurd_ft({L.eval_count_go(fuel, P.Add{id, a, b}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.Mul{id, a, b}:
      bool_absurd_ft({L.eval_count_go(fuel, P.Mul{id, a, b}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.Lt{a, b}:
      bool_absurd_ft({L.eval_count_go(fuel, P.Lt{a, b}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.And{a, b}:
      bool_absurd_ft({L.eval_count_go(fuel, P.And{a, b}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.OpApp{id, args}:
      bool_absurd_ft({L.eval_count_go(fuel, P.OpApp{id, args}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.Call{id, fn, args}:
      bool_absurd_ft({L.eval_count_go(fuel, P.Call{id, fn, args}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.DerivedCall{id, fn, args}:
      bool_absurd_ft({L.eval_count_go(fuel, P.DerivedCall{id, fn, args}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.Impossible{id}:
      bool_absurd_ft({L.eval_count_go(fuel, P.Impossible{id}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.If{id, c, t, f}:
      bool_absurd_ft({L.eval_count_go(fuel, P.If{id, c, t, f}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.Let{id, v, val, b}:
      bool_absurd_ft({L.eval_count_go(fuel, P.Let{id, v, val, b}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.ParLet{id, bs, b}:
      bool_absurd_ft({L.eval_count_go(fuel, P.ParLet{id, bs, b}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.Match{id, s, a2}:
      bool_absurd_ft({L.eval_count_go(fuel, P.Match{id, s, a2}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.SeqNil{}:
      bool_absurd_ft({L.eval_count_go(fuel, P.SeqNil{}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.SeqCons{h, t}:
      bool_absurd_ft({L.eval_count_go(fuel, P.SeqCons{h, t}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.BindNil{}:
      bool_absurd_ft({L.eval_count_go(fuel, P.BindNil{}, target, prog, sem, env, scrut) == 0n : Nat}, hall)
    case P.BindCons{bid, v, val, r}:
      bool_absurd_ft({L.eval_count_go(fuel, P.BindCons{bid, v, val, r}, target, prog, sem, env, scrut) == 0n : Nat}, hall)

law count_go_exact.call0:
  for hit: Bool
  for +id: Nat
  for +fn: Nat
  for +args: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  {L.eval_count_go(0n, Bool.pick(P.Expr, hit, P.DerivedCall{id, fn, args}, P.NatVal{0n}), target, prog, sem, env, scrut) == 0n : Nat}

def count_go_exact.call0(hit, id, fn, args, target, prog, sem, env, scrut):
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

law count_go_exact.maybe:
  for m: Maybe<&2, P.Def>
  for +p: Nat
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +fn: Nat
  for +vs: L.Val
  for +hm: {L.def_lookup(prog, fn) == m : Maybe<&2, P.Def>}
  for +hpsrc: {L.prog_is_source(prog) == True{} : Bool}
  for ih: @+body: P.Expr -> {L.is_source(body) == True{} : Bool} -> {L.eval_count_go(p, r_count_expr(body, target), target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}) == L.exec_calls_go(p, body, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}) : Nat}
  {L.maybe_def_count(m, sem, fn, vs, body => ce => L.eval_count_go(p, P.call_count_body(body, target), target, prog, sem, ce, L.VNil{}))
    == L.maybe_def_count(m, sem, fn, vs, body => ce => Nat.add(1n, L.exec_calls_go(p, body, target, prog, sem, ce, L.VNil{}))) : Nat}

def count_go_exact.maybe(m, p, target, prog, sem, fn, vs, hm, hpsrc, ih):
  match m:
    case None{}:
      {==}
    case Some{P.Def{+f2, +nm2, +bd2}}:
      +ce = L.sem_call_env(sem, fn, vs)
      +hbd = def_lookup_is_source(prog, fn, f2, nm2, bd2, hpsrc, hm)
      %Equal.sym(P.Expr, P.count_expr(bd2, target), r_count_expr(bd2, target), count_expr_refines(bd2, target, hbd)) : {L.eval_count_go(p, P.Add{0n, P.NatVal{1n}, _}, target, prog, sem, ce, L.VNil{}) == 1n+L.exec_calls_go(p, bd2, target, prog, sem, ce, L.VNil{}) : Nat}
      %Equal.sym(Nat, L.eval_count_go(p, P.Add{0n, P.NatVal{1n}, r_count_expr(bd2, target)}, target, prog, sem, ce, L.VNil{}), Nat.add(L.eval_count_go(p, P.NatVal{1n}, target, prog, sem, ce, L.VNil{}), L.eval_count_go(p, r_count_expr(bd2, target), target, prog, sem, ce, L.VNil{})), eval_count_add_eq(p, 0n, P.NatVal{1n}, r_count_expr(bd2, target), target, prog, sem, ce, L.VNil{})) : {_ == 1n+L.exec_calls_go(p, bd2, target, prog, sem, ce, L.VNil{}) : Nat}
      %Equal.sym(Nat, L.eval_count_go(p, P.NatVal{1n}, target, prog, sem, ce, L.VNil{}), 1n, eval_count_nat_eq(p, 1n, target, prog, sem, ce, L.VNil{})) : {Nat.add(_, L.eval_count_go(p, r_count_expr(bd2, target), target, prog, sem, ce, L.VNil{})) == 1n+L.exec_calls_go(p, bd2, target, prog, sem, ce, L.VNil{}) : Nat}
      Equal.cong(Nat, Nat, x => 1n+x,
        L.eval_count_go(p, r_count_expr(bd2, target), target, prog, sem, ce, L.VNil{}),
        L.exec_calls_go(p, bd2, target, prog, sem, ce, L.VNil{}),
        ih(bd2, hbd))

law count_go_exact.call:
  for hit: Bool
  for +p: Nat
  for +id: Nat
  for +fn: Nat
  for +args: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hpsrc: {L.prog_is_source(prog) == True{} : Bool}
  for ih: @+body: P.Expr -> {L.is_source(body) == True{} : Bool} -> {L.eval_count_go(p, r_count_expr(body, target), target, prog, sem, L.sem_call_env(sem, fn, L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))), L.VNil{}) == L.exec_calls_go(p, body, target, prog, sem, L.sem_call_env(sem, fn, L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))), L.VNil{}) : Nat}
  {L.eval_count_go(1n+p, Bool.pick(P.Expr, hit, P.DerivedCall{id, fn, args}, P.NatVal{0n}), target, prog, sem, env, scrut)
    == Bool.pick(Nat, hit,
         L.maybe_def_count(L.def_lookup(prog, fn), sem, fn, L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut)),
           body => ce => Nat.add(1n, L.exec_calls_go(p, body, target, prog, sem, ce, L.VNil{}))),
         0n) : Nat}

def count_go_exact.call(hit, p, id, fn, args, target, prog, sem, env, scrut, hpsrc, ih):
  match hit:
    case False{}:
      {==}
    case True{}:
      count_go_exact.maybe(L.def_lookup(prog, fn), p, target, prog, sem, fn, L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut)), {==}, hpsrc, ih)

law count_go_exact.if:
  for both_zero: Bool
  for +fuel: Nat
  for +id: Nat
  for +cond: P.Expr
  for +cy: P.Expr
  for +cn: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hbz: {Bool.and(P.is_zero(cy), P.is_zero(cn)) == both_zero : Bool}
  {L.eval_count_go(fuel, Bool.pick(P.Expr, Bool.and(P.is_zero(cy), P.is_zero(cn)), P.NatVal{0n}, P.If{id, cond, cy, cn}), target, prog, sem, env, scrut)
    == Bool.pick(Nat, L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut))),
         L.eval_count_go(fuel, cy, target, prog, sem, env, scrut),
         L.eval_count_go(fuel, cn, target, prog, sem, env, scrut)) : Nat}

def count_go_exact.if(both_zero, fuel, id, cond, cy, cn, target, prog, sem, env, scrut, hbz):
  match both_zero:
    case True{}:
      +c = L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut)))
      +hy = is_zero_eq(cy, and_fst(P.is_zero(cy), P.is_zero(cn), hbz))
      +hn = is_zero_eq(cn, and_snd(P.is_zero(cy), P.is_zero(cn), hbz))
      %Equal.sym(Bool, Bool.and(P.is_zero(cy), P.is_zero(cn)), True{}, hbz) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, P.NatVal{0n}, P.If{id, cond, cy, cn}), target, prog, sem, env, scrut) == Bool.pick(Nat, c, L.eval_count_go(fuel, cy, target, prog, sem, env, scrut), L.eval_count_go(fuel, cn, target, prog, sem, env, scrut)) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, env, scrut), 0n, eval_count_nat_eq(fuel, 0n, target, prog, sem, env, scrut)) : {_ == Bool.pick(Nat, c, L.eval_count_go(fuel, cy, target, prog, sem, env, scrut), L.eval_count_go(fuel, cn, target, prog, sem, env, scrut)) : Nat}
      %Equal.sym(P.Expr, cy, P.NatVal{0n}, hy) : {0n == Bool.pick(Nat, c, L.eval_count_go(fuel, _, target, prog, sem, env, scrut), L.eval_count_go(fuel, cn, target, prog, sem, env, scrut)) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, env, scrut), 0n, eval_count_nat_eq(fuel, 0n, target, prog, sem, env, scrut)) : {0n == Bool.pick(Nat, c, _, L.eval_count_go(fuel, cn, target, prog, sem, env, scrut)) : Nat}
      %Equal.sym(P.Expr, cn, P.NatVal{0n}, hn) : {0n == Bool.pick(Nat, c, 0n, L.eval_count_go(fuel, _, target, prog, sem, env, scrut)) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, env, scrut), 0n, eval_count_nat_eq(fuel, 0n, target, prog, sem, env, scrut)) : {0n == Bool.pick(Nat, c, 0n, _) : Nat}
      Equal.sym(Nat, Bool.pick(Nat, c, 0n, 0n), 0n, pick_same(Nat, c, 0n))
    case False{}:
      %Equal.sym(Bool, Bool.and(P.is_zero(cy), P.is_zero(cn)), False{}, hbz) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, P.NatVal{0n}, P.If{id, cond, cy, cn}), target, prog, sem, env, scrut) == Bool.pick(Nat, L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut))), L.eval_count_go(fuel, cy, target, prog, sem, env, scrut), L.eval_count_go(fuel, cn, target, prog, sem, env, scrut)) : Nat}
      eval_count_if_eq(fuel, id, cond, cy, cn, target, prog, sem, env, scrut)

law count_go_exact.let:
  for bz: Bool
  for +fuel: Nat
  for +id: Nat
  for +var_id: Nat
  for +val: P.Expr
  for +cb: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hbz: {P.is_zero(cb) == bz : Bool}
  {L.eval_count_go(fuel, Bool.pick(P.Expr, P.is_zero(cb), P.NatVal{0n}, P.Let{id, var_id, val, cb}), target, prog, sem, env, scrut)
    == L.eval_count_go(fuel, cb, target, prog, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut) : Nat}

def count_go_exact.let(bz, fuel, id, var_id, val, cb, target, prog, sem, env, scrut, hbz):
  match bz:
    case True{}:
      %Equal.sym(Bool, P.is_zero(cb), True{}, hbz) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, P.NatVal{0n}, P.Let{id, var_id, val, cb}), target, prog, sem, env, scrut) == L.eval_count_go(fuel, cb, target, prog, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, env, scrut), 0n, eval_count_nat_eq(fuel, 0n, target, prog, sem, env, scrut)) : {_ == L.eval_count_go(fuel, cb, target, prog, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut) : Nat}
      %Equal.sym(P.Expr, cb, P.NatVal{0n}, is_zero_eq(cb, hbz)) : {0n == L.eval_count_go(fuel, _, target, prog, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut) : Nat}
      Equal.sym(Nat, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut), 0n,
        eval_count_nat_eq(fuel, 0n, target, prog, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut))
    case False{}:
      %Equal.sym(Bool, P.is_zero(cb), False{}, hbz) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, P.NatVal{0n}, P.Let{id, var_id, val, cb}), target, prog, sem, env, scrut) == L.eval_count_go(fuel, cb, target, prog, sem, L.EnvCons{var_id, L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut)), env}, scrut) : Nat}
      eval_count_let_eq(fuel, id, var_id, val, cb, target, prog, sem, env, scrut)

law count_go_exact.parlet:
  for bz: Bool
  for +fuel: Nat
  for +id: Nat
  for +binds: P.Expr
  for +cb: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +hbz: {P.is_zero(cb) == bz : Bool}
  {L.eval_count_go(fuel, Bool.pick(P.Expr, P.is_zero(cb), P.NatVal{0n}, P.ParLet{id, binds, cb}), target, prog, sem, env, scrut)
    == L.eval_count_go(fuel, cb, target, prog, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut) : Nat}

def count_go_exact.parlet(bz, fuel, id, binds, cb, target, prog, sem, env, scrut, hbz):
  match bz:
    case True{}:
      %Equal.sym(Bool, P.is_zero(cb), True{}, hbz) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, P.NatVal{0n}, P.ParLet{id, binds, cb}), target, prog, sem, env, scrut) == L.eval_count_go(fuel, cb, target, prog, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, env, scrut), 0n, eval_count_nat_eq(fuel, 0n, target, prog, sem, env, scrut)) : {_ == L.eval_count_go(fuel, cb, target, prog, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut) : Nat}
      %Equal.sym(P.Expr, cb, P.NatVal{0n}, is_zero_eq(cb, hbz)) : {0n == L.eval_count_go(fuel, _, target, prog, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut) : Nat}
      Equal.sym(Nat, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut), 0n,
        eval_count_nat_eq(fuel, 0n, target, prog, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut))
    case False{}:
      %Equal.sym(Bool, P.is_zero(cb), False{}, hbz) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, P.NatVal{0n}, P.ParLet{id, binds, cb}), target, prog, sem, env, scrut) == L.eval_count_go(fuel, cb, target, prog, sem, L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut)), scrut) : Nat}
      eval_count_parlet_eq(fuel, id, binds, cb, target, prog, sem, env, scrut)

law count_go_exact.match:
  for az: Bool
  for +fuel: Nat
  for +id: Nat
  for +s: P.Expr
  for +carms: P.Expr
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +haz: {r_all_arms_zero(carms) == az : Bool}
  {L.eval_count_go(fuel, Bool.pick(P.Expr, r_all_arms_zero(carms), P.NatVal{0n}, P.Match{id, s, carms}), target, prog, sem, env, scrut)
    == L.eval_count_go(fuel, carms, target, prog, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))) : Nat}

def count_go_exact.match(az, fuel, id, s, carms, target, prog, sem, env, scrut, haz):
  match az:
    case True{}:
      %Equal.sym(Bool, r_all_arms_zero(carms), True{}, haz) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, P.NatVal{0n}, P.Match{id, s, carms}), target, prog, sem, env, scrut) == L.eval_count_go(fuel, carms, target, prog, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, env, scrut), 0n, eval_count_nat_eq(fuel, 0n, target, prog, sem, env, scrut)) : {_ == L.eval_count_go(fuel, carms, target, prog, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))) : Nat}
      Equal.sym(Nat,
        L.eval_count_go(fuel, carms, target, prog, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))),
        0n,
        all_arms_zero_eval(fuel, carms, target, prog, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut)), haz))
    case False{}:
      %Equal.sym(Bool, r_all_arms_zero(carms), False{}, haz) : {L.eval_count_go(fuel, Bool.pick(P.Expr, _, P.NatVal{0n}, P.Match{id, s, carms}), target, prog, sem, env, scrut) == L.eval_count_go(fuel, carms, target, prog, sem, env, L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))) : Nat}
      eval_count_match_eq(fuel, id, s, carms, target, prog, sem, env, scrut)

law count_go_exact:
  for +fuel: Nat
  for +e: P.Expr
  for +k: L.NodeKind
  for +target: Nat
  for +prog: List<&2, P.Def>
  for +sem: L.Sem
  for +env: L.Env
  for +scrut: L.Val
  for +tail: P.Expr
  for +hpsrc: {L.prog_is_source(prog) == True{} : Bool}
  for +hesrc: {L.is_source_kind(e, k) == True{} : Bool}
  {L.eval_count_go(fuel, r_count_go(e, target, tail), target, prog, sem, env, scrut)
    == Bool.pick(Nat, is_karm(k),
         L.exec_calls_go(fuel, e, target, prog, sem, env, scrut),
         Nat.add(L.exec_calls_go(fuel, e, target, prog, sem, env, scrut),
                 L.eval_count_go(fuel, tail, target, prog, sem, env, scrut))) : Nat}

def count_go_exact(fuel, e, k, target, prog, sem, env, scrut, tail, hpsrc, hesrc):
  match fuel e k:
    case _ P.BoolVal{_} L.KExpr{}:
      {==}
    case _ P.NatVal{_} L.KExpr{}:
      {==}
    case _ P.Pow2{_} L.KExpr{}:
      {==}
    case _ P.Leaf{_} L.KExpr{}:
      {==}
    case _ P.Impossible{_} L.KExpr{}:
      {==}
    case _ P.Add{_, +a, +b} L.KExpr{}:
      +tv = L.eval_count_go(fuel, tail, target, prog, sem, env, scrut)
      +ha_src = and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +hb_src = and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +ca = r_count_go(a, target, P.NatVal{0n})
      +cb = r_count_go(b, target, P.NatVal{0n})
      +xa = L.exec_calls_go(fuel, a, target, prog, sem, env, scrut)
      +xb = L.exec_calls_go(fuel, b, target, prog, sem, env, scrut)
      +ha = Equal.trans(Nat, L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), Nat.add(xa, 0n), xa,
        count_go_exact(fuel, a, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, ha_src), nat_add_zero_r(xa))
      +hb = Equal.trans(Nat, L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), Nat.add(xb, 0n), xb,
        count_go_exact(fuel, b, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, hb_src), nat_add_zero_r(xb))
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(ca, P.combine_add(cb, tail)), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), L.eval_count_go(fuel, P.combine_add(cb, tail), target, prog, sem, env, scrut)), combine_add_eval(fuel, ca, P.combine_add(cb, tail), target, prog, sem, env, scrut)) : {_ == Nat.add(Nat.add(xa, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(cb, tail), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), tv), combine_add_eval(fuel, cb, tail, target, prog, sem, env, scrut)) : {Nat.add(L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), _) == Nat.add(Nat.add(xa, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), xa, ha) : {Nat.add(_, Nat.add(L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), tv)) == Nat.add(Nat.add(xa, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), xb, hb) : {Nat.add(xa, Nat.add(_, tv)) == Nat.add(Nat.add(xa, xb), tv) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(xa, xb), tv), Nat.add(xa, Nat.add(xb, tv)), nat_add_assoc(xa, xb, tv))
    case _ P.Mul{_, +a, +b} L.KExpr{}:
      +tv = L.eval_count_go(fuel, tail, target, prog, sem, env, scrut)
      +ha_src = and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +hb_src = and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +ca = r_count_go(a, target, P.NatVal{0n})
      +cb = r_count_go(b, target, P.NatVal{0n})
      +xa = L.exec_calls_go(fuel, a, target, prog, sem, env, scrut)
      +xb = L.exec_calls_go(fuel, b, target, prog, sem, env, scrut)
      +ha = Equal.trans(Nat, L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), Nat.add(xa, 0n), xa,
        count_go_exact(fuel, a, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, ha_src), nat_add_zero_r(xa))
      +hb = Equal.trans(Nat, L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), Nat.add(xb, 0n), xb,
        count_go_exact(fuel, b, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, hb_src), nat_add_zero_r(xb))
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(ca, P.combine_add(cb, tail)), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), L.eval_count_go(fuel, P.combine_add(cb, tail), target, prog, sem, env, scrut)), combine_add_eval(fuel, ca, P.combine_add(cb, tail), target, prog, sem, env, scrut)) : {_ == Nat.add(Nat.add(xa, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(cb, tail), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), tv), combine_add_eval(fuel, cb, tail, target, prog, sem, env, scrut)) : {Nat.add(L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), _) == Nat.add(Nat.add(xa, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), xa, ha) : {Nat.add(_, Nat.add(L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), tv)) == Nat.add(Nat.add(xa, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), xb, hb) : {Nat.add(xa, Nat.add(_, tv)) == Nat.add(Nat.add(xa, xb), tv) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(xa, xb), tv), Nat.add(xa, Nat.add(xb, tv)), nat_add_assoc(xa, xb, tv))
    case _ P.Lt{+a, +b} L.KExpr{}:
      +tv = L.eval_count_go(fuel, tail, target, prog, sem, env, scrut)
      +ha_src = and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +hb_src = and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +ca = r_count_go(a, target, P.NatVal{0n})
      +cb = r_count_go(b, target, P.NatVal{0n})
      +xa = L.exec_calls_go(fuel, a, target, prog, sem, env, scrut)
      +xb = L.exec_calls_go(fuel, b, target, prog, sem, env, scrut)
      +ha = Equal.trans(Nat, L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), Nat.add(xa, 0n), xa,
        count_go_exact(fuel, a, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, ha_src), nat_add_zero_r(xa))
      +hb = Equal.trans(Nat, L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), Nat.add(xb, 0n), xb,
        count_go_exact(fuel, b, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, hb_src), nat_add_zero_r(xb))
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(ca, P.combine_add(cb, tail)), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), L.eval_count_go(fuel, P.combine_add(cb, tail), target, prog, sem, env, scrut)), combine_add_eval(fuel, ca, P.combine_add(cb, tail), target, prog, sem, env, scrut)) : {_ == Nat.add(Nat.add(xa, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(cb, tail), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), tv), combine_add_eval(fuel, cb, tail, target, prog, sem, env, scrut)) : {Nat.add(L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), _) == Nat.add(Nat.add(xa, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), xa, ha) : {Nat.add(_, Nat.add(L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), tv)) == Nat.add(Nat.add(xa, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), xb, hb) : {Nat.add(xa, Nat.add(_, tv)) == Nat.add(Nat.add(xa, xb), tv) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(xa, xb), tv), Nat.add(xa, Nat.add(xb, tv)), nat_add_assoc(xa, xb, tv))
    case _ P.And{+a, +b} L.KExpr{}:
      +tv = L.eval_count_go(fuel, tail, target, prog, sem, env, scrut)
      +ha_src = and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +hb_src = and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc)
      +ca = r_count_go(a, target, P.NatVal{0n})
      +cb = r_count_go(b, target, P.NatVal{0n})
      +xa = L.exec_calls_go(fuel, a, target, prog, sem, env, scrut)
      +xb = L.exec_calls_go(fuel, b, target, prog, sem, env, scrut)
      +ha = Equal.trans(Nat, L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), Nat.add(xa, 0n), xa,
        count_go_exact(fuel, a, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, ha_src), nat_add_zero_r(xa))
      +hb = Equal.trans(Nat, L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), Nat.add(xb, 0n), xb,
        count_go_exact(fuel, b, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, hb_src), nat_add_zero_r(xb))
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(ca, P.combine_add(cb, tail)), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), L.eval_count_go(fuel, P.combine_add(cb, tail), target, prog, sem, env, scrut)), combine_add_eval(fuel, ca, P.combine_add(cb, tail), target, prog, sem, env, scrut)) : {_ == Nat.add(Nat.add(xa, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(cb, tail), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), tv), combine_add_eval(fuel, cb, tail, target, prog, sem, env, scrut)) : {Nat.add(L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), _) == Nat.add(Nat.add(xa, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, ca, target, prog, sem, env, scrut), xa, ha) : {Nat.add(_, Nat.add(L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), tv)) == Nat.add(Nat.add(xa, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, cb, target, prog, sem, env, scrut), xb, hb) : {Nat.add(xa, Nat.add(_, tv)) == Nat.add(Nat.add(xa, xb), tv) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(xa, xb), tv), Nat.add(xa, Nat.add(xb, tv)), nat_add_assoc(xa, xb, tv))
    case _ P.OpApp{_, +args} L.KExpr{}:
      count_go_exact(fuel, args, L.KSeq{}, target, prog, sem, env, scrut, tail, hpsrc, hesrc)
    case 0n P.Call{+id, +fn, +args} L.KExpr{}:
      +tv = L.eval_count_go(0n, tail, target, prog, sem, env, scrut)
      +own = Bool.pick(P.Expr, Nat.is_eq(fn, target), P.DerivedCall{id, fn, args}, P.NatVal{0n})
      +cargs = L.exec_calls_go(0n, args, target, prog, sem, env, scrut)
      +hargs = count_go_exact(0n, args, L.KSeq{}, target, prog, sem, env, scrut, P.combine_add(own, tail), hpsrc, hesrc)
      +hcomb = combine_add_eval(0n, own, tail, target, prog, sem, env, scrut)
      +hown = count_go_exact.call0(Nat.is_eq(fn, target), id, fn, args, target, prog, sem, env, scrut)
      Equal.trans(Nat,
        L.eval_count_go(0n, r_count_go(args, target, P.combine_add(own, tail)), target, prog, sem, env, scrut),
        Nat.add(cargs, L.eval_count_go(0n, P.combine_add(own, tail), target, prog, sem, env, scrut)),
        Nat.add(cargs, tv),
        hargs,
        Equal.cong(Nat, Nat, x => Nat.add(cargs, x),
          L.eval_count_go(0n, P.combine_add(own, tail), target, prog, sem, env, scrut), tv,
          Equal.trans(Nat,
            L.eval_count_go(0n, P.combine_add(own, tail), target, prog, sem, env, scrut),
            Nat.add(L.eval_count_go(0n, own, target, prog, sem, env, scrut), tv),
            tv,
            hcomb,
            Equal.cong(Nat, Nat, x => Nat.add(x, tv), L.eval_count_go(0n, own, target, prog, sem, env, scrut), 0n, hown))))
    case 1n+p P.Call{+id, +fn, +args} L.KExpr{}:
      +tv = L.eval_count_go(1n+p, tail, target, prog, sem, env, scrut)
      +own = Bool.pick(P.Expr, Nat.is_eq(fn, target), P.DerivedCall{id, fn, args}, P.NatVal{0n})
      +cargs = L.exec_calls_go(1n+p, args, target, prog, sem, env, scrut)
      +vs = L.res_val(L.eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))
      +self = Bool.pick(Nat, Nat.is_eq(fn, target),
        L.maybe_def_count(L.def_lookup(prog, fn), sem, fn, vs,
          body => ce => Nat.add(1n, L.exec_calls_go(p, body, target, prog, sem, ce, L.VNil{}))), 0n)
      +hargs = count_go_exact(1n+p, args, L.KSeq{}, target, prog, sem, env, scrut, P.combine_add(own, tail), hpsrc, hesrc)
      +hcomb = combine_add_eval(1n+p, own, tail, target, prog, sem, env, scrut)
      +hown = count_go_exact.call(Nat.is_eq(fn, target), p, id, fn, args, target, prog, sem, env, scrut, hpsrc,
        body => hbs => Equal.trans(Nat,
          L.eval_count_go(p, r_count_expr(body, target), target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}),
          Nat.add(L.exec_calls_go(p, body, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}), L.eval_count_go(p, P.NatVal{0n}, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{})),
          L.exec_calls_go(p, body, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}),
          count_go_exact(p, body, L.KExpr{}, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}, P.NatVal{0n}, hpsrc, hbs),
          Equal.trans(Nat,
            Nat.add(L.exec_calls_go(p, body, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}), L.eval_count_go(p, P.NatVal{0n}, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{})),
            Nat.add(L.exec_calls_go(p, body, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}), 0n),
            L.exec_calls_go(p, body, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}),
            Equal.cong(Nat, Nat, x => Nat.add(L.exec_calls_go(p, body, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}), x),
              L.eval_count_go(p, P.NatVal{0n}, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{}),
              0n,
              eval_count_nat_eq(p, 0n, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{})),
            nat_add_zero_r(L.exec_calls_go(p, body, target, prog, sem, L.sem_call_env(sem, fn, vs), L.VNil{})))))
      Equal.trans(Nat,
        L.eval_count_go(1n+p, r_count_go(args, target, P.combine_add(own, tail)), target, prog, sem, env, scrut),
        Nat.add(cargs, Nat.add(self, tv)),
        Nat.add(Nat.add(cargs, self), tv),
        Equal.trans(Nat,
          L.eval_count_go(1n+p, r_count_go(args, target, P.combine_add(own, tail)), target, prog, sem, env, scrut),
          Nat.add(cargs, L.eval_count_go(1n+p, P.combine_add(own, tail), target, prog, sem, env, scrut)),
          Nat.add(cargs, Nat.add(self, tv)),
          hargs,
          Equal.cong(Nat, Nat, x => Nat.add(cargs, x),
            L.eval_count_go(1n+p, P.combine_add(own, tail), target, prog, sem, env, scrut),
            Nat.add(self, tv),
            Equal.trans(Nat,
              L.eval_count_go(1n+p, P.combine_add(own, tail), target, prog, sem, env, scrut),
              Nat.add(L.eval_count_go(1n+p, own, target, prog, sem, env, scrut), tv),
              Nat.add(self, tv),
              hcomb,
              Equal.cong(Nat, Nat, x => Nat.add(x, tv), L.eval_count_go(1n+p, own, target, prog, sem, env, scrut), self, hown)))),
        Equal.sym(Nat, Nat.add(Nat.add(cargs, self), tv), Nat.add(cargs, Nat.add(self, tv)), nat_add_assoc(cargs, self, tv)))
    case _ P.If{+id, +cond, +yes, +no} L.KExpr{}:
      +tv = L.eval_count_go(fuel, tail, target, prog, sem, env, scrut)
      +hc_src = and_fst(L.is_source_kind(cond, L.KExpr{}), Bool.and(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{})), hesrc)
      +hyn_src = and_snd(L.is_source_kind(cond, L.KExpr{}), Bool.and(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{})), hesrc)
      +hy_src = and_fst(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{}), hyn_src)
      +hn_src = and_snd(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{}), hyn_src)
      +cc = r_count_go(cond, target, P.NatVal{0n})
      +cy = r_count_go(yes, target, P.NatVal{0n})
      +cn = r_count_go(no, target, P.NatVal{0n})
      +br = Bool.pick(P.Expr, Bool.and(P.is_zero(cy), P.is_zero(cn)), P.NatVal{0n}, P.If{id, cond, cy, cn})
      +xc = L.exec_calls_go(fuel, cond, target, prog, sem, env, scrut)
      +xy = L.exec_calls_go(fuel, yes, target, prog, sem, env, scrut)
      +xn = L.exec_calls_go(fuel, no, target, prog, sem, env, scrut)
      +c = L.as_bool(L.res_val(L.eval_go(fuel, cond, prog, Nil{}, sem, env, scrut)))
      +hcc = Equal.trans(Nat, L.eval_count_go(fuel, cc, target, prog, sem, env, scrut), Nat.add(xc, 0n), xc,
        count_go_exact(fuel, cond, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, hc_src), nat_add_zero_r(xc))
      +hcy = Equal.trans(Nat, L.eval_count_go(fuel, cy, target, prog, sem, env, scrut), Nat.add(xy, 0n), xy,
        count_go_exact(fuel, yes, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, hy_src), nat_add_zero_r(xy))
      +hcn = Equal.trans(Nat, L.eval_count_go(fuel, cn, target, prog, sem, env, scrut), Nat.add(xn, 0n), xn,
        count_go_exact(fuel, no, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, hn_src), nat_add_zero_r(xn))
      +hbr = Equal.trans(Nat,
        L.eval_count_go(fuel, br, target, prog, sem, env, scrut),
        Bool.pick(Nat, c, L.eval_count_go(fuel, cy, target, prog, sem, env, scrut), L.eval_count_go(fuel, cn, target, prog, sem, env, scrut)),
        Bool.pick(Nat, c, xy, xn),
        count_go_exact.if(Bool.and(P.is_zero(cy), P.is_zero(cn)), fuel, id, cond, cy, cn, target, prog, sem, env, scrut, {==}),
        Equal.trans(Nat,
          Bool.pick(Nat, c, L.eval_count_go(fuel, cy, target, prog, sem, env, scrut), L.eval_count_go(fuel, cn, target, prog, sem, env, scrut)),
          Bool.pick(Nat, c, xy, L.eval_count_go(fuel, cn, target, prog, sem, env, scrut)),
          Bool.pick(Nat, c, xy, xn),
          Equal.cong(Nat, Nat, x => Bool.pick(Nat, c, x, L.eval_count_go(fuel, cn, target, prog, sem, env, scrut)),
            L.eval_count_go(fuel, cy, target, prog, sem, env, scrut), xy, hcy),
          Equal.cong(Nat, Nat, x => Bool.pick(Nat, c, xy, x),
            L.eval_count_go(fuel, cn, target, prog, sem, env, scrut), xn, hcn)))
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(cc, P.combine_add(br, tail)), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, cc, target, prog, sem, env, scrut), L.eval_count_go(fuel, P.combine_add(br, tail), target, prog, sem, env, scrut)), combine_add_eval(fuel, cc, P.combine_add(br, tail), target, prog, sem, env, scrut)) : {_ == Nat.add(Nat.add(xc, Bool.pick(Nat, c, xy, xn)), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(br, tail), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, br, target, prog, sem, env, scrut), tv), combine_add_eval(fuel, br, tail, target, prog, sem, env, scrut)) : {Nat.add(L.eval_count_go(fuel, cc, target, prog, sem, env, scrut), _) == Nat.add(Nat.add(xc, Bool.pick(Nat, c, xy, xn)), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, cc, target, prog, sem, env, scrut), xc, hcc) : {Nat.add(_, Nat.add(L.eval_count_go(fuel, br, target, prog, sem, env, scrut), tv)) == Nat.add(Nat.add(xc, Bool.pick(Nat, c, xy, xn)), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, br, target, prog, sem, env, scrut), Bool.pick(Nat, c, xy, xn), hbr) : {Nat.add(xc, Nat.add(_, tv)) == Nat.add(Nat.add(xc, Bool.pick(Nat, c, xy, xn)), tv) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(xc, Bool.pick(Nat, c, xy, xn)), tv), Nat.add(xc, Nat.add(Bool.pick(Nat, c, xy, xn), tv)), nat_add_assoc(xc, Bool.pick(Nat, c, xy, xn), tv))
    case _ P.Let{+id, +var_id, +val, +body} L.KExpr{}:
      +tv = L.eval_count_go(fuel, tail, target, prog, sem, env, scrut)
      +hv_src = and_fst(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(body, L.KExpr{}), hesrc)
      +hb_src = and_snd(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(body, L.KExpr{}), hesrc)
      +cv = r_count_go(val, target, P.NatVal{0n})
      +cb = r_count_go(body, target, P.NatVal{0n})
      +bp = Bool.pick(P.Expr, P.is_zero(cb), P.NatVal{0n}, P.Let{id, var_id, val, cb})
      +v = L.res_val(L.eval_go(fuel, val, prog, Nil{}, sem, env, scrut))
      +xv = L.exec_calls_go(fuel, val, target, prog, sem, env, scrut)
      +xb = L.exec_calls_go(fuel, body, target, prog, sem, L.EnvCons{var_id, v, env}, scrut)
      +hcv = Equal.trans(Nat, L.eval_count_go(fuel, cv, target, prog, sem, env, scrut), Nat.add(xv, 0n), xv,
        count_go_exact(fuel, val, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, hv_src), nat_add_zero_r(xv))
      +hcb = Equal.trans(Nat, L.eval_count_go(fuel, cb, target, prog, sem, L.EnvCons{var_id, v, env}, scrut), Nat.add(xb, 0n), xb,
        count_go_exact(fuel, body, L.KExpr{}, target, prog, sem, L.EnvCons{var_id, v, env}, scrut, P.NatVal{0n}, hpsrc, hb_src), nat_add_zero_r(xb))
      +hbp = Equal.trans(Nat,
        L.eval_count_go(fuel, bp, target, prog, sem, env, scrut),
        L.eval_count_go(fuel, cb, target, prog, sem, L.EnvCons{var_id, v, env}, scrut),
        xb,
        count_go_exact.let(P.is_zero(cb), fuel, id, var_id, val, cb, target, prog, sem, env, scrut, {==}),
        hcb)
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(cv, P.combine_add(bp, tail)), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, cv, target, prog, sem, env, scrut), L.eval_count_go(fuel, P.combine_add(bp, tail), target, prog, sem, env, scrut)), combine_add_eval(fuel, cv, P.combine_add(bp, tail), target, prog, sem, env, scrut)) : {_ == Nat.add(Nat.add(xv, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(bp, tail), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, bp, target, prog, sem, env, scrut), tv), combine_add_eval(fuel, bp, tail, target, prog, sem, env, scrut)) : {Nat.add(L.eval_count_go(fuel, cv, target, prog, sem, env, scrut), _) == Nat.add(Nat.add(xv, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, cv, target, prog, sem, env, scrut), xv, hcv) : {Nat.add(_, Nat.add(L.eval_count_go(fuel, bp, target, prog, sem, env, scrut), tv)) == Nat.add(Nat.add(xv, xb), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, bp, target, prog, sem, env, scrut), xb, hbp) : {Nat.add(xv, Nat.add(_, tv)) == Nat.add(Nat.add(xv, xb), tv) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(xv, xb), tv), Nat.add(xv, Nat.add(xb, tv)), nat_add_assoc(xv, xb, tv))
    case _ P.ParLet{+id, +binds, +body} L.KExpr{}:
      +tv = L.eval_count_go(fuel, tail, target, prog, sem, env, scrut)
      +hbs_src = and_fst(L.is_source_kind(binds, L.KBind{}), L.is_source_kind(body, L.KExpr{}), hesrc)
      +hb_src = and_snd(L.is_source_kind(binds, L.KBind{}), L.is_source_kind(body, L.KExpr{}), hesrc)
      +cb = r_count_go(body, target, P.NatVal{0n})
      +bp = Bool.pick(P.Expr, P.is_zero(cb), P.NatVal{0n}, P.ParLet{id, binds, cb})
      +env2 = L.res_env(L.eval_go(fuel, binds, prog, Nil{}, sem, env, scrut))
      +xbs = L.exec_calls_go(fuel, binds, target, prog, sem, env, scrut)
      +xb = L.exec_calls_go(fuel, body, target, prog, sem, env2, scrut)
      +hcb = Equal.trans(Nat, L.eval_count_go(fuel, cb, target, prog, sem, env2, scrut), Nat.add(xb, 0n), xb,
        count_go_exact(fuel, body, L.KExpr{}, target, prog, sem, env2, scrut, P.NatVal{0n}, hpsrc, hb_src), nat_add_zero_r(xb))
      +hbp = Equal.trans(Nat,
        L.eval_count_go(fuel, bp, target, prog, sem, env, scrut),
        L.eval_count_go(fuel, cb, target, prog, sem, env2, scrut),
        xb,
        count_go_exact.parlet(P.is_zero(cb), fuel, id, binds, cb, target, prog, sem, env, scrut, {==}),
        hcb)
      +hbinds = count_go_exact(fuel, binds, L.KBind{}, target, prog, sem, env, scrut, P.combine_add(bp, tail), hpsrc, hbs_src)
      +hcomb = combine_add_eval(fuel, bp, tail, target, prog, sem, env, scrut)
      Equal.trans(Nat,
        L.eval_count_go(fuel, r_count_go(binds, target, P.combine_add(bp, tail)), target, prog, sem, env, scrut),
        Nat.add(xbs, Nat.add(xb, tv)),
        Nat.add(Nat.add(xbs, xb), tv),
        Equal.trans(Nat,
          L.eval_count_go(fuel, r_count_go(binds, target, P.combine_add(bp, tail)), target, prog, sem, env, scrut),
          Nat.add(xbs, L.eval_count_go(fuel, P.combine_add(bp, tail), target, prog, sem, env, scrut)),
          Nat.add(xbs, Nat.add(xb, tv)),
          hbinds,
          Equal.cong(Nat, Nat, x => Nat.add(xbs, x),
            L.eval_count_go(fuel, P.combine_add(bp, tail), target, prog, sem, env, scrut),
            Nat.add(xb, tv),
            Equal.trans(Nat,
              L.eval_count_go(fuel, P.combine_add(bp, tail), target, prog, sem, env, scrut),
              Nat.add(L.eval_count_go(fuel, bp, target, prog, sem, env, scrut), tv),
              Nat.add(xb, tv),
              hcomb,
              Equal.cong(Nat, Nat, x => Nat.add(x, tv), L.eval_count_go(fuel, bp, target, prog, sem, env, scrut), xb, hbp)))),
        Equal.sym(Nat, Nat.add(Nat.add(xbs, xb), tv), Nat.add(xbs, Nat.add(xb, tv)), nat_add_assoc(xbs, xb, tv)))
    case _ P.Match{+id, +s, +arms} L.KExpr{}:
      +tv = L.eval_count_go(fuel, tail, target, prog, sem, env, scrut)
      +hs_src = and_fst(L.is_source_kind(s, L.KExpr{}), L.is_source_kind(arms, L.KArm{}), hesrc)
      +ha_src = and_snd(L.is_source_kind(s, L.KExpr{}), L.is_source_kind(arms, L.KArm{}), hesrc)
      +cs = r_count_go(s, target, P.NatVal{0n})
      +carms = r_count_go(arms, target, P.NatVal{0n})
      +ap = Bool.pick(P.Expr, r_all_arms_zero(carms), P.NatVal{0n}, P.Match{id, s, carms})
      +sv = L.res_val(L.eval_go(fuel, s, prog, Nil{}, sem, env, scrut))
      +xs = L.exec_calls_go(fuel, s, target, prog, sem, env, scrut)
      +xa = L.exec_calls_go(fuel, arms, target, prog, sem, env, sv)
      +hcs = Equal.trans(Nat, L.eval_count_go(fuel, cs, target, prog, sem, env, scrut), Nat.add(xs, 0n), xs,
        count_go_exact(fuel, s, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, hs_src), nat_add_zero_r(xs))
      +hca = count_go_exact(fuel, arms, L.KArm{}, target, prog, sem, env, sv, P.NatVal{0n}, hpsrc, ha_src)
      +hap = Equal.trans(Nat,
        L.eval_count_go(fuel, ap, target, prog, sem, env, scrut),
        L.eval_count_go(fuel, carms, target, prog, sem, env, sv),
        xa,
        count_go_exact.match(r_all_arms_zero(carms), fuel, id, s, carms, target, prog, sem, env, scrut, {==}),
        hca)
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(cs, P.combine_add(ap, tail)), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, cs, target, prog, sem, env, scrut), L.eval_count_go(fuel, P.combine_add(ap, tail), target, prog, sem, env, scrut)), combine_add_eval(fuel, cs, P.combine_add(ap, tail), target, prog, sem, env, scrut)) : {_ == Nat.add(Nat.add(xs, xa), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(ap, tail), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, ap, target, prog, sem, env, scrut), tv), combine_add_eval(fuel, ap, tail, target, prog, sem, env, scrut)) : {Nat.add(L.eval_count_go(fuel, cs, target, prog, sem, env, scrut), _) == Nat.add(Nat.add(xs, xa), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, cs, target, prog, sem, env, scrut), xs, hcs) : {Nat.add(_, Nat.add(L.eval_count_go(fuel, ap, target, prog, sem, env, scrut), tv)) == Nat.add(Nat.add(xs, xa), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, ap, target, prog, sem, env, scrut), xa, hap) : {Nat.add(xs, Nat.add(_, tv)) == Nat.add(Nat.add(xs, xa), tv) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(xs, xa), tv), Nat.add(xs, Nat.add(xa, tv)), nat_add_assoc(xs, xa, tv))
    case _ P.SeqNil{} L.KSeq{}:
      {==}
    case _ P.SeqCons{+h, +t} L.KSeq{}:
      +tv = L.eval_count_go(fuel, tail, target, prog, sem, env, scrut)
      +hh_src = and_fst(L.is_source_kind(h, L.KExpr{}), L.is_source_kind(t, L.KSeq{}), hesrc)
      +ht_src = and_snd(L.is_source_kind(h, L.KExpr{}), L.is_source_kind(t, L.KSeq{}), hesrc)
      +ch = r_count_go(h, target, P.NatVal{0n})
      +ct = r_count_go(t, target, tail)
      +xh = L.exec_calls_go(fuel, h, target, prog, sem, env, scrut)
      +xt = L.exec_calls_go(fuel, t, target, prog, sem, env, scrut)
      +hch = Equal.trans(Nat, L.eval_count_go(fuel, ch, target, prog, sem, env, scrut), Nat.add(xh, 0n), xh,
        count_go_exact(fuel, h, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, hh_src), nat_add_zero_r(xh))
      +hct = count_go_exact(fuel, t, L.KSeq{}, target, prog, sem, env, scrut, tail, hpsrc, ht_src)
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(ch, ct), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, ch, target, prog, sem, env, scrut), L.eval_count_go(fuel, ct, target, prog, sem, env, scrut)), combine_add_eval(fuel, ch, ct, target, prog, sem, env, scrut)) : {_ == Nat.add(Nat.add(xh, xt), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, ch, target, prog, sem, env, scrut), xh, hch) : {Nat.add(_, L.eval_count_go(fuel, ct, target, prog, sem, env, scrut)) == Nat.add(Nat.add(xh, xt), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, ct, target, prog, sem, env, scrut), Nat.add(xt, tv), hct) : {Nat.add(xh, _) == Nat.add(Nat.add(xh, xt), tv) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(xh, xt), tv), Nat.add(xh, Nat.add(xt, tv)), nat_add_assoc(xh, xt, tv))
    case _ P.BindNil{} L.KBind{}:
      {==}
    case _ P.BindCons{_, _, +val, +rest} L.KBind{}:
      +tv = L.eval_count_go(fuel, tail, target, prog, sem, env, scrut)
      +hv_src = and_fst(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(rest, L.KBind{}), hesrc)
      +hr_src = and_snd(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(rest, L.KBind{}), hesrc)
      +cv = r_count_go(val, target, P.NatVal{0n})
      +cr = r_count_go(rest, target, tail)
      +xv = L.exec_calls_go(fuel, val, target, prog, sem, env, scrut)
      +xr = L.exec_calls_go(fuel, rest, target, prog, sem, env, scrut)
      +hcv = Equal.trans(Nat, L.eval_count_go(fuel, cv, target, prog, sem, env, scrut), Nat.add(xv, 0n), xv,
        count_go_exact(fuel, val, L.KExpr{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, hv_src), nat_add_zero_r(xv))
      +hcr = count_go_exact(fuel, rest, L.KBind{}, target, prog, sem, env, scrut, tail, hpsrc, hr_src)
      %Equal.sym(Nat, L.eval_count_go(fuel, P.combine_add(cv, cr), target, prog, sem, env, scrut), Nat.add(L.eval_count_go(fuel, cv, target, prog, sem, env, scrut), L.eval_count_go(fuel, cr, target, prog, sem, env, scrut)), combine_add_eval(fuel, cv, cr, target, prog, sem, env, scrut)) : {_ == Nat.add(Nat.add(xv, xr), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, cv, target, prog, sem, env, scrut), xv, hcv) : {Nat.add(_, L.eval_count_go(fuel, cr, target, prog, sem, env, scrut)) == Nat.add(Nat.add(xv, xr), tv) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, cr, target, prog, sem, env, scrut), Nat.add(xr, tv), hcr) : {Nat.add(xv, _) == Nat.add(Nat.add(xv, xr), tv) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(xv, xr), tv), Nat.add(xv, Nat.add(xr, tv)), nat_add_assoc(xv, xr, tv))
    case _ P.ArmNil{} L.KArm{}:
      {==}
    case _ P.ArmCons{+arm_id, +tag, +body, +rest} L.KArm{}:
      +hb_src = and_fst(L.is_source_kind(body, L.KExpr{}), L.is_source_kind(rest, L.KArm{}), hesrc)
      +hr_src = and_snd(L.is_source_kind(body, L.KExpr{}), L.is_source_kind(rest, L.KArm{}), hesrc)
      +cb = r_count_go(body, target, P.NatVal{0n})
      +cr = r_count_go(rest, target, P.NatVal{0n})
      +aenv = L.sem_arm_env(sem, arm_id, scrut, env)
      +xb = L.exec_calls_go(fuel, body, target, prog, sem, aenv, scrut)
      +xr = L.exec_calls_go(fuel, rest, target, prog, sem, env, scrut)
      +m = L.arm_matches(tag, scrut)
      +hcb = Equal.trans(Nat, L.eval_count_go(fuel, cb, target, prog, sem, aenv, scrut), Nat.add(xb, 0n), xb,
        count_go_exact(fuel, body, L.KExpr{}, target, prog, sem, aenv, scrut, P.NatVal{0n}, hpsrc, hb_src), nat_add_zero_r(xb))
      +hcr = count_go_exact(fuel, rest, L.KArm{}, target, prog, sem, env, scrut, P.NatVal{0n}, hpsrc, hr_src)
      %Equal.sym(Nat, L.eval_count_go(fuel, cb, target, prog, sem, aenv, scrut), xb, hcb) : {Bool.pick(Nat, m, _, L.eval_count_go(fuel, cr, target, prog, sem, env, scrut)) == Bool.pick(Nat, m, xb, xr) : Nat}
      %Equal.sym(Nat, L.eval_count_go(fuel, cr, target, prog, sem, env, scrut), xr, hcr) : {Bool.pick(Nat, m, xb, _) == Bool.pick(Nat, m, xb, xr) : Nat}
      {==}
    case _ P.DerivedCall{id, fn, args} _:
      bool_absurd_ft({L.eval_count_go(fuel, r_count_go(P.DerivedCall{id, fn, args}, target, tail), target, prog, sem, env, scrut) == Bool.pick(Nat, is_karm(k), L.exec_calls_go(fuel, P.DerivedCall{id, fn, args}, target, prog, sem, env, scrut), Nat.add(L.exec_calls_go(fuel, P.DerivedCall{id, fn, args}, target, prog, sem, env, scrut), L.eval_count_go(fuel, tail, target, prog, sem, env, scrut))) : Nat}, hesrc)
    case _ _ L.KExpr{}:
      bool_absurd_ft({L.eval_count_go(fuel, r_count_go(e, target, tail), target, prog, sem, env, scrut) == Bool.pick(Nat, is_karm(L.KExpr{}), L.exec_calls_go(fuel, e, target, prog, sem, env, scrut), Nat.add(L.exec_calls_go(fuel, e, target, prog, sem, env, scrut), L.eval_count_go(fuel, tail, target, prog, sem, env, scrut))) : Nat}, hesrc)
    case _ _ L.KSeq{}:
      bool_absurd_ft({L.eval_count_go(fuel, r_count_go(e, target, tail), target, prog, sem, env, scrut) == Bool.pick(Nat, is_karm(L.KSeq{}), L.exec_calls_go(fuel, e, target, prog, sem, env, scrut), Nat.add(L.exec_calls_go(fuel, e, target, prog, sem, env, scrut), L.eval_count_go(fuel, tail, target, prog, sem, env, scrut))) : Nat}, hesrc)
    case _ _ L.KBind{}:
      bool_absurd_ft({L.eval_count_go(fuel, r_count_go(e, target, tail), target, prog, sem, env, scrut) == Bool.pick(Nat, is_karm(L.KBind{}), L.exec_calls_go(fuel, e, target, prog, sem, env, scrut), Nat.add(L.exec_calls_go(fuel, e, target, prog, sem, env, scrut), L.eval_count_go(fuel, tail, target, prog, sem, env, scrut))) : Nat}, hesrc)
    case _ _ L.KArm{}:
      bool_absurd_ft({L.eval_count_go(fuel, r_count_go(e, target, tail), target, prog, sem, env, scrut) == Bool.pick(Nat, is_karm(L.KArm{}), L.exec_calls_go(fuel, e, target, prog, sem, env, scrut), Nat.add(L.exec_calls_go(fuel, e, target, prog, sem, env, scrut), L.eval_count_go(fuel, tail, target, prog, sem, env, scrut))) : Nat}, hesrc)

law r_call_count_exact:
  for +fuel: Nat
  for +prog: List<&2, P.Def>
  for psrc: {L.prog_is_source(prog) == True{} : Bool}
  for +target: Nat
  for +sem: L.Sem
  for +env: L.Env
  for +e: P.Expr
  for esrc: {L.is_source(e) == True{} : Bool}
  {L.eval_count(fuel, r_count_expr(e, target), target, prog, sem, env) == L.exec_calls(fuel, e, target, prog, sem, env) : Nat}

def r_call_count_exact(fuel, prog, psrc, target, sem, env, e, esrc):
  +xc = L.exec_calls(fuel, e, target, prog, sem, env)
  Equal.trans(Nat,
    L.eval_count(fuel, r_count_expr(e, target), target, prog, sem, env),
    Nat.add(xc, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, env, L.VNil{})),
    xc,
    count_go_exact(fuel, e, L.KExpr{}, target, prog, sem, env, L.VNil{}, P.NatVal{0n}, psrc, esrc),
    Equal.trans(Nat,
      Nat.add(xc, L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, env, L.VNil{})),
      Nat.add(xc, 0n),
      xc,
      Equal.cong(Nat, Nat, x => Nat.add(xc, x),
        L.eval_count_go(fuel, P.NatVal{0n}, target, prog, sem, env, L.VNil{}),
        0n,
        eval_count_nat_eq(fuel, 0n, target, prog, sem, env, L.VNil{})),
      nat_add_zero_r(xc)))

def with_bool_true(-A: Type, +b: Bool, e: {b == True{} : Bool}, k: @+h: {b == True{} : Bool} -> A) -> A:
  match b:
    case True{}:
      k({==})
    case False{}:
      bool_absurd_ft(A, e)

def L.call_count_exact(fuel, prog, psrc, target, sem, env, e, esrc):
  with_bool_true({L.eval_count(fuel, P.count_expr(e, target), target, prog, sem, env) == L.exec_calls(fuel, e, target, prog, sem, env) : Nat},
    L.is_source(e), esrc,
    esrcp =>
      rewrite(P.Expr, r_count_expr(e, target), P.count_expr(e, target),
        ce => {L.eval_count(fuel, ce, target, prog, sem, env) == L.exec_calls(fuel, e, target, prog, sem, env) : Nat},
        Equal.sym(P.Expr, P.count_expr(e, target), r_count_expr(e, target), count_expr_refines(e, target, esrcp)),
        r_call_count_exact(fuel, prog, psrc, target, sem, env, e, esrcp)))

law nat_ge_one_succ:
  for +n: Nat
  {Nat.is_ge(1n+n, 1n) == True{} : Bool}

def nat_ge_one_succ(n):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def L.call_count_positive(fuel, prog, psrc, target, sem, env, e, esrc):
  %Equal.sym(Nat, L.eval_count_go(fuel, P.Add{0n, P.NatVal{1n}, P.count_expr(e, target)}, target, prog, sem, env, L.VNil{}), Nat.add(L.eval_count_go(fuel, P.NatVal{1n}, target, prog, sem, env, L.VNil{}), L.eval_count_go(fuel, P.count_expr(e, target), target, prog, sem, env, L.VNil{})), eval_count_add_eq(fuel, 0n, P.NatVal{1n}, P.count_expr(e, target), target, prog, sem, env, L.VNil{})) : {Nat.is_ge(_, 1n) == True{} : Bool}
  %Equal.sym(Nat, L.eval_count_go(fuel, P.NatVal{1n}, target, prog, sem, env, L.VNil{}), 1n, eval_count_nat_eq(fuel, 1n, target, prog, sem, env, L.VNil{})) : {Nat.is_ge(Nat.add(_, L.eval_count_go(fuel, P.count_expr(e, target), target, prog, sem, env, L.VNil{})), 1n) == True{} : Bool}
  nat_ge_one_succ(L.eval_count(fuel, P.count_expr(e, target), target, prog, sem, env))


# ===========================================================================
# Section 5: Refinement proofs (fast NatTree / StrSet / tail-recursive pass)
# ===========================================================================

# --- 5.1: Bool.or rotation helpers and Nat.cmp strict total order ---

law or_assoc:
  for a: Bool
  for b: Bool
  for c: Bool
  {Bool.or(Bool.or(a, b), c) == Bool.or(a, Bool.or(b, c)) : Bool}

def or_assoc(a, b, c):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

law or_comm:
  for a: Bool
  for b: Bool
  {Bool.or(a, b) == Bool.or(b, a) : Bool}

def or_comm(a, b):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

law or_idem:
  for a: Bool
  {Bool.or(a, a) == a : Bool}

def or_idem(a):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

law or_bal_ll:
  for k: Bool
  for y: Bool
  for +u: Bool
  for +c: Bool
  for +r: Bool
  {Bool.or(y, Bool.or(u, Bool.or(k, Bool.or(c, r))))
    == Bool.or(k, Bool.or(Bool.or(y, Bool.or(u, c)), r)) : Bool}

def or_bal_ll(k, y, u, c, r):
  match k y:
    case True{} True{}:
      {==}
    case True{} False{}:
      or_true_r(u)
    case False{} True{}:
      {==}
    case False{} False{}:
      Equal.sym(Bool, Bool.or(Bool.or(u, c), r), Bool.or(u, Bool.or(c, r)), or_assoc(u, c, r))

law or_bal_lr:
  for k: Bool
  for x: Bool
  for y: Bool
  for +a: Bool
  for +b: Bool
  for +c: Bool
  for +r: Bool
  {Bool.or(y, Bool.or(Bool.or(x, Bool.or(a, b)), Bool.or(k, Bool.or(c, r))))
    == Bool.or(k, Bool.or(Bool.or(x, Bool.or(a, Bool.or(y, Bool.or(b, c)))), r)) : Bool}

def or_bal_lr(k, x, y, a, b, c, r):
  match k x y:
    case True{} _ True{}:
      {==}
    case True{} _ False{}:
      or_true_r(Bool.or(x, Bool.or(a, b)))
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      Equal.sym(Bool, Bool.or(Bool.or(a, True{}), r), True{},
        Equal.trans(Bool, Bool.or(Bool.or(a, True{}), r), Bool.or(True{}, r), True{},
          Equal.cong(Bool, Bool, z => Bool.or(z, r), Bool.or(a, True{}), True{}, or_true_r(a)),
          {==}))
    case False{} False{} False{}:
      Equal.trans(Bool,
        Bool.or(Bool.or(a, b), Bool.or(c, r)),
        Bool.or(a, Bool.or(b, Bool.or(c, r))),
        Bool.or(Bool.or(a, Bool.or(b, c)), r),
        or_assoc(a, b, Bool.or(c, r)),
        Equal.sym(Bool,
          Bool.or(Bool.or(a, Bool.or(b, c)), r),
          Bool.or(a, Bool.or(b, Bool.or(c, r))),
          Equal.trans(Bool,
            Bool.or(Bool.or(a, Bool.or(b, c)), r),
            Bool.or(a, Bool.or(Bool.or(b, c), r)),
            Bool.or(a, Bool.or(b, Bool.or(c, r))),
            or_assoc(a, Bool.or(b, c), r),
            Equal.cong(Bool, Bool, z => Bool.or(a, z), Bool.or(Bool.or(b, c), r), Bool.or(b, Bool.or(c, r)), or_assoc(b, c, r)))))

law or_bal_rl:
  for k: Bool
  for y: Bool
  for z: Bool
  for +l: Bool
  for +b: Bool
  for +c: Bool
  for +d: Bool
  {Bool.or(y, Bool.or(Bool.or(k, Bool.or(l, b)), Bool.or(z, Bool.or(c, d))))
    == Bool.or(k, Bool.or(l, Bool.or(z, Bool.or(Bool.or(y, Bool.or(b, c)), d)))) : Bool}

def or_bal_rl(k, y, z, l, b, c, d):
  match k y z:
    case True{} True{} _:
      {==}
    case True{} False{} _:
      {==}
    case False{} True{} True{}:
      Equal.sym(Bool, Bool.or(l, True{}), True{}, or_true_r(l))
    case False{} True{} False{}:
      Equal.sym(Bool, Bool.or(l, True{}), True{}, or_true_r(l))
    case False{} False{} True{}:
      Equal.trans(Bool,
        Bool.or(Bool.or(l, b), True{}),
        True{},
        Bool.or(l, True{}),
        or_true_r(Bool.or(l, b)),
        Equal.sym(Bool, Bool.or(l, True{}), True{}, or_true_r(l)))
    case False{} False{} False{}:
      Equal.trans(Bool,
        Bool.or(Bool.or(l, b), Bool.or(c, d)),
        Bool.or(l, Bool.or(b, Bool.or(c, d))),
        Bool.or(l, Bool.or(Bool.or(b, c), d)),
        or_assoc(l, b, Bool.or(c, d)),
        Equal.cong(Bool, Bool, w => Bool.or(l, w),
          Bool.or(b, Bool.or(c, d)),
          Bool.or(Bool.or(b, c), d),
          Equal.sym(Bool, Bool.or(Bool.or(b, c), d), Bool.or(b, Bool.or(c, d)), or_assoc(b, c, d))))

law or_bal_rr:
  for k: Bool
  for y: Bool
  for +l: Bool
  for +b: Bool
  for +v: Bool
  {Bool.or(y, Bool.or(Bool.or(k, Bool.or(l, b)), v))
    == Bool.or(k, Bool.or(l, Bool.or(y, Bool.or(b, v)))) : Bool}

def or_bal_rr(k, y, l, b, v):
  match k y:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      Equal.sym(Bool, Bool.or(l, True{}), True{}, or_true_r(l))
    case False{} False{}:
      or_assoc(l, b, v)

law or_pull_l:
  for +p: Bool
  for +a: Bool
  for +b: Bool
  for +c: Bool
  {Bool.or(a, Bool.or(Bool.or(p, b), c)) == Bool.or(p, Bool.or(a, Bool.or(b, c))) : Bool}

def or_pull_l(p, a, b, c):
  Equal.trans(Bool,
    Bool.or(a, Bool.or(Bool.or(p, b), c)),
    Bool.or(a, Bool.or(p, Bool.or(b, c))),
    Bool.or(p, Bool.or(a, Bool.or(b, c))),
    Equal.cong(Bool, Bool, z => Bool.or(a, z), Bool.or(Bool.or(p, b), c), Bool.or(p, Bool.or(b, c)), or_assoc(p, b, c)),
    Equal.trans(Bool,
      Bool.or(a, Bool.or(p, Bool.or(b, c))),
      Bool.or(Bool.or(a, p), Bool.or(b, c)),
      Bool.or(p, Bool.or(a, Bool.or(b, c))),
      Equal.sym(Bool, Bool.or(Bool.or(a, p), Bool.or(b, c)), Bool.or(a, Bool.or(p, Bool.or(b, c))), or_assoc(a, p, Bool.or(b, c))),
      Equal.trans(Bool,
        Bool.or(Bool.or(a, p), Bool.or(b, c)),
        Bool.or(Bool.or(p, a), Bool.or(b, c)),
        Bool.or(p, Bool.or(a, Bool.or(b, c))),
        Equal.cong(Bool, Bool, z => Bool.or(z, Bool.or(b, c)), Bool.or(a, p), Bool.or(p, a), or_comm(a, p)),
        or_assoc(p, a, Bool.or(b, c)))))

law or_pull_r:
  for +p: Bool
  for +a: Bool
  for +b: Bool
  for +c: Bool
  {Bool.or(a, Bool.or(b, Bool.or(p, c))) == Bool.or(p, Bool.or(a, Bool.or(b, c))) : Bool}

def or_pull_r(p, a, b, c):
  Equal.trans(Bool,
    Bool.or(a, Bool.or(b, Bool.or(p, c))),
    Bool.or(a, Bool.or(p, Bool.or(b, c))),
    Bool.or(p, Bool.or(a, Bool.or(b, c))),
    Equal.cong(Bool, Bool, z => Bool.or(a, z), Bool.or(b, Bool.or(p, c)), Bool.or(p, Bool.or(b, c)),
      Equal.trans(Bool,
        Bool.or(b, Bool.or(p, c)),
        Bool.or(Bool.or(b, p), c),
        Bool.or(p, Bool.or(b, c)),
        Equal.sym(Bool, Bool.or(Bool.or(b, p), c), Bool.or(b, Bool.or(p, c)), or_assoc(b, p, c)),
        Equal.trans(Bool,
          Bool.or(Bool.or(b, p), c),
          Bool.or(Bool.or(p, b), c),
          Bool.or(p, Bool.or(b, c)),
          Equal.cong(Bool, Bool, z => Bool.or(z, c), Bool.or(b, p), Bool.or(p, b), or_comm(b, p)),
          or_assoc(p, b, c)))),
    Equal.trans(Bool,
      Bool.or(a, Bool.or(p, Bool.or(b, c))),
      Bool.or(Bool.or(a, p), Bool.or(b, c)),
      Bool.or(p, Bool.or(a, Bool.or(b, c))),
      Equal.sym(Bool, Bool.or(Bool.or(a, p), Bool.or(b, c)), Bool.or(a, Bool.or(p, Bool.or(b, c))), or_assoc(a, p, Bool.or(b, c))),
      Equal.trans(Bool,
        Bool.or(Bool.or(a, p), Bool.or(b, c)),
        Bool.or(Bool.or(p, a), Bool.or(b, c)),
        Bool.or(p, Bool.or(a, Bool.or(b, c))),
        Equal.cong(Bool, Bool, z => Bool.or(z, Bool.or(b, c)), Bool.or(a, p), Bool.or(p, a), or_comm(a, p)),
        or_assoc(p, a, Bool.or(b, c)))))

law nat_cmp_refl:
  for a: Nat
  {Nat.cmp(a, a) == EQ{} : Cmp}

def nat_cmp_refl(a):
  match a:
    case 0n:
      {==}
    case 1n+ap:
      nat_cmp_refl(ap)

law nat_cmp_eq_to_eq:
  for a: Nat
  for b: Nat
  for h: {Nat.cmp(a, b) == EQ{} : Cmp}
  {a == b : Nat}

def nat_cmp_eq_to_eq(a, b, h):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      bool_absurd({0n == 1n+bp : Nat}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), LT{}, EQ{}, h))
    case 1n+ap 0n:
      bool_absurd({1n+ap == 0n : Nat}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), GT{}, EQ{}, h))
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, x => 1n+x, ap, bp, nat_cmp_eq_to_eq(ap, bp, h))

law nat_cmp_lt_gt:
  for a: Nat
  for b: Nat
  for h: {Nat.cmp(a, b) == LT{} : Cmp}
  {Nat.cmp(b, a) == GT{} : Cmp}

def nat_cmp_lt_gt(a, b, h):
  match a b:
    case 0n 0n:
      bool_absurd_ft({EQ{} == GT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), EQ{}, LT{}, h))
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      bool_absurd_ft({LT{} == GT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), GT{}, LT{}, h))
    case 1n+ap 1n+bp:
      nat_cmp_lt_gt(ap, bp, h)

law nat_cmp_gt_lt:
  for a: Nat
  for b: Nat
  for h: {Nat.cmp(a, b) == GT{} : Cmp}
  {Nat.cmp(b, a) == LT{} : Cmp}

def nat_cmp_gt_lt(a, b, h):
  match a b:
    case 0n 0n:
      bool_absurd_ft({EQ{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), EQ{}, GT{}, h))
    case 0n 1n+_:
      bool_absurd_ft({GT{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), LT{}, GT{}, h))
    case 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp:
      nat_cmp_gt_lt(ap, bp, h)

law nat_cmp_lt_trans:
  for a: Nat
  for b: Nat
  for c: Nat
  for hab: {Nat.cmp(a, b) == LT{} : Cmp}
  for hbc: {Nat.cmp(b, c) == LT{} : Cmp}
  {Nat.cmp(a, c) == LT{} : Cmp}

def nat_cmp_lt_trans(a, b, c, hab, hbc):
  match a b c:
    case 0n 0n _:
      bool_absurd_ft({Nat.cmp(0n, c) == LT{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), EQ{}, LT{}, hab))
    case 0n 1n+_ 0n:
      bool_absurd_ft({EQ{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), GT{}, LT{}, hbc))
    case 0n 1n+_ 1n+_:
      {==}
    case 1n+ap 0n _:
      bool_absurd_ft({Nat.cmp(1n+ap, c) == LT{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), GT{}, LT{}, hab))
    case 1n+ap 1n+bp 0n:
      bool_absurd_ft({GT{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), GT{}, LT{}, hbc))
    case 1n+ap 1n+bp 1n+cp:
      nat_cmp_lt_trans(ap, bp, cp, hab, hbc)

law nat_eq_sym:
  for a: Nat
  for b: Nat
  {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}

def nat_eq_sym(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp:
      nat_eq_sym(ap, bp)

law cmp_is_lt_to_eq:
  for c: Cmp
  for h: {Cmp.is_lt(c) == True{} : Bool}
  {c == LT{} : Cmp}

def cmp_is_lt_to_eq(c, h):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      bool_absurd_ft({EQ{} == LT{} : Cmp}, h)
    case GT{}:
      bool_absurd_ft({GT{} == LT{} : Cmp}, h)

law cmp_is_eq_to_eq:
  for c: Cmp
  for h: {Cmp.is_eq(c) == True{} : Bool}
  {c == EQ{} : Cmp}

def cmp_is_eq_to_eq(c, h):
  match c:
    case LT{}:
      bool_absurd_ft({LT{} == EQ{} : Cmp}, h)
    case EQ{}:
      {==}
    case GT{}:
      bool_absurd_ft({GT{} == EQ{} : Cmp}, h)

# --- 5.2: NatTree (Okasaki red-black tree) refinement ---

def nat_gt_lo(lo: Maybe<&2, Nat>, x: Nat) -> Bool:
  match lo:
    case None{}:
      True{}
    case Some{a}:
      Cmp.is_lt(Nat.cmp(a, x))

def nat_lt_hi(x: Nat, hi: Maybe<&2, Nat>) -> Bool:
  match hi:
    case None{}:
      True{}
    case Some{b}:
      Cmp.is_lt(Nat.cmp(x, b))

def nt_bst(t: P.NatTree, +lo: Maybe<&2, Nat>, +hi: Maybe<&2, Nat>) -> Bool:
  match t:
    case P.NTip{}:
      True{}
    case P.NNode{_, l, +k, r}:
      Bool.and(nat_gt_lo(lo, k),
        Bool.and(nat_lt_hi(k, hi),
          Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi))))

def nt_mem(t: P.NatTree, +q: Nat) -> Bool:
  match t:
    case P.NTip{}:
      False{}
    case P.NNode{_, l, k, r}:
      Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q)))

law nat_gt_lo_trans:
  for lo: Maybe<&2, Nat>
  for +a: Nat
  for +b: Nat
  for hla: {nat_gt_lo(lo, a) == True{} : Bool}
  for hab: {Nat.cmp(a, b) == LT{} : Cmp}
  {nat_gt_lo(lo, b) == True{} : Bool}

def nat_gt_lo_trans(lo, a, b, hla, hab):
  match lo:
    case None{}:
      {==}
    case Some{+x}:
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(x, b), LT{},
        nat_cmp_lt_trans(x, a, b, cmp_is_lt_to_eq(Nat.cmp(x, a), hla), hab))

law nat_lt_hi_trans:
  for hi: Maybe<&2, Nat>
  for +a: Nat
  for +b: Nat
  for hab: {Nat.cmp(a, b) == LT{} : Cmp}
  for hbh: {nat_lt_hi(b, hi) == True{} : Bool}
  {nat_lt_hi(a, hi) == True{} : Bool}

def nat_lt_hi_trans(hi, a, b, hab, hbh):
  match hi:
    case None{}:
      {==}
    case Some{+x}:
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(a, x), LT{},
        nat_cmp_lt_trans(a, b, x, hab, cmp_is_lt_to_eq(Nat.cmp(b, x), hbh)))

law nt_mem_blacken:
  for t: P.NatTree
  for +q: Nat
  {nt_mem(P.nat_blacken(t), q) == nt_mem(t, q) : Bool}

def nt_mem_blacken(t, q):
  match t:
    case P.NTip{}:
      {==}
    case P.NNode{_, _, _, _}:
      {==}

law nt_bst_blacken:
  for t: P.NatTree
  for +lo: Maybe<&2, Nat>
  for +hi: Maybe<&2, Nat>
  for h: {nt_bst(t, lo, hi) == True{} : Bool}
  {nt_bst(P.nat_blacken(t), lo, hi) == True{} : Bool}

def nt_bst_blacken(t, lo, hi, h):
  match t:
    case P.NTip{}:
      {==}
    case P.NNode{_, _, _, _}:
      h

law nt_mem_bal_l.lr:
  for +ll: P.NatTree
  for +x: Nat
  for lr: P.NatTree
  for +k: Nat
  for +r: P.NatTree
  for +q: Nat
  {nt_mem(P.nat_bal_l.lr(ll, x, lr, k, r), q) == nt_mem(P.NNode{P.Blk{}, P.NNode{P.Red{}, ll, x, lr}, k, r}, q) : Bool}

def nt_mem_bal_l.lr(ll, x, lr, k, r, q):
  match lr:
    case P.NTip{}:
      {==}
    case P.NNode{P.Blk{}, _, _, _}:
      {==}
    case P.NNode{P.Red{}, +b, +y, +c}:
      or_bal_lr(Nat.is_eq(q, k), Nat.is_eq(q, x), Nat.is_eq(q, y), nt_mem(ll, q), nt_mem(b, q), nt_mem(c, q), nt_mem(r, q))

law nt_mem_bal_l:
  for col: P.Color
  for l: P.NatTree
  for +k: Nat
  for +r: P.NatTree
  for +q: Nat
  {nt_mem(P.nat_bal_l(col, l, k, r), q) == nt_mem(P.NNode{col, l, k, r}, q) : Bool}

def nt_mem_bal_l(col, l, k, r, q):
  match col:
    case P.Red{}:
      {==}
    case P.Blk{}:
      match l:
        case P.NTip{}:
          {==}
        case P.NNode{P.Blk{}, _, _, _}:
          {==}
        case P.NNode{P.Red{}, ll, +y, +lr}:
          match ll:
            case P.NTip{}:
              nt_mem_bal_l.lr(P.NTip{}, y, lr, k, r, q)
            case P.NNode{P.Blk{}, a, x, b}:
              nt_mem_bal_l.lr(P.NNode{P.Blk{}, a, x, b}, y, lr, k, r, q)
            case P.NNode{P.Red{}, +a, +x, +b}:
              or_bal_ll(Nat.is_eq(q, k), Nat.is_eq(q, y), Bool.or(Nat.is_eq(q, x), Bool.or(nt_mem(a, q), nt_mem(b, q))), nt_mem(lr, q), nt_mem(r, q))

law nt_mem_bal_r.rr:
  for +l: P.NatTree
  for +k: Nat
  for +rl: P.NatTree
  for +y: Nat
  for rr: P.NatTree
  for +q: Nat
  {nt_mem(P.nat_bal_r.rr(l, k, rl, y, rr), q) == nt_mem(P.NNode{P.Blk{}, l, k, P.NNode{P.Red{}, rl, y, rr}}, q) : Bool}

def nt_mem_bal_r.rr(l, k, rl, y, rr, q):
  match rr:
    case P.NTip{}:
      {==}
    case P.NNode{P.Blk{}, _, _, _}:
      {==}
    case P.NNode{P.Red{}, +c, +z, +d}:
      or_bal_rr(Nat.is_eq(q, k), Nat.is_eq(q, y), nt_mem(l, q), nt_mem(rl, q), Bool.or(Nat.is_eq(q, z), Bool.or(nt_mem(c, q), nt_mem(d, q))))

law nt_mem_bal_r:
  for col: P.Color
  for r: P.NatTree
  for +l: P.NatTree
  for +k: Nat
  for +q: Nat
  {nt_mem(P.nat_bal_r(col, r, l, k), q) == nt_mem(P.NNode{col, l, k, r}, q) : Bool}

def nt_mem_bal_r(col, r, l, k, q):
  match col:
    case P.Red{}:
      {==}
    case P.Blk{}:
      match r:
        case P.NTip{}:
          {==}
        case P.NNode{P.Blk{}, _, _, _}:
          {==}
        case P.NNode{P.Red{}, rl, +z, +rr}:
          match rl:
            case P.NTip{}:
              nt_mem_bal_r.rr(l, k, P.NTip{}, z, rr, q)
            case P.NNode{P.Blk{}, b, y, c}:
              nt_mem_bal_r.rr(l, k, P.NNode{P.Blk{}, b, y, c}, z, rr, q)
            case P.NNode{P.Red{}, +b, +y, +c}:
              or_bal_rl(Nat.is_eq(q, k), Nat.is_eq(q, y), Nat.is_eq(q, z), nt_mem(l, q), nt_mem(b, q), nt_mem(c, q), nt_mem(rr, q))

law nt_bst_bal_l.lr:
  for +ll: P.NatTree
  for +x: Nat
  for lr: P.NatTree
  for +k: Nat
  for +r: P.NatTree
  for +lo: Maybe<&2, Nat>
  for +hi: Maybe<&2, Nat>
  for +hlk: {nat_gt_lo(lo, k) == True{} : Bool}
  for +hkh: {nat_lt_hi(k, hi) == True{} : Bool}
  for +hl: {nt_bst(P.NNode{P.Red{}, ll, x, lr}, lo, Some{k}) == True{} : Bool}
  for +hr: {nt_bst(r, Some{k}, hi) == True{} : Bool}
  {nt_bst(P.nat_bal_l.lr(ll, x, lr, k, r), lo, hi) == True{} : Bool}

def nt_bst_bal_l.lr(ll, x, lr, k, r, lo, hi, hlk, hkh, hl, hr):
  match lr:
    case P.NTip{}:
      and_both(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(P.NNode{P.Red{}, ll, x, P.NTip{}}, lo, Some{k}), nt_bst(r, Some{k}, hi))),
        hlk, and_both(nat_lt_hi(k, hi), Bool.and(nt_bst(P.NNode{P.Red{}, ll, x, P.NTip{}}, lo, Some{k}), nt_bst(r, Some{k}, hi)),
          hkh, and_both(nt_bst(P.NNode{P.Red{}, ll, x, P.NTip{}}, lo, Some{k}), nt_bst(r, Some{k}, hi), hl, hr)))
    case P.NNode{P.Blk{}, +b, +y, +c}:
      and_both(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(P.NNode{P.Red{}, ll, x, P.NNode{P.Blk{}, b, y, c}}, lo, Some{k}), nt_bst(r, Some{k}, hi))),
        hlk, and_both(nat_lt_hi(k, hi), Bool.and(nt_bst(P.NNode{P.Red{}, ll, x, P.NNode{P.Blk{}, b, y, c}}, lo, Some{k}), nt_bst(r, Some{k}, hi)),
          hkh, and_both(nt_bst(P.NNode{P.Red{}, ll, x, P.NNode{P.Blk{}, b, y, c}}, lo, Some{k}), nt_bst(r, Some{k}, hi), hl, hr)))
    case P.NNode{P.Red{}, +b, +y, +c}:
      +hlx = and_fst(nat_gt_lo(lo, x), Bool.and(Cmp.is_lt(Nat.cmp(x, k)), Bool.and(nt_bst(ll, lo, Some{x}), nt_bst(P.NNode{P.Red{}, b, y, c}, Some{x}, Some{k}))), hl)
      +h1 = and_snd(nat_gt_lo(lo, x), Bool.and(Cmp.is_lt(Nat.cmp(x, k)), Bool.and(nt_bst(ll, lo, Some{x}), nt_bst(P.NNode{P.Red{}, b, y, c}, Some{x}, Some{k}))), hl)
      +h2 = and_snd(Cmp.is_lt(Nat.cmp(x, k)), Bool.and(nt_bst(ll, lo, Some{x}), nt_bst(P.NNode{P.Red{}, b, y, c}, Some{x}, Some{k})), h1)
      +ha = and_fst(nt_bst(ll, lo, Some{x}), nt_bst(P.NNode{P.Red{}, b, y, c}, Some{x}, Some{k}), h2)
      +hyn = and_snd(nt_bst(ll, lo, Some{x}), nt_bst(P.NNode{P.Red{}, b, y, c}, Some{x}, Some{k}), h2)
      +hxy = and_fst(Cmp.is_lt(Nat.cmp(x, y)), Bool.and(Cmp.is_lt(Nat.cmp(y, k)), Bool.and(nt_bst(b, Some{x}, Some{y}), nt_bst(c, Some{y}, Some{k}))), hyn)
      +hy1 = and_snd(Cmp.is_lt(Nat.cmp(x, y)), Bool.and(Cmp.is_lt(Nat.cmp(y, k)), Bool.and(nt_bst(b, Some{x}, Some{y}), nt_bst(c, Some{y}, Some{k}))), hyn)
      +hyk = and_fst(Cmp.is_lt(Nat.cmp(y, k)), Bool.and(nt_bst(b, Some{x}, Some{y}), nt_bst(c, Some{y}, Some{k})), hy1)
      +hy2 = and_snd(Cmp.is_lt(Nat.cmp(y, k)), Bool.and(nt_bst(b, Some{x}, Some{y}), nt_bst(c, Some{y}, Some{k})), hy1)
      +hb = and_fst(nt_bst(b, Some{x}, Some{y}), nt_bst(c, Some{y}, Some{k}), hy2)
      +hc = and_snd(nt_bst(b, Some{x}, Some{y}), nt_bst(c, Some{y}, Some{k}), hy2)
      +hly = nat_gt_lo_trans(lo, x, y, hlx, cmp_is_lt_to_eq(Nat.cmp(x, y), hxy))
      +hyh = nat_lt_hi_trans(hi, y, k, cmp_is_lt_to_eq(Nat.cmp(y, k), hyk), hkh)
      and_both(nat_gt_lo(lo, y), Bool.and(nat_lt_hi(y, hi), Bool.and(nt_bst(P.NNode{P.Blk{}, ll, x, b}, lo, Some{y}), nt_bst(P.NNode{P.Blk{}, c, k, r}, Some{y}, hi))),
        hly,
        and_both(nat_lt_hi(y, hi), Bool.and(nt_bst(P.NNode{P.Blk{}, ll, x, b}, lo, Some{y}), nt_bst(P.NNode{P.Blk{}, c, k, r}, Some{y}, hi)),
          hyh,
          and_both(nt_bst(P.NNode{P.Blk{}, ll, x, b}, lo, Some{y}), nt_bst(P.NNode{P.Blk{}, c, k, r}, Some{y}, hi),
            and_both(nat_gt_lo(lo, x), Bool.and(Cmp.is_lt(Nat.cmp(x, y)), Bool.and(nt_bst(ll, lo, Some{x}), nt_bst(b, Some{x}, Some{y}))),
              hlx,
              and_both(Cmp.is_lt(Nat.cmp(x, y)), Bool.and(nt_bst(ll, lo, Some{x}), nt_bst(b, Some{x}, Some{y})),
                hxy,
                and_both(nt_bst(ll, lo, Some{x}), nt_bst(b, Some{x}, Some{y}), ha, hb))),
            and_both(Cmp.is_lt(Nat.cmp(y, k)), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(c, Some{y}, Some{k}), nt_bst(r, Some{k}, hi))),
              hyk,
              and_both(nat_lt_hi(k, hi), Bool.and(nt_bst(c, Some{y}, Some{k}), nt_bst(r, Some{k}, hi)),
                hkh,
                and_both(nt_bst(c, Some{y}, Some{k}), nt_bst(r, Some{k}, hi), hc, hr))))))

law nt_bst_bal_l:
  for col: P.Color
  for +l: P.NatTree
  for +k: Nat
  for +r: P.NatTree
  for +lo: Maybe<&2, Nat>
  for +hi: Maybe<&2, Nat>
  for +hlk: {nat_gt_lo(lo, k) == True{} : Bool}
  for +hkh: {nat_lt_hi(k, hi) == True{} : Bool}
  for +hl: {nt_bst(l, lo, Some{k}) == True{} : Bool}
  for +hr: {nt_bst(r, Some{k}, hi) == True{} : Bool}
  {nt_bst(P.nat_bal_l(col, l, k, r), lo, hi) == True{} : Bool}

def nt_bst_bal_l(col, l, k, r, lo, hi, hlk, hkh, hl, hr):
  match col:
    case P.Red{}:
      and_both(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi))),
        hlk, and_both(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi)),
          hkh, and_both(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi), hl, hr)))
    case P.Blk{}:
      match l:
        case P.NTip{}:
          and_both(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(True{}, nt_bst(r, Some{k}, hi))),
            hlk, and_both(nat_lt_hi(k, hi), Bool.and(True{}, nt_bst(r, Some{k}, hi)),
              hkh, and_both(True{}, nt_bst(r, Some{k}, hi), {==}, hr)))
        case P.NNode{P.Blk{}, +a, +x, +b}:
          and_both(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(P.NNode{P.Blk{}, a, x, b}, lo, Some{k}), nt_bst(r, Some{k}, hi))),
            hlk, and_both(nat_lt_hi(k, hi), Bool.and(nt_bst(P.NNode{P.Blk{}, a, x, b}, lo, Some{k}), nt_bst(r, Some{k}, hi)),
              hkh, and_both(nt_bst(P.NNode{P.Blk{}, a, x, b}, lo, Some{k}), nt_bst(r, Some{k}, hi), hl, hr)))
        case P.NNode{P.Red{}, ll, +y, +lr}:
          match ll:
            case P.NTip{}:
              nt_bst_bal_l.lr(P.NTip{}, y, lr, k, r, lo, hi, hlk, hkh, hl, hr)
            case P.NNode{P.Blk{}, a, x, b}:
              nt_bst_bal_l.lr(P.NNode{P.Blk{}, a, x, b}, y, lr, k, r, lo, hi, hlk, hkh, hl, hr)
            case P.NNode{P.Red{}, +a, +x, +b}:
              +hly = and_fst(nat_gt_lo(lo, y), Bool.and(Cmp.is_lt(Nat.cmp(y, k)), Bool.and(nt_bst(P.NNode{P.Red{}, a, x, b}, lo, Some{y}), nt_bst(lr, Some{y}, Some{k}))), hl)
              +h1 = and_snd(nat_gt_lo(lo, y), Bool.and(Cmp.is_lt(Nat.cmp(y, k)), Bool.and(nt_bst(P.NNode{P.Red{}, a, x, b}, lo, Some{y}), nt_bst(lr, Some{y}, Some{k}))), hl)
              +hyk = and_fst(Cmp.is_lt(Nat.cmp(y, k)), Bool.and(nt_bst(P.NNode{P.Red{}, a, x, b}, lo, Some{y}), nt_bst(lr, Some{y}, Some{k})), h1)
              +h2 = and_snd(Cmp.is_lt(Nat.cmp(y, k)), Bool.and(nt_bst(P.NNode{P.Red{}, a, x, b}, lo, Some{y}), nt_bst(lr, Some{y}, Some{k})), h1)
              +hxnode = and_fst(nt_bst(P.NNode{P.Red{}, a, x, b}, lo, Some{y}), nt_bst(lr, Some{y}, Some{k}), h2)
              +hc = and_snd(nt_bst(P.NNode{P.Red{}, a, x, b}, lo, Some{y}), nt_bst(lr, Some{y}, Some{k}), h2)
              +hyh = nat_lt_hi_trans(hi, y, k, cmp_is_lt_to_eq(Nat.cmp(y, k), hyk), hkh)
              and_both(nat_gt_lo(lo, y), Bool.and(nat_lt_hi(y, hi), Bool.and(nt_bst(P.NNode{P.Blk{}, a, x, b}, lo, Some{y}), nt_bst(P.NNode{P.Blk{}, lr, k, r}, Some{y}, hi))),
                hly,
                and_both(nat_lt_hi(y, hi), Bool.and(nt_bst(P.NNode{P.Blk{}, a, x, b}, lo, Some{y}), nt_bst(P.NNode{P.Blk{}, lr, k, r}, Some{y}, hi)),
                  hyh,
                  and_both(nt_bst(P.NNode{P.Blk{}, a, x, b}, lo, Some{y}), nt_bst(P.NNode{P.Blk{}, lr, k, r}, Some{y}, hi),
                    hxnode,
                    and_both(Cmp.is_lt(Nat.cmp(y, k)), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(lr, Some{y}, Some{k}), nt_bst(r, Some{k}, hi))),
                      hyk,
                      and_both(nat_lt_hi(k, hi), Bool.and(nt_bst(lr, Some{y}, Some{k}), nt_bst(r, Some{k}, hi)),
                        hkh,
                        and_both(nt_bst(lr, Some{y}, Some{k}), nt_bst(r, Some{k}, hi), hc, hr))))))

law nt_bst_bal_r.rr:
  for +l: P.NatTree
  for +k: Nat
  for +rl: P.NatTree
  for +y: Nat
  for rr: P.NatTree
  for +lo: Maybe<&2, Nat>
  for +hi: Maybe<&2, Nat>
  for +hlk: {nat_gt_lo(lo, k) == True{} : Bool}
  for +hkh: {nat_lt_hi(k, hi) == True{} : Bool}
  for +hl: {nt_bst(l, lo, Some{k}) == True{} : Bool}
  for +hr: {nt_bst(P.NNode{P.Red{}, rl, y, rr}, Some{k}, hi) == True{} : Bool}
  {nt_bst(P.nat_bal_r.rr(l, k, rl, y, rr), lo, hi) == True{} : Bool}

def nt_bst_bal_r.rr(l, k, rl, y, rr, lo, hi, hlk, hkh, hl, hr):
  match rr:
    case P.NTip{}:
      and_both(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(P.NNode{P.Red{}, rl, y, P.NTip{}}, Some{k}, hi))),
        hlk, and_both(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(P.NNode{P.Red{}, rl, y, P.NTip{}}, Some{k}, hi)),
          hkh, and_both(nt_bst(l, lo, Some{k}), nt_bst(P.NNode{P.Red{}, rl, y, P.NTip{}}, Some{k}, hi), hl, hr)))
    case P.NNode{P.Blk{}, +c, +z, +d}:
      and_both(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(P.NNode{P.Red{}, rl, y, P.NNode{P.Blk{}, c, z, d}}, Some{k}, hi))),
        hlk, and_both(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(P.NNode{P.Red{}, rl, y, P.NNode{P.Blk{}, c, z, d}}, Some{k}, hi)),
          hkh, and_both(nt_bst(l, lo, Some{k}), nt_bst(P.NNode{P.Red{}, rl, y, P.NNode{P.Blk{}, c, z, d}}, Some{k}, hi), hl, hr)))
    case P.NNode{P.Red{}, +c, +z, +d}:
      +hky = and_fst(Cmp.is_lt(Nat.cmp(k, y)), Bool.and(nat_lt_hi(y, hi), Bool.and(nt_bst(rl, Some{k}, Some{y}), nt_bst(P.NNode{P.Red{}, c, z, d}, Some{y}, hi))), hr)
      +h1 = and_snd(Cmp.is_lt(Nat.cmp(k, y)), Bool.and(nat_lt_hi(y, hi), Bool.and(nt_bst(rl, Some{k}, Some{y}), nt_bst(P.NNode{P.Red{}, c, z, d}, Some{y}, hi))), hr)
      +hyh = and_fst(nat_lt_hi(y, hi), Bool.and(nt_bst(rl, Some{k}, Some{y}), nt_bst(P.NNode{P.Red{}, c, z, d}, Some{y}, hi)), h1)
      +h2 = and_snd(nat_lt_hi(y, hi), Bool.and(nt_bst(rl, Some{k}, Some{y}), nt_bst(P.NNode{P.Red{}, c, z, d}, Some{y}, hi)), h1)
      +hb = and_fst(nt_bst(rl, Some{k}, Some{y}), nt_bst(P.NNode{P.Red{}, c, z, d}, Some{y}, hi), h2)
      +hzn = and_snd(nt_bst(rl, Some{k}, Some{y}), nt_bst(P.NNode{P.Red{}, c, z, d}, Some{y}, hi), h2)
      +hly = nat_gt_lo_trans(lo, k, y, hlk, cmp_is_lt_to_eq(Nat.cmp(k, y), hky))
      and_both(nat_gt_lo(lo, y), Bool.and(nat_lt_hi(y, hi), Bool.and(nt_bst(P.NNode{P.Blk{}, l, k, rl}, lo, Some{y}), nt_bst(P.NNode{P.Blk{}, c, z, d}, Some{y}, hi))),
        hly,
        and_both(nat_lt_hi(y, hi), Bool.and(nt_bst(P.NNode{P.Blk{}, l, k, rl}, lo, Some{y}), nt_bst(P.NNode{P.Blk{}, c, z, d}, Some{y}, hi)),
          hyh,
          and_both(nt_bst(P.NNode{P.Blk{}, l, k, rl}, lo, Some{y}), nt_bst(P.NNode{P.Blk{}, c, z, d}, Some{y}, hi),
            and_both(nat_gt_lo(lo, k), Bool.and(Cmp.is_lt(Nat.cmp(k, y)), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(rl, Some{k}, Some{y}))),
              hlk,
              and_both(Cmp.is_lt(Nat.cmp(k, y)), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(rl, Some{k}, Some{y})),
                hky,
                and_both(nt_bst(l, lo, Some{k}), nt_bst(rl, Some{k}, Some{y}), hl, hb))),
            hzn)))

law nt_bst_bal_r:
  for col: P.Color
  for +r: P.NatTree
  for +l: P.NatTree
  for +k: Nat
  for +lo: Maybe<&2, Nat>
  for +hi: Maybe<&2, Nat>
  for +hlk: {nat_gt_lo(lo, k) == True{} : Bool}
  for +hkh: {nat_lt_hi(k, hi) == True{} : Bool}
  for +hl: {nt_bst(l, lo, Some{k}) == True{} : Bool}
  for +hr: {nt_bst(r, Some{k}, hi) == True{} : Bool}
  {nt_bst(P.nat_bal_r(col, r, l, k), lo, hi) == True{} : Bool}

def nt_bst_bal_r(col, r, l, k, lo, hi, hlk, hkh, hl, hr):
  match col:
    case P.Red{}:
      and_both(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi))),
        hlk, and_both(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi)),
          hkh, and_both(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi), hl, hr)))
    case P.Blk{}:
      match r:
        case P.NTip{}:
          and_both(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), True{})),
            hlk, and_both(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), True{}),
              hkh, and_both(nt_bst(l, lo, Some{k}), True{}, hl, {==})))
        case P.NNode{P.Blk{}, +b, +y, +c}:
          and_both(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(P.NNode{P.Blk{}, b, y, c}, Some{k}, hi))),
            hlk, and_both(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(P.NNode{P.Blk{}, b, y, c}, Some{k}, hi)),
              hkh, and_both(nt_bst(l, lo, Some{k}), nt_bst(P.NNode{P.Blk{}, b, y, c}, Some{k}, hi), hl, hr)))
        case P.NNode{P.Red{}, rl, +z, +rr}:
          match rl:
            case P.NTip{}:
              nt_bst_bal_r.rr(l, k, P.NTip{}, z, rr, lo, hi, hlk, hkh, hl, hr)
            case P.NNode{P.Blk{}, b, y, c}:
              nt_bst_bal_r.rr(l, k, P.NNode{P.Blk{}, b, y, c}, z, rr, lo, hi, hlk, hkh, hl, hr)
            case P.NNode{P.Red{}, +b, +y, +c}:
              +h1 = and_snd(Cmp.is_lt(Nat.cmp(k, z)), Bool.and(nat_lt_hi(z, hi), Bool.and(nt_bst(P.NNode{P.Red{}, b, y, c}, Some{k}, Some{z}), nt_bst(rr, Some{z}, hi))), hr)
              +hzh = and_fst(nat_lt_hi(z, hi), Bool.and(nt_bst(P.NNode{P.Red{}, b, y, c}, Some{k}, Some{z}), nt_bst(rr, Some{z}, hi)), h1)
              +h2 = and_snd(nat_lt_hi(z, hi), Bool.and(nt_bst(P.NNode{P.Red{}, b, y, c}, Some{k}, Some{z}), nt_bst(rr, Some{z}, hi)), h1)
              +hyn = and_fst(nt_bst(P.NNode{P.Red{}, b, y, c}, Some{k}, Some{z}), nt_bst(rr, Some{z}, hi), h2)
              +hd = and_snd(nt_bst(P.NNode{P.Red{}, b, y, c}, Some{k}, Some{z}), nt_bst(rr, Some{z}, hi), h2)
              +hky = and_fst(Cmp.is_lt(Nat.cmp(k, y)), Bool.and(Cmp.is_lt(Nat.cmp(y, z)), Bool.and(nt_bst(b, Some{k}, Some{y}), nt_bst(c, Some{y}, Some{z}))), hyn)
              +hy1 = and_snd(Cmp.is_lt(Nat.cmp(k, y)), Bool.and(Cmp.is_lt(Nat.cmp(y, z)), Bool.and(nt_bst(b, Some{k}, Some{y}), nt_bst(c, Some{y}, Some{z}))), hyn)
              +hyz = and_fst(Cmp.is_lt(Nat.cmp(y, z)), Bool.and(nt_bst(b, Some{k}, Some{y}), nt_bst(c, Some{y}, Some{z})), hy1)
              +hy2 = and_snd(Cmp.is_lt(Nat.cmp(y, z)), Bool.and(nt_bst(b, Some{k}, Some{y}), nt_bst(c, Some{y}, Some{z})), hy1)
              +hb = and_fst(nt_bst(b, Some{k}, Some{y}), nt_bst(c, Some{y}, Some{z}), hy2)
              +hc = and_snd(nt_bst(b, Some{k}, Some{y}), nt_bst(c, Some{y}, Some{z}), hy2)
              +hly = nat_gt_lo_trans(lo, k, y, hlk, cmp_is_lt_to_eq(Nat.cmp(k, y), hky))
              +hyh = nat_lt_hi_trans(hi, y, z, cmp_is_lt_to_eq(Nat.cmp(y, z), hyz), hzh)
              and_both(nat_gt_lo(lo, y), Bool.and(nat_lt_hi(y, hi), Bool.and(nt_bst(P.NNode{P.Blk{}, l, k, b}, lo, Some{y}), nt_bst(P.NNode{P.Blk{}, c, z, rr}, Some{y}, hi))),
                hly,
                and_both(nat_lt_hi(y, hi), Bool.and(nt_bst(P.NNode{P.Blk{}, l, k, b}, lo, Some{y}), nt_bst(P.NNode{P.Blk{}, c, z, rr}, Some{y}, hi)),
                  hyh,
                  and_both(nt_bst(P.NNode{P.Blk{}, l, k, b}, lo, Some{y}), nt_bst(P.NNode{P.Blk{}, c, z, rr}, Some{y}, hi),
                    and_both(nat_gt_lo(lo, k), Bool.and(Cmp.is_lt(Nat.cmp(k, y)), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(b, Some{k}, Some{y}))),
                      hlk,
                      and_both(Cmp.is_lt(Nat.cmp(k, y)), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(b, Some{k}, Some{y})),
                        hky,
                        and_both(nt_bst(l, lo, Some{k}), nt_bst(b, Some{k}, Some{y}), hl, hb))),
                    and_both(Cmp.is_lt(Nat.cmp(y, z)), Bool.and(nat_lt_hi(z, hi), Bool.and(nt_bst(c, Some{y}, Some{z}), nt_bst(rr, Some{z}, hi))),
                      hyz,
                      and_both(nat_lt_hi(z, hi), Bool.and(nt_bst(c, Some{y}, Some{z}), nt_bst(rr, Some{z}, hi)),
                        hzh,
                        and_both(nt_bst(c, Some{y}, Some{z}), nt_bst(rr, Some{z}, hi), hc, hd))))))

law nt_bst_ins_go.step:
  for c: Cmp
  for +col: P.Color
  for +l: P.NatTree
  for +k: Nat
  for +r: P.NatTree
  for +a: Nat
  for +lo: Maybe<&2, Nat>
  for +hi: Maybe<&2, Nat>
  for +hc: {Nat.cmp(a, k) == c : Cmp}
  for +hlk: {nat_gt_lo(lo, k) == True{} : Bool}
  for +hkh: {nat_lt_hi(k, hi) == True{} : Bool}
  for +hl: {nt_bst(l, lo, Some{k}) == True{} : Bool}
  for +hr: {nt_bst(r, Some{k}, hi) == True{} : Bool}
  for hla: {nat_gt_lo(lo, a) == True{} : Bool}
  for hah: {nat_lt_hi(a, hi) == True{} : Bool}
  for ihl: {nat_gt_lo(lo, a) == True{} : Bool} -> {Cmp.is_lt(Nat.cmp(a, k)) == True{} : Bool} -> {nt_bst(l, lo, Some{k}) == True{} : Bool} -> {nt_bst(P.nat_ins.go(l, 1n, EQ{}, a), lo, Some{k}) == True{} : Bool}
  for ihr: {Cmp.is_lt(Nat.cmp(k, a)) == True{} : Bool} -> {nat_lt_hi(a, hi) == True{} : Bool} -> {nt_bst(r, Some{k}, hi) == True{} : Bool} -> {nt_bst(P.nat_ins.go(r, 1n, EQ{}, a), Some{k}, hi) == True{} : Bool}
  {nt_bst(P.nat_ins.go(P.NNode{col, l, k, r}, 0n, c, a), lo, hi) == True{} : Bool}

def nt_bst_ins_go.step(c, col, l, k, r, a, lo, hi, hc, hlk, hkh, hl, hr, hla, hah, ihl, ihr):
  match c:
    case LT{}:
      nt_bst_bal_l(col, P.nat_ins.go(l, 1n, EQ{}, a), k, r, lo, hi, hlk, hkh,
        ihl(hla, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), Nat.cmp(a, k), LT{}, hc), hl), hr)
    case EQ{}:
      and_both(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi))),
        hlk, and_both(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi)),
          hkh, and_both(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi), hl, hr)))
    case GT{}:
      nt_bst_bal_r(col, P.nat_ins.go(r, 1n, EQ{}, a), l, k, lo, hi, hlk, hkh, hl,
        ihr(Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), Nat.cmp(k, a), LT{}, nat_cmp_gt_lt(a, k, hc)), hah, hr))

law nt_bst_ins_go:
  for t: P.NatTree
  for +a: Nat
  for +lo: Maybe<&2, Nat>
  for +hi: Maybe<&2, Nat>
  for +hla: {nat_gt_lo(lo, a) == True{} : Bool}
  for +hah: {nat_lt_hi(a, hi) == True{} : Bool}
  for +ht: {nt_bst(t, lo, hi) == True{} : Bool}
  {nt_bst(P.nat_ins.go(t, 1n, EQ{}, a), lo, hi) == True{} : Bool}

def nt_bst_ins_go(t, a, lo, hi, hla, hah, ht):
  match t:
    case P.NTip{}:
      and_both(nat_gt_lo(lo, a), Bool.and(nat_lt_hi(a, hi), True{}), hla,
        and_both(nat_lt_hi(a, hi), True{}, hah, {==}))
    case P.NNode{+col, +l, +k, +r}:
      +hlk = and_fst(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi))), ht)
      +h1 = and_snd(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi))), ht)
      +hkh = and_fst(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi)), h1)
      +h2 = and_snd(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi)), h1)
      +hl = and_fst(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi), h2)
      +hr = and_snd(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi), h2)
      nt_bst_ins_go.step(Nat.cmp(a, k), col, l, k, r, a, lo, hi, {==}, hlk, hkh, hl, hr, hla, hah,
        h1a => h2a => h3a => nt_bst_ins_go(l, a, lo, Some{k}, h1a, h2a, h3a),
        h1b => h2b => h3b => nt_bst_ins_go(r, a, Some{k}, hi, h1b, h2b, h3b))

law nt_bst_ins:
  for +t: P.NatTree
  for +a: Nat
  for ht: {nt_bst(t, None{}, None{}) == True{} : Bool}
  {nt_bst(P.nat_ins(t, a), None{}, None{}) == True{} : Bool}

def nt_bst_ins(t, a, ht):
  nt_bst_blacken(P.nat_ins.go(t, 1n, EQ{}, a), None{}, None{}, nt_bst_ins_go(t, a, None{}, None{}, {==}, {==}, ht))

law nt_mem_ins_go.step:
  for c: Cmp
  for +col: P.Color
  for +l: P.NatTree
  for +k: Nat
  for +r: P.NatTree
  for +a: Nat
  for +q: Nat
  for +hc: {Nat.cmp(a, k) == c : Cmp}
  for ihl: {nt_mem(P.nat_ins.go(l, 1n, EQ{}, a), q) == Bool.or(Nat.is_eq(q, a), nt_mem(l, q)) : Bool}
  for ihr: {nt_mem(P.nat_ins.go(r, 1n, EQ{}, a), q) == Bool.or(Nat.is_eq(q, a), nt_mem(r, q)) : Bool}
  {nt_mem(P.nat_ins.go(P.NNode{col, l, k, r}, 0n, c, a), q) == Bool.or(Nat.is_eq(q, a), nt_mem(P.NNode{col, l, k, r}, q)) : Bool}

def nt_mem_ins_go.step(c, col, l, k, r, a, q, hc, ihl, ihr):
  match c:
    case LT{}:
      Equal.trans(Bool,
        nt_mem(P.nat_bal_l(col, P.nat_ins.go(l, 1n, EQ{}, a), k, r), q),
        Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(P.nat_ins.go(l, 1n, EQ{}, a), q), nt_mem(r, q))),
        Bool.or(Nat.is_eq(q, a), Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q)))),
        nt_mem_bal_l(col, P.nat_ins.go(l, 1n, EQ{}, a), k, r, q),
        Equal.trans(Bool,
          Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(P.nat_ins.go(l, 1n, EQ{}, a), q), nt_mem(r, q))),
          Bool.or(Nat.is_eq(q, k), Bool.or(Bool.or(Nat.is_eq(q, a), nt_mem(l, q)), nt_mem(r, q))),
          Bool.or(Nat.is_eq(q, a), Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q)))),
          Equal.cong(Bool, Bool, z => Bool.or(Nat.is_eq(q, k), Bool.or(z, nt_mem(r, q))),
            nt_mem(P.nat_ins.go(l, 1n, EQ{}, a), q), Bool.or(Nat.is_eq(q, a), nt_mem(l, q)), ihl),
          or_pull_l(Nat.is_eq(q, a), Nat.is_eq(q, k), nt_mem(l, q), nt_mem(r, q))))
    case EQ{}:
      +hak = nat_cmp_eq_to_eq(a, k, hc)
      %Equal.sym(Nat, a, k, hak) : {Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q))) == Bool.or(Nat.is_eq(q, _), Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q)))) : Bool}
      Equal.sym(Bool,
        Bool.or(Nat.is_eq(q, k), Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q)))),
        Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q))),
        Equal.trans(Bool,
          Bool.or(Nat.is_eq(q, k), Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q)))),
          Bool.or(Bool.or(Nat.is_eq(q, k), Nat.is_eq(q, k)), Bool.or(nt_mem(l, q), nt_mem(r, q))),
          Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q))),
          Equal.sym(Bool, Bool.or(Bool.or(Nat.is_eq(q, k), Nat.is_eq(q, k)), Bool.or(nt_mem(l, q), nt_mem(r, q))), Bool.or(Nat.is_eq(q, k), Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q)))), or_assoc(Nat.is_eq(q, k), Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q)))),
          Equal.cong(Bool, Bool, z => Bool.or(z, Bool.or(nt_mem(l, q), nt_mem(r, q))), Bool.or(Nat.is_eq(q, k), Nat.is_eq(q, k)), Nat.is_eq(q, k), or_idem(Nat.is_eq(q, k)))))
    case GT{}:
      Equal.trans(Bool,
        nt_mem(P.nat_bal_r(col, P.nat_ins.go(r, 1n, EQ{}, a), l, k), q),
        Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(P.nat_ins.go(r, 1n, EQ{}, a), q))),
        Bool.or(Nat.is_eq(q, a), Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q)))),
        nt_mem_bal_r(col, P.nat_ins.go(r, 1n, EQ{}, a), l, k, q),
        Equal.trans(Bool,
          Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(P.nat_ins.go(r, 1n, EQ{}, a), q))),
          Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), Bool.or(Nat.is_eq(q, a), nt_mem(r, q)))),
          Bool.or(Nat.is_eq(q, a), Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), nt_mem(r, q)))),
          Equal.cong(Bool, Bool, z => Bool.or(Nat.is_eq(q, k), Bool.or(nt_mem(l, q), z)),
            nt_mem(P.nat_ins.go(r, 1n, EQ{}, a), q), Bool.or(Nat.is_eq(q, a), nt_mem(r, q)), ihr),
          or_pull_r(Nat.is_eq(q, a), Nat.is_eq(q, k), nt_mem(l, q), nt_mem(r, q))))

law nt_mem_ins_go:
  for t: P.NatTree
  for +a: Nat
  for +q: Nat
  {nt_mem(P.nat_ins.go(t, 1n, EQ{}, a), q) == Bool.or(Nat.is_eq(q, a), nt_mem(t, q)) : Bool}

def nt_mem_ins_go(t, a, q):
  match t:
    case P.NTip{}:
      {==}
    case P.NNode{+col, +l, +k, +r}:
      nt_mem_ins_go.step(Nat.cmp(a, k), col, l, k, r, a, q, {==},
        nt_mem_ins_go(l, a, q), nt_mem_ins_go(r, a, q))

law nt_mem_ins:
  for +t: P.NatTree
  for +a: Nat
  for +q: Nat
  {nt_mem(P.nat_ins(t, a), q) == Bool.or(Nat.is_eq(a, q), nt_mem(t, q)) : Bool}

def nt_mem_ins(t, a, q):
  Equal.trans(Bool,
    nt_mem(P.nat_blacken(P.nat_ins.go(t, 1n, EQ{}, a)), q),
    Bool.or(Nat.is_eq(q, a), nt_mem(t, q)),
    Bool.or(Nat.is_eq(a, q), nt_mem(t, q)),
    Equal.trans(Bool,
      nt_mem(P.nat_blacken(P.nat_ins.go(t, 1n, EQ{}, a)), q),
      nt_mem(P.nat_ins.go(t, 1n, EQ{}, a), q),
      Bool.or(Nat.is_eq(q, a), nt_mem(t, q)),
      nt_mem_blacken(P.nat_ins.go(t, 1n, EQ{}, a), q),
      nt_mem_ins_go(t, a, q)),
    Equal.cong(Bool, Bool, z => Bool.or(z, nt_mem(t, q)), Nat.is_eq(q, a), Nat.is_eq(a, q), nat_eq_sym(q, a)))

law nat_cmp_le_lt_lt:
  for c: Cmp
  for +q: Nat
  for +a: Nat
  for +k: Nat
  for hc: {Nat.cmp(q, a) == c : Cmp}
  for hnotgt: {Cmp.is_gt(c) == False{} : Bool}
  for hak: {Nat.cmp(a, k) == LT{} : Cmp}
  {Nat.cmp(q, k) == LT{} : Cmp}

def nat_cmp_le_lt_lt(c, q, a, k, hc, hnotgt, hak):
  match c:
    case LT{}:
      nat_cmp_lt_trans(q, a, k, hc, hak)
    case EQ{}:
      rewrite(Nat, a, q, n => {Nat.cmp(n, k) == LT{} : Cmp}, Equal.sym(Nat, q, a, nat_cmp_eq_to_eq(q, a, hc)), hak)
    case GT{}:
      bool_absurd({Nat.cmp(q, k) == LT{} : Cmp}, hnotgt)

law nat_cmp_ge_gt_gt:
  for c: Cmp
  for +q: Nat
  for +b: Nat
  for +k: Nat
  for hc: {Nat.cmp(q, b) == c : Cmp}
  for hnotlt: {Cmp.is_lt(c) == False{} : Bool}
  for hkb: {Nat.cmp(k, b) == LT{} : Cmp}
  {Nat.cmp(q, k) == GT{} : Cmp}

def nat_cmp_ge_gt_gt(c, q, b, k, hc, hnotlt, hkb):
  match c:
    case LT{}:
      bool_absurd({Nat.cmp(q, k) == GT{} : Cmp}, hnotlt)
    case EQ{}:
      rewrite(Nat, b, q, n => {Nat.cmp(n, k) == GT{} : Cmp}, Equal.sym(Nat, q, b, nat_cmp_eq_to_eq(q, b, hc)), nat_cmp_lt_gt(k, b, hkb))
    case GT{}:
      nat_cmp_lt_gt(k, q, nat_cmp_lt_trans(k, b, q, hkb, nat_cmp_gt_lt(q, b, hc)))

law nt_mem_oob_lo:
  for t: P.NatTree
  for +a: Nat
  for +hi: Maybe<&2, Nat>
  for +q: Nat
  for +hnotgt: {Cmp.is_gt(Nat.cmp(q, a)) == False{} : Bool}
  for +hbst: {nt_bst(t, Some{a}, hi) == True{} : Bool}
  {nt_mem(t, q) == False{} : Bool}

def nt_mem_oob_lo(t, a, hi, q, hnotgt, hbst):
  match t:
    case P.NTip{}:
      {==}
    case P.NNode{_, +l, +k, +r}:
      +hak = cmp_is_lt_to_eq(Nat.cmp(a, k), and_fst(Cmp.is_lt(Nat.cmp(a, k)), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(l, Some{a}, Some{k}), nt_bst(r, Some{k}, hi))), hbst))
      +h1 = and_snd(Cmp.is_lt(Nat.cmp(a, k)), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(l, Some{a}, Some{k}), nt_bst(r, Some{k}, hi))), hbst)
      +h2 = and_snd(nat_lt_hi(k, hi), Bool.and(nt_bst(l, Some{a}, Some{k}), nt_bst(r, Some{k}, hi)), h1)
      +hl = and_fst(nt_bst(l, Some{a}, Some{k}), nt_bst(r, Some{k}, hi), h2)
      +hr = and_snd(nt_bst(l, Some{a}, Some{k}), nt_bst(r, Some{k}, hi), h2)
      +hqk = nat_cmp_le_lt_lt(Nat.cmp(q, a), q, a, k, {==}, hnotgt, hak)
      +hneq = Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), Nat.cmp(q, k), LT{}, hqk)
      +hml = nt_mem_oob_lo(l, a, Some{k}, q, hnotgt, hl)
      +hmr = nt_mem_oob_lo(r, k, hi, q, Equal.cong(Cmp, Bool, x => Cmp.is_gt(x), Nat.cmp(q, k), LT{}, hqk), hr)
      %Equal.sym(Bool, Nat.is_eq(q, k), False{}, hneq) : {Bool.or(_, Bool.or(nt_mem(l, q), nt_mem(r, q))) == False{} : Bool}
      %Equal.sym(Bool, nt_mem(l, q), False{}, hml) : {Bool.or(_, nt_mem(r, q)) == False{} : Bool}
      hmr

law nt_mem_oob_hi:
  for t: P.NatTree
  for +lo: Maybe<&2, Nat>
  for +b: Nat
  for +q: Nat
  for +hnotlt: {Cmp.is_lt(Nat.cmp(q, b)) == False{} : Bool}
  for +hbst: {nt_bst(t, lo, Some{b}) == True{} : Bool}
  {nt_mem(t, q) == False{} : Bool}

def nt_mem_oob_hi(t, lo, b, q, hnotlt, hbst):
  match t:
    case P.NTip{}:
      {==}
    case P.NNode{_, +l, +k, +r}:
      +h1 = and_snd(nat_gt_lo(lo, k), Bool.and(Cmp.is_lt(Nat.cmp(k, b)), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, Some{b}))), hbst)
      +hkb = cmp_is_lt_to_eq(Nat.cmp(k, b), and_fst(Cmp.is_lt(Nat.cmp(k, b)), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, Some{b})), h1))
      +h2 = and_snd(Cmp.is_lt(Nat.cmp(k, b)), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, Some{b})), h1)
      +hl = and_fst(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, Some{b}), h2)
      +hr = and_snd(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, Some{b}), h2)
      +hqk = nat_cmp_ge_gt_gt(Nat.cmp(q, b), q, b, k, {==}, hnotlt, hkb)
      +hneq = Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), Nat.cmp(q, k), GT{}, hqk)
      +hml = nt_mem_oob_hi(l, lo, k, q, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), Nat.cmp(q, k), GT{}, hqk), hl)
      +hmr = nt_mem_oob_hi(r, Some{k}, b, q, hnotlt, hr)
      %Equal.sym(Bool, Nat.is_eq(q, k), False{}, hneq) : {Bool.or(_, Bool.or(nt_mem(l, q), nt_mem(r, q))) == False{} : Bool}
      %Equal.sym(Bool, nt_mem(l, q), False{}, hml) : {Bool.or(_, nt_mem(r, q)) == False{} : Bool}
      hmr

law nt_has_eq_mem.step:
  for c: Cmp
  for +col: P.Color
  for +l: P.NatTree
  for +k: Nat
  for +r: P.NatTree
  for +lo: Maybe<&2, Nat>
  for +hi: Maybe<&2, Nat>
  for +q: Nat
  for +hc: {Nat.cmp(q, k) == c : Cmp}
  for hl: {nt_bst(l, lo, Some{k}) == True{} : Bool}
  for hr: {nt_bst(r, Some{k}, hi) == True{} : Bool}
  for ihl: {P.nat_has(l, q) == nt_mem(l, q) : Bool}
  for ihr: {P.nat_has(r, q) == nt_mem(r, q) : Bool}
  {P.nat_has.go(P.NNode{col, l, k, r}, 0n, c, q) == nt_mem(P.NNode{col, l, k, r}, q) : Bool}

def nt_has_eq_mem.step(c, col, l, k, r, lo, hi, q, hc, hl, hr, ihl, ihr):
  match c:
    case LT{}:
      +hneq = Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), Nat.cmp(q, k), LT{}, hc)
      +hmr = nt_mem_oob_lo(r, k, hi, q, Equal.cong(Cmp, Bool, x => Cmp.is_gt(x), Nat.cmp(q, k), LT{}, hc), hr)
      %Equal.sym(Bool, Nat.is_eq(q, k), False{}, hneq) : {P.nat_has(l, q) == Bool.or(_, Bool.or(nt_mem(l, q), nt_mem(r, q))) : Bool}
      %Equal.sym(Bool, nt_mem(r, q), False{}, hmr) : {P.nat_has(l, q) == Bool.or(nt_mem(l, q), _) : Bool}
      Equal.trans(Bool, P.nat_has(l, q), nt_mem(l, q), Bool.or(nt_mem(l, q), False{}),
        ihl, Equal.sym(Bool, Bool.or(nt_mem(l, q), False{}), nt_mem(l, q), or_false_r(nt_mem(l, q))))
    case EQ{}:
      +heq = Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), Nat.cmp(q, k), EQ{}, hc)
      %Equal.sym(Bool, Nat.is_eq(q, k), True{}, heq) : {True{} == Bool.or(_, Bool.or(nt_mem(l, q), nt_mem(r, q))) : Bool}
      {==}
    case GT{}:
      +hneq = Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), Nat.cmp(q, k), GT{}, hc)
      +hml = nt_mem_oob_hi(l, lo, k, q, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), Nat.cmp(q, k), GT{}, hc), hl)
      %Equal.sym(Bool, Nat.is_eq(q, k), False{}, hneq) : {P.nat_has(r, q) == Bool.or(_, Bool.or(nt_mem(l, q), nt_mem(r, q))) : Bool}
      %Equal.sym(Bool, nt_mem(l, q), False{}, hml) : {P.nat_has(r, q) == Bool.or(_, nt_mem(r, q)) : Bool}
      ihr

law nt_has_eq_mem:
  for t: P.NatTree
  for +lo: Maybe<&2, Nat>
  for +hi: Maybe<&2, Nat>
  for +q: Nat
  for +hbst: {nt_bst(t, lo, hi) == True{} : Bool}
  {P.nat_has(t, q) == nt_mem(t, q) : Bool}

def nt_has_eq_mem(t, lo, hi, q, hbst):
  match t:
    case P.NTip{}:
      {==}
    case P.NNode{+col, +l, +k, +r}:
      +h1 = and_snd(nat_gt_lo(lo, k), Bool.and(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi))), hbst)
      +h2 = and_snd(nat_lt_hi(k, hi), Bool.and(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi)), h1)
      +hl = and_fst(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi), h2)
      +hr = and_snd(nt_bst(l, lo, Some{k}), nt_bst(r, Some{k}, hi), h2)
      nt_has_eq_mem.step(Nat.cmp(q, k), col, l, k, r, lo, hi, q, {==}, hl, hr,
        nt_has_eq_mem(l, lo, Some{k}, q, hl), nt_has_eq_mem(r, Some{k}, hi, q, hr))

law nat_has_ins:
  for +t: P.NatTree
  for +a: Nat
  for +q: Nat
  for +ht: {nt_bst(t, None{}, None{}) == True{} : Bool}
  {P.nat_has(P.nat_ins(t, a), q) == Bool.or(Nat.is_eq(a, q), P.nat_has(t, q)) : Bool}

def nat_has_ins(t, a, q, ht):
  Equal.trans(Bool,
    P.nat_has(P.nat_ins(t, a), q),
    Bool.or(Nat.is_eq(a, q), nt_mem(t, q)),
    Bool.or(Nat.is_eq(a, q), P.nat_has(t, q)),
    Equal.trans(Bool,
      P.nat_has(P.nat_ins(t, a), q),
      nt_mem(P.nat_ins(t, a), q),
      Bool.or(Nat.is_eq(a, q), nt_mem(t, q)),
      nt_has_eq_mem(P.nat_ins(t, a), None{}, None{}, q, nt_bst_ins(t, a, ht)),
      nt_mem_ins(t, a, q)),
    Equal.cong(Bool, Bool, z => Bool.or(Nat.is_eq(a, q), z), nt_mem(t, q), P.nat_has(t, q),
      Equal.sym(Bool, P.nat_has(t, q), nt_mem(t, q), nt_has_eq_mem(t, None{}, None{}, q, ht))))


# --- 5.3: U32.cmp strict total order and StrSet refinement ---

def cmp_flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

law bool_cmp_flip:
  for a: Bool
  for b: Bool
  {Bool.cmp(b, a) == cmp_flip(Bool.cmp(a, b)) : Cmp}

def bool_cmp_flip(a, b):
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

law bool_cmp_lt_trans:
  for a: Bool
  for b: Bool
  for c: Bool
  for hab: {Bool.cmp(a, b) == LT{} : Cmp}
  for hbc: {Bool.cmp(b, c) == LT{} : Cmp}
  {Bool.cmp(a, c) == LT{} : Cmp}

def bool_cmp_lt_trans(a, b, c, hab, hbc):
  match a b c:
    case False{} False{} _:
      bool_absurd_ft({Bool.cmp(False{}, c) == LT{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), EQ{}, LT{}, hab))
    case False{} True{} False{}:
      bool_absurd_ft({EQ{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), GT{}, LT{}, hbc))
    case False{} True{} True{}:
      {==}
    case True{} False{} _:
      bool_absurd_ft({Bool.cmp(True{}, c) == LT{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), GT{}, LT{}, hab))
    case True{} True{} _:
      bool_absurd_ft({Bool.cmp(True{}, c) == LT{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), EQ{}, LT{}, hab))

law word_cmp_fin_flip:
  for ab: Bool
  for bb: Bool
  for t: Cmp
  {Word.cmp.fin(bb, ab, cmp_flip(t)) == cmp_flip(Word.cmp.fin(ab, bb, t)) : Cmp}

def word_cmp_fin_flip(ab, bb, t):
  match t:
    case LT{}:
      {==}
    case EQ{}:
      bool_cmp_flip(ab, bb)
    case GT{}:
      {==}

law word_cmp_flip:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {Word.cmp(n, b, a) == cmp_flip(Word.cmp(n, a, b)) : Cmp}

def word_cmp_flip(n, a, b):
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+p WCon{+ab, +at} WCon{+bb, +bt}:
      %Equal.sym(Cmp, Word.cmp(p, bt, at), cmp_flip(Word.cmp(p, at, bt)), word_cmp_flip(p, at, bt)) : {Word.cmp.fin(bb, ab, _) == cmp_flip(Word.cmp.fin(ab, bb, Word.cmp(p, at, bt))) : Cmp}
      word_cmp_fin_flip(ab, bb, Word.cmp(p, at, bt))

law u32_cmp_flip:
  for +a: U32
  for +b: U32
  {U32.cmp(b, a) == cmp_flip(U32.cmp(a, b)) : Cmp}

def u32_cmp_flip(a, b):
  match a b:
    case U32{x} U32{y}:
      word_cmp_flip(32n, x, y)

law u32_cmp_lt_gt:
  for +a: U32
  for +b: U32
  for h: {U32.cmp(a, b) == LT{} : Cmp}
  {U32.cmp(b, a) == GT{} : Cmp}

def u32_cmp_lt_gt(a, b, h):
  Equal.trans(Cmp, U32.cmp(b, a), cmp_flip(U32.cmp(a, b)), GT{},
    u32_cmp_flip(a, b),
    Equal.cong(Cmp, Cmp, x => cmp_flip(x), U32.cmp(a, b), LT{}, h))

law u32_cmp_gt_lt:
  for +a: U32
  for +b: U32
  for h: {U32.cmp(a, b) == GT{} : Cmp}
  {U32.cmp(b, a) == LT{} : Cmp}

def u32_cmp_gt_lt(a, b, h):
  Equal.trans(Cmp, U32.cmp(b, a), cmp_flip(U32.cmp(a, b)), LT{},
    u32_cmp_flip(a, b),
    Equal.cong(Cmp, Cmp, x => cmp_flip(x), U32.cmp(a, b), GT{}, h))

law u32_cmp_eq_to_eq:
  for +a: U32
  for +b: U32
  for h: {U32.cmp(a, b) == EQ{} : Cmp}
  {a == b : U32}

def u32_cmp_eq_to_eq(a, b, h):
  u32_eq_to_eq(a, b, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), EQ{}, h))

law word_cmp_lt_trans.step:
  for tab: Cmp
  for tbc: Cmp
  for +p: Nat
  for +ab: Bool
  for +at: Word(p)
  for +bb: Bool
  for +bt: Word(p)
  for +cb: Bool
  for +ct: Word(p)
  for +htab: {Word.cmp(p, at, bt) == tab : Cmp}
  for +htbc: {Word.cmp(p, bt, ct) == tbc : Cmp}
  for +hab: {Word.cmp.fin(ab, bb, tab) == LT{} : Cmp}
  for +hbc: {Word.cmp.fin(bb, cb, tbc) == LT{} : Cmp}
  for ih: {Word.cmp(p, at, bt) == LT{} : Cmp} -> {Word.cmp(p, bt, ct) == LT{} : Cmp} -> {Word.cmp(p, at, ct) == LT{} : Cmp}
  {Word.cmp.fin(ab, cb, Word.cmp(p, at, ct)) == LT{} : Cmp}

def word_cmp_lt_trans.step(tab, tbc, p, ab, at, bb, bt, cb, ct, htab, htbc, hab, hbc, ih):
  match tab tbc:
    case LT{} LT{}:
      %Equal.sym(Cmp, Word.cmp(p, at, ct), LT{}, ih(htab, htbc)) : {Word.cmp.fin(ab, cb, _) == LT{} : Cmp}
      {==}
    case LT{} EQ{}:
      +hbe = word_cmp_to_eq(p, bt, ct, htbc)
      +hatc = rewrite(Word(p), bt, ct, w => {Word.cmp(p, at, w) == LT{} : Cmp}, hbe, htab)
      %Equal.sym(Cmp, Word.cmp(p, at, ct), LT{}, hatc) : {Word.cmp.fin(ab, cb, _) == LT{} : Cmp}
      {==}
    case LT{} GT{}:
      bool_absurd_ft({Word.cmp.fin(ab, cb, Word.cmp(p, at, ct)) == LT{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), GT{}, LT{}, hbc))
    case EQ{} LT{}:
      +hae = word_cmp_to_eq(p, at, bt, htab)
      +hatc = rewrite(Word(p), bt, at, w => {Word.cmp(p, w, ct) == LT{} : Cmp}, Equal.sym(Word(p), at, bt, hae), htbc)
      %Equal.sym(Cmp, Word.cmp(p, at, ct), LT{}, hatc) : {Word.cmp.fin(ab, cb, _) == LT{} : Cmp}
      {==}
    case EQ{} EQ{}:
      +hae = word_cmp_to_eq(p, at, bt, htab)
      +hbe = word_cmp_to_eq(p, bt, ct, htbc)
      +hatc = rewrite(Word(p), at, ct, w => {Word.cmp(p, at, w) == EQ{} : Cmp}, Equal.trans(Word(p), at, bt, ct, hae, hbe), word_cmp_refl(p, at))
      %Equal.sym(Cmp, Word.cmp(p, at, ct), EQ{}, hatc) : {Word.cmp.fin(ab, cb, _) == LT{} : Cmp}
      bool_cmp_lt_trans(ab, bb, cb, hab, hbc)
    case EQ{} GT{}:
      bool_absurd_ft({Word.cmp.fin(ab, cb, Word.cmp(p, at, ct)) == LT{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), GT{}, LT{}, hbc))
    case GT{} _:
      bool_absurd_ft({Word.cmp.fin(ab, cb, Word.cmp(p, at, ct)) == LT{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), GT{}, LT{}, hab))

law word_cmp_lt_trans:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  for +c: Word(n)
  for +hab: {Word.cmp(n, a, b) == LT{} : Cmp}
  for +hbc: {Word.cmp(n, b, c) == LT{} : Cmp}
  {Word.cmp(n, a, c) == LT{} : Cmp}

def word_cmp_lt_trans(n, a, b, c, hab, hbc):
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      bool_absurd_ft({EQ{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), EQ{}, LT{}, hab))
    case 1n+p WCon{+ab, +at} WCon{+bb, +bt} WCon{+cb, +ct}:
      word_cmp_lt_trans.step(Word.cmp(p, at, bt), Word.cmp(p, bt, ct), p, ab, at, bb, bt, cb, ct, {==}, {==}, hab, hbc,
        h1 => h2 => word_cmp_lt_trans(p, at, bt, ct, h1, h2))

law u32_cmp_lt_trans:
  for +a: U32
  for +b: U32
  for +c: U32
  for +hab: {U32.cmp(a, b) == LT{} : Cmp}
  for +hbc: {U32.cmp(b, c) == LT{} : Cmp}
  {U32.cmp(a, c) == LT{} : Cmp}

def u32_cmp_lt_trans(a, b, c, hab, hbc):
  match a b c:
    case U32{wa} U32{wb} U32{wc}:
      word_cmp_lt_trans(32n, wa, wb, wc, hab, hbc)

law u32_cmp_le_lt_lt:
  for c: Cmp
  for +q: U32
  for +a: U32
  for +k: U32
  for hc: {U32.cmp(q, a) == c : Cmp}
  for hnotgt: {Cmp.is_gt(c) == False{} : Bool}
  for hak: {U32.cmp(a, k) == LT{} : Cmp}
  {U32.cmp(q, k) == LT{} : Cmp}

def u32_cmp_le_lt_lt(c, q, a, k, hc, hnotgt, hak):
  match c:
    case LT{}:
      u32_cmp_lt_trans(q, a, k, hc, hak)
    case EQ{}:
      rewrite(U32, a, q, n => {U32.cmp(n, k) == LT{} : Cmp}, Equal.sym(U32, q, a, u32_cmp_eq_to_eq(q, a, hc)), hak)
    case GT{}:
      bool_absurd({U32.cmp(q, k) == LT{} : Cmp}, hnotgt)

law u32_cmp_ge_gt_gt:
  for c: Cmp
  for +q: U32
  for +b: U32
  for +k: U32
  for hc: {U32.cmp(q, b) == c : Cmp}
  for hnotlt: {Cmp.is_lt(c) == False{} : Bool}
  for hkb: {U32.cmp(k, b) == LT{} : Cmp}
  {U32.cmp(q, k) == GT{} : Cmp}

def u32_cmp_ge_gt_gt(c, q, b, k, hc, hnotlt, hkb):
  match c:
    case LT{}:
      bool_absurd({U32.cmp(q, k) == GT{} : Cmp}, hnotlt)
    case EQ{}:
      rewrite(U32, b, q, n => {U32.cmp(n, k) == GT{} : Cmp}, Equal.sym(U32, q, b, u32_cmp_eq_to_eq(q, b, hc)), u32_cmp_lt_gt(k, b, hkb))
    case GT{}:
      u32_cmp_lt_gt(k, q, u32_cmp_lt_trans(k, b, q, hkb, u32_cmp_gt_lt(q, b, hc)))

def u32_gt_lo(lo: Maybe<&2, U32>, x: U32) -> Bool:
  match lo:
    case None{}:
      True{}
    case Some{a}:
      Cmp.is_lt(U32.cmp(a, x))

def u32_lt_hi(x: U32, hi: Maybe<&2, U32>) -> Bool:
  match hi:
    case None{}:
      True{}
    case Some{b}:
      Cmp.is_lt(U32.cmp(x, b))

def bucket_hash(vs: List<&2, String>, +k: U32) -> Bool:
  match vs:
    case Nil{}:
      True{}
    case s <> rest:
      Bool.and(Cmp.is_eq(U32.cmp(P.str_hash(s), k)), bucket_hash(rest, k))

def st_bst(t: P.StrSet, +lo: Maybe<&2, U32>, +hi: Maybe<&2, U32>) -> Bool:
  match t:
    case P.STip{}:
      True{}
    case P.SNode{_, l, +k, vs, r}:
      Bool.and(u32_gt_lo(lo, k),
        Bool.and(u32_lt_hi(k, hi),
          Bool.and(bucket_hash(vs, k),
            Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi)))))

def st_mem(t: P.StrSet, +q: String) -> Bool:
  match t:
    case P.STip{}:
      False{}
    case P.SNode{_, l, _, vs, r}:
      Bool.or(P.str_in(vs, q), Bool.or(st_mem(l, q), st_mem(r, q)))

law u32_gt_lo_trans:
  for lo: Maybe<&2, U32>
  for +a: U32
  for +b: U32
  for hla: {u32_gt_lo(lo, a) == True{} : Bool}
  for hab: {U32.cmp(a, b) == LT{} : Cmp}
  {u32_gt_lo(lo, b) == True{} : Bool}

def u32_gt_lo_trans(lo, a, b, hla, hab):
  match lo:
    case None{}:
      {==}
    case Some{+x}:
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(x, b), LT{},
        u32_cmp_lt_trans(x, a, b, cmp_is_lt_to_eq(U32.cmp(x, a), hla), hab))

law u32_lt_hi_trans:
  for hi: Maybe<&2, U32>
  for +a: U32
  for +b: U32
  for hab: {U32.cmp(a, b) == LT{} : Cmp}
  for hbh: {u32_lt_hi(b, hi) == True{} : Bool}
  {u32_lt_hi(a, hi) == True{} : Bool}

def u32_lt_hi_trans(hi, a, b, hab, hbh):
  match hi:
    case None{}:
      {==}
    case Some{+x}:
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(a, x), LT{},
        u32_cmp_lt_trans(a, b, x, hab, cmp_is_lt_to_eq(U32.cmp(b, x), hbh)))

law st_mem_blacken:
  for t: P.StrSet
  for +q: String
  {st_mem(P.sset_blacken(t), q) == st_mem(t, q) : Bool}

def st_mem_blacken(t, q):
  match t:
    case P.STip{}:
      {==}
    case P.SNode{_, _, _, _, _}:
      {==}

law st_bst_blacken:
  for t: P.StrSet
  for +lo: Maybe<&2, U32>
  for +hi: Maybe<&2, U32>
  for h: {st_bst(t, lo, hi) == True{} : Bool}
  {st_bst(P.sset_blacken(t), lo, hi) == True{} : Bool}

def st_bst_blacken(t, lo, hi, h):
  match t:
    case P.STip{}:
      {==}
    case P.SNode{_, _, _, _, _}:
      h

law st_mem_bal_l.lr:
  for +ll: P.StrSet
  for +x: U32
  for +vx: List<&2, String>
  for lr: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +r: P.StrSet
  for +q: String
  {st_mem(P.sset_bal_l.lr(ll, x, vx, lr, k, vs, r), q) == st_mem(P.SNode{P.Blk{}, P.SNode{P.Red{}, ll, x, vx, lr}, k, vs, r}, q) : Bool}

def st_mem_bal_l.lr(ll, x, vx, lr, k, vs, r, q):
  match lr:
    case P.STip{}:
      {==}
    case P.SNode{P.Blk{}, _, _, _, _}:
      {==}
    case P.SNode{P.Red{}, +b, _, +vy, +c}:
      or_bal_lr(P.str_in(vs, q), P.str_in(vx, q), P.str_in(vy, q), st_mem(ll, q), st_mem(b, q), st_mem(c, q), st_mem(r, q))

law st_mem_bal_l:
  for col: P.Color
  for l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +r: P.StrSet
  for +q: String
  {st_mem(P.sset_bal_l(col, l, k, vs, r), q) == st_mem(P.SNode{col, l, k, vs, r}, q) : Bool}

def st_mem_bal_l(col, l, k, vs, r, q):
  match col:
    case P.Red{}:
      {==}
    case P.Blk{}:
      match l:
        case P.STip{}:
          {==}
        case P.SNode{P.Blk{}, _, _, _, _}:
          {==}
        case P.SNode{P.Red{}, ll, +y, +vy, +lr}:
          match ll:
            case P.STip{}:
              st_mem_bal_l.lr(P.STip{}, y, vy, lr, k, vs, r, q)
            case P.SNode{P.Blk{}, a, x, vx, b}:
              st_mem_bal_l.lr(P.SNode{P.Blk{}, a, x, vx, b}, y, vy, lr, k, vs, r, q)
            case P.SNode{P.Red{}, +a, _, +vx, +b}:
              or_bal_ll(P.str_in(vs, q), P.str_in(vy, q), Bool.or(P.str_in(vx, q), Bool.or(st_mem(a, q), st_mem(b, q))), st_mem(lr, q), st_mem(r, q))

law st_mem_bal_r.rr:
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +rl: P.StrSet
  for +y: U32
  for +vy: List<&2, String>
  for rr: P.StrSet
  for +q: String
  {st_mem(P.sset_bal_r.rr(l, k, vs, rl, y, vy, rr), q) == st_mem(P.SNode{P.Blk{}, l, k, vs, P.SNode{P.Red{}, rl, y, vy, rr}}, q) : Bool}

def st_mem_bal_r.rr(l, k, vs, rl, y, vy, rr, q):
  match rr:
    case P.STip{}:
      {==}
    case P.SNode{P.Blk{}, _, _, _, _}:
      {==}
    case P.SNode{P.Red{}, +c, _, +vz, +d}:
      or_bal_rr(P.str_in(vs, q), P.str_in(vy, q), st_mem(l, q), st_mem(rl, q), Bool.or(P.str_in(vz, q), Bool.or(st_mem(c, q), st_mem(d, q))))

law st_mem_bal_r:
  for col: P.Color
  for r: P.StrSet
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +q: String
  {st_mem(P.sset_bal_r(col, r, l, k, vs), q) == st_mem(P.SNode{col, l, k, vs, r}, q) : Bool}

def st_mem_bal_r(col, r, l, k, vs, q):
  match col:
    case P.Red{}:
      {==}
    case P.Blk{}:
      match r:
        case P.STip{}:
          {==}
        case P.SNode{P.Blk{}, _, _, _, _}:
          {==}
        case P.SNode{P.Red{}, rl, +z, +vz, +rr}:
          match rl:
            case P.STip{}:
              st_mem_bal_r.rr(l, k, vs, P.STip{}, z, vz, rr, q)
            case P.SNode{P.Blk{}, b, y, vy, c}:
              st_mem_bal_r.rr(l, k, vs, P.SNode{P.Blk{}, b, y, vy, c}, z, vz, rr, q)
            case P.SNode{P.Red{}, +b, _, +vy, +c}:
              or_bal_rl(P.str_in(vs, q), P.str_in(vy, q), P.str_in(vz, q), st_mem(l, q), st_mem(b, q), st_mem(c, q), st_mem(rr, q))

law st_bst_node:
  for col: P.Color
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +r: P.StrSet
  for +lo: Maybe<&2, U32>
  for +hi: Maybe<&2, U32>
  for hlk: {u32_gt_lo(lo, k) == True{} : Bool}
  for hkh: {u32_lt_hi(k, hi) == True{} : Bool}
  for hbh: {bucket_hash(vs, k) == True{} : Bool}
  for hl: {st_bst(l, lo, Some{k}) == True{} : Bool}
  for hr: {st_bst(r, Some{k}, hi) == True{} : Bool}
  {st_bst(P.SNode{col, l, k, vs, r}, lo, hi) == True{} : Bool}

def st_bst_node(col, l, k, vs, r, lo, hi, hlk, hkh, hbh, hl, hr):
  and_both(u32_gt_lo(lo, k), Bool.and(u32_lt_hi(k, hi), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi)))),
    hlk,
    and_both(u32_lt_hi(k, hi), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi))),
      hkh,
      and_both(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi)),
        hbh,
        and_both(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi), hl, hr))))

law st_bst_bal_l.lr:
  for +ll: P.StrSet
  for +x: U32
  for +vx: List<&2, String>
  for lr: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +r: P.StrSet
  for +lo: Maybe<&2, U32>
  for +hi: Maybe<&2, U32>
  for +hlk: {u32_gt_lo(lo, k) == True{} : Bool}
  for +hkh: {u32_lt_hi(k, hi) == True{} : Bool}
  for +hbk: {bucket_hash(vs, k) == True{} : Bool}
  for +hl: {st_bst(P.SNode{P.Red{}, ll, x, vx, lr}, lo, Some{k}) == True{} : Bool}
  for +hr: {st_bst(r, Some{k}, hi) == True{} : Bool}
  {st_bst(P.sset_bal_l.lr(ll, x, vx, lr, k, vs, r), lo, hi) == True{} : Bool}

def st_bst_bal_l.lr(ll, x, vx, lr, k, vs, r, lo, hi, hlk, hkh, hbk, hl, hr):
  match lr:
    case P.STip{}:
      st_bst_node(P.Blk{}, P.SNode{P.Red{}, ll, x, vx, P.STip{}}, k, vs, r, lo, hi, hlk, hkh, hbk, hl, hr)
    case P.SNode{P.Blk{}, +b, +y, +vy, +c}:
      st_bst_node(P.Blk{}, P.SNode{P.Red{}, ll, x, vx, P.SNode{P.Blk{}, b, y, vy, c}}, k, vs, r, lo, hi, hlk, hkh, hbk, hl, hr)
    case P.SNode{P.Red{}, +b, +y, +vy, +c}:
      +hlx = and_fst(u32_gt_lo(lo, x), Bool.and(Cmp.is_lt(U32.cmp(x, k)), Bool.and(bucket_hash(vx, x), Bool.and(st_bst(ll, lo, Some{x}), st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{x}, Some{k})))), hl)
      +h1 = and_snd(u32_gt_lo(lo, x), Bool.and(Cmp.is_lt(U32.cmp(x, k)), Bool.and(bucket_hash(vx, x), Bool.and(st_bst(ll, lo, Some{x}), st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{x}, Some{k})))), hl)
      +h2 = and_snd(Cmp.is_lt(U32.cmp(x, k)), Bool.and(bucket_hash(vx, x), Bool.and(st_bst(ll, lo, Some{x}), st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{x}, Some{k}))), h1)
      +hbx = and_fst(bucket_hash(vx, x), Bool.and(st_bst(ll, lo, Some{x}), st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{x}, Some{k})), h2)
      +h3 = and_snd(bucket_hash(vx, x), Bool.and(st_bst(ll, lo, Some{x}), st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{x}, Some{k})), h2)
      +ha = and_fst(st_bst(ll, lo, Some{x}), st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{x}, Some{k}), h3)
      +hyn = and_snd(st_bst(ll, lo, Some{x}), st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{x}, Some{k}), h3)
      +hxy = and_fst(Cmp.is_lt(U32.cmp(x, y)), Bool.and(Cmp.is_lt(U32.cmp(y, k)), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(b, Some{x}, Some{y}), st_bst(c, Some{y}, Some{k})))), hyn)
      +hy1 = and_snd(Cmp.is_lt(U32.cmp(x, y)), Bool.and(Cmp.is_lt(U32.cmp(y, k)), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(b, Some{x}, Some{y}), st_bst(c, Some{y}, Some{k})))), hyn)
      +hyk = and_fst(Cmp.is_lt(U32.cmp(y, k)), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(b, Some{x}, Some{y}), st_bst(c, Some{y}, Some{k}))), hy1)
      +hy2 = and_snd(Cmp.is_lt(U32.cmp(y, k)), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(b, Some{x}, Some{y}), st_bst(c, Some{y}, Some{k}))), hy1)
      +hby = and_fst(bucket_hash(vy, y), Bool.and(st_bst(b, Some{x}, Some{y}), st_bst(c, Some{y}, Some{k})), hy2)
      +hy3 = and_snd(bucket_hash(vy, y), Bool.and(st_bst(b, Some{x}, Some{y}), st_bst(c, Some{y}, Some{k})), hy2)
      +hb = and_fst(st_bst(b, Some{x}, Some{y}), st_bst(c, Some{y}, Some{k}), hy3)
      +hc = and_snd(st_bst(b, Some{x}, Some{y}), st_bst(c, Some{y}, Some{k}), hy3)
      +hly = u32_gt_lo_trans(lo, x, y, hlx, cmp_is_lt_to_eq(U32.cmp(x, y), hxy))
      +hyh = u32_lt_hi_trans(hi, y, k, cmp_is_lt_to_eq(U32.cmp(y, k), hyk), hkh)
      st_bst_node(P.Red{}, P.SNode{P.Blk{}, ll, x, vx, b}, y, vy, P.SNode{P.Blk{}, c, k, vs, r}, lo, hi,
        hly, hyh, hby,
        st_bst_node(P.Blk{}, ll, x, vx, b, lo, Some{y}, hlx, hxy, hbx, ha, hb),
        st_bst_node(P.Blk{}, c, k, vs, r, Some{y}, hi, hyk, hkh, hbk, hc, hr))

law st_bst_bal_l:
  for col: P.Color
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +r: P.StrSet
  for +lo: Maybe<&2, U32>
  for +hi: Maybe<&2, U32>
  for +hlk: {u32_gt_lo(lo, k) == True{} : Bool}
  for +hkh: {u32_lt_hi(k, hi) == True{} : Bool}
  for +hbk: {bucket_hash(vs, k) == True{} : Bool}
  for +hl: {st_bst(l, lo, Some{k}) == True{} : Bool}
  for +hr: {st_bst(r, Some{k}, hi) == True{} : Bool}
  {st_bst(P.sset_bal_l(col, l, k, vs, r), lo, hi) == True{} : Bool}

def st_bst_bal_l(col, l, k, vs, r, lo, hi, hlk, hkh, hbk, hl, hr):
  match col:
    case P.Red{}:
      st_bst_node(P.Red{}, l, k, vs, r, lo, hi, hlk, hkh, hbk, hl, hr)
    case P.Blk{}:
      match l:
        case P.STip{}:
          st_bst_node(P.Blk{}, P.STip{}, k, vs, r, lo, hi, hlk, hkh, hbk, {==}, hr)
        case P.SNode{P.Blk{}, +a, +x, +vx, +b}:
          st_bst_node(P.Blk{}, P.SNode{P.Blk{}, a, x, vx, b}, k, vs, r, lo, hi, hlk, hkh, hbk, hl, hr)
        case P.SNode{P.Red{}, ll, +y, +vy, +lr}:
          match ll:
            case P.STip{}:
              st_bst_bal_l.lr(P.STip{}, y, vy, lr, k, vs, r, lo, hi, hlk, hkh, hbk, hl, hr)
            case P.SNode{P.Blk{}, a, x, vx, b}:
              st_bst_bal_l.lr(P.SNode{P.Blk{}, a, x, vx, b}, y, vy, lr, k, vs, r, lo, hi, hlk, hkh, hbk, hl, hr)
            case P.SNode{P.Red{}, +a, +x, +vx, +b}:
              +hly = and_fst(u32_gt_lo(lo, y), Bool.and(Cmp.is_lt(U32.cmp(y, k)), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(P.SNode{P.Red{}, a, x, vx, b}, lo, Some{y}), st_bst(lr, Some{y}, Some{k})))), hl)
              +h1 = and_snd(u32_gt_lo(lo, y), Bool.and(Cmp.is_lt(U32.cmp(y, k)), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(P.SNode{P.Red{}, a, x, vx, b}, lo, Some{y}), st_bst(lr, Some{y}, Some{k})))), hl)
              +hyk = and_fst(Cmp.is_lt(U32.cmp(y, k)), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(P.SNode{P.Red{}, a, x, vx, b}, lo, Some{y}), st_bst(lr, Some{y}, Some{k}))), h1)
              +h2 = and_snd(Cmp.is_lt(U32.cmp(y, k)), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(P.SNode{P.Red{}, a, x, vx, b}, lo, Some{y}), st_bst(lr, Some{y}, Some{k}))), h1)
              +hby = and_fst(bucket_hash(vy, y), Bool.and(st_bst(P.SNode{P.Red{}, a, x, vx, b}, lo, Some{y}), st_bst(lr, Some{y}, Some{k})), h2)
              +h3 = and_snd(bucket_hash(vy, y), Bool.and(st_bst(P.SNode{P.Red{}, a, x, vx, b}, lo, Some{y}), st_bst(lr, Some{y}, Some{k})), h2)
              +hxnode = and_fst(st_bst(P.SNode{P.Red{}, a, x, vx, b}, lo, Some{y}), st_bst(lr, Some{y}, Some{k}), h3)
              +hc = and_snd(st_bst(P.SNode{P.Red{}, a, x, vx, b}, lo, Some{y}), st_bst(lr, Some{y}, Some{k}), h3)
              +hyh = u32_lt_hi_trans(hi, y, k, cmp_is_lt_to_eq(U32.cmp(y, k), hyk), hkh)
              st_bst_node(P.Red{}, P.SNode{P.Blk{}, a, x, vx, b}, y, vy, P.SNode{P.Blk{}, lr, k, vs, r}, lo, hi,
                hly, hyh, hby, hxnode,
                st_bst_node(P.Blk{}, lr, k, vs, r, Some{y}, hi, hyk, hkh, hbk, hc, hr))

law st_bst_bal_r.rr:
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +rl: P.StrSet
  for +y: U32
  for +vy: List<&2, String>
  for rr: P.StrSet
  for +lo: Maybe<&2, U32>
  for +hi: Maybe<&2, U32>
  for +hlk: {u32_gt_lo(lo, k) == True{} : Bool}
  for +hkh: {u32_lt_hi(k, hi) == True{} : Bool}
  for +hbk: {bucket_hash(vs, k) == True{} : Bool}
  for +hl: {st_bst(l, lo, Some{k}) == True{} : Bool}
  for +hr: {st_bst(P.SNode{P.Red{}, rl, y, vy, rr}, Some{k}, hi) == True{} : Bool}
  {st_bst(P.sset_bal_r.rr(l, k, vs, rl, y, vy, rr), lo, hi) == True{} : Bool}

def st_bst_bal_r.rr(l, k, vs, rl, y, vy, rr, lo, hi, hlk, hkh, hbk, hl, hr):
  match rr:
    case P.STip{}:
      st_bst_node(P.Blk{}, l, k, vs, P.SNode{P.Red{}, rl, y, vy, P.STip{}}, lo, hi, hlk, hkh, hbk, hl, hr)
    case P.SNode{P.Blk{}, +c, +z, +vz, +d}:
      st_bst_node(P.Blk{}, l, k, vs, P.SNode{P.Red{}, rl, y, vy, P.SNode{P.Blk{}, c, z, vz, d}}, lo, hi, hlk, hkh, hbk, hl, hr)
    case P.SNode{P.Red{}, +c, +z, +vz, +d}:
      +hky = and_fst(Cmp.is_lt(U32.cmp(k, y)), Bool.and(u32_lt_hi(y, hi), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(rl, Some{k}, Some{y}), st_bst(P.SNode{P.Red{}, c, z, vz, d}, Some{y}, hi)))), hr)
      +h1 = and_snd(Cmp.is_lt(U32.cmp(k, y)), Bool.and(u32_lt_hi(y, hi), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(rl, Some{k}, Some{y}), st_bst(P.SNode{P.Red{}, c, z, vz, d}, Some{y}, hi)))), hr)
      +hyh = and_fst(u32_lt_hi(y, hi), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(rl, Some{k}, Some{y}), st_bst(P.SNode{P.Red{}, c, z, vz, d}, Some{y}, hi))), h1)
      +h2 = and_snd(u32_lt_hi(y, hi), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(rl, Some{k}, Some{y}), st_bst(P.SNode{P.Red{}, c, z, vz, d}, Some{y}, hi))), h1)
      +hby = and_fst(bucket_hash(vy, y), Bool.and(st_bst(rl, Some{k}, Some{y}), st_bst(P.SNode{P.Red{}, c, z, vz, d}, Some{y}, hi)), h2)
      +h3 = and_snd(bucket_hash(vy, y), Bool.and(st_bst(rl, Some{k}, Some{y}), st_bst(P.SNode{P.Red{}, c, z, vz, d}, Some{y}, hi)), h2)
      +hb = and_fst(st_bst(rl, Some{k}, Some{y}), st_bst(P.SNode{P.Red{}, c, z, vz, d}, Some{y}, hi), h3)
      +hzn = and_snd(st_bst(rl, Some{k}, Some{y}), st_bst(P.SNode{P.Red{}, c, z, vz, d}, Some{y}, hi), h3)
      +hly = u32_gt_lo_trans(lo, k, y, hlk, cmp_is_lt_to_eq(U32.cmp(k, y), hky))
      st_bst_node(P.Red{}, P.SNode{P.Blk{}, l, k, vs, rl}, y, vy, P.SNode{P.Blk{}, c, z, vz, d}, lo, hi,
        hly, hyh, hby,
        st_bst_node(P.Blk{}, l, k, vs, rl, lo, Some{y}, hlk, hky, hbk, hl, hb),
        hzn)

law st_bst_bal_r:
  for col: P.Color
  for +r: P.StrSet
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +lo: Maybe<&2, U32>
  for +hi: Maybe<&2, U32>
  for +hlk: {u32_gt_lo(lo, k) == True{} : Bool}
  for +hkh: {u32_lt_hi(k, hi) == True{} : Bool}
  for +hbk: {bucket_hash(vs, k) == True{} : Bool}
  for +hl: {st_bst(l, lo, Some{k}) == True{} : Bool}
  for +hr: {st_bst(r, Some{k}, hi) == True{} : Bool}
  {st_bst(P.sset_bal_r(col, r, l, k, vs), lo, hi) == True{} : Bool}

def st_bst_bal_r(col, r, l, k, vs, lo, hi, hlk, hkh, hbk, hl, hr):
  match col:
    case P.Red{}:
      st_bst_node(P.Red{}, l, k, vs, r, lo, hi, hlk, hkh, hbk, hl, hr)
    case P.Blk{}:
      match r:
        case P.STip{}:
          st_bst_node(P.Blk{}, l, k, vs, P.STip{}, lo, hi, hlk, hkh, hbk, hl, {==})
        case P.SNode{P.Blk{}, +b, +y, +vy, +c}:
          st_bst_node(P.Blk{}, l, k, vs, P.SNode{P.Blk{}, b, y, vy, c}, lo, hi, hlk, hkh, hbk, hl, hr)
        case P.SNode{P.Red{}, rl, +z, +vz, +rr}:
          match rl:
            case P.STip{}:
              st_bst_bal_r.rr(l, k, vs, P.STip{}, z, vz, rr, lo, hi, hlk, hkh, hbk, hl, hr)
            case P.SNode{P.Blk{}, b, y, vy, c}:
              st_bst_bal_r.rr(l, k, vs, P.SNode{P.Blk{}, b, y, vy, c}, z, vz, rr, lo, hi, hlk, hkh, hbk, hl, hr)
            case P.SNode{P.Red{}, +b, +y, +vy, +c}:
              +h1 = and_snd(Cmp.is_lt(U32.cmp(k, z)), Bool.and(u32_lt_hi(z, hi), Bool.and(bucket_hash(vz, z), Bool.and(st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{k}, Some{z}), st_bst(rr, Some{z}, hi)))), hr)
              +hzh = and_fst(u32_lt_hi(z, hi), Bool.and(bucket_hash(vz, z), Bool.and(st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{k}, Some{z}), st_bst(rr, Some{z}, hi))), h1)
              +h2 = and_snd(u32_lt_hi(z, hi), Bool.and(bucket_hash(vz, z), Bool.and(st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{k}, Some{z}), st_bst(rr, Some{z}, hi))), h1)
              +hbz = and_fst(bucket_hash(vz, z), Bool.and(st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{k}, Some{z}), st_bst(rr, Some{z}, hi)), h2)
              +h3 = and_snd(bucket_hash(vz, z), Bool.and(st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{k}, Some{z}), st_bst(rr, Some{z}, hi)), h2)
              +hyn = and_fst(st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{k}, Some{z}), st_bst(rr, Some{z}, hi), h3)
              +hd = and_snd(st_bst(P.SNode{P.Red{}, b, y, vy, c}, Some{k}, Some{z}), st_bst(rr, Some{z}, hi), h3)
              +hky = and_fst(Cmp.is_lt(U32.cmp(k, y)), Bool.and(Cmp.is_lt(U32.cmp(y, z)), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(b, Some{k}, Some{y}), st_bst(c, Some{y}, Some{z})))), hyn)
              +hy1 = and_snd(Cmp.is_lt(U32.cmp(k, y)), Bool.and(Cmp.is_lt(U32.cmp(y, z)), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(b, Some{k}, Some{y}), st_bst(c, Some{y}, Some{z})))), hyn)
              +hyz = and_fst(Cmp.is_lt(U32.cmp(y, z)), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(b, Some{k}, Some{y}), st_bst(c, Some{y}, Some{z}))), hy1)
              +hy2 = and_snd(Cmp.is_lt(U32.cmp(y, z)), Bool.and(bucket_hash(vy, y), Bool.and(st_bst(b, Some{k}, Some{y}), st_bst(c, Some{y}, Some{z}))), hy1)
              +hby = and_fst(bucket_hash(vy, y), Bool.and(st_bst(b, Some{k}, Some{y}), st_bst(c, Some{y}, Some{z})), hy2)
              +hy3 = and_snd(bucket_hash(vy, y), Bool.and(st_bst(b, Some{k}, Some{y}), st_bst(c, Some{y}, Some{z})), hy2)
              +hb = and_fst(st_bst(b, Some{k}, Some{y}), st_bst(c, Some{y}, Some{z}), hy3)
              +hc = and_snd(st_bst(b, Some{k}, Some{y}), st_bst(c, Some{y}, Some{z}), hy3)
              +hly = u32_gt_lo_trans(lo, k, y, hlk, cmp_is_lt_to_eq(U32.cmp(k, y), hky))
              +hyh = u32_lt_hi_trans(hi, y, z, cmp_is_lt_to_eq(U32.cmp(y, z), hyz), hzh)
              st_bst_node(P.Red{}, P.SNode{P.Blk{}, l, k, vs, b}, y, vy, P.SNode{P.Blk{}, c, z, vz, rr}, lo, hi,
                hly, hyh, hby,
                st_bst_node(P.Blk{}, l, k, vs, b, lo, Some{y}, hlk, hky, hbk, hl, hb),
                st_bst_node(P.Blk{}, c, z, vz, rr, Some{y}, hi, hyz, hzh, hbz, hc, hd))

law st_bst_ins_go.step:
  for c: Cmp
  for +col: P.Color
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +r: P.StrSet
  for +h: U32
  for +s: String
  for +lo: Maybe<&2, U32>
  for +hi: Maybe<&2, U32>
  for +hs: {P.str_hash(s) == h : U32}
  for +hc: {U32.cmp(h, k) == c : Cmp}
  for +hlk: {u32_gt_lo(lo, k) == True{} : Bool}
  for +hkh: {u32_lt_hi(k, hi) == True{} : Bool}
  for +hbk: {bucket_hash(vs, k) == True{} : Bool}
  for +hl: {st_bst(l, lo, Some{k}) == True{} : Bool}
  for +hr: {st_bst(r, Some{k}, hi) == True{} : Bool}
  for +hla: {u32_gt_lo(lo, h) == True{} : Bool}
  for +hah: {u32_lt_hi(h, hi) == True{} : Bool}
  for ihl: {u32_gt_lo(lo, h) == True{} : Bool} -> {Cmp.is_lt(U32.cmp(h, k)) == True{} : Bool} -> {st_bst(l, lo, Some{k}) == True{} : Bool} -> {st_bst(P.sset_ins.go(l, 1n, EQ{}, h, s), lo, Some{k}) == True{} : Bool}
  for ihr: {Cmp.is_lt(U32.cmp(k, h)) == True{} : Bool} -> {u32_lt_hi(h, hi) == True{} : Bool} -> {st_bst(r, Some{k}, hi) == True{} : Bool} -> {st_bst(P.sset_ins.go(r, 1n, EQ{}, h, s), Some{k}, hi) == True{} : Bool}
  {st_bst(P.sset_ins.go(P.SNode{col, l, k, vs, r}, 0n, c, h, s), lo, hi) == True{} : Bool}

def st_bst_ins_go.step(c, col, l, k, vs, r, h, s, lo, hi, hs, hc, hlk, hkh, hbk, hl, hr, hla, hah, ihl, ihr):
  match c:
    case LT{}:
      st_bst_bal_l(col, P.sset_ins.go(l, 1n, EQ{}, h, s), k, vs, r, lo, hi, hlk, hkh, hbk,
        ihl(hla, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), U32.cmp(h, k), LT{}, hc), hl), hr)
    case EQ{}:
      +hsk = Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), U32.cmp(P.str_hash(s), k), EQ{},
        Equal.trans(Cmp, U32.cmp(P.str_hash(s), k), U32.cmp(h, k), EQ{},
          Equal.cong(U32, Cmp, x => U32.cmp(x, k), P.str_hash(s), h, hs), hc))
      st_bst_node(col, l, k, s <> vs, r, lo, hi, hlk, hkh,
        and_both(Cmp.is_eq(U32.cmp(P.str_hash(s), k)), bucket_hash(vs, k), hsk, hbk), hl, hr)
    case GT{}:
      st_bst_bal_r(col, P.sset_ins.go(r, 1n, EQ{}, h, s), l, k, vs, lo, hi, hlk, hkh, hbk, hl,
        ihr(Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), U32.cmp(k, h), LT{}, u32_cmp_gt_lt(h, k, hc)), hah, hr))

law st_bst_ins_go:
  for t: P.StrSet
  for +h: U32
  for +s: String
  for +lo: Maybe<&2, U32>
  for +hi: Maybe<&2, U32>
  for +hs: {P.str_hash(s) == h : U32}
  for +hla: {u32_gt_lo(lo, h) == True{} : Bool}
  for +hah: {u32_lt_hi(h, hi) == True{} : Bool}
  for +ht: {st_bst(t, lo, hi) == True{} : Bool}
  {st_bst(P.sset_ins.go(t, 1n, EQ{}, h, s), lo, hi) == True{} : Bool}

def st_bst_ins_go(t, h, s, lo, hi, hs, hla, hah, ht):
  match t:
    case P.STip{}:
      +hsh = Equal.trans(Bool, Cmp.is_eq(U32.cmp(P.str_hash(s), h)), U32.is_eq(h, h), True{},
        Equal.cong(U32, Bool, x => Cmp.is_eq(U32.cmp(x, h)), P.str_hash(s), h, hs),
        u32_eq_refl(h))
      st_bst_node(P.Red{}, P.STip{}, h, s <> Nil{}, P.STip{}, lo, hi, hla, hah,
        and_both(Cmp.is_eq(U32.cmp(P.str_hash(s), h)), True{}, hsh, {==}), {==}, {==})
    case P.SNode{+col, +l, +k, +vs, +r}:
      +hlk = and_fst(u32_gt_lo(lo, k), Bool.and(u32_lt_hi(k, hi), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi)))), ht)
      +h1 = and_snd(u32_gt_lo(lo, k), Bool.and(u32_lt_hi(k, hi), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi)))), ht)
      +hkh = and_fst(u32_lt_hi(k, hi), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi))), h1)
      +h2 = and_snd(u32_lt_hi(k, hi), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi))), h1)
      +hbk = and_fst(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi)), h2)
      +h3 = and_snd(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi)), h2)
      +hl = and_fst(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi), h3)
      +hr = and_snd(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi), h3)
      st_bst_ins_go.step(U32.cmp(h, k), col, l, k, vs, r, h, s, lo, hi, hs, {==}, hlk, hkh, hbk, hl, hr, hla, hah,
        h1a => h2a => h3a => st_bst_ins_go(l, h, s, lo, Some{k}, hs, h1a, h2a, h3a),
        h1b => h2b => h3b => st_bst_ins_go(r, h, s, Some{k}, hi, hs, h1b, h2b, h3b))

law st_bst_ins:
  for +t: P.StrSet
  for +s: String
  for +ht: {st_bst(t, None{}, None{}) == True{} : Bool}
  {st_bst(P.sset_ins(t, s), None{}, None{}) == True{} : Bool}

def st_bst_ins(t, s, ht):
  st_bst_blacken(P.sset_ins.go(t, 1n, EQ{}, P.str_hash(s), s), None{}, None{},
    st_bst_ins_go(t, P.str_hash(s), s, None{}, None{}, {==}, {==}, {==}, ht))

law st_mem_ins_go.step:
  for c: Cmp
  for +col: P.Color
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +r: P.StrSet
  for +h: U32
  for +s: String
  for +q: String
  for ihl: {st_mem(P.sset_ins.go(l, 1n, EQ{}, h, s), q) == Bool.or(String.eq(s, q), st_mem(l, q)) : Bool}
  for ihr: {st_mem(P.sset_ins.go(r, 1n, EQ{}, h, s), q) == Bool.or(String.eq(s, q), st_mem(r, q)) : Bool}
  {st_mem(P.sset_ins.go(P.SNode{col, l, k, vs, r}, 0n, c, h, s), q) == Bool.or(String.eq(s, q), st_mem(P.SNode{col, l, k, vs, r}, q)) : Bool}

def st_mem_ins_go.step(c, col, l, k, vs, r, h, s, q, ihl, ihr):
  match c:
    case LT{}:
      Equal.trans(Bool,
        st_mem(P.sset_bal_l(col, P.sset_ins.go(l, 1n, EQ{}, h, s), k, vs, r), q),
        Bool.or(P.str_in(vs, q), Bool.or(st_mem(P.sset_ins.go(l, 1n, EQ{}, h, s), q), st_mem(r, q))),
        Bool.or(String.eq(s, q), Bool.or(P.str_in(vs, q), Bool.or(st_mem(l, q), st_mem(r, q)))),
        st_mem_bal_l(col, P.sset_ins.go(l, 1n, EQ{}, h, s), k, vs, r, q),
        Equal.trans(Bool,
          Bool.or(P.str_in(vs, q), Bool.or(st_mem(P.sset_ins.go(l, 1n, EQ{}, h, s), q), st_mem(r, q))),
          Bool.or(P.str_in(vs, q), Bool.or(Bool.or(String.eq(s, q), st_mem(l, q)), st_mem(r, q))),
          Bool.or(String.eq(s, q), Bool.or(P.str_in(vs, q), Bool.or(st_mem(l, q), st_mem(r, q)))),
          Equal.cong(Bool, Bool, z => Bool.or(P.str_in(vs, q), Bool.or(z, st_mem(r, q))),
            st_mem(P.sset_ins.go(l, 1n, EQ{}, h, s), q), Bool.or(String.eq(s, q), st_mem(l, q)), ihl),
          or_pull_l(String.eq(s, q), P.str_in(vs, q), st_mem(l, q), st_mem(r, q))))
    case EQ{}:
      Equal.trans(Bool,
        Bool.or(P.str_in(s <> vs, q), Bool.or(st_mem(l, q), st_mem(r, q))),
        Bool.or(Bool.or(String.eq(s, q), P.str_in(vs, q)), Bool.or(st_mem(l, q), st_mem(r, q))),
        Bool.or(String.eq(s, q), Bool.or(P.str_in(vs, q), Bool.or(st_mem(l, q), st_mem(r, q)))),
        Equal.cong(Bool, Bool, z => Bool.or(z, Bool.or(st_mem(l, q), st_mem(r, q))),
          P.str_in(s <> vs, q), Bool.or(String.eq(s, q), P.str_in(vs, q)), str_in_cons(s, vs, q)),
        or_assoc(String.eq(s, q), P.str_in(vs, q), Bool.or(st_mem(l, q), st_mem(r, q))))
    case GT{}:
      Equal.trans(Bool,
        st_mem(P.sset_bal_r(col, P.sset_ins.go(r, 1n, EQ{}, h, s), l, k, vs), q),
        Bool.or(P.str_in(vs, q), Bool.or(st_mem(l, q), st_mem(P.sset_ins.go(r, 1n, EQ{}, h, s), q))),
        Bool.or(String.eq(s, q), Bool.or(P.str_in(vs, q), Bool.or(st_mem(l, q), st_mem(r, q)))),
        st_mem_bal_r(col, P.sset_ins.go(r, 1n, EQ{}, h, s), l, k, vs, q),
        Equal.trans(Bool,
          Bool.or(P.str_in(vs, q), Bool.or(st_mem(l, q), st_mem(P.sset_ins.go(r, 1n, EQ{}, h, s), q))),
          Bool.or(P.str_in(vs, q), Bool.or(st_mem(l, q), Bool.or(String.eq(s, q), st_mem(r, q)))),
          Bool.or(String.eq(s, q), Bool.or(P.str_in(vs, q), Bool.or(st_mem(l, q), st_mem(r, q)))),
          Equal.cong(Bool, Bool, z => Bool.or(P.str_in(vs, q), Bool.or(st_mem(l, q), z)),
            st_mem(P.sset_ins.go(r, 1n, EQ{}, h, s), q), Bool.or(String.eq(s, q), st_mem(r, q)), ihr),
          or_pull_r(String.eq(s, q), P.str_in(vs, q), st_mem(l, q), st_mem(r, q))))

law st_mem_ins_go:
  for t: P.StrSet
  for +h: U32
  for +s: String
  for +q: String
  {st_mem(P.sset_ins.go(t, 1n, EQ{}, h, s), q) == Bool.or(String.eq(s, q), st_mem(t, q)) : Bool}

def st_mem_ins_go(t, h, s, q):
  match t:
    case P.STip{}:
      Equal.trans(Bool,
        Bool.or(P.str_in(s <> Nil{}, q), False{}),
        P.str_in(s <> Nil{}, q),
        Bool.or(String.eq(s, q), False{}),
        or_false_r(P.str_in(s <> Nil{}, q)),
        str_in_cons(s, Nil{}, q))
    case P.SNode{+col, +l, +k, +vs, +r}:
      st_mem_ins_go.step(U32.cmp(h, k), col, l, k, vs, r, h, s, q,
        st_mem_ins_go(l, h, s, q), st_mem_ins_go(r, h, s, q))

law st_mem_ins:
  for +t: P.StrSet
  for +s: String
  for +q: String
  {st_mem(P.sset_ins(t, s), q) == Bool.or(String.eq(s, q), st_mem(t, q)) : Bool}

def st_mem_ins(t, s, q):
  Equal.trans(Bool,
    st_mem(P.sset_blacken(P.sset_ins.go(t, 1n, EQ{}, P.str_hash(s), s)), q),
    st_mem(P.sset_ins.go(t, 1n, EQ{}, P.str_hash(s), s), q),
    Bool.or(String.eq(s, q), st_mem(t, q)),
    st_mem_blacken(P.sset_ins.go(t, 1n, EQ{}, P.str_hash(s), s), q),
    st_mem_ins_go(t, P.str_hash(s), s, q))

law bucket_hash_in_false.step:
  for b: Bool
  for +s: String
  for +rest: List<&2, String>
  for +k: U32
  for +q: String
  for hb: {String.eq(s, q) == b : Bool}
  for hsk: {Cmp.is_eq(U32.cmp(P.str_hash(s), k)) == True{} : Bool}
  for hneq: {Cmp.is_eq(U32.cmp(P.str_hash(q), k)) == False{} : Bool}
  for ih: {P.str_in(rest, q) == False{} : Bool}
  {Bool.or(b, P.str_in(rest, q)) == False{} : Bool}

def bucket_hash_in_false.step(b, s, rest, k, q, hb, hsk, hneq, ih):
  match b:
    case True{}:
      +hsq = str_eq_to_eq(s, q, hb)
      +hTrue = rewrite(String, s, q, x => {Cmp.is_eq(U32.cmp(P.str_hash(x), k)) == True{} : Bool}, hsq, hsk)
      bool_absurd({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Cmp.is_eq(U32.cmp(P.str_hash(q), k)), False{}, Equal.sym(Bool, Cmp.is_eq(U32.cmp(P.str_hash(q), k)), True{}, hTrue), hneq))
    case False{}:
      ih

law bucket_hash_in_false:
  for vs: List<&2, String>
  for +k: U32
  for +q: String
  for +hbh: {bucket_hash(vs, k) == True{} : Bool}
  for +hneq: {Cmp.is_eq(U32.cmp(P.str_hash(q), k)) == False{} : Bool}
  {P.str_in(vs, q) == False{} : Bool}

def bucket_hash_in_false(vs, k, q, hbh, hneq):
  match vs:
    case Nil{}:
      {==}
    case +s <> +rest:
      +hsk = and_fst(Cmp.is_eq(U32.cmp(P.str_hash(s), k)), bucket_hash(rest, k), hbh)
      +hrest = and_snd(Cmp.is_eq(U32.cmp(P.str_hash(s), k)), bucket_hash(rest, k), hbh)
      Equal.trans(Bool,
        P.str_in(s <> rest, q),
        Bool.or(String.eq(s, q), P.str_in(rest, q)),
        False{},
        str_in_cons(s, rest, q),
        bucket_hash_in_false.step(String.eq(s, q), s, rest, k, q, {==}, hsk, hneq,
          bucket_hash_in_false(rest, k, q, hrest, hneq)))

law st_mem_oob_lo:
  for t: P.StrSet
  for +a: U32
  for +hi: Maybe<&2, U32>
  for +q: String
  for +hnotgt: {Cmp.is_gt(U32.cmp(P.str_hash(q), a)) == False{} : Bool}
  for +hbst: {st_bst(t, Some{a}, hi) == True{} : Bool}
  {st_mem(t, q) == False{} : Bool}

def st_mem_oob_lo(t, a, hi, q, hnotgt, hbst):
  match t:
    case P.STip{}:
      {==}
    case P.SNode{_, +l, +k, +vs, +r}:
      +hak = cmp_is_lt_to_eq(U32.cmp(a, k), and_fst(Cmp.is_lt(U32.cmp(a, k)), Bool.and(u32_lt_hi(k, hi), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, Some{a}, Some{k}), st_bst(r, Some{k}, hi)))), hbst))
      +h1 = and_snd(Cmp.is_lt(U32.cmp(a, k)), Bool.and(u32_lt_hi(k, hi), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, Some{a}, Some{k}), st_bst(r, Some{k}, hi)))), hbst)
      +h2 = and_snd(u32_lt_hi(k, hi), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, Some{a}, Some{k}), st_bst(r, Some{k}, hi))), h1)
      +hbk = and_fst(bucket_hash(vs, k), Bool.and(st_bst(l, Some{a}, Some{k}), st_bst(r, Some{k}, hi)), h2)
      +h3 = and_snd(bucket_hash(vs, k), Bool.and(st_bst(l, Some{a}, Some{k}), st_bst(r, Some{k}, hi)), h2)
      +hl = and_fst(st_bst(l, Some{a}, Some{k}), st_bst(r, Some{k}, hi), h3)
      +hr = and_snd(st_bst(l, Some{a}, Some{k}), st_bst(r, Some{k}, hi), h3)
      +hqk = u32_cmp_le_lt_lt(U32.cmp(P.str_hash(q), a), P.str_hash(q), a, k, {==}, hnotgt, hak)
      +hneq = Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), U32.cmp(P.str_hash(q), k), LT{}, hqk)
      +hvs = bucket_hash_in_false(vs, k, q, hbk, hneq)
      +hml = st_mem_oob_lo(l, a, Some{k}, q, hnotgt, hl)
      +hmr = st_mem_oob_lo(r, k, hi, q, Equal.cong(Cmp, Bool, x => Cmp.is_gt(x), U32.cmp(P.str_hash(q), k), LT{}, hqk), hr)
      %Equal.sym(Bool, P.str_in(vs, q), False{}, hvs) : {Bool.or(_, Bool.or(st_mem(l, q), st_mem(r, q))) == False{} : Bool}
      %Equal.sym(Bool, st_mem(l, q), False{}, hml) : {Bool.or(_, st_mem(r, q)) == False{} : Bool}
      hmr

law st_mem_oob_hi:
  for t: P.StrSet
  for +lo: Maybe<&2, U32>
  for +b: U32
  for +q: String
  for +hnotlt: {Cmp.is_lt(U32.cmp(P.str_hash(q), b)) == False{} : Bool}
  for +hbst: {st_bst(t, lo, Some{b}) == True{} : Bool}
  {st_mem(t, q) == False{} : Bool}

def st_mem_oob_hi(t, lo, b, q, hnotlt, hbst):
  match t:
    case P.STip{}:
      {==}
    case P.SNode{_, +l, +k, +vs, +r}:
      +h1 = and_snd(u32_gt_lo(lo, k), Bool.and(Cmp.is_lt(U32.cmp(k, b)), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, Some{b})))), hbst)
      +hkb = cmp_is_lt_to_eq(U32.cmp(k, b), and_fst(Cmp.is_lt(U32.cmp(k, b)), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, Some{b}))), h1))
      +h2 = and_snd(Cmp.is_lt(U32.cmp(k, b)), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, Some{b}))), h1)
      +hbk = and_fst(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, Some{b})), h2)
      +h3 = and_snd(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, Some{b})), h2)
      +hl = and_fst(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, Some{b}), h3)
      +hr = and_snd(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, Some{b}), h3)
      +hqk = u32_cmp_ge_gt_gt(U32.cmp(P.str_hash(q), b), P.str_hash(q), b, k, {==}, hnotlt, hkb)
      +hneq = Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), U32.cmp(P.str_hash(q), k), GT{}, hqk)
      +hvs = bucket_hash_in_false(vs, k, q, hbk, hneq)
      +hml = st_mem_oob_hi(l, lo, k, q, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), U32.cmp(P.str_hash(q), k), GT{}, hqk), hl)
      +hmr = st_mem_oob_hi(r, Some{k}, b, q, hnotlt, hr)
      %Equal.sym(Bool, P.str_in(vs, q), False{}, hvs) : {Bool.or(_, Bool.or(st_mem(l, q), st_mem(r, q))) == False{} : Bool}
      %Equal.sym(Bool, st_mem(l, q), False{}, hml) : {Bool.or(_, st_mem(r, q)) == False{} : Bool}
      hmr

law st_has_eq_mem.step:
  for c: Cmp
  for +col: P.Color
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +r: P.StrSet
  for +lo: Maybe<&2, U32>
  for +hi: Maybe<&2, U32>
  for +h: U32
  for +q: String
  for +hq: {P.str_hash(q) == h : U32}
  for +hc: {U32.cmp(h, k) == c : Cmp}
  for +hbk: {bucket_hash(vs, k) == True{} : Bool}
  for +hl: {st_bst(l, lo, Some{k}) == True{} : Bool}
  for +hr: {st_bst(r, Some{k}, hi) == True{} : Bool}
  for ihl: {P.sset_has.go(l, 1n, EQ{}, h, q) == st_mem(l, q) : Bool}
  for ihr: {P.sset_has.go(r, 1n, EQ{}, h, q) == st_mem(r, q) : Bool}
  {P.sset_has.go(P.SNode{col, l, k, vs, r}, 0n, c, h, q) == st_mem(P.SNode{col, l, k, vs, r}, q) : Bool}

def st_has_eq_mem.step(c, col, l, k, vs, r, lo, hi, h, q, hq, hc, hbk, hl, hr, ihl, ihr):
  match c:
    case LT{}:
      +hqk = Equal.trans(Cmp, U32.cmp(P.str_hash(q), k), U32.cmp(h, k), LT{}, Equal.cong(U32, Cmp, x => U32.cmp(x, k), P.str_hash(q), h, hq), hc)
      +hvs = bucket_hash_in_false(vs, k, q, hbk, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), U32.cmp(P.str_hash(q), k), LT{}, hqk))
      +hmr = st_mem_oob_lo(r, k, hi, q, Equal.cong(Cmp, Bool, x => Cmp.is_gt(x), U32.cmp(P.str_hash(q), k), LT{}, hqk), hr)
      %Equal.sym(Bool, P.str_in(vs, q), False{}, hvs) : {P.sset_has.go(l, 1n, EQ{}, h, q) == Bool.or(_, Bool.or(st_mem(l, q), st_mem(r, q))) : Bool}
      %Equal.sym(Bool, st_mem(r, q), False{}, hmr) : {P.sset_has.go(l, 1n, EQ{}, h, q) == Bool.or(st_mem(l, q), _) : Bool}
      Equal.trans(Bool, P.sset_has.go(l, 1n, EQ{}, h, q), st_mem(l, q), Bool.or(st_mem(l, q), False{}),
        ihl, Equal.sym(Bool, Bool.or(st_mem(l, q), False{}), st_mem(l, q), or_false_r(st_mem(l, q))))
    case EQ{}:
      +hqk = Equal.trans(Cmp, U32.cmp(P.str_hash(q), k), U32.cmp(h, k), EQ{}, Equal.cong(U32, Cmp, x => U32.cmp(x, k), P.str_hash(q), h, hq), hc)
      +hml = st_mem_oob_hi(l, lo, k, q, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), U32.cmp(P.str_hash(q), k), EQ{}, hqk), hl)
      +hmr = st_mem_oob_lo(r, k, hi, q, Equal.cong(Cmp, Bool, x => Cmp.is_gt(x), U32.cmp(P.str_hash(q), k), EQ{}, hqk), hr)
      %Equal.sym(Bool, st_mem(l, q), False{}, hml) : {P.str_in(vs, q) == Bool.or(P.str_in(vs, q), Bool.or(_, st_mem(r, q))) : Bool}
      %Equal.sym(Bool, st_mem(r, q), False{}, hmr) : {P.str_in(vs, q) == Bool.or(P.str_in(vs, q), _) : Bool}
      Equal.sym(Bool, Bool.or(P.str_in(vs, q), False{}), P.str_in(vs, q), or_false_r(P.str_in(vs, q)))
    case GT{}:
      +hqk = Equal.trans(Cmp, U32.cmp(P.str_hash(q), k), U32.cmp(h, k), GT{}, Equal.cong(U32, Cmp, x => U32.cmp(x, k), P.str_hash(q), h, hq), hc)
      +hvs = bucket_hash_in_false(vs, k, q, hbk, Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), U32.cmp(P.str_hash(q), k), GT{}, hqk))
      +hml = st_mem_oob_hi(l, lo, k, q, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), U32.cmp(P.str_hash(q), k), GT{}, hqk), hl)
      %Equal.sym(Bool, P.str_in(vs, q), False{}, hvs) : {P.sset_has.go(r, 1n, EQ{}, h, q) == Bool.or(_, Bool.or(st_mem(l, q), st_mem(r, q))) : Bool}
      %Equal.sym(Bool, st_mem(l, q), False{}, hml) : {P.sset_has.go(r, 1n, EQ{}, h, q) == Bool.or(_, st_mem(r, q)) : Bool}
      ihr

law st_has_go_eq_mem:
  for t: P.StrSet
  for +lo: Maybe<&2, U32>
  for +hi: Maybe<&2, U32>
  for +h: U32
  for +q: String
  for +hq: {P.str_hash(q) == h : U32}
  for +hbst: {st_bst(t, lo, hi) == True{} : Bool}
  {P.sset_has.go(t, 1n, EQ{}, h, q) == st_mem(t, q) : Bool}

def st_has_go_eq_mem(t, lo, hi, h, q, hq, hbst):
  match t:
    case P.STip{}:
      {==}
    case P.SNode{+col, +l, +k, +vs, +r}:
      +h1 = and_snd(u32_gt_lo(lo, k), Bool.and(u32_lt_hi(k, hi), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi)))), hbst)
      +h2 = and_snd(u32_lt_hi(k, hi), Bool.and(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi))), h1)
      +hbk = and_fst(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi)), h2)
      +h3 = and_snd(bucket_hash(vs, k), Bool.and(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi)), h2)
      +hl = and_fst(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi), h3)
      +hr = and_snd(st_bst(l, lo, Some{k}), st_bst(r, Some{k}, hi), h3)
      st_has_eq_mem.step(U32.cmp(h, k), col, l, k, vs, r, lo, hi, h, q, hq, {==}, hbk, hl, hr,
        st_has_go_eq_mem(l, lo, Some{k}, h, q, hq, hl),
        st_has_go_eq_mem(r, Some{k}, hi, h, q, hq, hr))

law st_has_eq_mem:
  for +t: P.StrSet
  for +q: String
  for +hbst: {st_bst(t, None{}, None{}) == True{} : Bool}
  {P.sset_has(t, q) == st_mem(t, q) : Bool}

def st_has_eq_mem(t, q, hbst):
  st_has_go_eq_mem(t, None{}, None{}, P.str_hash(q), q, {==}, hbst)

law sset_has_ins:
  for +t: P.StrSet
  for +a: String
  for +q: String
  for +ht: {st_bst(t, None{}, None{}) == True{} : Bool}
  {P.sset_has(P.sset_ins(t, a), q) == Bool.or(String.eq(a, q), P.sset_has(t, q)) : Bool}

def sset_has_ins(t, a, q, ht):
  Equal.trans(Bool,
    P.sset_has(P.sset_ins(t, a), q),
    Bool.or(String.eq(a, q), st_mem(t, q)),
    Bool.or(String.eq(a, q), P.sset_has(t, q)),
    Equal.trans(Bool,
      P.sset_has(P.sset_ins(t, a), q),
      st_mem(P.sset_ins(t, a), q),
      Bool.or(String.eq(a, q), st_mem(t, q)),
      st_has_eq_mem(P.sset_ins(t, a), q, st_bst_ins(t, a, ht)),
      st_mem_ins(t, a, q)),
    Equal.cong(Bool, Bool, z => Bool.or(String.eq(a, q), z), st_mem(t, q), P.sset_has(t, q),
      Equal.sym(Bool, P.sset_has(t, q), st_mem(t, q), st_has_eq_mem(t, q, ht))))

law sset_from_list_bst:
  for xs: List<&2, String>
  for +acc: P.StrSet
  for +hacc: {st_bst(acc, None{}, None{}) == True{} : Bool}
  {st_bst(P.sset_from_list(xs, acc), None{}, None{}) == True{} : Bool}

def sset_from_list_bst(xs, acc, hacc):
  match xs:
    case Nil{}:
      hacc
    case +h <> t:
      sset_from_list_bst(t, P.sset_ins(acc, h), st_bst_ins(acc, h, hacc))

law sset_from_list_has:
  for xs: List<&2, String>
  for +acc: P.StrSet
  for +q: String
  for +hacc: {st_bst(acc, None{}, None{}) == True{} : Bool}
  {P.sset_has(P.sset_from_list(xs, acc), q) == Bool.or(P.str_in(xs, q), P.sset_has(acc, q)) : Bool}

def sset_from_list_has(xs, acc, q, hacc):
  match xs:
    case Nil{}:
      {==}
    case +h <> +t:
      +hih = sset_from_list_has(t, P.sset_ins(acc, h), q, st_bst_ins(acc, h, hacc))
      +hins = sset_has_ins(acc, h, q, hacc)
      Equal.trans(Bool,
        P.sset_has(P.sset_from_list(t, P.sset_ins(acc, h)), q),
        Bool.or(P.str_in(t, q), Bool.or(String.eq(h, q), P.sset_has(acc, q))),
        Bool.or(P.str_in(h <> t, q), P.sset_has(acc, q)),
        Equal.trans(Bool,
          P.sset_has(P.sset_from_list(t, P.sset_ins(acc, h)), q),
          Bool.or(P.str_in(t, q), P.sset_has(P.sset_ins(acc, h), q)),
          Bool.or(P.str_in(t, q), Bool.or(String.eq(h, q), P.sset_has(acc, q))),
          hih,
          Equal.cong(Bool, Bool, z => Bool.or(P.str_in(t, q), z), P.sset_has(P.sset_ins(acc, h), q), Bool.or(String.eq(h, q), P.sset_has(acc, q)), hins)),
        Equal.trans(Bool,
          Bool.or(P.str_in(t, q), Bool.or(String.eq(h, q), P.sset_has(acc, q))),
          Bool.or(Bool.or(String.eq(h, q), P.str_in(t, q)), P.sset_has(acc, q)),
          Bool.or(P.str_in(h <> t, q), P.sset_has(acc, q)),
          Equal.trans(Bool,
            Bool.or(P.str_in(t, q), Bool.or(String.eq(h, q), P.sset_has(acc, q))),
            Bool.or(Bool.or(P.str_in(t, q), String.eq(h, q)), P.sset_has(acc, q)),
            Bool.or(Bool.or(String.eq(h, q), P.str_in(t, q)), P.sset_has(acc, q)),
            Equal.sym(Bool, Bool.or(Bool.or(P.str_in(t, q), String.eq(h, q)), P.sset_has(acc, q)), Bool.or(P.str_in(t, q), Bool.or(String.eq(h, q), P.sset_has(acc, q))), or_assoc(P.str_in(t, q), String.eq(h, q), P.sset_has(acc, q))),
            Equal.cong(Bool, Bool, z => Bool.or(z, P.sset_has(acc, q)), Bool.or(P.str_in(t, q), String.eq(h, q)), Bool.or(String.eq(h, q), P.str_in(t, q)), or_comm(P.str_in(t, q), String.eq(h, q)))),
          Equal.cong(Bool, Bool, z => Bool.or(z, P.sset_has(acc, q)), Bool.or(String.eq(h, q), P.str_in(t, q)), P.str_in(h <> t, q), Equal.sym(Bool, P.str_in(h <> t, q), Bool.or(String.eq(h, q), P.str_in(t, q)), str_in_cons(h, t, q)))))

law sset_from_list_tip_has:
  for +xs: List<&2, String>
  for +q: String
  {P.sset_has(P.sset_from_list(xs, P.STip{}), q) == P.str_in(xs, q) : Bool}

def sset_from_list_tip_has(xs, q):
  Equal.trans(Bool,
    P.sset_has(P.sset_from_list(xs, P.STip{}), q),
    Bool.or(P.str_in(xs, q), False{}),
    P.str_in(xs, q),
    sset_from_list_has(xs, P.STip{}, q, {==}),
    or_false_r(P.str_in(xs, q)))


# --- 5.4a: Decidable set-equivalence predicates (Data-level refinement invariants) ---

def nt_all_in(t: P.NatTree, +xs: List<&2, Nat>) -> Bool:
  match t:
    case P.NTip{}:
      True{}
    case P.NNode{_, l, k, r}:
      Bool.and(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(r, xs)))

def list_all_in_nt(xs: List<&2, Nat>, +t: P.NatTree) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case h <> rest:
      Bool.and(P.nat_has(t, h), list_all_in_nt(rest, t))

def nt_eq_list(+t: P.NatTree, +xs: List<&2, Nat>) -> Bool:
  Bool.and(nt_bst(t, None{}, None{}), Bool.and(nt_all_in(t, xs), list_all_in_nt(xs, t)))

law nt_all_in_mem.or:
  for b: Bool
  for +l: P.NatTree
  for +r: P.NatTree
  for +q: Nat
  for +xs: List<&2, Nat>
  for hb: {nt_mem(l, q) == b : Bool}
  for hor: {Bool.or(b, nt_mem(r, q)) == True{} : Bool}
  for ihl: {nt_mem(l, q) == True{} : Bool} -> {r_nat_in(xs, q) == True{} : Bool}
  for ihr: {nt_mem(r, q) == True{} : Bool} -> {r_nat_in(xs, q) == True{} : Bool}
  {r_nat_in(xs, q) == True{} : Bool}

def nt_all_in_mem.or(b, l, r, q, xs, hb, hor, ihl, ihr):
  match b:
    case True{}:
      ihl(hb)
    case False{}:
      ihr(hor)

law nt_all_in_mem.step:
  for b: Bool
  for +q: Nat
  for +k: Nat
  for +l: P.NatTree
  for +r: P.NatTree
  for +xs: List<&2, Nat>
  for hb: {Nat.is_eq(q, k) == b : Bool}
  for hmem: {Bool.or(b, Bool.or(nt_mem(l, q), nt_mem(r, q))) == True{} : Bool}
  for hk: {r_nat_in(xs, k) == True{} : Bool}
  for ihl: {nt_mem(l, q) == True{} : Bool} -> {r_nat_in(xs, q) == True{} : Bool}
  for ihr: {nt_mem(r, q) == True{} : Bool} -> {r_nat_in(xs, q) == True{} : Bool}
  {r_nat_in(xs, q) == True{} : Bool}

def nt_all_in_mem.step(b, q, k, l, r, xs, hb, hmem, hk, ihl, ihr):
  match b:
    case True{}:
      rewrite(Nat, k, q, x => {r_nat_in(xs, x) == True{} : Bool}, Equal.sym(Nat, q, k, nat_eq_to_eq(q, k, hb)), hk)
    case False{}:
      nt_all_in_mem.or(nt_mem(l, q), l, r, q, xs, {==}, hmem, ihl, ihr)

law nt_all_in_mem:
  for t: P.NatTree
  for +xs: List<&2, Nat>
  for +q: Nat
  for +hall: {nt_all_in(t, xs) == True{} : Bool}
  for hmem: {nt_mem(t, q) == True{} : Bool}
  {r_nat_in(xs, q) == True{} : Bool}

def nt_all_in_mem(t, xs, q, hall, hmem):
  match t:
    case P.NTip{}:
      bool_absurd_ft({r_nat_in(xs, q) == True{} : Bool}, hmem)
    case P.NNode{_, +l, +k, +r}:
      +hk = and_fst(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(r, xs)), hall)
      +h1 = and_snd(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(r, xs)), hall)
      +hl = and_fst(nt_all_in(l, xs), nt_all_in(r, xs), h1)
      +hr = and_snd(nt_all_in(l, xs), nt_all_in(r, xs), h1)
      nt_all_in_mem.step(Nat.is_eq(q, k), q, k, l, r, xs, {==}, hmem, hk,
        hm => nt_all_in_mem(l, xs, q, hl, hm),
        hm => nt_all_in_mem(r, xs, q, hr, hm))

law list_all_in_nt_mem.step:
  for b: Bool
  for +h: Nat
  for +rest: List<&2, Nat>
  for +t: P.NatTree
  for +q: Nat
  for hb: {Nat.is_eq(h, q) == b : Bool}
  for hor: {Bool.or(b, r_nat_in(rest, q)) == True{} : Bool}
  for hh: {P.nat_has(t, h) == True{} : Bool}
  for ih: {r_nat_in(rest, q) == True{} : Bool} -> {P.nat_has(t, q) == True{} : Bool}
  {P.nat_has(t, q) == True{} : Bool}

def list_all_in_nt_mem.step(b, h, rest, t, q, hb, hor, hh, ih):
  match b:
    case True{}:
      rewrite(Nat, h, q, x => {P.nat_has(t, x) == True{} : Bool}, nat_eq_to_eq(h, q, hb), hh)
    case False{}:
      ih(hor)

law list_all_in_nt_mem:
  for xs: List<&2, Nat>
  for +t: P.NatTree
  for +q: Nat
  for +hall: {list_all_in_nt(xs, t) == True{} : Bool}
  for hin: {r_nat_in(xs, q) == True{} : Bool}
  {P.nat_has(t, q) == True{} : Bool}

def list_all_in_nt_mem(xs, t, q, hall, hin):
  match xs:
    case Nil{}:
      bool_absurd_ft({P.nat_has(t, q) == True{} : Bool}, hin)
    case +h <> +rest:
      +hh = and_fst(P.nat_has(t, h), list_all_in_nt(rest, t), hall)
      +hr = and_snd(P.nat_has(t, h), list_all_in_nt(rest, t), hall)
      +hor = Equal.trans(Bool, Bool.or(Nat.is_eq(h, q), r_nat_in(rest, q)), r_nat_in(h <> rest, q), True{},
        Equal.sym(Bool, r_nat_in(h <> rest, q), Bool.or(Nat.is_eq(h, q), r_nat_in(rest, q)), nat_in_cons(h, rest, q)),
        hin)
      list_all_in_nt_mem.step(Nat.is_eq(h, q), h, rest, t, q, {==}, hor, hh,
        hi => list_all_in_nt_mem(rest, t, q, hr, hi))

law nt_eq_list_has.step:
  for b1: Bool
  for b2: Bool
  for +t: P.NatTree
  for +xs: List<&2, Nat>
  for +q: Nat
  for hb1: {P.nat_has(t, q) == b1 : Bool}
  for hb2: {r_nat_in(xs, q) == b2 : Bool}
  for +hbst: {nt_bst(t, None{}, None{}) == True{} : Bool}
  for +ht: {nt_all_in(t, xs) == True{} : Bool}
  for +hl: {list_all_in_nt(xs, t) == True{} : Bool}
  {b1 == b2 : Bool}

def nt_eq_list_has.step(b1, b2, t, xs, q, hb1, hb2, hbst, ht, hl):
  match b1 b2:
    case True{} True{}:
      {==}
    case True{} False{}:
      +hm = Equal.trans(Bool, nt_mem(t, q), P.nat_has(t, q), True{},
        Equal.sym(Bool, P.nat_has(t, q), nt_mem(t, q), nt_has_eq_mem(t, None{}, None{}, q, hbst)), hb1)
      Equal.trans(Bool, True{}, r_nat_in(xs, q), False{}, Equal.sym(Bool, r_nat_in(xs, q), True{}, nt_all_in_mem(t, xs, q, ht, hm)), hb2)
    case False{} True{}:
      Equal.trans(Bool, False{}, P.nat_has(t, q), True{}, Equal.sym(Bool, P.nat_has(t, q), False{}, hb1), list_all_in_nt_mem(xs, t, q, hl, hb2))
    case False{} False{}:
      {==}

law nt_eq_list_has:
  for +t: P.NatTree
  for +xs: List<&2, Nat>
  for +q: Nat
  for +heq: {nt_eq_list(t, xs) == True{} : Bool}
  {P.nat_has(t, q) == r_nat_in(xs, q) : Bool}

def nt_eq_list_has(t, xs, q, heq):
  +hbst = and_fst(nt_bst(t, None{}, None{}), Bool.and(nt_all_in(t, xs), list_all_in_nt(xs, t)), heq)
  +h1 = and_snd(nt_bst(t, None{}, None{}), Bool.and(nt_all_in(t, xs), list_all_in_nt(xs, t)), heq)
  +ht = and_fst(nt_all_in(t, xs), list_all_in_nt(xs, t), h1)
  +hl = and_snd(nt_all_in(t, xs), list_all_in_nt(xs, t), h1)
  nt_eq_list_has.step(P.nat_has(t, q), r_nat_in(xs, q), t, xs, q, {==}, {==}, hbst, ht, hl)

law nt_all_in_blacken:
  for t: P.NatTree
  for +xs: List<&2, Nat>
  for h: {nt_all_in(t, xs) == True{} : Bool}
  {nt_all_in(P.nat_blacken(t), xs) == True{} : Bool}

def nt_all_in_blacken(t, xs, h):
  match t:
    case P.NTip{}:
      {==}
    case P.NNode{_, _, _, _}:
      h

law nt_all_in_bal_l.lr:
  for +ll: P.NatTree
  for +x: Nat
  for lr: P.NatTree
  for +k: Nat
  for +r: P.NatTree
  for +xs: List<&2, Nat>
  for +hk: {r_nat_in(xs, k) == True{} : Bool}
  for +hl: {nt_all_in(P.NNode{P.Red{}, ll, x, lr}, xs) == True{} : Bool}
  for +hr: {nt_all_in(r, xs) == True{} : Bool}
  {nt_all_in(P.nat_bal_l.lr(ll, x, lr, k, r), xs) == True{} : Bool}

def nt_all_in_bal_l.lr(ll, x, lr, k, r, xs, hk, hl, hr):
  match lr:
    case P.NTip{}:
      and_both(r_nat_in(xs, k), Bool.and(nt_all_in(P.NNode{P.Red{}, ll, x, P.NTip{}}, xs), nt_all_in(r, xs)),
        hk, and_both(nt_all_in(P.NNode{P.Red{}, ll, x, P.NTip{}}, xs), nt_all_in(r, xs), hl, hr))
    case P.NNode{P.Blk{}, +b, +y, +c}:
      and_both(r_nat_in(xs, k), Bool.and(nt_all_in(P.NNode{P.Red{}, ll, x, P.NNode{P.Blk{}, b, y, c}}, xs), nt_all_in(r, xs)),
        hk, and_both(nt_all_in(P.NNode{P.Red{}, ll, x, P.NNode{P.Blk{}, b, y, c}}, xs), nt_all_in(r, xs), hl, hr))
    case P.NNode{P.Red{}, +b, +y, +c}:
      +hx = and_fst(r_nat_in(xs, x), Bool.and(nt_all_in(ll, xs), nt_all_in(P.NNode{P.Red{}, b, y, c}, xs)), hl)
      +h1 = and_snd(r_nat_in(xs, x), Bool.and(nt_all_in(ll, xs), nt_all_in(P.NNode{P.Red{}, b, y, c}, xs)), hl)
      +hll = and_fst(nt_all_in(ll, xs), nt_all_in(P.NNode{P.Red{}, b, y, c}, xs), h1)
      +hyn = and_snd(nt_all_in(ll, xs), nt_all_in(P.NNode{P.Red{}, b, y, c}, xs), h1)
      +hy = and_fst(r_nat_in(xs, y), Bool.and(nt_all_in(b, xs), nt_all_in(c, xs)), hyn)
      +hy1 = and_snd(r_nat_in(xs, y), Bool.and(nt_all_in(b, xs), nt_all_in(c, xs)), hyn)
      +hb = and_fst(nt_all_in(b, xs), nt_all_in(c, xs), hy1)
      +hc = and_snd(nt_all_in(b, xs), nt_all_in(c, xs), hy1)
      and_both(r_nat_in(xs, y), Bool.and(nt_all_in(P.NNode{P.Blk{}, ll, x, b}, xs), nt_all_in(P.NNode{P.Blk{}, c, k, r}, xs)),
        hy,
        and_both(nt_all_in(P.NNode{P.Blk{}, ll, x, b}, xs), nt_all_in(P.NNode{P.Blk{}, c, k, r}, xs),
          and_both(r_nat_in(xs, x), Bool.and(nt_all_in(ll, xs), nt_all_in(b, xs)), hx, and_both(nt_all_in(ll, xs), nt_all_in(b, xs), hll, hb)),
          and_both(r_nat_in(xs, k), Bool.and(nt_all_in(c, xs), nt_all_in(r, xs)), hk, and_both(nt_all_in(c, xs), nt_all_in(r, xs), hc, hr))))

law nt_all_in_bal_l:
  for col: P.Color
  for +l: P.NatTree
  for +k: Nat
  for +r: P.NatTree
  for +xs: List<&2, Nat>
  for +hk: {r_nat_in(xs, k) == True{} : Bool}
  for +hl: {nt_all_in(l, xs) == True{} : Bool}
  for +hr: {nt_all_in(r, xs) == True{} : Bool}
  {nt_all_in(P.nat_bal_l(col, l, k, r), xs) == True{} : Bool}

def nt_all_in_bal_l(col, l, k, r, xs, hk, hl, hr):
  match col:
    case P.Red{}:
      and_both(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(r, xs)), hk, and_both(nt_all_in(l, xs), nt_all_in(r, xs), hl, hr))
    case P.Blk{}:
      match l:
        case P.NTip{}:
          and_both(r_nat_in(xs, k), Bool.and(True{}, nt_all_in(r, xs)), hk, and_both(True{}, nt_all_in(r, xs), {==}, hr))
        case P.NNode{P.Blk{}, +a, +x, +b}:
          and_both(r_nat_in(xs, k), Bool.and(nt_all_in(P.NNode{P.Blk{}, a, x, b}, xs), nt_all_in(r, xs)),
            hk, and_both(nt_all_in(P.NNode{P.Blk{}, a, x, b}, xs), nt_all_in(r, xs), hl, hr))
        case P.NNode{P.Red{}, ll, +y, +lr}:
          match ll:
            case P.NTip{}:
              nt_all_in_bal_l.lr(P.NTip{}, y, lr, k, r, xs, hk, hl, hr)
            case P.NNode{P.Blk{}, a, x, b}:
              nt_all_in_bal_l.lr(P.NNode{P.Blk{}, a, x, b}, y, lr, k, r, xs, hk, hl, hr)
            case P.NNode{P.Red{}, +a, +x, +b}:
              +hy = and_fst(r_nat_in(xs, y), Bool.and(nt_all_in(P.NNode{P.Red{}, a, x, b}, xs), nt_all_in(lr, xs)), hl)
              +h1 = and_snd(r_nat_in(xs, y), Bool.and(nt_all_in(P.NNode{P.Red{}, a, x, b}, xs), nt_all_in(lr, xs)), hl)
              +hxn = and_fst(nt_all_in(P.NNode{P.Red{}, a, x, b}, xs), nt_all_in(lr, xs), h1)
              +hlr = and_snd(nt_all_in(P.NNode{P.Red{}, a, x, b}, xs), nt_all_in(lr, xs), h1)
              and_both(r_nat_in(xs, y), Bool.and(nt_all_in(P.NNode{P.Blk{}, a, x, b}, xs), nt_all_in(P.NNode{P.Blk{}, lr, k, r}, xs)),
                hy,
                and_both(nt_all_in(P.NNode{P.Blk{}, a, x, b}, xs), nt_all_in(P.NNode{P.Blk{}, lr, k, r}, xs),
                  hxn,
                  and_both(r_nat_in(xs, k), Bool.and(nt_all_in(lr, xs), nt_all_in(r, xs)), hk, and_both(nt_all_in(lr, xs), nt_all_in(r, xs), hlr, hr))))

law nt_all_in_bal_r.rr:
  for +l: P.NatTree
  for +k: Nat
  for +rl: P.NatTree
  for +y: Nat
  for rr: P.NatTree
  for +xs: List<&2, Nat>
  for +hk: {r_nat_in(xs, k) == True{} : Bool}
  for +hl: {nt_all_in(l, xs) == True{} : Bool}
  for +hr: {nt_all_in(P.NNode{P.Red{}, rl, y, rr}, xs) == True{} : Bool}
  {nt_all_in(P.nat_bal_r.rr(l, k, rl, y, rr), xs) == True{} : Bool}

def nt_all_in_bal_r.rr(l, k, rl, y, rr, xs, hk, hl, hr):
  match rr:
    case P.NTip{}:
      and_both(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(P.NNode{P.Red{}, rl, y, P.NTip{}}, xs)),
        hk, and_both(nt_all_in(l, xs), nt_all_in(P.NNode{P.Red{}, rl, y, P.NTip{}}, xs), hl, hr))
    case P.NNode{P.Blk{}, +c, +z, +d}:
      and_both(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(P.NNode{P.Red{}, rl, y, P.NNode{P.Blk{}, c, z, d}}, xs)),
        hk, and_both(nt_all_in(l, xs), nt_all_in(P.NNode{P.Red{}, rl, y, P.NNode{P.Blk{}, c, z, d}}, xs), hl, hr))
    case P.NNode{P.Red{}, +c, +z, +d}:
      +hy = and_fst(r_nat_in(xs, y), Bool.and(nt_all_in(rl, xs), nt_all_in(P.NNode{P.Red{}, c, z, d}, xs)), hr)
      +h1 = and_snd(r_nat_in(xs, y), Bool.and(nt_all_in(rl, xs), nt_all_in(P.NNode{P.Red{}, c, z, d}, xs)), hr)
      +hrl = and_fst(nt_all_in(rl, xs), nt_all_in(P.NNode{P.Red{}, c, z, d}, xs), h1)
      +hzn = and_snd(nt_all_in(rl, xs), nt_all_in(P.NNode{P.Red{}, c, z, d}, xs), h1)
      and_both(r_nat_in(xs, y), Bool.and(nt_all_in(P.NNode{P.Blk{}, l, k, rl}, xs), nt_all_in(P.NNode{P.Blk{}, c, z, d}, xs)),
        hy,
        and_both(nt_all_in(P.NNode{P.Blk{}, l, k, rl}, xs), nt_all_in(P.NNode{P.Blk{}, c, z, d}, xs),
          and_both(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(rl, xs)), hk, and_both(nt_all_in(l, xs), nt_all_in(rl, xs), hl, hrl)),
          hzn))

law nt_all_in_bal_r:
  for col: P.Color
  for +r: P.NatTree
  for +l: P.NatTree
  for +k: Nat
  for +xs: List<&2, Nat>
  for +hk: {r_nat_in(xs, k) == True{} : Bool}
  for +hl: {nt_all_in(l, xs) == True{} : Bool}
  for +hr: {nt_all_in(r, xs) == True{} : Bool}
  {nt_all_in(P.nat_bal_r(col, r, l, k), xs) == True{} : Bool}

def nt_all_in_bal_r(col, r, l, k, xs, hk, hl, hr):
  match col:
    case P.Red{}:
      and_both(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(r, xs)), hk, and_both(nt_all_in(l, xs), nt_all_in(r, xs), hl, hr))
    case P.Blk{}:
      match r:
        case P.NTip{}:
          and_both(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), True{}), hk, and_both(nt_all_in(l, xs), True{}, hl, {==}))
        case P.NNode{P.Blk{}, +b, +y, +c}:
          and_both(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(P.NNode{P.Blk{}, b, y, c}, xs)),
            hk, and_both(nt_all_in(l, xs), nt_all_in(P.NNode{P.Blk{}, b, y, c}, xs), hl, hr))
        case P.NNode{P.Red{}, rl, +z, +rr}:
          match rl:
            case P.NTip{}:
              nt_all_in_bal_r.rr(l, k, P.NTip{}, z, rr, xs, hk, hl, hr)
            case P.NNode{P.Blk{}, b, y, c}:
              nt_all_in_bal_r.rr(l, k, P.NNode{P.Blk{}, b, y, c}, z, rr, xs, hk, hl, hr)
            case P.NNode{P.Red{}, +b, +y, +c}:
              +hz = and_fst(r_nat_in(xs, z), Bool.and(nt_all_in(P.NNode{P.Red{}, b, y, c}, xs), nt_all_in(rr, xs)), hr)
              +h1 = and_snd(r_nat_in(xs, z), Bool.and(nt_all_in(P.NNode{P.Red{}, b, y, c}, xs), nt_all_in(rr, xs)), hr)
              +hyn = and_fst(nt_all_in(P.NNode{P.Red{}, b, y, c}, xs), nt_all_in(rr, xs), h1)
              +hrr = and_snd(nt_all_in(P.NNode{P.Red{}, b, y, c}, xs), nt_all_in(rr, xs), h1)
              +hy = and_fst(r_nat_in(xs, y), Bool.and(nt_all_in(b, xs), nt_all_in(c, xs)), hyn)
              +hy1 = and_snd(r_nat_in(xs, y), Bool.and(nt_all_in(b, xs), nt_all_in(c, xs)), hyn)
              +hb = and_fst(nt_all_in(b, xs), nt_all_in(c, xs), hy1)
              +hc = and_snd(nt_all_in(b, xs), nt_all_in(c, xs), hy1)
              and_both(r_nat_in(xs, y), Bool.and(nt_all_in(P.NNode{P.Blk{}, l, k, b}, xs), nt_all_in(P.NNode{P.Blk{}, c, z, rr}, xs)),
                hy,
                and_both(nt_all_in(P.NNode{P.Blk{}, l, k, b}, xs), nt_all_in(P.NNode{P.Blk{}, c, z, rr}, xs),
                  and_both(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(b, xs)), hk, and_both(nt_all_in(l, xs), nt_all_in(b, xs), hl, hb)),
                  and_both(r_nat_in(xs, z), Bool.and(nt_all_in(c, xs), nt_all_in(rr, xs)), hz, and_both(nt_all_in(c, xs), nt_all_in(rr, xs), hc, hrr))))

law nt_all_in_ins_go.step:
  for c: Cmp
  for +col: P.Color
  for +l: P.NatTree
  for +k: Nat
  for +r: P.NatTree
  for +a: Nat
  for +xs: List<&2, Nat>
  for +hk: {r_nat_in(xs, k) == True{} : Bool}
  for +hl: {nt_all_in(l, xs) == True{} : Bool}
  for +hr: {nt_all_in(r, xs) == True{} : Bool}
  for +ihl: {nt_all_in(P.nat_ins.go(l, 1n, EQ{}, a), xs) == True{} : Bool}
  for +ihr: {nt_all_in(P.nat_ins.go(r, 1n, EQ{}, a), xs) == True{} : Bool}
  {nt_all_in(P.nat_ins.go(P.NNode{col, l, k, r}, 0n, c, a), xs) == True{} : Bool}

def nt_all_in_ins_go.step(c, col, l, k, r, a, xs, hk, hl, hr, ihl, ihr):
  match c:
    case LT{}:
      nt_all_in_bal_l(col, P.nat_ins.go(l, 1n, EQ{}, a), k, r, xs, hk, ihl, hr)
    case EQ{}:
      and_both(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(r, xs)), hk, and_both(nt_all_in(l, xs), nt_all_in(r, xs), hl, hr))
    case GT{}:
      nt_all_in_bal_r(col, P.nat_ins.go(r, 1n, EQ{}, a), l, k, xs, hk, hl, ihr)

law nt_all_in_ins_go:
  for t: P.NatTree
  for +a: Nat
  for +xs: List<&2, Nat>
  for +ha: {r_nat_in(xs, a) == True{} : Bool}
  for +ht: {nt_all_in(t, xs) == True{} : Bool}
  {nt_all_in(P.nat_ins.go(t, 1n, EQ{}, a), xs) == True{} : Bool}

def nt_all_in_ins_go(t, a, xs, ha, ht):
  match t:
    case P.NTip{}:
      and_both(r_nat_in(xs, a), True{}, ha, {==})
    case P.NNode{+col, +l, +k, +r}:
      +hk = and_fst(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(r, xs)), ht)
      +h1 = and_snd(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(r, xs)), ht)
      +hl = and_fst(nt_all_in(l, xs), nt_all_in(r, xs), h1)
      +hr = and_snd(nt_all_in(l, xs), nt_all_in(r, xs), h1)
      nt_all_in_ins_go.step(Nat.cmp(a, k), col, l, k, r, a, xs, hk, hl, hr,
        nt_all_in_ins_go(l, a, xs, ha, hl), nt_all_in_ins_go(r, a, xs, ha, hr))

law nt_all_in_ins:
  for +t: P.NatTree
  for +a: Nat
  for +xs: List<&2, Nat>
  for +ha: {r_nat_in(xs, a) == True{} : Bool}
  for +ht: {nt_all_in(t, xs) == True{} : Bool}
  {nt_all_in(P.nat_ins(t, a), xs) == True{} : Bool}

def nt_all_in_ins(t, a, xs, ha, ht):
  nt_all_in_blacken(P.nat_ins.go(t, 1n, EQ{}, a), xs, nt_all_in_ins_go(t, a, xs, ha, ht))

law nt_all_in_cons:
  for t: P.NatTree
  for +a: Nat
  for +xs: List<&2, Nat>
  for +ht: {nt_all_in(t, xs) == True{} : Bool}
  {nt_all_in(t, a <> xs) == True{} : Bool}

def nt_all_in_cons(t, a, xs, ht):
  match t:
    case P.NTip{}:
      {==}
    case P.NNode{_, +l, +k, +r}:
      +hk = and_fst(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(r, xs)), ht)
      +h1 = and_snd(r_nat_in(xs, k), Bool.and(nt_all_in(l, xs), nt_all_in(r, xs)), ht)
      +hl = and_fst(nt_all_in(l, xs), nt_all_in(r, xs), h1)
      +hr = and_snd(nt_all_in(l, xs), nt_all_in(r, xs), h1)
      +hk2 = Equal.trans(Bool, r_nat_in(a <> xs, k), Bool.or(Nat.is_eq(a, k), r_nat_in(xs, k)), True{},
        nat_in_cons(a, xs, k),
        Equal.trans(Bool, Bool.or(Nat.is_eq(a, k), r_nat_in(xs, k)), Bool.or(Nat.is_eq(a, k), True{}), True{},
          Equal.cong(Bool, Bool, z => Bool.or(Nat.is_eq(a, k), z), r_nat_in(xs, k), True{}, hk),
          or_true_r(Nat.is_eq(a, k))))
      and_both(r_nat_in(a <> xs, k), Bool.and(nt_all_in(l, a <> xs), nt_all_in(r, a <> xs)),
        hk2, and_both(nt_all_in(l, a <> xs), nt_all_in(r, a <> xs), nt_all_in_cons(l, a, xs, hl), nt_all_in_cons(r, a, xs, hr)))

law list_all_in_nt_ins:
  for xs: List<&2, Nat>
  for +t: P.NatTree
  for +a: Nat
  for +hbst: {nt_bst(t, None{}, None{}) == True{} : Bool}
  for +hl: {list_all_in_nt(xs, t) == True{} : Bool}
  {list_all_in_nt(xs, P.nat_ins(t, a)) == True{} : Bool}

def list_all_in_nt_ins(xs, t, a, hbst, hl):
  match xs:
    case Nil{}:
      {==}
    case +h <> +rest:
      +hh = and_fst(P.nat_has(t, h), list_all_in_nt(rest, t), hl)
      +hr = and_snd(P.nat_has(t, h), list_all_in_nt(rest, t), hl)
      +hh2 = Equal.trans(Bool, P.nat_has(P.nat_ins(t, a), h), Bool.or(Nat.is_eq(a, h), P.nat_has(t, h)), True{},
        nat_has_ins(t, a, h, hbst),
        Equal.trans(Bool, Bool.or(Nat.is_eq(a, h), P.nat_has(t, h)), Bool.or(Nat.is_eq(a, h), True{}), True{},
          Equal.cong(Bool, Bool, z => Bool.or(Nat.is_eq(a, h), z), P.nat_has(t, h), True{}, hh),
          or_true_r(Nat.is_eq(a, h))))
      and_both(P.nat_has(P.nat_ins(t, a), h), list_all_in_nt(rest, P.nat_ins(t, a)), hh2, list_all_in_nt_ins(rest, t, a, hbst, hr))

law nt_eq_list_ins:
  for +t: P.NatTree
  for +xs: List<&2, Nat>
  for +a: Nat
  for +heq: {nt_eq_list(t, xs) == True{} : Bool}
  {nt_eq_list(P.nat_ins(t, a), a <> xs) == True{} : Bool}

def nt_eq_list_ins(t, xs, a, heq):
  +hbst = and_fst(nt_bst(t, None{}, None{}), Bool.and(nt_all_in(t, xs), list_all_in_nt(xs, t)), heq)
  +h1 = and_snd(nt_bst(t, None{}, None{}), Bool.and(nt_all_in(t, xs), list_all_in_nt(xs, t)), heq)
  +ht = and_fst(nt_all_in(t, xs), list_all_in_nt(xs, t), h1)
  +hl = and_snd(nt_all_in(t, xs), list_all_in_nt(xs, t), h1)
  +ha_xs = Equal.trans(Bool, r_nat_in(a <> xs, a), Bool.or(Nat.is_eq(a, a), r_nat_in(xs, a)), True{},
    nat_in_cons(a, xs, a),
    Equal.cong(Bool, Bool, z => Bool.or(z, r_nat_in(xs, a)), Nat.is_eq(a, a), True{}, nat_eq_refl(a)))
  +ha_t = Equal.trans(Bool, P.nat_has(P.nat_ins(t, a), a), Bool.or(Nat.is_eq(a, a), P.nat_has(t, a)), True{},
    nat_has_ins(t, a, a, hbst),
    Equal.cong(Bool, Bool, z => Bool.or(z, P.nat_has(t, a)), Nat.is_eq(a, a), True{}, nat_eq_refl(a)))
  and_both(nt_bst(P.nat_ins(t, a), None{}, None{}), Bool.and(nt_all_in(P.nat_ins(t, a), a <> xs), list_all_in_nt(a <> xs, P.nat_ins(t, a))),
    nt_bst_ins(t, a, hbst),
    and_both(nt_all_in(P.nat_ins(t, a), a <> xs), list_all_in_nt(a <> xs, P.nat_ins(t, a)),
      nt_all_in_ins(t, a, a <> xs, ha_xs, nt_all_in_cons(t, a, xs, ht)),
      and_both(P.nat_has(P.nat_ins(t, a), a), list_all_in_nt(xs, P.nat_ins(t, a)),
        ha_t, list_all_in_nt_ins(xs, t, a, hbst, hl))))

# --- StrSet decidable equivalence predicate ---

def list_sub_str(ys: List<&2, String>, +xs: List<&2, String>) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case s <> rest:
      Bool.and(P.str_in(xs, s), list_sub_str(rest, xs))

def st_all_in(t: P.StrSet, +xs: List<&2, String>) -> Bool:
  match t:
    case P.STip{}:
      True{}
    case P.SNode{_, l, _, vs, r}:
      Bool.and(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(r, xs)))

def list_all_in_st(xs: List<&2, String>, +t: P.StrSet) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case h <> rest:
      Bool.and(P.sset_has(t, h), list_all_in_st(rest, t))

def st_eq_list(+t: P.StrSet, +xs: List<&2, String>) -> Bool:
  Bool.and(st_bst(t, None{}, None{}), Bool.and(st_all_in(t, xs), list_all_in_st(xs, t)))

law list_sub_str_mem.step:
  for b: Bool
  for +h: String
  for +rest: List<&2, String>
  for +xs: List<&2, String>
  for +q: String
  for hb: {String.eq(h, q) == b : Bool}
  for hor: {Bool.or(b, P.str_in(rest, q)) == True{} : Bool}
  for hh: {P.str_in(xs, h) == True{} : Bool}
  for ih: {P.str_in(rest, q) == True{} : Bool} -> {P.str_in(xs, q) == True{} : Bool}
  {P.str_in(xs, q) == True{} : Bool}

def list_sub_str_mem.step(b, h, rest, xs, q, hb, hor, hh, ih):
  match b:
    case True{}:
      rewrite(String, h, q, s => {P.str_in(xs, s) == True{} : Bool}, str_eq_to_eq(h, q, hb), hh)
    case False{}:
      ih(hor)

law list_sub_str_mem:
  for ys: List<&2, String>
  for +xs: List<&2, String>
  for +q: String
  for +hsub: {list_sub_str(ys, xs) == True{} : Bool}
  for hin: {P.str_in(ys, q) == True{} : Bool}
  {P.str_in(xs, q) == True{} : Bool}

def list_sub_str_mem(ys, xs, q, hsub, hin):
  match ys:
    case Nil{}:
      bool_absurd_ft({P.str_in(xs, q) == True{} : Bool}, hin)
    case +h <> +rest:
      +hh = and_fst(P.str_in(xs, h), list_sub_str(rest, xs), hsub)
      +hr = and_snd(P.str_in(xs, h), list_sub_str(rest, xs), hsub)
      +hor = Equal.trans(Bool, Bool.or(String.eq(h, q), P.str_in(rest, q)), P.str_in(h <> rest, q), True{},
        Equal.sym(Bool, P.str_in(h <> rest, q), Bool.or(String.eq(h, q), P.str_in(rest, q)), str_in_cons(h, rest, q)),
        hin)
      list_sub_str_mem.step(String.eq(h, q), h, rest, xs, q, {==}, hor, hh,
        hi => list_sub_str_mem(rest, xs, q, hr, hi))

law st_all_in_mem.or:
  for b: Bool
  for +l: P.StrSet
  for +r: P.StrSet
  for +q: String
  for +xs: List<&2, String>
  for hb: {st_mem(l, q) == b : Bool}
  for hor: {Bool.or(b, st_mem(r, q)) == True{} : Bool}
  for ihl: {st_mem(l, q) == True{} : Bool} -> {P.str_in(xs, q) == True{} : Bool}
  for ihr: {st_mem(r, q) == True{} : Bool} -> {P.str_in(xs, q) == True{} : Bool}
  {P.str_in(xs, q) == True{} : Bool}

def st_all_in_mem.or(b, l, r, q, xs, hb, hor, ihl, ihr):
  match b:
    case True{}:
      ihl(hb)
    case False{}:
      ihr(hor)

law st_all_in_mem.step:
  for b: Bool
  for +vs: List<&2, String>
  for +l: P.StrSet
  for +r: P.StrSet
  for +q: String
  for +xs: List<&2, String>
  for hb: {P.str_in(vs, q) == b : Bool}
  for hmem: {Bool.or(b, Bool.or(st_mem(l, q), st_mem(r, q))) == True{} : Bool}
  for +hvs: {list_sub_str(vs, xs) == True{} : Bool}
  for ihl: {st_mem(l, q) == True{} : Bool} -> {P.str_in(xs, q) == True{} : Bool}
  for ihr: {st_mem(r, q) == True{} : Bool} -> {P.str_in(xs, q) == True{} : Bool}
  {P.str_in(xs, q) == True{} : Bool}

def st_all_in_mem.step(b, vs, l, r, q, xs, hb, hmem, hvs, ihl, ihr):
  match b:
    case True{}:
      list_sub_str_mem(vs, xs, q, hvs, hb)
    case False{}:
      st_all_in_mem.or(st_mem(l, q), l, r, q, xs, {==}, hmem, ihl, ihr)

law st_all_in_mem:
  for t: P.StrSet
  for +xs: List<&2, String>
  for +q: String
  for +hall: {st_all_in(t, xs) == True{} : Bool}
  for hmem: {st_mem(t, q) == True{} : Bool}
  {P.str_in(xs, q) == True{} : Bool}

def st_all_in_mem(t, xs, q, hall, hmem):
  match t:
    case P.STip{}:
      bool_absurd_ft({P.str_in(xs, q) == True{} : Bool}, hmem)
    case P.SNode{_, +l, _, +vs, +r}:
      +hvs = and_fst(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(r, xs)), hall)
      +h1 = and_snd(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(r, xs)), hall)
      +hl = and_fst(st_all_in(l, xs), st_all_in(r, xs), h1)
      +hr = and_snd(st_all_in(l, xs), st_all_in(r, xs), h1)
      st_all_in_mem.step(P.str_in(vs, q), vs, l, r, q, xs, {==}, hmem, hvs,
        hm => st_all_in_mem(l, xs, q, hl, hm),
        hm => st_all_in_mem(r, xs, q, hr, hm))

law list_all_in_st_mem.step:
  for b: Bool
  for +h: String
  for +rest: List<&2, String>
  for +t: P.StrSet
  for +q: String
  for hb: {String.eq(h, q) == b : Bool}
  for hor: {Bool.or(b, P.str_in(rest, q)) == True{} : Bool}
  for hh: {P.sset_has(t, h) == True{} : Bool}
  for ih: {P.str_in(rest, q) == True{} : Bool} -> {P.sset_has(t, q) == True{} : Bool}
  {P.sset_has(t, q) == True{} : Bool}

def list_all_in_st_mem.step(b, h, rest, t, q, hb, hor, hh, ih):
  match b:
    case True{}:
      rewrite(String, h, q, s => {P.sset_has(t, s) == True{} : Bool}, str_eq_to_eq(h, q, hb), hh)
    case False{}:
      ih(hor)

law list_all_in_st_mem:
  for xs: List<&2, String>
  for +t: P.StrSet
  for +q: String
  for +hall: {list_all_in_st(xs, t) == True{} : Bool}
  for hin: {P.str_in(xs, q) == True{} : Bool}
  {P.sset_has(t, q) == True{} : Bool}

def list_all_in_st_mem(xs, t, q, hall, hin):
  match xs:
    case Nil{}:
      bool_absurd_ft({P.sset_has(t, q) == True{} : Bool}, hin)
    case +h <> +rest:
      +hh = and_fst(P.sset_has(t, h), list_all_in_st(rest, t), hall)
      +hr = and_snd(P.sset_has(t, h), list_all_in_st(rest, t), hall)
      +hor = Equal.trans(Bool, Bool.or(String.eq(h, q), P.str_in(rest, q)), P.str_in(h <> rest, q), True{},
        Equal.sym(Bool, P.str_in(h <> rest, q), Bool.or(String.eq(h, q), P.str_in(rest, q)), str_in_cons(h, rest, q)),
        hin)
      list_all_in_st_mem.step(String.eq(h, q), h, rest, t, q, {==}, hor, hh,
        hi => list_all_in_st_mem(rest, t, q, hr, hi))

law st_eq_list_has.step:
  for b1: Bool
  for b2: Bool
  for +t: P.StrSet
  for +xs: List<&2, String>
  for +q: String
  for hb1: {P.sset_has(t, q) == b1 : Bool}
  for hb2: {P.str_in(xs, q) == b2 : Bool}
  for +hbst: {st_bst(t, None{}, None{}) == True{} : Bool}
  for +ht: {st_all_in(t, xs) == True{} : Bool}
  for +hl: {list_all_in_st(xs, t) == True{} : Bool}
  {b1 == b2 : Bool}

def st_eq_list_has.step(b1, b2, t, xs, q, hb1, hb2, hbst, ht, hl):
  match b1 b2:
    case True{} True{}:
      {==}
    case True{} False{}:
      +hm = Equal.trans(Bool, st_mem(t, q), P.sset_has(t, q), True{},
        Equal.sym(Bool, P.sset_has(t, q), st_mem(t, q), st_has_eq_mem(t, q, hbst)), hb1)
      Equal.trans(Bool, True{}, P.str_in(xs, q), False{}, Equal.sym(Bool, P.str_in(xs, q), True{}, st_all_in_mem(t, xs, q, ht, hm)), hb2)
    case False{} True{}:
      Equal.trans(Bool, False{}, P.sset_has(t, q), True{}, Equal.sym(Bool, P.sset_has(t, q), False{}, hb1), list_all_in_st_mem(xs, t, q, hl, hb2))
    case False{} False{}:
      {==}

law st_eq_list_has:
  for +t: P.StrSet
  for +xs: List<&2, String>
  for +q: String
  for +hseq: {st_eq_list(t, xs) == True{} : Bool}
  {P.sset_has(t, q) == P.str_in(xs, q) : Bool}

def st_eq_list_has(t, xs, q, hseq):
  +hbst = and_fst(st_bst(t, None{}, None{}), Bool.and(st_all_in(t, xs), list_all_in_st(xs, t)), hseq)
  +h1 = and_snd(st_bst(t, None{}, None{}), Bool.and(st_all_in(t, xs), list_all_in_st(xs, t)), hseq)
  +ht = and_fst(st_all_in(t, xs), list_all_in_st(xs, t), h1)
  +hl = and_snd(st_all_in(t, xs), list_all_in_st(xs, t), h1)
  st_eq_list_has.step(P.sset_has(t, q), P.str_in(xs, q), t, xs, q, {==}, {==}, hbst, ht, hl)

law st_all_in_blacken:
  for t: P.StrSet
  for +xs: List<&2, String>
  for h: {st_all_in(t, xs) == True{} : Bool}
  {st_all_in(P.sset_blacken(t), xs) == True{} : Bool}

def st_all_in_blacken(t, xs, h):
  match t:
    case P.STip{}:
      {==}
    case P.SNode{_, _, _, _, _}:
      h

law st_all_in_bal_l.lr:
  for +ll: P.StrSet
  for +x: U32
  for +vx: List<&2, String>
  for lr: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +r: P.StrSet
  for +xs: List<&2, String>
  for +hvs: {list_sub_str(vs, xs) == True{} : Bool}
  for +hl: {st_all_in(P.SNode{P.Red{}, ll, x, vx, lr}, xs) == True{} : Bool}
  for +hr: {st_all_in(r, xs) == True{} : Bool}
  {st_all_in(P.sset_bal_l.lr(ll, x, vx, lr, k, vs, r), xs) == True{} : Bool}

def st_all_in_bal_l.lr(ll, x, vx, lr, k, vs, r, xs, hvs, hl, hr):
  match lr:
    case P.STip{}:
      and_both(list_sub_str(vs, xs), Bool.and(st_all_in(P.SNode{P.Red{}, ll, x, vx, P.STip{}}, xs), st_all_in(r, xs)),
        hvs, and_both(st_all_in(P.SNode{P.Red{}, ll, x, vx, P.STip{}}, xs), st_all_in(r, xs), hl, hr))
    case P.SNode{P.Blk{}, +b, +y, +vy, +c}:
      and_both(list_sub_str(vs, xs), Bool.and(st_all_in(P.SNode{P.Red{}, ll, x, vx, P.SNode{P.Blk{}, b, y, vy, c}}, xs), st_all_in(r, xs)),
        hvs, and_both(st_all_in(P.SNode{P.Red{}, ll, x, vx, P.SNode{P.Blk{}, b, y, vy, c}}, xs), st_all_in(r, xs), hl, hr))
    case P.SNode{P.Red{}, +b, +y, +vy, +c}:
      +hvx = and_fst(list_sub_str(vx, xs), Bool.and(st_all_in(ll, xs), st_all_in(P.SNode{P.Red{}, b, y, vy, c}, xs)), hl)
      +h1 = and_snd(list_sub_str(vx, xs), Bool.and(st_all_in(ll, xs), st_all_in(P.SNode{P.Red{}, b, y, vy, c}, xs)), hl)
      +hll = and_fst(st_all_in(ll, xs), st_all_in(P.SNode{P.Red{}, b, y, vy, c}, xs), h1)
      +hyn = and_snd(st_all_in(ll, xs), st_all_in(P.SNode{P.Red{}, b, y, vy, c}, xs), h1)
      +hvy = and_fst(list_sub_str(vy, xs), Bool.and(st_all_in(b, xs), st_all_in(c, xs)), hyn)
      +hy1 = and_snd(list_sub_str(vy, xs), Bool.and(st_all_in(b, xs), st_all_in(c, xs)), hyn)
      +hb = and_fst(st_all_in(b, xs), st_all_in(c, xs), hy1)
      +hc = and_snd(st_all_in(b, xs), st_all_in(c, xs), hy1)
      and_both(list_sub_str(vy, xs), Bool.and(st_all_in(P.SNode{P.Blk{}, ll, x, vx, b}, xs), st_all_in(P.SNode{P.Blk{}, c, k, vs, r}, xs)),
        hvy,
        and_both(st_all_in(P.SNode{P.Blk{}, ll, x, vx, b}, xs), st_all_in(P.SNode{P.Blk{}, c, k, vs, r}, xs),
          and_both(list_sub_str(vx, xs), Bool.and(st_all_in(ll, xs), st_all_in(b, xs)), hvx, and_both(st_all_in(ll, xs), st_all_in(b, xs), hll, hb)),
          and_both(list_sub_str(vs, xs), Bool.and(st_all_in(c, xs), st_all_in(r, xs)), hvs, and_both(st_all_in(c, xs), st_all_in(r, xs), hc, hr))))

law st_all_in_bal_l:
  for col: P.Color
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +r: P.StrSet
  for +xs: List<&2, String>
  for +hvs: {list_sub_str(vs, xs) == True{} : Bool}
  for +hl: {st_all_in(l, xs) == True{} : Bool}
  for +hr: {st_all_in(r, xs) == True{} : Bool}
  {st_all_in(P.sset_bal_l(col, l, k, vs, r), xs) == True{} : Bool}

def st_all_in_bal_l(col, l, k, vs, r, xs, hvs, hl, hr):
  match col:
    case P.Red{}:
      and_both(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(r, xs)), hvs, and_both(st_all_in(l, xs), st_all_in(r, xs), hl, hr))
    case P.Blk{}:
      match l:
        case P.STip{}:
          and_both(list_sub_str(vs, xs), Bool.and(True{}, st_all_in(r, xs)), hvs, and_both(True{}, st_all_in(r, xs), {==}, hr))
        case P.SNode{P.Blk{}, +a, +x, +vx, +b}:
          and_both(list_sub_str(vs, xs), Bool.and(st_all_in(P.SNode{P.Blk{}, a, x, vx, b}, xs), st_all_in(r, xs)),
            hvs, and_both(st_all_in(P.SNode{P.Blk{}, a, x, vx, b}, xs), st_all_in(r, xs), hl, hr))
        case P.SNode{P.Red{}, ll, +y, +vy, +lr}:
          match ll:
            case P.STip{}:
              st_all_in_bal_l.lr(P.STip{}, y, vy, lr, k, vs, r, xs, hvs, hl, hr)
            case P.SNode{P.Blk{}, a, x, vx, b}:
              st_all_in_bal_l.lr(P.SNode{P.Blk{}, a, x, vx, b}, y, vy, lr, k, vs, r, xs, hvs, hl, hr)
            case P.SNode{P.Red{}, +a, +x, +vx, +b}:
              +hvy = and_fst(list_sub_str(vy, xs), Bool.and(st_all_in(P.SNode{P.Red{}, a, x, vx, b}, xs), st_all_in(lr, xs)), hl)
              +h1 = and_snd(list_sub_str(vy, xs), Bool.and(st_all_in(P.SNode{P.Red{}, a, x, vx, b}, xs), st_all_in(lr, xs)), hl)
              +hxn = and_fst(st_all_in(P.SNode{P.Red{}, a, x, vx, b}, xs), st_all_in(lr, xs), h1)
              +hlr = and_snd(st_all_in(P.SNode{P.Red{}, a, x, vx, b}, xs), st_all_in(lr, xs), h1)
              and_both(list_sub_str(vy, xs), Bool.and(st_all_in(P.SNode{P.Blk{}, a, x, vx, b}, xs), st_all_in(P.SNode{P.Blk{}, lr, k, vs, r}, xs)),
                hvy,
                and_both(st_all_in(P.SNode{P.Blk{}, a, x, vx, b}, xs), st_all_in(P.SNode{P.Blk{}, lr, k, vs, r}, xs),
                  hxn,
                  and_both(list_sub_str(vs, xs), Bool.and(st_all_in(lr, xs), st_all_in(r, xs)), hvs, and_both(st_all_in(lr, xs), st_all_in(r, xs), hlr, hr))))

law st_all_in_bal_r.rr:
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +rl: P.StrSet
  for +y: U32
  for +vy: List<&2, String>
  for rr: P.StrSet
  for +xs: List<&2, String>
  for +hvs: {list_sub_str(vs, xs) == True{} : Bool}
  for +hl: {st_all_in(l, xs) == True{} : Bool}
  for +hr: {st_all_in(P.SNode{P.Red{}, rl, y, vy, rr}, xs) == True{} : Bool}
  {st_all_in(P.sset_bal_r.rr(l, k, vs, rl, y, vy, rr), xs) == True{} : Bool}

def st_all_in_bal_r.rr(l, k, vs, rl, y, vy, rr, xs, hvs, hl, hr):
  match rr:
    case P.STip{}:
      and_both(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(P.SNode{P.Red{}, rl, y, vy, P.STip{}}, xs)),
        hvs, and_both(st_all_in(l, xs), st_all_in(P.SNode{P.Red{}, rl, y, vy, P.STip{}}, xs), hl, hr))
    case P.SNode{P.Blk{}, +c, +z, +vz, +d}:
      and_both(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(P.SNode{P.Red{}, rl, y, vy, P.SNode{P.Blk{}, c, z, vz, d}}, xs)),
        hvs, and_both(st_all_in(l, xs), st_all_in(P.SNode{P.Red{}, rl, y, vy, P.SNode{P.Blk{}, c, z, vz, d}}, xs), hl, hr))
    case P.SNode{P.Red{}, +c, +z, +vz, +d}:
      +hvy = and_fst(list_sub_str(vy, xs), Bool.and(st_all_in(rl, xs), st_all_in(P.SNode{P.Red{}, c, z, vz, d}, xs)), hr)
      +h1 = and_snd(list_sub_str(vy, xs), Bool.and(st_all_in(rl, xs), st_all_in(P.SNode{P.Red{}, c, z, vz, d}, xs)), hr)
      +hrl = and_fst(st_all_in(rl, xs), st_all_in(P.SNode{P.Red{}, c, z, vz, d}, xs), h1)
      +hzn = and_snd(st_all_in(rl, xs), st_all_in(P.SNode{P.Red{}, c, z, vz, d}, xs), h1)
      and_both(list_sub_str(vy, xs), Bool.and(st_all_in(P.SNode{P.Blk{}, l, k, vs, rl}, xs), st_all_in(P.SNode{P.Blk{}, c, z, vz, d}, xs)),
        hvy,
        and_both(st_all_in(P.SNode{P.Blk{}, l, k, vs, rl}, xs), st_all_in(P.SNode{P.Blk{}, c, z, vz, d}, xs),
          and_both(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(rl, xs)), hvs, and_both(st_all_in(l, xs), st_all_in(rl, xs), hl, hrl)),
          hzn))

law st_all_in_bal_r:
  for col: P.Color
  for +r: P.StrSet
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +xs: List<&2, String>
  for +hvs: {list_sub_str(vs, xs) == True{} : Bool}
  for +hl: {st_all_in(l, xs) == True{} : Bool}
  for +hr: {st_all_in(r, xs) == True{} : Bool}
  {st_all_in(P.sset_bal_r(col, r, l, k, vs), xs) == True{} : Bool}

def st_all_in_bal_r(col, r, l, k, vs, xs, hvs, hl, hr):
  match col:
    case P.Red{}:
      and_both(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(r, xs)), hvs, and_both(st_all_in(l, xs), st_all_in(r, xs), hl, hr))
    case P.Blk{}:
      match r:
        case P.STip{}:
          and_both(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), True{}), hvs, and_both(st_all_in(l, xs), True{}, hl, {==}))
        case P.SNode{P.Blk{}, +b, +y, +vy, +c}:
          and_both(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(P.SNode{P.Blk{}, b, y, vy, c}, xs)),
            hvs, and_both(st_all_in(l, xs), st_all_in(P.SNode{P.Blk{}, b, y, vy, c}, xs), hl, hr))
        case P.SNode{P.Red{}, rl, +z, +vz, +rr}:
          match rl:
            case P.STip{}:
              st_all_in_bal_r.rr(l, k, vs, P.STip{}, z, vz, rr, xs, hvs, hl, hr)
            case P.SNode{P.Blk{}, b, y, vy, c}:
              st_all_in_bal_r.rr(l, k, vs, P.SNode{P.Blk{}, b, y, vy, c}, z, vz, rr, xs, hvs, hl, hr)
            case P.SNode{P.Red{}, +b, +y, +vy, +c}:
              +hvz = and_fst(list_sub_str(vz, xs), Bool.and(st_all_in(P.SNode{P.Red{}, b, y, vy, c}, xs), st_all_in(rr, xs)), hr)
              +h1 = and_snd(list_sub_str(vz, xs), Bool.and(st_all_in(P.SNode{P.Red{}, b, y, vy, c}, xs), st_all_in(rr, xs)), hr)
              +hyn = and_fst(st_all_in(P.SNode{P.Red{}, b, y, vy, c}, xs), st_all_in(rr, xs), h1)
              +hrr = and_snd(st_all_in(P.SNode{P.Red{}, b, y, vy, c}, xs), st_all_in(rr, xs), h1)
              +hvy = and_fst(list_sub_str(vy, xs), Bool.and(st_all_in(b, xs), st_all_in(c, xs)), hyn)
              +hy1 = and_snd(list_sub_str(vy, xs), Bool.and(st_all_in(b, xs), st_all_in(c, xs)), hyn)
              +hb = and_fst(st_all_in(b, xs), st_all_in(c, xs), hy1)
              +hc = and_snd(st_all_in(b, xs), st_all_in(c, xs), hy1)
              and_both(list_sub_str(vy, xs), Bool.and(st_all_in(P.SNode{P.Blk{}, l, k, vs, b}, xs), st_all_in(P.SNode{P.Blk{}, c, z, vz, rr}, xs)),
                hvy,
                and_both(st_all_in(P.SNode{P.Blk{}, l, k, vs, b}, xs), st_all_in(P.SNode{P.Blk{}, c, z, vz, rr}, xs),
                  and_both(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(b, xs)), hvs, and_both(st_all_in(l, xs), st_all_in(b, xs), hl, hb)),
                  and_both(list_sub_str(vz, xs), Bool.and(st_all_in(c, xs), st_all_in(rr, xs)), hvz, and_both(st_all_in(c, xs), st_all_in(rr, xs), hc, hrr))))

law st_all_in_ins_go.step:
  for c: Cmp
  for +col: P.Color
  for +l: P.StrSet
  for +k: U32
  for +vs: List<&2, String>
  for +r: P.StrSet
  for +h: U32
  for +a: String
  for +xs: List<&2, String>
  for +ha: {P.str_in(xs, a) == True{} : Bool}
  for +hvs: {list_sub_str(vs, xs) == True{} : Bool}
  for +hl: {st_all_in(l, xs) == True{} : Bool}
  for +hr: {st_all_in(r, xs) == True{} : Bool}
  for +ihl: {st_all_in(P.sset_ins.go(l, 1n, EQ{}, h, a), xs) == True{} : Bool}
  for +ihr: {st_all_in(P.sset_ins.go(r, 1n, EQ{}, h, a), xs) == True{} : Bool}
  {st_all_in(P.sset_ins.go(P.SNode{col, l, k, vs, r}, 0n, c, h, a), xs) == True{} : Bool}

def st_all_in_ins_go.step(c, col, l, k, vs, r, h, a, xs, ha, hvs, hl, hr, ihl, ihr):
  match c:
    case LT{}:
      st_all_in_bal_l(col, P.sset_ins.go(l, 1n, EQ{}, h, a), k, vs, r, xs, hvs, ihl, hr)
    case EQ{}:
      and_both(list_sub_str(a <> vs, xs), Bool.and(st_all_in(l, xs), st_all_in(r, xs)),
        and_both(P.str_in(xs, a), list_sub_str(vs, xs), ha, hvs),
        and_both(st_all_in(l, xs), st_all_in(r, xs), hl, hr))
    case GT{}:
      st_all_in_bal_r(col, P.sset_ins.go(r, 1n, EQ{}, h, a), l, k, vs, xs, hvs, hl, ihr)

law st_all_in_ins_go:
  for t: P.StrSet
  for +h: U32
  for +a: String
  for +xs: List<&2, String>
  for +ha: {P.str_in(xs, a) == True{} : Bool}
  for +ht: {st_all_in(t, xs) == True{} : Bool}
  {st_all_in(P.sset_ins.go(t, 1n, EQ{}, h, a), xs) == True{} : Bool}

def st_all_in_ins_go(t, h, a, xs, ha, ht):
  match t:
    case P.STip{}:
      and_both(list_sub_str(a <> Nil{}, xs), True{}, and_both(P.str_in(xs, a), True{}, ha, {==}), {==})
    case P.SNode{+col, +l, +k, +vs, +r}:
      +hvs = and_fst(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(r, xs)), ht)
      +h1 = and_snd(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(r, xs)), ht)
      +hl = and_fst(st_all_in(l, xs), st_all_in(r, xs), h1)
      +hr = and_snd(st_all_in(l, xs), st_all_in(r, xs), h1)
      st_all_in_ins_go.step(U32.cmp(h, k), col, l, k, vs, r, h, a, xs, ha, hvs, hl, hr,
        st_all_in_ins_go(l, h, a, xs, ha, hl), st_all_in_ins_go(r, h, a, xs, ha, hr))

law st_all_in_ins:
  for +t: P.StrSet
  for +a: String
  for +xs: List<&2, String>
  for +ha: {P.str_in(xs, a) == True{} : Bool}
  for +ht: {st_all_in(t, xs) == True{} : Bool}
  {st_all_in(P.sset_ins(t, a), xs) == True{} : Bool}

def st_all_in_ins(t, a, xs, ha, ht):
  st_all_in_blacken(P.sset_ins.go(t, 1n, EQ{}, P.str_hash(a), a), xs, st_all_in_ins_go(t, P.str_hash(a), a, xs, ha, ht))

law list_sub_str_cons:
  for ys: List<&2, String>
  for +a: String
  for +xs: List<&2, String>
  for +hsub: {list_sub_str(ys, xs) == True{} : Bool}
  {list_sub_str(ys, a <> xs) == True{} : Bool}

def list_sub_str_cons(ys, a, xs, hsub):
  match ys:
    case Nil{}:
      {==}
    case +h <> +rest:
      +hh = and_fst(P.str_in(xs, h), list_sub_str(rest, xs), hsub)
      +hr = and_snd(P.str_in(xs, h), list_sub_str(rest, xs), hsub)
      +hh2 = Equal.trans(Bool, P.str_in(a <> xs, h), Bool.or(String.eq(a, h), P.str_in(xs, h)), True{},
        str_in_cons(a, xs, h),
        Equal.trans(Bool, Bool.or(String.eq(a, h), P.str_in(xs, h)), Bool.or(String.eq(a, h), True{}), True{},
          Equal.cong(Bool, Bool, z => Bool.or(String.eq(a, h), z), P.str_in(xs, h), True{}, hh),
          or_true_r(String.eq(a, h))))
      and_both(P.str_in(a <> xs, h), list_sub_str(rest, a <> xs), hh2, list_sub_str_cons(rest, a, xs, hr))

law list_sub_str_refl:
  for +xs: List<&2, String>
  {list_sub_str(xs, xs) == True{} : Bool}

def list_sub_str_refl(xs):
  match xs:
    case Nil{}:
      {==}
    case +h <> +rest:
      +hh = Equal.trans(Bool, P.str_in(h <> rest, h), Bool.or(String.eq(h, h), P.str_in(rest, h)), True{},
        str_in_cons(h, rest, h),
        Equal.cong(Bool, Bool, z => Bool.or(z, P.str_in(rest, h)), String.eq(h, h), True{}, str_eq_refl(h)))
      and_both(P.str_in(h <> rest, h), list_sub_str(rest, h <> rest), hh, list_sub_str_cons(rest, h, rest, list_sub_str_refl(rest)))

law st_all_in_cons:
  for t: P.StrSet
  for +a: String
  for +xs: List<&2, String>
  for +ht: {st_all_in(t, xs) == True{} : Bool}
  {st_all_in(t, a <> xs) == True{} : Bool}

def st_all_in_cons(t, a, xs, ht):
  match t:
    case P.STip{}:
      {==}
    case P.SNode{_, +l, _, +vs, +r}:
      +hvs = and_fst(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(r, xs)), ht)
      +h1 = and_snd(list_sub_str(vs, xs), Bool.and(st_all_in(l, xs), st_all_in(r, xs)), ht)
      +hl = and_fst(st_all_in(l, xs), st_all_in(r, xs), h1)
      +hr = and_snd(st_all_in(l, xs), st_all_in(r, xs), h1)
      and_both(list_sub_str(vs, a <> xs), Bool.and(st_all_in(l, a <> xs), st_all_in(r, a <> xs)),
        list_sub_str_cons(vs, a, xs, hvs),
        and_both(st_all_in(l, a <> xs), st_all_in(r, a <> xs), st_all_in_cons(l, a, xs, hl), st_all_in_cons(r, a, xs, hr)))

law list_all_in_st_ins:
  for xs: List<&2, String>
  for +t: P.StrSet
  for +a: String
  for +hbst: {st_bst(t, None{}, None{}) == True{} : Bool}
  for +hl: {list_all_in_st(xs, t) == True{} : Bool}
  {list_all_in_st(xs, P.sset_ins(t, a)) == True{} : Bool}

def list_all_in_st_ins(xs, t, a, hbst, hl):
  match xs:
    case Nil{}:
      {==}
    case +h <> +rest:
      +hh = and_fst(P.sset_has(t, h), list_all_in_st(rest, t), hl)
      +hr = and_snd(P.sset_has(t, h), list_all_in_st(rest, t), hl)
      +hh2 = Equal.trans(Bool, P.sset_has(P.sset_ins(t, a), h), Bool.or(String.eq(a, h), P.sset_has(t, h)), True{},
        sset_has_ins(t, a, h, hbst),
        Equal.trans(Bool, Bool.or(String.eq(a, h), P.sset_has(t, h)), Bool.or(String.eq(a, h), True{}), True{},
          Equal.cong(Bool, Bool, z => Bool.or(String.eq(a, h), z), P.sset_has(t, h), True{}, hh),
          or_true_r(String.eq(a, h))))
      and_both(P.sset_has(P.sset_ins(t, a), h), list_all_in_st(rest, P.sset_ins(t, a)), hh2, list_all_in_st_ins(rest, t, a, hbst, hr))

law st_eq_list_ins:
  for +t: P.StrSet
  for +xs: List<&2, String>
  for +a: String
  for +hseq: {st_eq_list(t, xs) == True{} : Bool}
  {st_eq_list(P.sset_ins(t, a), a <> xs) == True{} : Bool}

def st_eq_list_ins(t, xs, a, hseq):
  +hbst = and_fst(st_bst(t, None{}, None{}), Bool.and(st_all_in(t, xs), list_all_in_st(xs, t)), hseq)
  +h1 = and_snd(st_bst(t, None{}, None{}), Bool.and(st_all_in(t, xs), list_all_in_st(xs, t)), hseq)
  +ht = and_fst(st_all_in(t, xs), list_all_in_st(xs, t), h1)
  +hl = and_snd(st_all_in(t, xs), list_all_in_st(xs, t), h1)
  +ha_xs = Equal.trans(Bool, P.str_in(a <> xs, a), Bool.or(String.eq(a, a), P.str_in(xs, a)), True{},
    str_in_cons(a, xs, a),
    Equal.cong(Bool, Bool, z => Bool.or(z, P.str_in(xs, a)), String.eq(a, a), True{}, str_eq_refl(a)))
  +ha_t = Equal.trans(Bool, P.sset_has(P.sset_ins(t, a), a), Bool.or(String.eq(a, a), P.sset_has(t, a)), True{},
    sset_has_ins(t, a, a, hbst),
    Equal.cong(Bool, Bool, z => Bool.or(z, P.sset_has(t, a)), String.eq(a, a), True{}, str_eq_refl(a)))
  and_both(st_bst(P.sset_ins(t, a), None{}, None{}), Bool.and(st_all_in(P.sset_ins(t, a), a <> xs), list_all_in_st(a <> xs, P.sset_ins(t, a))),
    st_bst_ins(t, a, hbst),
    and_both(st_all_in(P.sset_ins(t, a), a <> xs), list_all_in_st(a <> xs, P.sset_ins(t, a)),
      st_all_in_ins(t, a, a <> xs, ha_xs, st_all_in_cons(t, a, xs, ht)),
      and_both(P.sset_has(P.sset_ins(t, a), a), list_all_in_st(xs, P.sset_ins(t, a)),
        ha_t, list_all_in_st_ins(xs, t, a, hbst, hl))))

law st_all_in_from_list:
  for ys: List<&2, String>
  for +acc: P.StrSet
  for +full: List<&2, String>
  for +hsub: {list_sub_str(ys, full) == True{} : Bool}
  for +hacc: {st_all_in(acc, full) == True{} : Bool}
  {st_all_in(P.sset_from_list(ys, acc), full) == True{} : Bool}

def st_all_in_from_list(ys, acc, full, hsub, hacc):
  match ys:
    case Nil{}:
      hacc
    case +h <> +rest:
      +hh = and_fst(P.str_in(full, h), list_sub_str(rest, full), hsub)
      +hr = and_snd(P.str_in(full, h), list_sub_str(rest, full), hsub)
      st_all_in_from_list(rest, P.sset_ins(acc, h), full, hr, st_all_in_ins(acc, h, full, hh, hacc))

law list_all_in_st_from_sub:
  for ys: List<&2, String>
  for +xs: List<&2, String>
  for +hsub: {list_sub_str(ys, xs) == True{} : Bool}
  {list_all_in_st(ys, P.sset_from_list(xs, P.STip{})) == True{} : Bool}

def list_all_in_st_from_sub(ys, xs, hsub):
  match ys:
    case Nil{}:
      {==}
    case +h <> +rest:
      +hh = and_fst(P.str_in(xs, h), list_sub_str(rest, xs), hsub)
      +hr = and_snd(P.str_in(xs, h), list_sub_str(rest, xs), hsub)
      +hh2 = Equal.trans(Bool, P.sset_has(P.sset_from_list(xs, P.STip{}), h), P.str_in(xs, h), True{},
        sset_from_list_tip_has(xs, h), hh)
      and_both(P.sset_has(P.sset_from_list(xs, P.STip{}), h), list_all_in_st(rest, P.sset_from_list(xs, P.STip{})),
        hh2, list_all_in_st_from_sub(rest, xs, hr))

law st_eq_list_from_list:
  for +xs: List<&2, String>
  {st_eq_list(P.sset_from_list(xs, P.STip{}), xs) == True{} : Bool}

def st_eq_list_from_list(xs):
  +hsub = list_sub_str_refl(xs)
  and_both(st_bst(P.sset_from_list(xs, P.STip{}), None{}, None{}), Bool.and(st_all_in(P.sset_from_list(xs, P.STip{}), xs), list_all_in_st(xs, P.sset_from_list(xs, P.STip{}))),
    sset_from_list_bst(xs, P.STip{}, {==}),
    and_both(st_all_in(P.sset_from_list(xs, P.STip{}), xs), list_all_in_st(xs, P.sset_from_list(xs, P.STip{})),
      st_all_in_from_list(xs, P.STip{}, xs, hsub, {==}),
      list_all_in_st_from_sub(xs, xs, hsub)))


# --- 5.4b: Pass refinement and final proofs of LAWS.bend ---

law all_arms_true_go_false:
  for arms: P.Expr
  {P.all_arms_true.go(arms, False{}) == False{} : Bool}

def all_arms_true_go_false(arms):
  match arms:
    case P.BoolVal{_}:
      {==}
    case P.NatVal{_}:
      {==}
    case P.Pow2{_}:
      {==}
    case P.Leaf{_}:
      {==}
    case P.Add{_, _, _}:
      {==}
    case P.Mul{_, _, _}:
      {==}
    case P.Lt{_, _}:
      {==}
    case P.And{_, _}:
      {==}
    case P.OpApp{_, _}:
      {==}
    case P.Call{_, _, _}:
      {==}
    case P.DerivedCall{_, _, _}:
      {==}
    case P.Impossible{_}:
      {==}
    case P.If{_, _, _, _}:
      {==}
    case P.Let{_, _, _, _}:
      {==}
    case P.ParLet{_, _, _}:
      {==}
    case P.Match{_, _, _}:
      {==}
    case P.SeqNil{}:
      {==}
    case P.SeqCons{_, _}:
      {==}
    case P.BindNil{}:
      {==}
    case P.BindCons{_, _, _, _}:
      {==}
    case P.ArmNil{}:
      {==}
    case P.ArmCons{_, _, _, _}:
      {==}

law all_arms_true_go_refines:
  for arms: P.Expr
  for ok: Bool
  {P.all_arms_true.go(arms, ok) == Bool.and(ok, r_all_arms_true(arms)) : Bool}

def all_arms_true_go_refines(arms, ok):
  match arms ok:
    case _ False{}:
      all_arms_true_go_false(arms)
    case P.BoolVal{_} True{}:
      {==}
    case P.NatVal{_} True{}:
      {==}
    case P.Pow2{_} True{}:
      {==}
    case P.Leaf{_} True{}:
      {==}
    case P.Add{_, _, _} True{}:
      {==}
    case P.Mul{_, _, _} True{}:
      {==}
    case P.Lt{_, _} True{}:
      {==}
    case P.And{_, _} True{}:
      {==}
    case P.OpApp{_, _} True{}:
      {==}
    case P.Call{_, _, _} True{}:
      {==}
    case P.DerivedCall{_, _, _} True{}:
      {==}
    case P.Impossible{_} True{}:
      {==}
    case P.If{_, _, _, _} True{}:
      {==}
    case P.Let{_, _, _, _} True{}:
      {==}
    case P.ParLet{_, _, _} True{}:
      {==}
    case P.Match{_, _, _} True{}:
      {==}
    case P.SeqNil{} True{}:
      {==}
    case P.SeqCons{_, _} True{}:
      {==}
    case P.BindNil{} True{}:
      {==}
    case P.BindCons{_, _, _, _} True{}:
      {==}
    case P.ArmNil{} True{}:
      {==}
    case P.ArmCons{_, _, body, rest} True{}:
      all_arms_true_go_refines(rest, P.is_true(body))

law all_arms_true_refines:
  for arms: P.Expr
  {P.all_arms_true(arms) == r_all_arms_true(arms) : Bool}

def all_arms_true_refines(arms):
  all_arms_true_go_refines(arms, True{})

law expr_needs_go_true:
  for e: P.Expr
  for +t: P.NatTree
  {P.expr_needs.go(e, True{}, t) == True{} : Bool}

def expr_needs_go_true(e, t):
  match e:
    case P.BoolVal{_}:
      {==}
    case P.NatVal{_}:
      {==}
    case P.Pow2{_}:
      {==}
    case P.Leaf{_}:
      {==}
    case P.Add{_, _, _}:
      {==}
    case P.Mul{_, _, _}:
      {==}
    case P.Lt{_, _}:
      {==}
    case P.And{_, _}:
      {==}
    case P.OpApp{_, _}:
      {==}
    case P.Call{_, _, _}:
      {==}
    case P.DerivedCall{_, _, _}:
      {==}
    case P.Impossible{_}:
      {==}
    case P.If{_, _, _, _}:
      {==}
    case P.Let{_, _, _, _}:
      {==}
    case P.ParLet{_, _, _}:
      {==}
    case P.Match{_, _, _}:
      {==}
    case P.SeqNil{}:
      {==}
    case P.SeqCons{_, _}:
      {==}
    case P.BindNil{}:
      {==}
    case P.BindCons{_, _, _, _}:
      {==}
    case P.ArmNil{}:
      {==}
    case P.ArmCons{_, _, _, _}:
      {==}

law expr_needs_go_split:
  for b: Bool
  for +e: P.Expr
  for +t: P.NatTree
  for +xs: List<&2, Nat>
  for ih: {P.expr_needs.go(e, False{}, t) == r_expr_needs(e, xs) : Bool}
  {P.expr_needs.go(e, b, t) == Bool.or(b, r_expr_needs(e, xs)) : Bool}

def expr_needs_go_split(b, e, t, xs, ih):
  match b:
    case True{}:
      expr_needs_go_true(e, t)
    case False{}:
      ih

law expr_needs_refines:
  for e: P.Expr
  for +t: P.NatTree
  for +xs: List<&2, Nat>
  for +heq: {nt_eq_list(t, xs) == True{} : Bool}
  {P.expr_needs(e, t) == r_expr_needs(e, xs) : Bool}

def expr_needs_refines(e, t, xs, heq):
  match e:
    case P.BoolVal{_}:
      {==}
    case P.NatVal{_}:
      {==}
    case P.Pow2{_}:
      {==}
    case P.Leaf{_}:
      {==}
    case P.Add{_, _, _}:
      {==}
    case P.Mul{_, _, _}:
      {==}
    case P.Lt{+a, +b}:
      Equal.trans(Bool,
        P.expr_needs.go(b, P.expr_needs(a, t), t),
        P.expr_needs.go(b, r_expr_needs(a, xs), t),
        Bool.or(r_expr_needs(a, xs), r_expr_needs(b, xs)),
        Equal.cong(Bool, Bool, hit => P.expr_needs.go(b, hit, t), P.expr_needs(a, t), r_expr_needs(a, xs), expr_needs_refines(a, t, xs, heq)),
        expr_needs_go_split(r_expr_needs(a, xs), b, t, xs, expr_needs_refines(b, t, xs, heq)))
    case P.And{+a, +b}:
      Equal.trans(Bool,
        P.expr_needs.go(b, P.expr_needs(a, t), t),
        P.expr_needs.go(b, r_expr_needs(a, xs), t),
        Bool.or(r_expr_needs(a, xs), r_expr_needs(b, xs)),
        Equal.cong(Bool, Bool, hit => P.expr_needs.go(b, hit, t), P.expr_needs(a, t), r_expr_needs(a, xs), expr_needs_refines(a, t, xs, heq)),
        expr_needs_go_split(r_expr_needs(a, xs), b, t, xs, expr_needs_refines(b, t, xs, heq)))
    case P.OpApp{_, args}:
      expr_needs_refines(args, t, xs, heq)
    case P.Call{_, +fn, +args}:
      Equal.trans(Bool,
        P.expr_needs.go(args, P.nat_has(t, fn), t),
        P.expr_needs.go(args, r_nat_in(xs, fn), t),
        Bool.or(r_nat_in(xs, fn), r_expr_needs(args, xs)),
        Equal.cong(Bool, Bool, hit => P.expr_needs.go(args, hit, t), P.nat_has(t, fn), r_nat_in(xs, fn), nt_eq_list_has(t, xs, fn, heq)),
        expr_needs_go_split(r_nat_in(xs, fn), args, t, xs, expr_needs_refines(args, t, xs, heq)))
    case P.DerivedCall{_, _, args}:
      expr_needs_refines(args, t, xs, heq)
    case P.Impossible{_}:
      {==}
    case P.If{_, +cond, +yes, +no}:
      +hy = Equal.trans(Bool,
        P.expr_needs.go(yes, P.expr_needs(cond, t), t),
        P.expr_needs.go(yes, r_expr_needs(cond, xs), t),
        Bool.or(r_expr_needs(cond, xs), r_expr_needs(yes, xs)),
        Equal.cong(Bool, Bool, hit => P.expr_needs.go(yes, hit, t), P.expr_needs(cond, t), r_expr_needs(cond, xs), expr_needs_refines(cond, t, xs, heq)),
        expr_needs_go_split(r_expr_needs(cond, xs), yes, t, xs, expr_needs_refines(yes, t, xs, heq)))
      Equal.trans(Bool,
        P.expr_needs.go(no, P.expr_needs.go(yes, P.expr_needs(cond, t), t), t),
        Bool.or(Bool.or(r_expr_needs(cond, xs), r_expr_needs(yes, xs)), r_expr_needs(no, xs)),
        Bool.or(r_expr_needs(cond, xs), Bool.or(r_expr_needs(yes, xs), r_expr_needs(no, xs))),
        Equal.trans(Bool,
          P.expr_needs.go(no, P.expr_needs.go(yes, P.expr_needs(cond, t), t), t),
          P.expr_needs.go(no, Bool.or(r_expr_needs(cond, xs), r_expr_needs(yes, xs)), t),
          Bool.or(Bool.or(r_expr_needs(cond, xs), r_expr_needs(yes, xs)), r_expr_needs(no, xs)),
          Equal.cong(Bool, Bool, hit => P.expr_needs.go(no, hit, t), P.expr_needs.go(yes, P.expr_needs(cond, t), t), Bool.or(r_expr_needs(cond, xs), r_expr_needs(yes, xs)), hy),
          expr_needs_go_split(Bool.or(r_expr_needs(cond, xs), r_expr_needs(yes, xs)), no, t, xs, expr_needs_refines(no, t, xs, heq))),
        or_assoc(r_expr_needs(cond, xs), r_expr_needs(yes, xs), r_expr_needs(no, xs)))
    case P.Let{_, _, +val, +body}:
      Equal.trans(Bool,
        P.expr_needs.go(body, P.expr_needs(val, t), t),
        P.expr_needs.go(body, r_expr_needs(val, xs), t),
        Bool.or(r_expr_needs(val, xs), r_expr_needs(body, xs)),
        Equal.cong(Bool, Bool, hit => P.expr_needs.go(body, hit, t), P.expr_needs(val, t), r_expr_needs(val, xs), expr_needs_refines(val, t, xs, heq)),
        expr_needs_go_split(r_expr_needs(val, xs), body, t, xs, expr_needs_refines(body, t, xs, heq)))
    case P.ParLet{_, +binds, +body}:
      Equal.trans(Bool,
        P.expr_needs.go(body, P.expr_needs(binds, t), t),
        P.expr_needs.go(body, r_expr_needs(binds, xs), t),
        Bool.or(r_expr_needs(binds, xs), r_expr_needs(body, xs)),
        Equal.cong(Bool, Bool, hit => P.expr_needs.go(body, hit, t), P.expr_needs(binds, t), r_expr_needs(binds, xs), expr_needs_refines(binds, t, xs, heq)),
        expr_needs_go_split(r_expr_needs(binds, xs), body, t, xs, expr_needs_refines(body, t, xs, heq)))
    case P.Match{_, +scrut, +arms}:
      Equal.trans(Bool,
        P.expr_needs.go(arms, P.expr_needs(scrut, t), t),
        P.expr_needs.go(arms, r_expr_needs(scrut, xs), t),
        Bool.or(r_expr_needs(scrut, xs), r_expr_needs(arms, xs)),
        Equal.cong(Bool, Bool, hit => P.expr_needs.go(arms, hit, t), P.expr_needs(scrut, t), r_expr_needs(scrut, xs), expr_needs_refines(scrut, t, xs, heq)),
        expr_needs_go_split(r_expr_needs(scrut, xs), arms, t, xs, expr_needs_refines(arms, t, xs, heq)))
    case P.SeqNil{}:
      {==}
    case P.SeqCons{+h, +tl}:
      Equal.trans(Bool,
        P.expr_needs.go(tl, P.expr_needs(h, t), t),
        P.expr_needs.go(tl, r_expr_needs(h, xs), t),
        Bool.or(r_expr_needs(h, xs), r_expr_needs(tl, xs)),
        Equal.cong(Bool, Bool, hit => P.expr_needs.go(tl, hit, t), P.expr_needs(h, t), r_expr_needs(h, xs), expr_needs_refines(h, t, xs, heq)),
        expr_needs_go_split(r_expr_needs(h, xs), tl, t, xs, expr_needs_refines(tl, t, xs, heq)))
    case P.BindNil{}:
      {==}
    case P.BindCons{_, _, +val, +rest}:
      Equal.trans(Bool,
        P.expr_needs.go(rest, P.expr_needs(val, t), t),
        P.expr_needs.go(rest, r_expr_needs(val, xs), t),
        Bool.or(r_expr_needs(val, xs), r_expr_needs(rest, xs)),
        Equal.cong(Bool, Bool, hit => P.expr_needs.go(rest, hit, t), P.expr_needs(val, t), r_expr_needs(val, xs), expr_needs_refines(val, t, xs, heq)),
        expr_needs_go_split(r_expr_needs(val, xs), rest, t, xs, expr_needs_refines(rest, t, xs, heq)))
    case P.ArmNil{}:
      {==}
    case P.ArmCons{_, _, +body, +rest}:
      Equal.trans(Bool,
        P.expr_needs.go(rest, P.expr_needs(body, t), t),
        P.expr_needs.go(rest, r_expr_needs(body, xs), t),
        Bool.or(r_expr_needs(body, xs), r_expr_needs(rest, xs)),
        Equal.cong(Bool, Bool, hit => P.expr_needs.go(rest, hit, t), P.expr_needs(body, t), r_expr_needs(body, xs), expr_needs_refines(body, t, xs, heq)),
        expr_needs_go_split(r_expr_needs(body, xs), rest, t, xs, expr_needs_refines(rest, t, xs, heq)))

# --- compute_needed refinement ---

def step_needed(st: P.StepState) -> P.NatTree:
  match st:
    case P.StepState{t, _}:
      t

def step_changed(st: P.StepState) -> Bool:
  match st:
    case P.StepState{_, ch}:
      ch

def r_step_needed(st: RStepState) -> List<&2, Nat>:
  match st:
    case RStepState{xs, _}:
      xs

def r_step_changed(st: RStepState) -> Bool:
  match st:
    case RStepState{_, ch}:
      ch

law needed_step_add_ch:
  for hit1: Bool
  for hit2: Bool
  for +fn: Nat
  for +cur: P.NatTree
  for +rcur: List<&2, Nat>
  for +ch1: Bool
  for +ch2: Bool
  for hhit: {hit1 == hit2 : Bool}
  for hch: {ch1 == ch2 : Bool}
  {step_changed(P.needed_step.add(hit1, fn, cur, ch1))
    == r_step_changed(Bool.pick(RStepState, hit2, RStepState{fn <> rcur, True{}}, RStepState{rcur, ch2})) : Bool}

def needed_step_add_ch(hit1, hit2, fn, cur, rcur, ch1, ch2, hhit, hch):
  match hit1 hit2:
    case True{} True{}:
      {==}
    case True{} False{}:
      bool_absurd({True{} == ch2 : Bool}, hhit)
    case False{} True{}:
      bool_absurd_ft({ch1 == True{} : Bool}, hhit)
    case False{} False{}:
      hch

law needed_step_add_eq:
  for hit1: Bool
  for hit2: Bool
  for +fn: Nat
  for +cur: P.NatTree
  for +rcur: List<&2, Nat>
  for ch1: Bool
  for ch2: Bool
  for hhit: {hit1 == hit2 : Bool}
  for +heq: {nt_eq_list(cur, rcur) == True{} : Bool}
  {nt_eq_list(step_needed(P.needed_step.add(hit1, fn, cur, ch1)),
              r_step_needed(Bool.pick(RStepState, hit2, RStepState{fn <> rcur, True{}}, RStepState{rcur, ch2}))) == True{} : Bool}

def needed_step_add_eq(hit1, hit2, fn, cur, rcur, ch1, ch2, hhit, heq):
  match hit1 hit2:
    case True{} True{}:
      nt_eq_list_ins(cur, rcur, fn, heq)
    case True{} False{}:
      bool_absurd({nt_eq_list(P.nat_ins(cur, fn), rcur) == True{} : Bool}, hhit)
    case False{} True{}:
      bool_absurd_ft({nt_eq_list(cur, fn <> rcur) == True{} : Bool}, hhit)
    case False{} False{}:
      heq

law needed_step_one_ch:
  for a1: Bool
  for a2: Bool
  for +fn: Nat
  for +body: P.Expr
  for +cur: P.NatTree
  for +rcur: List<&2, Nat>
  for +ch1: Bool
  for +ch2: Bool
  for ha: {a1 == a2 : Bool}
  for hch: {ch1 == ch2 : Bool}
  for +heq: {nt_eq_list(cur, rcur) == True{} : Bool}
  {step_changed(P.needed_step.one(a1, fn, body, cur, ch1))
    == r_step_changed(r_needed_step.one(a2, fn, body, rcur, ch2)) : Bool}

def needed_step_one_ch(a1, a2, fn, body, cur, rcur, ch1, ch2, ha, hch, heq):
  match a1 a2:
    case True{} True{}:
      hch
    case True{} False{}:
      bool_absurd({ch1 == r_step_changed(Bool.pick(RStepState, r_expr_needs(body, rcur), RStepState{fn <> rcur, True{}}, RStepState{rcur, ch2})) : Bool}, ha)
    case False{} True{}:
      bool_absurd_ft({step_changed(P.needed_step.add(P.expr_needs(body, cur), fn, cur, ch1)) == ch2 : Bool}, ha)
    case False{} False{}:
      needed_step_add_ch(P.expr_needs(body, cur), r_expr_needs(body, rcur), fn, cur, rcur, ch1, ch2,
        expr_needs_refines(body, cur, rcur, heq), hch)

law needed_step_one_eq:
  for a1: Bool
  for a2: Bool
  for +fn: Nat
  for +body: P.Expr
  for +cur: P.NatTree
  for +rcur: List<&2, Nat>
  for ch1: Bool
  for ch2: Bool
  for ha: {a1 == a2 : Bool}
  for +heq: {nt_eq_list(cur, rcur) == True{} : Bool}
  {nt_eq_list(step_needed(P.needed_step.one(a1, fn, body, cur, ch1)),
              r_step_needed(r_needed_step.one(a2, fn, body, rcur, ch2))) == True{} : Bool}

def needed_step_one_eq(a1, a2, fn, body, cur, rcur, ch1, ch2, ha, heq):
  match a1 a2:
    case True{} True{}:
      heq
    case True{} False{}:
      bool_absurd({nt_eq_list(cur, r_step_needed(Bool.pick(RStepState, r_expr_needs(body, rcur), RStepState{fn <> rcur, True{}}, RStepState{rcur, ch2}))) == True{} : Bool}, ha)
    case False{} True{}:
      bool_absurd_ft({nt_eq_list(step_needed(P.needed_step.add(P.expr_needs(body, cur), fn, cur, ch1)), rcur) == True{} : Bool}, ha)
    case False{} False{}:
      needed_step_add_eq(P.expr_needs(body, cur), r_expr_needs(body, rcur), fn, cur, rcur, ch1, ch2,
        expr_needs_refines(body, cur, rcur, heq), heq)

law needed_step_ch:
  for defs: List<&2, P.Def>
  for st: P.StepState
  for rst: RStepState
  for hch: {step_changed(st) == r_step_changed(rst) : Bool}
  for +heq: {nt_eq_list(step_needed(st), r_step_needed(rst)) == True{} : Bool}
  {step_changed(P.needed_step(defs, st)) == r_step_changed(r_needed_step(defs, rst)) : Bool}

def needed_step_ch(defs, st, rst, hch, heq):
  match defs st rst:
    case Nil{} P.StepState{_, _} RStepState{_, _}:
      hch
    case P.Def{+fn, _, +body} <> rest P.StepState{+cur, +ch1} RStepState{+rcur, +ch2}:
      +ha = nt_eq_list_has(cur, rcur, fn, heq)
      needed_step_ch(rest,
        P.needed_step.one(P.nat_has(cur, fn), fn, body, cur, ch1),
        r_needed_step.one(r_nat_in(rcur, fn), fn, body, rcur, ch2),
        needed_step_one_ch(P.nat_has(cur, fn), r_nat_in(rcur, fn), fn, body, cur, rcur, ch1, ch2, ha, hch, heq),
        needed_step_one_eq(P.nat_has(cur, fn), r_nat_in(rcur, fn), fn, body, cur, rcur, ch1, ch2, ha, heq))

law needed_step_eq:
  for defs: List<&2, P.Def>
  for st: P.StepState
  for rst: RStepState
  for hch: {step_changed(st) == r_step_changed(rst) : Bool}
  for +heq: {nt_eq_list(step_needed(st), r_step_needed(rst)) == True{} : Bool}
  {nt_eq_list(step_needed(P.needed_step(defs, st)), r_step_needed(r_needed_step(defs, rst))) == True{} : Bool}

def needed_step_eq(defs, st, rst, hch, heq):
  match defs st rst:
    case Nil{} P.StepState{_, _} RStepState{_, _}:
      heq
    case P.Def{+fn, _, +body} <> rest P.StepState{+cur, +ch1} RStepState{+rcur, +ch2}:
      +ha = nt_eq_list_has(cur, rcur, fn, heq)
      needed_step_eq(rest,
        P.needed_step.one(P.nat_has(cur, fn), fn, body, cur, ch1),
        r_needed_step.one(r_nat_in(rcur, fn), fn, body, rcur, ch2),
        needed_step_one_ch(P.nat_has(cur, fn), r_nat_in(rcur, fn), fn, body, cur, rcur, ch1, ch2, ha, hch, heq),
        needed_step_one_eq(P.nat_has(cur, fn), r_nat_in(rcur, fn), fn, body, cur, rcur, ch1, ch2, ha, heq))

law needed_go_eq:
  for fuel: List<&2, P.Def>
  for st: P.StepState
  for rst: RStepState
  for +defs: List<&2, P.Def>
  for hch: {step_changed(st) == r_step_changed(rst) : Bool}
  for +heq: {nt_eq_list(step_needed(st), r_step_needed(rst)) == True{} : Bool}
  {nt_eq_list(P.needed_go(fuel, st, defs), r_needed_go(fuel, rst, defs)) == True{} : Bool}

def needed_go_eq(fuel, st, rst, defs, hch, heq):
  match fuel st rst:
    case Nil{} P.StepState{_, _} RStepState{_, _}:
      heq
    case _ <> _ P.StepState{_, False{}} RStepState{_, False{}}:
      heq
    case _ <> rest P.StepState{+cur, False{}} RStepState{+rcur, True{}}:
      bool_absurd_ft({nt_eq_list(cur, r_needed_go(rest, r_needed_step(defs, RStepState{rcur, False{}}), defs)) == True{} : Bool}, hch)
    case _ <> rest P.StepState{+cur, True{}} RStepState{+rcur, False{}}:
      bool_absurd({nt_eq_list(P.needed_go(rest, P.needed_step(defs, P.StepState{cur, False{}}), defs), rcur) == True{} : Bool}, hch)
    case _ <> rest P.StepState{+cur, True{}} RStepState{+rcur, True{}}:
      needed_go_eq(rest,
        P.needed_step(defs, P.StepState{cur, False{}}),
        r_needed_step(defs, RStepState{rcur, False{}}),
        defs,
        needed_step_ch(defs, P.StepState{cur, False{}}, RStepState{rcur, False{}}, {==}, heq),
        needed_step_eq(defs, P.StepState{cur, False{}}, RStepState{rcur, False{}}, {==}, heq))

law compute_needed_eq:
  for +defs: List<&2, P.Def>
  {nt_eq_list(P.compute_needed(defs), r_compute_needed(defs)) == True{} : Bool}

def compute_needed_eq(defs):
  needed_go_eq(defs, P.StepState{P.NTip{}, True{}}, RStepState{[], True{}}, defs, {==}, {==})

law compute_needed_has:
  for +defs: List<&2, P.Def>
  for +q: Nat
  {P.nat_has(P.compute_needed(defs), q) == r_nat_in(r_compute_needed(defs), q) : Bool}

def compute_needed_has(defs, q):
  nt_eq_list_has(P.compute_needed(defs), r_compute_needed(defs), q, compute_needed_eq(defs))

# --- fits_expr refinement ---

def wrap_fits(k: L.NodeKind, acc: P.Expr, e: P.Expr) -> P.Expr:
  match k:
    case L.KExpr{}:
      e
    case L.KSeq{}:
      P.fold_and(acc, e)
    case L.KBind{}:
      P.fold_and(acc, e)
    case L.KArm{}:
      P.rev_arms(acc, e)

law fits_go_refines:
  for +e: P.Expr
  for +k: L.NodeKind
  for +needed: P.NatTree
  for +rneeded: List<&2, Nat>
  for +tail: P.Expr
  for +acc: P.Expr
  for +heq: {nt_eq_list(needed, rneeded) == True{} : Bool}
  for +hesrc: {L.is_source_kind(e, k) == True{} : Bool}
  {P.fits_go(e, needed, tail, acc) == wrap_fits(k, acc, r_fits_go(e, rneeded, tail)) : P.Expr}

def fits_go_refines(e, k, needed, rneeded, tail, acc, heq, hesrc):
  match e k:
    case P.BoolVal{_} L.KExpr{}:
      {==}
    case P.NatVal{_} L.KExpr{}:
      {==}
    case P.Pow2{_} L.KExpr{}:
      {==}
    case P.Leaf{_} L.KExpr{}:
      {==}
    case P.Impossible{_} L.KExpr{}:
      {==}
    case P.Add{+id, +a, +b} L.KExpr{}:
      +ha = fits_go_refines(a, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      +hb = fits_go_refines(b, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      %Equal.sym(P.Expr, P.fits_go(a, needed, P.BoolVal{True{}}, P.SeqNil{}), r_fits_go(a, rneeded, P.BoolVal{True{}}), ha) : {P.combine_and(_, P.combine_and(P.fits_go(b, needed, P.BoolVal{True{}}, P.SeqNil{}), P.combine_and(P.Lt{P.Add{id, a, b}, P.Pow2{64n}}, tail))) == P.combine_and(r_fits_go(a, rneeded, P.BoolVal{True{}}), P.combine_and(r_fits_go(b, rneeded, P.BoolVal{True{}}), P.combine_and(P.Lt{P.Add{id, a, b}, P.Pow2{64n}}, tail))) : P.Expr}
      %Equal.sym(P.Expr, P.fits_go(b, needed, P.BoolVal{True{}}, P.SeqNil{}), r_fits_go(b, rneeded, P.BoolVal{True{}}), hb) : {P.combine_and(r_fits_go(a, rneeded, P.BoolVal{True{}}), P.combine_and(_, P.combine_and(P.Lt{P.Add{id, a, b}, P.Pow2{64n}}, tail))) == P.combine_and(r_fits_go(a, rneeded, P.BoolVal{True{}}), P.combine_and(r_fits_go(b, rneeded, P.BoolVal{True{}}), P.combine_and(P.Lt{P.Add{id, a, b}, P.Pow2{64n}}, tail))) : P.Expr}
      {==}
    case P.Mul{+id, +a, +b} L.KExpr{}:
      +ha = fits_go_refines(a, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      +hb = fits_go_refines(b, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      %Equal.sym(P.Expr, P.fits_go(a, needed, P.BoolVal{True{}}, P.SeqNil{}), r_fits_go(a, rneeded, P.BoolVal{True{}}), ha) : {P.combine_and(_, P.combine_and(P.fits_go(b, needed, P.BoolVal{True{}}, P.SeqNil{}), P.combine_and(P.Lt{P.Mul{id, a, b}, P.Pow2{64n}}, tail))) == P.combine_and(r_fits_go(a, rneeded, P.BoolVal{True{}}), P.combine_and(r_fits_go(b, rneeded, P.BoolVal{True{}}), P.combine_and(P.Lt{P.Mul{id, a, b}, P.Pow2{64n}}, tail))) : P.Expr}
      %Equal.sym(P.Expr, P.fits_go(b, needed, P.BoolVal{True{}}, P.SeqNil{}), r_fits_go(b, rneeded, P.BoolVal{True{}}), hb) : {P.combine_and(r_fits_go(a, rneeded, P.BoolVal{True{}}), P.combine_and(_, P.combine_and(P.Lt{P.Mul{id, a, b}, P.Pow2{64n}}, tail))) == P.combine_and(r_fits_go(a, rneeded, P.BoolVal{True{}}), P.combine_and(r_fits_go(b, rneeded, P.BoolVal{True{}}), P.combine_and(P.Lt{P.Mul{id, a, b}, P.Pow2{64n}}, tail))) : P.Expr}
      {==}
    case P.Lt{+a, +b} L.KExpr{}:
      +ha = fits_go_refines(a, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      +hb = fits_go_refines(b, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      %Equal.sym(P.Expr, P.fits_go(a, needed, P.BoolVal{True{}}, P.SeqNil{}), r_fits_go(a, rneeded, P.BoolVal{True{}}), ha) : {P.combine_and(_, P.combine_and(P.fits_go(b, needed, P.BoolVal{True{}}, P.SeqNil{}), tail)) == P.combine_and(r_fits_go(a, rneeded, P.BoolVal{True{}}), P.combine_and(r_fits_go(b, rneeded, P.BoolVal{True{}}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.fits_go(b, needed, P.BoolVal{True{}}, P.SeqNil{}), r_fits_go(b, rneeded, P.BoolVal{True{}}), hb) : {P.combine_and(r_fits_go(a, rneeded, P.BoolVal{True{}}), P.combine_and(_, tail)) == P.combine_and(r_fits_go(a, rneeded, P.BoolVal{True{}}), P.combine_and(r_fits_go(b, rneeded, P.BoolVal{True{}}), tail)) : P.Expr}
      {==}
    case P.And{+a, +b} L.KExpr{}:
      +ha = fits_go_refines(a, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_fst(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      +hb = fits_go_refines(b, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_snd(L.is_source_kind(a, L.KExpr{}), L.is_source_kind(b, L.KExpr{}), hesrc))
      %Equal.sym(P.Expr, P.fits_go(a, needed, P.BoolVal{True{}}, P.SeqNil{}), r_fits_go(a, rneeded, P.BoolVal{True{}}), ha) : {P.combine_and(_, P.combine_and(P.fits_go(b, needed, P.BoolVal{True{}}, P.SeqNil{}), tail)) == P.combine_and(r_fits_go(a, rneeded, P.BoolVal{True{}}), P.combine_and(r_fits_go(b, rneeded, P.BoolVal{True{}}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.fits_go(b, needed, P.BoolVal{True{}}, P.SeqNil{}), r_fits_go(b, rneeded, P.BoolVal{True{}}), hb) : {P.combine_and(r_fits_go(a, rneeded, P.BoolVal{True{}}), P.combine_and(_, tail)) == P.combine_and(r_fits_go(a, rneeded, P.BoolVal{True{}}), P.combine_and(r_fits_go(b, rneeded, P.BoolVal{True{}}), tail)) : P.Expr}
      {==}
    case P.OpApp{_, +args} L.KExpr{}:
      fits_go_refines(args, L.KSeq{}, needed, rneeded, tail, P.SeqNil{}, heq, hesrc)
    case P.Call{+id, +fn, +args} L.KExpr{}:
      %Equal.sym(Bool, P.nat_has(needed, fn), r_nat_in(rneeded, fn), nt_eq_list_has(needed, rneeded, fn, heq)) : {P.fits_go(args, needed, P.combine_and(Bool.pick(P.Expr, _, P.DerivedCall{id, fn, args}, P.BoolVal{True{}}), tail), P.SeqNil{}) == r_fits_go(args, rneeded, P.combine_and(Bool.pick(P.Expr, r_nat_in(rneeded, fn), P.DerivedCall{id, fn, args}, P.BoolVal{True{}}), tail)) : P.Expr}
      fits_go_refines(args, L.KSeq{}, needed, rneeded, P.combine_and(Bool.pick(P.Expr, r_nat_in(rneeded, fn), P.DerivedCall{id, fn, args}, P.BoolVal{True{}}), tail), P.SeqNil{}, heq, hesrc)
    case P.If{+id, +cond, +yes, +no} L.KExpr{}:
      +hc_src = and_fst(L.is_source_kind(cond, L.KExpr{}), Bool.and(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{})), hesrc)
      +hyn_src = and_snd(L.is_source_kind(cond, L.KExpr{}), Bool.and(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{})), hesrc)
      +hc = fits_go_refines(cond, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, hc_src)
      +hy = fits_go_refines(yes, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_fst(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{}), hyn_src))
      +hn = fits_go_refines(no, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_snd(L.is_source_kind(yes, L.KExpr{}), L.is_source_kind(no, L.KExpr{}), hyn_src))
      +ry = r_fits_go(yes, rneeded, P.BoolVal{True{}})
      +rn = r_fits_go(no, rneeded, P.BoolVal{True{}})
      %Equal.sym(P.Expr, P.fits_go(cond, needed, P.BoolVal{True{}}, P.SeqNil{}), r_fits_go(cond, rneeded, P.BoolVal{True{}}), hc) : {P.combine_and(_, P.combine_and(Bool.pick(P.Expr, Bool.and(P.is_true(P.fits_go(yes, needed, P.BoolVal{True{}}, P.SeqNil{})), P.is_true(P.fits_go(no, needed, P.BoolVal{True{}}, P.SeqNil{}))), P.BoolVal{True{}}, P.If{id, cond, P.fits_go(yes, needed, P.BoolVal{True{}}, P.SeqNil{}), P.fits_go(no, needed, P.BoolVal{True{}}, P.SeqNil{})}), tail)) == P.combine_and(r_fits_go(cond, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, Bool.and(P.is_true(ry), P.is_true(rn)), P.BoolVal{True{}}, P.If{id, cond, ry, rn}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.fits_go(yes, needed, P.BoolVal{True{}}, P.SeqNil{}), ry, hy) : {P.combine_and(r_fits_go(cond, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, Bool.and(P.is_true(_), P.is_true(P.fits_go(no, needed, P.BoolVal{True{}}, P.SeqNil{}))), P.BoolVal{True{}}, P.If{id, cond, _, P.fits_go(no, needed, P.BoolVal{True{}}, P.SeqNil{})}), tail)) == P.combine_and(r_fits_go(cond, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, Bool.and(P.is_true(ry), P.is_true(rn)), P.BoolVal{True{}}, P.If{id, cond, ry, rn}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.fits_go(no, needed, P.BoolVal{True{}}, P.SeqNil{}), rn, hn) : {P.combine_and(r_fits_go(cond, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, Bool.and(P.is_true(ry), P.is_true(_)), P.BoolVal{True{}}, P.If{id, cond, ry, _}), tail)) == P.combine_and(r_fits_go(cond, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, Bool.and(P.is_true(ry), P.is_true(rn)), P.BoolVal{True{}}, P.If{id, cond, ry, rn}), tail)) : P.Expr}
      {==}
    case P.Let{+id, +var_id, +val, +body} L.KExpr{}:
      +hv = fits_go_refines(val, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_fst(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(body, L.KExpr{}), hesrc))
      +hb = fits_go_refines(body, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_snd(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(body, L.KExpr{}), hesrc))
      +rb = r_fits_go(body, rneeded, P.BoolVal{True{}})
      %Equal.sym(P.Expr, P.fits_go(val, needed, P.BoolVal{True{}}, P.SeqNil{}), r_fits_go(val, rneeded, P.BoolVal{True{}}), hv) : {P.combine_and(_, P.combine_and(Bool.pick(P.Expr, P.is_true(P.fits_go(body, needed, P.BoolVal{True{}}, P.SeqNil{})), P.BoolVal{True{}}, P.Let{id, var_id, val, P.fits_go(body, needed, P.BoolVal{True{}}, P.SeqNil{})}), tail)) == P.combine_and(r_fits_go(val, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, P.is_true(rb), P.BoolVal{True{}}, P.Let{id, var_id, val, rb}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.fits_go(body, needed, P.BoolVal{True{}}, P.SeqNil{}), rb, hb) : {P.combine_and(r_fits_go(val, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, P.is_true(_), P.BoolVal{True{}}, P.Let{id, var_id, val, _}), tail)) == P.combine_and(r_fits_go(val, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, P.is_true(rb), P.BoolVal{True{}}, P.Let{id, var_id, val, rb}), tail)) : P.Expr}
      {==}
    case P.ParLet{+id, +binds, +body} L.KExpr{}:
      +hb = fits_go_refines(body, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_snd(L.is_source_kind(binds, L.KBind{}), L.is_source_kind(body, L.KExpr{}), hesrc))
      +rb = r_fits_go(body, rneeded, P.BoolVal{True{}})
      %Equal.sym(P.Expr, P.fits_go(body, needed, P.BoolVal{True{}}, P.SeqNil{}), rb, hb) : {P.fits_go(binds, needed, P.combine_and(Bool.pick(P.Expr, P.is_true(_), P.BoolVal{True{}}, P.ParLet{id, binds, _}), tail), P.SeqNil{}) == r_fits_go(binds, rneeded, P.combine_and(Bool.pick(P.Expr, P.is_true(rb), P.BoolVal{True{}}, P.ParLet{id, binds, rb}), tail)) : P.Expr}
      fits_go_refines(binds, L.KBind{}, needed, rneeded, P.combine_and(Bool.pick(P.Expr, P.is_true(rb), P.BoolVal{True{}}, P.ParLet{id, binds, rb}), tail), P.SeqNil{}, heq, and_fst(L.is_source_kind(binds, L.KBind{}), L.is_source_kind(body, L.KExpr{}), hesrc))
    case P.Match{+id, +s, +arms} L.KExpr{}:
      +hs = fits_go_refines(s, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_fst(L.is_source_kind(s, L.KExpr{}), L.is_source_kind(arms, L.KArm{}), hesrc))
      +ha = fits_go_refines(arms, L.KArm{}, needed, rneeded, P.BoolVal{True{}}, P.ArmNil{}, heq, and_snd(L.is_source_kind(s, L.KExpr{}), L.is_source_kind(arms, L.KArm{}), hesrc))
      +ra = r_fits_go(arms, rneeded, P.BoolVal{True{}})
      %Equal.sym(P.Expr, P.fits_go(s, needed, P.BoolVal{True{}}, P.SeqNil{}), r_fits_go(s, rneeded, P.BoolVal{True{}}), hs) : {P.combine_and(_, P.combine_and(Bool.pick(P.Expr, P.all_arms_true(P.fits_go(arms, needed, P.BoolVal{True{}}, P.ArmNil{})), P.BoolVal{True{}}, P.Match{id, s, P.fits_go(arms, needed, P.BoolVal{True{}}, P.ArmNil{})}), tail)) == P.combine_and(r_fits_go(s, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, r_all_arms_true(ra), P.BoolVal{True{}}, P.Match{id, s, ra}), tail)) : P.Expr}
      %Equal.sym(P.Expr, P.fits_go(arms, needed, P.BoolVal{True{}}, P.ArmNil{}), ra, ha) : {P.combine_and(r_fits_go(s, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, P.all_arms_true(_), P.BoolVal{True{}}, P.Match{id, s, _}), tail)) == P.combine_and(r_fits_go(s, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, r_all_arms_true(ra), P.BoolVal{True{}}, P.Match{id, s, ra}), tail)) : P.Expr}
      %Equal.sym(Bool, P.all_arms_true(ra), r_all_arms_true(ra), all_arms_true_refines(ra)) : {P.combine_and(r_fits_go(s, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, _, P.BoolVal{True{}}, P.Match{id, s, ra}), tail)) == P.combine_and(r_fits_go(s, rneeded, P.BoolVal{True{}}), P.combine_and(Bool.pick(P.Expr, r_all_arms_true(ra), P.BoolVal{True{}}, P.Match{id, s, ra}), tail)) : P.Expr}
      {==}
    case P.SeqNil{} L.KSeq{}:
      {==}
    case P.SeqCons{+h, +t} L.KSeq{}:
      +hh = fits_go_refines(h, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_fst(L.is_source_kind(h, L.KExpr{}), L.is_source_kind(t, L.KSeq{}), hesrc))
      +rh = r_fits_go(h, rneeded, P.BoolVal{True{}})
      %Equal.sym(P.Expr, P.fits_go(h, needed, P.BoolVal{True{}}, P.SeqNil{}), rh, hh) : {P.fits_go(t, needed, tail, P.SeqCons{_, acc}) == P.fold_and(acc, P.combine_and(rh, r_fits_go(t, rneeded, tail))) : P.Expr}
      fits_go_refines(t, L.KSeq{}, needed, rneeded, tail, P.SeqCons{rh, acc}, heq, and_snd(L.is_source_kind(h, L.KExpr{}), L.is_source_kind(t, L.KSeq{}), hesrc))
    case P.BindNil{} L.KBind{}:
      {==}
    case P.BindCons{_, _, +val, +rest} L.KBind{}:
      +hv = fits_go_refines(val, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_fst(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(rest, L.KBind{}), hesrc))
      +rv = r_fits_go(val, rneeded, P.BoolVal{True{}})
      %Equal.sym(P.Expr, P.fits_go(val, needed, P.BoolVal{True{}}, P.SeqNil{}), rv, hv) : {P.fits_go(rest, needed, tail, P.SeqCons{_, acc}) == P.fold_and(acc, P.combine_and(rv, r_fits_go(rest, rneeded, tail))) : P.Expr}
      fits_go_refines(rest, L.KBind{}, needed, rneeded, tail, P.SeqCons{rv, acc}, heq, and_snd(L.is_source_kind(val, L.KExpr{}), L.is_source_kind(rest, L.KBind{}), hesrc))
    case P.ArmNil{} L.KArm{}:
      {==}
    case P.ArmCons{+aid, +tag, +bd, +rest} L.KArm{}:
      +hb = fits_go_refines(bd, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, and_fst(L.is_source_kind(bd, L.KExpr{}), L.is_source_kind(rest, L.KArm{}), hesrc))
      +rb = r_fits_go(bd, rneeded, P.BoolVal{True{}})
      %Equal.sym(P.Expr, P.fits_go(bd, needed, P.BoolVal{True{}}, P.SeqNil{}), rb, hb) : {P.fits_go(rest, needed, P.BoolVal{True{}}, P.ArmCons{aid, tag, _, acc}) == P.rev_arms(acc, P.ArmCons{aid, tag, rb, r_fits_go(rest, rneeded, P.BoolVal{True{}})}) : P.Expr}
      fits_go_refines(rest, L.KArm{}, needed, rneeded, P.BoolVal{True{}}, P.ArmCons{aid, tag, rb, acc}, heq, and_snd(L.is_source_kind(bd, L.KExpr{}), L.is_source_kind(rest, L.KArm{}), hesrc))
    case P.DerivedCall{id, fn, args} _:
      bool_absurd_ft({P.fits_go(P.DerivedCall{id, fn, args}, needed, tail, acc) == wrap_fits(k, acc, r_fits_go(P.DerivedCall{id, fn, args}, rneeded, tail)) : P.Expr}, hesrc)
    case _ L.KExpr{}:
      bool_absurd_ft({P.fits_go(e, needed, tail, acc) == wrap_fits(L.KExpr{}, acc, r_fits_go(e, rneeded, tail)) : P.Expr}, hesrc)
    case _ L.KSeq{}:
      bool_absurd_ft({P.fits_go(e, needed, tail, acc) == wrap_fits(L.KSeq{}, acc, r_fits_go(e, rneeded, tail)) : P.Expr}, hesrc)
    case _ L.KBind{}:
      bool_absurd_ft({P.fits_go(e, needed, tail, acc) == wrap_fits(L.KBind{}, acc, r_fits_go(e, rneeded, tail)) : P.Expr}, hesrc)
    case _ L.KArm{}:
      bool_absurd_ft({P.fits_go(e, needed, tail, acc) == wrap_fits(L.KArm{}, acc, r_fits_go(e, rneeded, tail)) : P.Expr}, hesrc)

law fits_expr_refines:
  for +e: P.Expr
  for +needed: P.NatTree
  for +rneeded: List<&2, Nat>
  for +heq: {nt_eq_list(needed, rneeded) == True{} : Bool}
  for +hesrc: {L.is_source(e) == True{} : Bool}
  {P.fits_expr(e, needed) == r_fits_expr(e, rneeded) : P.Expr}

def fits_expr_refines(e, needed, rneeded, heq, hesrc):
  fits_go_refines(e, L.KExpr{}, needed, rneeded, P.BoolVal{True{}}, P.SeqNil{}, heq, hesrc)

# --- fresh_fits_name refinement ---

law fits_try_refines:
  for fuel: List<&2, String>
  for hit: Bool
  for +tset: P.StrSet
  for +taken: List<&2, String>
  for +cand: String
  for +hseq: {st_eq_list(tset, taken) == True{} : Bool}
  {P.fits_try(fuel, hit, tset, cand) == r_fits_try(fuel, hit, taken, cand) : String}

def fits_try_refines(fuel, hit, tset, taken, cand, hseq):
  match fuel hit:
    case _ False{}:
      {==}
    case Nil{} True{}:
      {==}
    case _ <> rest True{}:
      +next = String.append(cand, "_here")
      %Equal.sym(Bool, P.sset_has(tset, next), P.str_in(taken, next), st_eq_list_has(tset, taken, next, hseq)) : {P.fits_try(rest, _, tset, next) == r_fits_try(rest, P.str_in(taken, next), taken, next) : String}
      fits_try_refines(rest, P.str_in(taken, next), tset, taken, next, hseq)

law fresh_fits_name_in_refines:
  for +tset: P.StrSet
  for +taken: List<&2, String>
  for +base: String
  for +hseq: {st_eq_list(tset, taken) == True{} : Bool}
  {P.fresh_fits_name.in(tset, taken, base) == r_fresh_fits_name(taken, base) : String}

def fresh_fits_name_in_refines(tset, taken, base, hseq):
  +cand = String.append(base, "_fits")
  %Equal.sym(Bool, P.sset_has(tset, cand), P.str_in(taken, cand), st_eq_list_has(tset, taken, cand, hseq)) : {P.fits_try(taken, _, tset, cand) == r_fits_try(taken, P.str_in(taken, cand), taken, cand) : String}
  fits_try_refines(taken, P.str_in(taken, cand), tset, taken, cand, hseq)

law fresh_fits_name_refines:
  for +taken: List<&2, String>
  for +base: String
  {P.fresh_fits_name(taken, base) == r_fresh_fits_name(taken, base) : String}

def fresh_fits_name_refines(taken, base):
  fresh_fits_name_in_refines(P.sset_from_list(taken, P.STip{}), taken, base, st_eq_list_from_list(taken))

# --- build_guards and derive_preconditions refinement ---

law r_build_guards_go_step:
  for defs: List<&2, P.Def>
  for +item: Maybe<&2, P.GuardDef>
  for +taken: List<&2, String>
  for +rneeded: List<&2, Nat>
  {r_build_guards.go(defs, RGuardStep{item, taken}, rneeded)
    == r_prepend_guard(item, r_build_guards.go(defs, RGuardStep{None{}, taken}, rneeded)) : List<&2, P.GuardDef>}

def r_build_guards_go_step(defs, item, taken, rneeded):
  match defs:
    case Nil{}:
      {==}
    case P.Def{_, _, _} <> _:
      {==}

law r_build_guards_empty:
  for defs: List<&2, P.Def>
  for +taken: List<&2, String>
  for +rneeded: List<&2, Nat>
  for +heq: {nt_eq_list(P.NTip{}, rneeded) == True{} : Bool}
  {r_build_guards.go(defs, RGuardStep{None{}, taken}, rneeded) == Nil{} : List<&2, P.GuardDef>}

def r_build_guards_empty(defs, taken, rneeded, heq):
  match defs:
    case Nil{}:
      {==}
    case P.Def{+fn, nm, bd} <> rest:
      %nt_eq_list_has(P.NTip{}, rneeded, fn, heq) : {r_build_guards.go(rest, r_build_guards.one(_, fn, nm, bd, rneeded, taken), rneeded) == Nil{} : List<&2, P.GuardDef>}
      r_build_guards_empty(rest, taken, rneeded, heq)

def rev_guard_names(acc: List<&2, P.GuardDef>, rest: List<&2, String>) -> List<&2, String>:
  match acc:
    case Nil{}:
      rest
    case P.GuardDef{_, gname, _} <> t:
      rev_guard_names(t, gname <> rest)

law guard_names_rev_guards:
  for acc: List<&2, P.GuardDef>
  for +rest: List<&2, P.GuardDef>
  {L.guard_names(P.rev_guards.go(acc, rest)) == rev_guard_names(acc, L.guard_names(rest)) : List<&2, String>}

def guard_names_rev_guards(acc, rest):
  match acc:
    case Nil{}:
      {==}
    case P.GuardDef{fn, gname, bd} <> t:
      guard_names_rev_guards(t, P.GuardDef{fn, gname, bd} <> rest)

law build_guards_go_names_refines.step:
  for keep: Bool
  for +fn: Nat
  for +nm: String
  for +bd: P.Expr
  for +rest: List<&2, P.Def>
  for +tset: P.StrSet
  for +taken: List<&2, String>
  for +acc: List<&2, P.GuardDef>
  for +needed: P.NatTree
  for +rneeded: List<&2, Nat>
  for +hseq: {st_eq_list(tset, taken) == True{} : Bool}
  for ih: @+tset2: P.StrSet -> @+taken2: List<&2, String> -> @+acc2: List<&2, P.GuardDef> -> {st_eq_list(tset2, taken2) == True{} : Bool} -> {L.guard_names(P.build_guards.go(rest, P.BuildState{tset2, taken2, acc2}, needed)) == rev_guard_names(acc2, L.guard_names(r_build_guards.go(rest, RGuardStep{None{}, taken2}, rneeded))) : List<&2, String>}
  {L.guard_names(P.build_guards.go(rest, P.build_guards.one(keep, fn, nm, bd, needed, tset, taken, acc), needed))
    == rev_guard_names(acc, L.guard_names(r_build_guards.go(rest, r_build_guards.one(keep, fn, nm, bd, rneeded, taken), rneeded))) : List<&2, String>}

def build_guards_go_names_refines.step(keep, fn, nm, bd, rest, tset, taken, acc, needed, rneeded, hseq, ih):
  match keep:
    case False{}:
      ih(tset, taken, acc, hseq)
    case True{}:
      +gn = P.fresh_fits_name.in(tset, taken, nm)
      +rgn = r_fresh_fits_name(taken, nm)
      +hgn = fresh_fits_name_in_refines(tset, taken, nm, hseq)
      +hstep = ih(P.sset_ins(tset, gn), gn <> taken, P.GuardDef{fn, gn, P.fits_expr(bd, needed)} <> acc, st_eq_list_ins(tset, taken, gn, hseq))
      +hrstep = Equal.cong(List<&2, P.GuardDef>, List<&2, String>, gs => rev_guard_names(acc, L.guard_names(gs)),
        r_build_guards.go(rest, RGuardStep{Some{P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)}}, rgn <> taken}, rneeded),
        P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)} <> r_build_guards.go(rest, RGuardStep{None{}, rgn <> taken}, rneeded),
        r_build_guards_go_step(rest, Some{P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)}}, rgn <> taken, rneeded))
      Equal.trans(List<&2, String>,
        L.guard_names(P.build_guards.go(rest, P.BuildState{P.sset_ins(tset, gn), gn <> taken, P.GuardDef{fn, gn, P.fits_expr(bd, needed)} <> acc}, needed)),
        rev_guard_names(acc, gn <> L.guard_names(r_build_guards.go(rest, RGuardStep{None{}, gn <> taken}, rneeded))),
        rev_guard_names(acc, L.guard_names(r_build_guards.go(rest, RGuardStep{Some{P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)}}, rgn <> taken}, rneeded))),
        hstep,
        Equal.trans(List<&2, String>,
          rev_guard_names(acc, gn <> L.guard_names(r_build_guards.go(rest, RGuardStep{None{}, gn <> taken}, rneeded))),
          rev_guard_names(acc, rgn <> L.guard_names(r_build_guards.go(rest, RGuardStep{None{}, rgn <> taken}, rneeded))),
          rev_guard_names(acc, L.guard_names(r_build_guards.go(rest, RGuardStep{Some{P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)}}, rgn <> taken}, rneeded))),
          Equal.cong(String, List<&2, String>, g => rev_guard_names(acc, g <> L.guard_names(r_build_guards.go(rest, RGuardStep{None{}, g <> taken}, rneeded))), gn, rgn, hgn),
          Equal.sym(List<&2, String>,
            rev_guard_names(acc, L.guard_names(r_build_guards.go(rest, RGuardStep{Some{P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)}}, rgn <> taken}, rneeded))),
            rev_guard_names(acc, rgn <> L.guard_names(r_build_guards.go(rest, RGuardStep{None{}, rgn <> taken}, rneeded))),
            hrstep)))

law build_guards_go_names_refines:
  for defs: List<&2, P.Def>
  for +tset: P.StrSet
  for +taken: List<&2, String>
  for +acc: List<&2, P.GuardDef>
  for +needed: P.NatTree
  for +rneeded: List<&2, Nat>
  for +heq: {nt_eq_list(needed, rneeded) == True{} : Bool}
  for +hseq: {st_eq_list(tset, taken) == True{} : Bool}
  {L.guard_names(P.build_guards.go(defs, P.BuildState{tset, taken, acc}, needed))
    == rev_guard_names(acc, L.guard_names(r_build_guards.go(defs, RGuardStep{None{}, taken}, rneeded))) : List<&2, String>}

def build_guards_go_names_refines(defs, tset, taken, acc, needed, rneeded, heq, hseq):
  match defs:
    case Nil{}:
      guard_names_rev_guards(acc, Nil{})
    case P.Def{+fn, +nm, +bd} <> +rest:
      %Equal.sym(Bool, P.nat_has(needed, fn), r_nat_in(rneeded, fn), nt_eq_list_has(needed, rneeded, fn, heq)) : {L.guard_names(P.build_guards.go(rest, P.build_guards.one(_, fn, nm, bd, needed, tset, taken, acc), needed)) == rev_guard_names(acc, L.guard_names(r_build_guards.go(rest, r_build_guards.one(r_nat_in(rneeded, fn), fn, nm, bd, rneeded, taken), rneeded))) : List<&2, String>}
      build_guards_go_names_refines.step(r_nat_in(rneeded, fn), fn, nm, bd, rest, tset, taken, acc, needed, rneeded, hseq,
        tset2 => taken2 => acc2 => hseq2 => build_guards_go_names_refines(rest, tset2, taken2, acc2, needed, rneeded, heq, hseq2))

law build_guards_names_refines:
  for +defs: List<&2, P.Def>
  for needed: P.NatTree
  for +rneeded: List<&2, Nat>
  for +taken: List<&2, String>
  for +heq: {nt_eq_list(needed, rneeded) == True{} : Bool}
  {L.guard_names(P.build_guards(defs, needed, taken)) == L.guard_names(r_build_guards(defs, rneeded, taken)) : List<&2, String>}

def build_guards_names_refines(defs, needed, rneeded, taken, heq):
  match needed:
    case P.NTip{}:
      Equal.sym(List<&2, String>,
        L.guard_names(r_build_guards(defs, rneeded, taken)),
        Nil{},
        Equal.cong(List<&2, P.GuardDef>, List<&2, String>, gs => L.guard_names(gs),
          r_build_guards(defs, rneeded, taken), Nil{},
          r_build_guards_empty(defs, taken, rneeded, heq)))
    case P.NNode{c, l, k, r}:
      build_guards_go_names_refines(defs, P.sset_from_list(taken, P.STip{}), taken, Nil{}, P.NNode{c, l, k, r}, rneeded,
        heq, st_eq_list_from_list(taken))

law derive_names_refines:
  for +defs: List<&2, P.Def>
  for +taken: List<&2, String>
  {L.guard_names(P.derive_preconditions(defs, taken)) == L.guard_names(r_derive_preconditions(defs, taken)) : List<&2, String>}

def derive_names_refines(defs, taken):
  build_guards_names_refines(defs, P.compute_needed(defs), r_compute_needed(defs), taken, compute_needed_eq(defs))

law build_guards_go_refines.step:
  for keep: Bool
  for +fn: Nat
  for +nm: String
  for +bd: P.Expr
  for +rest: List<&2, P.Def>
  for +tset: P.StrSet
  for +taken: List<&2, String>
  for +acc: List<&2, P.GuardDef>
  for +needed: P.NatTree
  for +rneeded: List<&2, Nat>
  for +hbd: {L.is_source(bd) == True{} : Bool}
  for +heq: {nt_eq_list(needed, rneeded) == True{} : Bool}
  for +hseq: {st_eq_list(tset, taken) == True{} : Bool}
  for ih: @+tset2: P.StrSet -> @+taken2: List<&2, String> -> @+acc2: List<&2, P.GuardDef> -> {st_eq_list(tset2, taken2) == True{} : Bool} -> {P.build_guards.go(rest, P.BuildState{tset2, taken2, acc2}, needed) == P.rev_guards.go(acc2, r_build_guards.go(rest, RGuardStep{None{}, taken2}, rneeded)) : List<&2, P.GuardDef>}
  {P.build_guards.go(rest, P.build_guards.one(keep, fn, nm, bd, needed, tset, taken, acc), needed)
    == P.rev_guards.go(acc, r_build_guards.go(rest, r_build_guards.one(keep, fn, nm, bd, rneeded, taken), rneeded)) : List<&2, P.GuardDef>}

def build_guards_go_refines.step(keep, fn, nm, bd, rest, tset, taken, acc, needed, rneeded, hbd, heq, hseq, ih):
  match keep:
    case False{}:
      ih(tset, taken, acc, hseq)
    case True{}:
      +gn = P.fresh_fits_name.in(tset, taken, nm)
      +rgn = r_fresh_fits_name(taken, nm)
      +hgn = fresh_fits_name_in_refines(tset, taken, nm, hseq)
      +hfe = fits_expr_refines(bd, needed, rneeded, heq, hbd)
      +hstep = ih(P.sset_ins(tset, gn), gn <> taken, P.GuardDef{fn, gn, P.fits_expr(bd, needed)} <> acc, st_eq_list_ins(tset, taken, gn, hseq))
      +hrstep = Equal.cong(List<&2, P.GuardDef>, List<&2, P.GuardDef>, gs => P.rev_guards.go(acc, gs),
        r_build_guards.go(rest, RGuardStep{Some{P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)}}, rgn <> taken}, rneeded),
        P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)} <> r_build_guards.go(rest, RGuardStep{None{}, rgn <> taken}, rneeded),
        r_build_guards_go_step(rest, Some{P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)}}, rgn <> taken, rneeded))
      Equal.trans(List<&2, P.GuardDef>,
        P.build_guards.go(rest, P.BuildState{P.sset_ins(tset, gn), gn <> taken, P.GuardDef{fn, gn, P.fits_expr(bd, needed)} <> acc}, needed),
        P.rev_guards.go(acc, P.GuardDef{fn, gn, P.fits_expr(bd, needed)} <> r_build_guards.go(rest, RGuardStep{None{}, gn <> taken}, rneeded)),
        P.rev_guards.go(acc, r_build_guards.go(rest, RGuardStep{Some{P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)}}, rgn <> taken}, rneeded)),
        hstep,
        Equal.trans(List<&2, P.GuardDef>,
          P.rev_guards.go(acc, P.GuardDef{fn, gn, P.fits_expr(bd, needed)} <> r_build_guards.go(rest, RGuardStep{None{}, gn <> taken}, rneeded)),
          P.rev_guards.go(acc, P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)} <> r_build_guards.go(rest, RGuardStep{None{}, rgn <> taken}, rneeded)),
          P.rev_guards.go(acc, r_build_guards.go(rest, RGuardStep{Some{P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)}}, rgn <> taken}, rneeded)),
          Equal.trans(List<&2, P.GuardDef>,
            P.rev_guards.go(acc, P.GuardDef{fn, gn, P.fits_expr(bd, needed)} <> r_build_guards.go(rest, RGuardStep{None{}, gn <> taken}, rneeded)),
            P.rev_guards.go(acc, P.GuardDef{fn, gn, r_fits_expr(bd, rneeded)} <> r_build_guards.go(rest, RGuardStep{None{}, gn <> taken}, rneeded)),
            P.rev_guards.go(acc, P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)} <> r_build_guards.go(rest, RGuardStep{None{}, rgn <> taken}, rneeded)),
            Equal.cong(P.Expr, List<&2, P.GuardDef>, fb => P.rev_guards.go(acc, P.GuardDef{fn, gn, fb} <> r_build_guards.go(rest, RGuardStep{None{}, gn <> taken}, rneeded)), P.fits_expr(bd, needed), r_fits_expr(bd, rneeded), hfe),
            Equal.cong(String, List<&2, P.GuardDef>, g => P.rev_guards.go(acc, P.GuardDef{fn, g, r_fits_expr(bd, rneeded)} <> r_build_guards.go(rest, RGuardStep{None{}, g <> taken}, rneeded)), gn, rgn, hgn)),
          Equal.sym(List<&2, P.GuardDef>,
            P.rev_guards.go(acc, r_build_guards.go(rest, RGuardStep{Some{P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)}}, rgn <> taken}, rneeded)),
            P.rev_guards.go(acc, P.GuardDef{fn, rgn, r_fits_expr(bd, rneeded)} <> r_build_guards.go(rest, RGuardStep{None{}, rgn <> taken}, rneeded)),
            hrstep)))

law build_guards_go_refines:
  for defs: List<&2, P.Def>
  for +tset: P.StrSet
  for +taken: List<&2, String>
  for +acc: List<&2, P.GuardDef>
  for +needed: P.NatTree
  for +rneeded: List<&2, Nat>
  for +hpsrc: {L.prog_is_source(defs) == True{} : Bool}
  for +heq: {nt_eq_list(needed, rneeded) == True{} : Bool}
  for +hseq: {st_eq_list(tset, taken) == True{} : Bool}
  {P.build_guards.go(defs, P.BuildState{tset, taken, acc}, needed)
    == P.rev_guards.go(acc, r_build_guards.go(defs, RGuardStep{None{}, taken}, rneeded)) : List<&2, P.GuardDef>}

def build_guards_go_refines(defs, tset, taken, acc, needed, rneeded, hpsrc, heq, hseq):
  match defs:
    case Nil{}:
      {==}
    case P.Def{+fn, +nm, +bd} <> +rest:
      +hbd = and_fst(L.is_source(bd), L.prog_is_source(rest), hpsrc)
      +hrest = and_snd(L.is_source(bd), L.prog_is_source(rest), hpsrc)
      %Equal.sym(Bool, P.nat_has(needed, fn), r_nat_in(rneeded, fn), nt_eq_list_has(needed, rneeded, fn, heq)) : {P.build_guards.go(rest, P.build_guards.one(_, fn, nm, bd, needed, tset, taken, acc), needed) == P.rev_guards.go(acc, r_build_guards.go(rest, r_build_guards.one(r_nat_in(rneeded, fn), fn, nm, bd, rneeded, taken), rneeded)) : List<&2, P.GuardDef>}
      build_guards_go_refines.step(r_nat_in(rneeded, fn), fn, nm, bd, rest, tset, taken, acc, needed, rneeded, hbd, heq, hseq,
        tset2 => taken2 => acc2 => hseq2 => build_guards_go_refines(rest, tset2, taken2, acc2, needed, rneeded, hrest, heq, hseq2))

law build_guards_refines:
  for +defs: List<&2, P.Def>
  for needed: P.NatTree
  for +rneeded: List<&2, Nat>
  for +taken: List<&2, String>
  for +hpsrc: {L.prog_is_source(defs) == True{} : Bool}
  for +heq: {nt_eq_list(needed, rneeded) == True{} : Bool}
  {P.build_guards(defs, needed, taken) == r_build_guards(defs, rneeded, taken) : List<&2, P.GuardDef>}

def build_guards_refines(defs, needed, rneeded, taken, hpsrc, heq):
  match needed:
    case P.NTip{}:
      Equal.sym(List<&2, P.GuardDef>, r_build_guards(defs, rneeded, taken), Nil{}, r_build_guards_empty(defs, taken, rneeded, heq))
    case P.NNode{c, l, k, r}:
      build_guards_go_refines(defs, P.sset_from_list(taken, P.STip{}), taken, Nil{}, P.NNode{c, l, k, r}, rneeded,
        hpsrc, heq, st_eq_list_from_list(taken))

law derive_preconditions_refines:
  for +defs: List<&2, P.Def>
  for +taken: List<&2, String>
  for +hpsrc: {L.prog_is_source(defs) == True{} : Bool}
  {P.derive_preconditions(defs, taken) == r_derive_preconditions(defs, taken) : List<&2, P.GuardDef>}

def derive_preconditions_refines(defs, taken, hpsrc):
  build_guards_refines(defs, P.compute_needed(defs), r_compute_needed(defs), taken, hpsrc, compute_needed_eq(defs))

# --- Final proofs of the 6 remaining LAWS.bend theorems ---

def L.fresh_fits_name_disjoint(taken, base):
  rewrite(String, r_fresh_fits_name(taken, base), P.fresh_fits_name(taken, base),
    s => {P.str_in(taken, s) == False{} : Bool},
    Equal.sym(String, P.fresh_fits_name(taken, base), r_fresh_fits_name(taken, base), fresh_fits_name_refines(taken, base)),
    r_fresh_fits_name_disjoint(taken, base))

def L.derive_names_disjoint(defs, taken):
  rewrite(List<&2, String>, L.guard_names(r_derive_preconditions(defs, taken)), L.guard_names(P.derive_preconditions(defs, taken)),
    ns => {L.all_disjoint(ns, taken) == True{} : Bool},
    Equal.sym(List<&2, String>, L.guard_names(P.derive_preconditions(defs, taken)), L.guard_names(r_derive_preconditions(defs, taken)), derive_names_refines(defs, taken)),
    r_derive_names_disjoint(defs, taken))

def L.derive_names_unique(defs, taken):
  rewrite(List<&2, String>, L.guard_names(r_derive_preconditions(defs, taken)), L.guard_names(P.derive_preconditions(defs, taken)),
    ns => {L.no_dups(ns) == True{} : Bool},
    Equal.sym(List<&2, String>, L.guard_names(P.derive_preconditions(defs, taken)), L.guard_names(r_derive_preconditions(defs, taken)), derive_names_refines(defs, taken)),
    r_derive_names_unique(defs, taken))

def L.needed_closed(prog, fn, name, body, eq, needs):
  +rneeds = Equal.trans(Bool,
    r_expr_needs(body, r_compute_needed(prog)),
    P.expr_needs(body, P.compute_needed(prog)),
    True{},
    Equal.sym(Bool, P.expr_needs(body, P.compute_needed(prog)), r_expr_needs(body, r_compute_needed(prog)),
      expr_needs_refines(body, P.compute_needed(prog), r_compute_needed(prog), compute_needed_eq(prog))),
    needs)
  Equal.trans(Bool,
    P.nat_has(P.compute_needed(prog), fn),
    r_nat_in(r_compute_needed(prog), fn),
    True{},
    compute_needed_has(prog, fn),
    r_needed_closed(prog, fn, name, body, eq, rneeds))

def L.unneeded_always_safe(fuel, prog, psrc, sem, env, fn, name, body, eq, omitted):
  +romitted = Equal.trans(Bool,
    r_nat_in(r_compute_needed(prog), fn),
    P.nat_has(P.compute_needed(prog), fn),
    False{},
    Equal.sym(Bool, P.nat_has(P.compute_needed(prog), fn), r_nat_in(r_compute_needed(prog), fn), compute_needed_has(prog, fn)),
    omitted)
  r_unneeded_always_safe(fuel, prog, psrc, sem, env, fn, name, body, eq, romitted)

def L.fits_exact(fuel, prog, psrc, taken, sem, env, e, esrc):
  with_bool_true({L.as_bool(L.eval_expr(fuel, P.fits_expr(e, P.compute_needed(prog)), prog, P.derive_preconditions(prog, taken), sem, env)) == L.exec_safe(fuel, e, prog, sem, env) : Bool},
    L.prog_is_source(prog), psrc,
    psrcp =>
      with_bool_true({L.as_bool(L.eval_expr(fuel, P.fits_expr(e, P.compute_needed(prog)), prog, P.derive_preconditions(prog, taken), sem, env)) == L.exec_safe(fuel, e, prog, sem, env) : Bool},
        L.is_source(e), esrc,
        esrcp =>
          rewrite(P.Expr, r_fits_expr(e, r_compute_needed(prog)), P.fits_expr(e, P.compute_needed(prog)),
            fe => {L.as_bool(L.eval_expr(fuel, fe, prog, P.derive_preconditions(prog, taken), sem, env)) == L.exec_safe(fuel, e, prog, sem, env) : Bool},
            Equal.sym(P.Expr, P.fits_expr(e, P.compute_needed(prog)), r_fits_expr(e, r_compute_needed(prog)),
              fits_expr_refines(e, P.compute_needed(prog), r_compute_needed(prog), compute_needed_eq(prog), esrcp)),
            rewrite(List<&2, P.GuardDef>, r_derive_preconditions(prog, taken), P.derive_preconditions(prog, taken),
              gs => {L.as_bool(L.eval_expr(fuel, r_fits_expr(e, r_compute_needed(prog)), prog, gs, sem, env)) == L.exec_safe(fuel, e, prog, sem, env) : Bool},
              Equal.sym(List<&2, P.GuardDef>, P.derive_preconditions(prog, taken), r_derive_preconditions(prog, taken),
                derive_preconditions_refines(prog, taken, psrcp)),
              r_fits_exact(fuel, prog, psrcp, taken, sem, env, e, esrcp)))))
