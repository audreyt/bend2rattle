import Base

# Overflow and impossibility guard derivation (`_fits`), plus recursive
# call-count derivation (`-calls`), for bend2rattle's structural mode.
#
# Every function here is total, first-order, and structurally recursive so
# Bend checks its universal proofs (LAWS.bend / PROOF.bend) without @unsafe
# and bend2rattle translates and verifies this module itself with
# `--structural --read-back`.
#
# Performance and stack guarantees:
# - `NatTree` (Okasaki red-black tree over `Nat`) gives O(log N) lookup and
#   insert for `needed`, with O(1) lookup stack and O(log N) insert stack.
# - `StrSet` (Okasaki red-black tree keyed by 32-bit string hash with bucket
#   lists) gives O(log M) lookup and insert for `taken` names.
# - All traversals over definitions (`needed_step`, `needed_go`, `build_guards`,
#   `rev_guards`), `taken` lists (`sset_from_list`, `fits_try`), and flat
#   expression sequences/bindings/arms (`expr_needs`, `fits_go`, `count_go`,
#   `fold_and`, `fold_add`, `rev_arms`, `all_arms_true`, `all_arms_zero`) are
#   tail-recursive so Bend compiles them to constant-stack loops.

type Expr is Data:
  BoolVal{val: Bool}
  NatVal{val: Nat}
  Pow2{bits: Nat}
  Leaf{id: Nat}
  Add{id: Nat, a: Expr, b: Expr}
  Mul{id: Nat, a: Expr, b: Expr}
  Lt{a: Expr, b: Expr}
  And{a: Expr, b: Expr}
  OpApp{id: Nat, args: Expr}
  Call{id: Nat, fn: Nat, args: Expr}
  DerivedCall{id: Nat, fn: Nat, args: Expr}
  Impossible{id: Nat}
  If{id: Nat, cond: Expr, yes: Expr, no: Expr}
  Let{id: Nat, var_id: Nat, val: Expr, body: Expr}
  ParLet{id: Nat, binds: Expr, body: Expr}
  Match{id: Nat, scrut: Expr, arms: Expr}
  SeqNil{}
  SeqCons{head: Expr, tail: Expr}
  BindNil{}
  BindCons{bind_id: Nat, var_id: Nat, val: Expr, rest: Expr}
  ArmNil{}
  ArmCons{arm_id: Nat, tag: Nat, body: Expr, rest: Expr}

type Def is Data:
  Def{fn: Nat, antt_name: String, body: Expr}

type GuardDef is Data:
  GuardDef{fn: Nat, antt_name: String, body: Expr}

type Color is Data:
  Red{}
  Blk{}

type NatTree is Data:
  NTip{}
  NNode{c: Color, l: NatTree, k: Nat, r: NatTree}

type StrSet is Data:
  STip{}
  SNode{c: Color, l: StrSet, k: U32, vs: List<&2, String>, r: StrSet}

type StepState is Data:
  StepState{needed: NatTree, changed: Bool}

type BuildState is Data:
  BuildState{taken: StrSet, fuel: List<&2, String>, acc: List<&2, GuardDef>}

# --- Membership helpers: NatTree (RB tree) and StrSet (hashed RB tree) ---

def str_in.go(xs: List<&2, String>, hit: Bool, +s: String) -> Bool:
  match xs hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case h <> t False{}:
      str_in.go(t, String.eq(h, s), s)

def str_in(xs: List<&2, String>, s: String) -> Bool:
  str_in.go(xs, False{}, s)

def nat_has.go(t: NatTree, phase: Nat, c: Cmp, +x: Nat) -> Bool:
  match t phase c:
    case NTip{} _ _:
      False{}
    case NNode{+col, +l, +k, +r} 1n+p _:
      nat_has.go(NNode{col, l, k, r}, p, Nat.cmp(x, k), x)
    case NNode{_, l, _, _} 0n LT{}:
      nat_has.go(l, 1n, EQ{}, x)
    case NNode{_, _, _, _} 0n EQ{}:
      True{}
    case NNode{_, _, _, r} 0n GT{}:
      nat_has.go(r, 1n, EQ{}, x)

def nat_has(t: NatTree, x: Nat) -> Bool:
  nat_has.go(t, 1n, EQ{}, x)

def nat_bal_l.lr(ll: NatTree, x: Nat, lr: NatTree, k: Nat, r: NatTree) -> NatTree:
  match lr:
    case NTip{}:
      NNode{Blk{}, NNode{Red{}, ll, x, NTip{}}, k, r}
    case NNode{Blk{}, b, y, c}:
      NNode{Blk{}, NNode{Red{}, ll, x, NNode{Blk{}, b, y, c}}, k, r}
    case NNode{Red{}, b, y, c}:
      NNode{Red{}, NNode{Blk{}, ll, x, b}, y, NNode{Blk{}, c, k, r}}

def nat_bal_l(col: Color, l: NatTree, k: Nat, r: NatTree) -> NatTree:
  match col:
    case Red{}:
      NNode{Red{}, l, k, r}
    case Blk{}:
      match l:
        case NTip{}:
          NNode{Blk{}, NTip{}, k, r}
        case NNode{Blk{}, a, x, b}:
          NNode{Blk{}, NNode{Blk{}, a, x, b}, k, r}
        case NNode{Red{}, ll, y, lr}:
          match ll:
            case NTip{}:
              nat_bal_l.lr(NTip{}, y, lr, k, r)
            case NNode{Blk{}, a, x, b}:
              nat_bal_l.lr(NNode{Blk{}, a, x, b}, y, lr, k, r)
            case NNode{Red{}, a, x, b}:
              NNode{Red{}, NNode{Blk{}, a, x, b}, y, NNode{Blk{}, lr, k, r}}

def nat_bal_r.rr(l: NatTree, k: Nat, rl: NatTree, y: Nat, rr: NatTree) -> NatTree:
  match rr:
    case NTip{}:
      NNode{Blk{}, l, k, NNode{Red{}, rl, y, NTip{}}}
    case NNode{Blk{}, c, z, d}:
      NNode{Blk{}, l, k, NNode{Red{}, rl, y, NNode{Blk{}, c, z, d}}}
    case NNode{Red{}, c, z, d}:
      NNode{Red{}, NNode{Blk{}, l, k, rl}, y, NNode{Blk{}, c, z, d}}

def nat_bal_r(col: Color, r: NatTree, l: NatTree, k: Nat) -> NatTree:
  match col:
    case Red{}:
      NNode{Red{}, l, k, r}
    case Blk{}:
      match r:
        case NTip{}:
          NNode{Blk{}, l, k, NTip{}}
        case NNode{Blk{}, b, y, c}:
          NNode{Blk{}, l, k, NNode{Blk{}, b, y, c}}
        case NNode{Red{}, rl, z, rr}:
          match rl:
            case NTip{}:
              nat_bal_r.rr(l, k, NTip{}, z, rr)
            case NNode{Blk{}, b, y, c}:
              nat_bal_r.rr(l, k, NNode{Blk{}, b, y, c}, z, rr)
            case NNode{Red{}, b, y, c}:
              NNode{Red{}, NNode{Blk{}, l, k, b}, y, NNode{Blk{}, c, z, rr}}

def nat_blacken(t: NatTree) -> NatTree:
  match t:
    case NTip{}:
      NTip{}
    case NNode{_, l, k, r}:
      NNode{Blk{}, l, k, r}

def nat_ins.go(t: NatTree, phase: Nat, c: Cmp, +x: Nat) -> NatTree:
  match t phase c:
    case NTip{} _ _:
      NNode{Red{}, NTip{}, x, NTip{}}
    case NNode{+col, +l, +k, +r} 1n+p _:
      nat_ins.go(NNode{col, l, k, r}, p, Nat.cmp(x, k), x)
    case NNode{col, l, k, r} 0n LT{}:
      nat_bal_l(col, nat_ins.go(l, 1n, EQ{}, x), k, r)
    case NNode{col, l, k, r} 0n EQ{}:
      NNode{col, l, k, r}
    case NNode{col, l, k, r} 0n GT{}:
      nat_bal_r(col, nat_ins.go(r, 1n, EQ{}, x), l, k)

def nat_ins(t: NatTree, x: Nat) -> NatTree:
  nat_blacken(nat_ins.go(t, 1n, EQ{}, x))

def str_hash.go(s: String, acc: U32) -> U32:
  match s:
    case SNil{}:
      acc
    case SCon{c, rest}:
      str_hash.go(rest, U32.add(U32.mul(acc, 31), Char.to_u32(c)))

def str_hash(s: String) -> U32:
  str_hash.go(s, 5381)

def sset_has.go(t: StrSet, phase: Nat, c: Cmp, +h: U32, +s: String) -> Bool:
  match t phase c:
    case STip{} _ _:
      False{}
    case SNode{+col, +l, +k, +vs, +r} 1n+p _:
      sset_has.go(SNode{col, l, k, vs, r}, p, U32.cmp(h, k), h, s)
    case SNode{_, l, _, _, _} 0n LT{}:
      sset_has.go(l, 1n, EQ{}, h, s)
    case SNode{_, _, _, vs, _} 0n EQ{}:
      str_in(vs, s)
    case SNode{_, _, _, _, r} 0n GT{}:
      sset_has.go(r, 1n, EQ{}, h, s)

def sset_has(t: StrSet, +s: String) -> Bool:
  sset_has.go(t, 1n, EQ{}, str_hash(s), s)

def sset_bal_l.lr(ll: StrSet, x: U32, vx: List<&2, String>, lr: StrSet, k: U32, vs: List<&2, String>, r: StrSet) -> StrSet:
  match lr:
    case STip{}:
      SNode{Blk{}, SNode{Red{}, ll, x, vx, STip{}}, k, vs, r}
    case SNode{Blk{}, b, y, vy, c}:
      SNode{Blk{}, SNode{Red{}, ll, x, vx, SNode{Blk{}, b, y, vy, c}}, k, vs, r}
    case SNode{Red{}, b, y, vy, c}:
      SNode{Red{}, SNode{Blk{}, ll, x, vx, b}, y, vy, SNode{Blk{}, c, k, vs, r}}

def sset_bal_l(col: Color, l: StrSet, k: U32, vs: List<&2, String>, r: StrSet) -> StrSet:
  match col:
    case Red{}:
      SNode{Red{}, l, k, vs, r}
    case Blk{}:
      match l:
        case STip{}:
          SNode{Blk{}, STip{}, k, vs, r}
        case SNode{Blk{}, a, x, vx, b}:
          SNode{Blk{}, SNode{Blk{}, a, x, vx, b}, k, vs, r}
        case SNode{Red{}, ll, y, vy, lr}:
          match ll:
            case STip{}:
              sset_bal_l.lr(STip{}, y, vy, lr, k, vs, r)
            case SNode{Blk{}, a, x, vx, b}:
              sset_bal_l.lr(SNode{Blk{}, a, x, vx, b}, y, vy, lr, k, vs, r)
            case SNode{Red{}, a, x, vx, b}:
              SNode{Red{}, SNode{Blk{}, a, x, vx, b}, y, vy, SNode{Blk{}, lr, k, vs, r}}

def sset_bal_r.rr(l: StrSet, k: U32, vs: List<&2, String>, rl: StrSet, y: U32, vy: List<&2, String>, rr: StrSet) -> StrSet:
  match rr:
    case STip{}:
      SNode{Blk{}, l, k, vs, SNode{Red{}, rl, y, vy, STip{}}}
    case SNode{Blk{}, c, z, vz, d}:
      SNode{Blk{}, l, k, vs, SNode{Red{}, rl, y, vy, SNode{Blk{}, c, z, vz, d}}}
    case SNode{Red{}, c, z, vz, d}:
      SNode{Red{}, SNode{Blk{}, l, k, vs, rl}, y, vy, SNode{Blk{}, c, z, vz, d}}

def sset_bal_r(col: Color, r: StrSet, l: StrSet, k: U32, vs: List<&2, String>) -> StrSet:
  match col:
    case Red{}:
      SNode{Red{}, l, k, vs, r}
    case Blk{}:
      match r:
        case STip{}:
          SNode{Blk{}, l, k, vs, STip{}}
        case SNode{Blk{}, b, y, vy, c}:
          SNode{Blk{}, l, k, vs, SNode{Blk{}, b, y, vy, c}}
        case SNode{Red{}, rl, z, vz, rr}:
          match rl:
            case STip{}:
              sset_bal_r.rr(l, k, vs, STip{}, z, vz, rr)
            case SNode{Blk{}, b, y, vy, c}:
              sset_bal_r.rr(l, k, vs, SNode{Blk{}, b, y, vy, c}, z, vz, rr)
            case SNode{Red{}, b, y, vy, c}:
              SNode{Red{}, SNode{Blk{}, l, k, vs, b}, y, vy, SNode{Blk{}, c, z, vz, rr}}

def sset_blacken(t: StrSet) -> StrSet:
  match t:
    case STip{}:
      STip{}
    case SNode{_, l, k, vs, r}:
      SNode{Blk{}, l, k, vs, r}

def sset_ins.go(t: StrSet, phase: Nat, c: Cmp, +h: U32, +s: String) -> StrSet:
  match t phase c:
    case STip{} _ _:
      SNode{Red{}, STip{}, h, s <> Nil{}, STip{}}
    case SNode{+col, +l, +k, +vs, +r} 1n+p _:
      sset_ins.go(SNode{col, l, k, vs, r}, p, U32.cmp(h, k), h, s)
    case SNode{col, l, k, vs, r} 0n LT{}:
      sset_bal_l(col, sset_ins.go(l, 1n, EQ{}, h, s), k, vs, r)
    case SNode{col, l, k, vs, r} 0n EQ{}:
      SNode{col, l, k, s <> vs, r}
    case SNode{col, l, k, vs, r} 0n GT{}:
      sset_bal_r(col, sset_ins.go(r, 1n, EQ{}, h, s), l, k, vs)

def sset_ins(t: StrSet, +s: String) -> StrSet:
  sset_blacken(sset_ins.go(t, 1n, EQ{}, str_hash(s), s))

def sset_from_list(xs: List<&2, String>, acc: StrSet) -> StrSet:
  match xs:
    case Nil{}:
      acc
    case h <> t:
      sset_from_list(t, sset_ins(acc, h))

# --- Empty-element and sequence-folding helpers ---

def is_true(e: Expr) -> Bool:
  match e:
    case BoolVal{True{}}:
      True{}
    case _:
      False{}

def is_zero(e: Expr) -> Bool:
  match e:
    case NatVal{0n}:
      True{}
    case _:
      False{}

def combine_and(+a: Expr, +b: Expr) -> Expr:
  Bool.pick(Expr, is_true(a), b, Bool.pick(Expr, is_true(b), a, And{a, b}))

def combine_add(+a: Expr, +b: Expr) -> Expr:
  Bool.pick(Expr, is_zero(a), b, Bool.pick(Expr, is_zero(b), a, Add{0n, a, b}))

def fold_and(xs: Expr, acc: Expr) -> Expr:
  match xs:
    case SeqCons{h, t}:
      fold_and(t, combine_and(h, acc))
    case _:
      acc

def fold_add(xs: Expr, acc: Expr) -> Expr:
  match xs:
    case SeqCons{h, t}:
      fold_add(t, combine_add(h, acc))
    case _:
      acc

def rev_arms(xs: Expr, acc: Expr) -> Expr:
  match xs:
    case ArmCons{arm_id, tag, body, rest}:
      rev_arms(rest, ArmCons{arm_id, tag, body, acc})
    case _:
      acc

def all_arms_true.go(arms: Expr, ok: Bool) -> Bool:
  match arms ok:
    case _ False{}:
      False{}
    case ArmNil{} True{}:
      True{}
    case ArmCons{_, _, body, rest} True{}:
      all_arms_true.go(rest, is_true(body))
    case _ True{}:
      False{}

def all_arms_true(arms: Expr) -> Bool:
  all_arms_true.go(arms, True{})

def all_arms_zero.go(arms: Expr, ok: Bool) -> Bool:
  match arms ok:
    case _ False{}:
      False{}
    case ArmNil{} True{}:
      True{}
    case ArmCons{_, _, body, rest} True{}:
      all_arms_zero.go(rest, is_zero(body))
    case _ True{}:
      False{}

def all_arms_zero(arms: Expr) -> Bool:
  all_arms_zero.go(arms, True{})

# --- Fixed-point reachability of overflow / impossibility ---

def expr_needs.go(e: Expr, hit: Bool, +needed: NatTree) -> Bool:
  match e hit:
    case _ True{}:
      True{}
    case BoolVal{_} False{}:
      False{}
    case NatVal{_} False{}:
      False{}
    case Pow2{_} False{}:
      False{}
    case Leaf{_} False{}:
      False{}
    case Add{_, _, _} False{}:
      True{}
    case Mul{_, _, _} False{}:
      True{}
    case Lt{a, b} False{}:
      expr_needs.go(b, expr_needs.go(a, False{}, needed), needed)
    case And{a, b} False{}:
      expr_needs.go(b, expr_needs.go(a, False{}, needed), needed)
    case OpApp{_, args} False{}:
      expr_needs.go(args, False{}, needed)
    case Call{_, fn, args} False{}:
      expr_needs.go(args, nat_has(needed, fn), needed)
    case DerivedCall{_, _, args} False{}:
      expr_needs.go(args, False{}, needed)
    case Impossible{_} False{}:
      True{}
    case If{_, cond, yes, no} False{}:
      expr_needs.go(no, expr_needs.go(yes, expr_needs.go(cond, False{}, needed), needed), needed)
    case Let{_, _, val, body} False{}:
      expr_needs.go(body, expr_needs.go(val, False{}, needed), needed)
    case ParLet{_, binds, body} False{}:
      expr_needs.go(body, expr_needs.go(binds, False{}, needed), needed)
    case Match{_, scrut, arms} False{}:
      expr_needs.go(arms, expr_needs.go(scrut, False{}, needed), needed)
    case SeqNil{} False{}:
      False{}
    case SeqCons{h, t} False{}:
      expr_needs.go(t, expr_needs.go(h, False{}, needed), needed)
    case BindNil{} False{}:
      False{}
    case BindCons{_, _, val, rest} False{}:
      expr_needs.go(rest, expr_needs.go(val, False{}, needed), needed)
    case ArmNil{} False{}:
      False{}
    case ArmCons{_, _, body, rest} False{}:
      expr_needs.go(rest, expr_needs.go(body, False{}, needed), needed)

def expr_needs(e: Expr, needed: NatTree) -> Bool:
  expr_needs.go(e, False{}, needed)

def needed_step.add(hit: Bool, fn: Nat, cur: NatTree, changed: Bool) -> StepState:
  match hit:
    case True{}:
      StepState{nat_ins(cur, fn), True{}}
    case False{}:
      StepState{cur, changed}

def needed_step.one(already: Bool, fn: Nat, body: Expr, +cur: NatTree, changed: Bool) -> StepState:
  match already:
    case True{}:
      StepState{cur, changed}
    case False{}:
      needed_step.add(expr_needs(body, cur), fn, cur, changed)

def needed_step(defs: List<&2, Def>, st: StepState) -> StepState:
  match defs st:
    case Nil{} s:
      s
    case Def{+fn, _, body} <> rest StepState{+cur, changed}:
      needed_step(rest, needed_step.one(nat_has(cur, fn), fn, body, cur, changed))

def needed_go(fuel: List<&2, Def>, st: StepState, +defs: List<&2, Def>) -> NatTree:
  match fuel st:
    case Nil{} StepState{cur, _}:
      cur
    case _ <> _ StepState{cur, False{}}:
      cur
    case _ <> rest StepState{cur, True{}}:
      needed_go(rest, needed_step(defs, StepState{cur, False{}}), defs)

def compute_needed(+defs: List<&2, Def>) -> NatTree:
  needed_go(defs, StepState{NTip{}, True{}}, defs)

# --- Guard expression derivation (`fits`) ---

def fits_go(e: Expr, +needed: NatTree, +tail: Expr, acc: Expr) -> Expr:
  match e:
    case BoolVal{_}:
      tail
    case NatVal{_}:
      tail
    case Pow2{_}:
      tail
    case Leaf{_}:
      tail
    case Add{id, +a, +b}:
      combine_and(fits_go(a, needed, BoolVal{True{}}, SeqNil{}),
        combine_and(fits_go(b, needed, BoolVal{True{}}, SeqNil{}),
          combine_and(Lt{Add{id, a, b}, Pow2{64n}}, tail)))
    case Mul{id, +a, +b}:
      combine_and(fits_go(a, needed, BoolVal{True{}}, SeqNil{}),
        combine_and(fits_go(b, needed, BoolVal{True{}}, SeqNil{}),
          combine_and(Lt{Mul{id, a, b}, Pow2{64n}}, tail)))
    case Lt{a, b}:
      combine_and(fits_go(a, needed, BoolVal{True{}}, SeqNil{}),
        combine_and(fits_go(b, needed, BoolVal{True{}}, SeqNil{}), tail))
    case And{a, b}:
      combine_and(fits_go(a, needed, BoolVal{True{}}, SeqNil{}),
        combine_and(fits_go(b, needed, BoolVal{True{}}, SeqNil{}), tail))
    case OpApp{_, args}:
      fits_go(args, needed, tail, SeqNil{})
    case Call{id, +fn, +args}:
      fits_go(args, needed, combine_and(Bool.pick(Expr, nat_has(needed, fn), DerivedCall{id, fn, args}, BoolVal{True{}}), tail), SeqNil{})
    case DerivedCall{_, _, args}:
      fits_go(args, needed, tail, SeqNil{})
    case Impossible{_}:
      combine_and(BoolVal{False{}}, tail)
    case If{id, +cond, yes, no}:
      +fy = fits_go(yes, needed, BoolVal{True{}}, SeqNil{})
      +fn_br = fits_go(no, needed, BoolVal{True{}}, SeqNil{})
      combine_and(fits_go(cond, needed, BoolVal{True{}}, SeqNil{}),
        combine_and(Bool.pick(Expr, Bool.and(is_true(fy), is_true(fn_br)), BoolVal{True{}}, If{id, cond, fy, fn_br}), tail))
    case Let{id, var_id, +val, body}:
      +fb = fits_go(body, needed, BoolVal{True{}}, SeqNil{})
      combine_and(fits_go(val, needed, BoolVal{True{}}, SeqNil{}),
        combine_and(Bool.pick(Expr, is_true(fb), BoolVal{True{}}, Let{id, var_id, val, fb}), tail))
    case ParLet{id, +binds, body}:
      +fb = fits_go(body, needed, BoolVal{True{}}, SeqNil{})
      fits_go(binds, needed, combine_and(Bool.pick(Expr, is_true(fb), BoolVal{True{}}, ParLet{id, binds, fb}), tail), SeqNil{})
    case Match{id, +scrut, arms}:
      +farms = fits_go(arms, needed, BoolVal{True{}}, ArmNil{})
      combine_and(fits_go(scrut, needed, BoolVal{True{}}, SeqNil{}),
        combine_and(Bool.pick(Expr, all_arms_true(farms), BoolVal{True{}}, Match{id, scrut, farms}), tail))
    case SeqNil{}:
      fold_and(acc, tail)
    case SeqCons{h, t}:
      fits_go(t, needed, tail, SeqCons{fits_go(h, needed, BoolVal{True{}}, SeqNil{}), acc})
    case BindNil{}:
      fold_and(acc, tail)
    case BindCons{_, _, val, rest}:
      fits_go(rest, needed, tail, SeqCons{fits_go(val, needed, BoolVal{True{}}, SeqNil{}), acc})
    case ArmNil{}:
      rev_arms(acc, ArmNil{})
    case ArmCons{arm_id, tag, body, rest}:
      fits_go(rest, needed, BoolVal{True{}}, ArmCons{arm_id, tag, fits_go(body, needed, BoolVal{True{}}, SeqNil{}), acc})

def fits_expr(e: Expr, needed: NatTree) -> Expr:
  fits_go(e, needed, BoolVal{True{}}, SeqNil{})

# --- Recursive call-count derivation (`callCount`) ---

def count_go(e: Expr, +target: Nat, +tail: Expr, acc: Expr) -> Expr:
  match e:
    case BoolVal{_}:
      tail
    case NatVal{_}:
      tail
    case Pow2{_}:
      tail
    case Leaf{_}:
      tail
    case Add{_, a, b}:
      combine_add(count_go(a, target, NatVal{0n}, SeqNil{}),
        combine_add(count_go(b, target, NatVal{0n}, SeqNil{}), tail))
    case Mul{_, a, b}:
      combine_add(count_go(a, target, NatVal{0n}, SeqNil{}),
        combine_add(count_go(b, target, NatVal{0n}, SeqNil{}), tail))
    case Lt{a, b}:
      combine_add(count_go(a, target, NatVal{0n}, SeqNil{}),
        combine_add(count_go(b, target, NatVal{0n}, SeqNil{}), tail))
    case And{a, b}:
      combine_add(count_go(a, target, NatVal{0n}, SeqNil{}),
        combine_add(count_go(b, target, NatVal{0n}, SeqNil{}), tail))
    case OpApp{_, args}:
      count_go(args, target, tail, SeqNil{})
    case Call{id, +fn, +args}:
      count_go(args, target, combine_add(Bool.pick(Expr, Nat.is_eq(fn, target), DerivedCall{id, fn, args}, NatVal{0n}), tail), SeqNil{})
    case DerivedCall{_, _, args}:
      count_go(args, target, tail, SeqNil{})
    case Impossible{_}:
      tail
    case If{id, +cond, yes, no}:
      +cy = count_go(yes, target, NatVal{0n}, SeqNil{})
      +cn = count_go(no, target, NatVal{0n}, SeqNil{})
      combine_add(count_go(cond, target, NatVal{0n}, SeqNil{}),
        combine_add(Bool.pick(Expr, Bool.and(is_zero(cy), is_zero(cn)), NatVal{0n}, If{id, cond, cy, cn}), tail))
    case Let{id, var_id, +val, body}:
      +cb = count_go(body, target, NatVal{0n}, SeqNil{})
      combine_add(count_go(val, target, NatVal{0n}, SeqNil{}),
        combine_add(Bool.pick(Expr, is_zero(cb), NatVal{0n}, Let{id, var_id, val, cb}), tail))
    case ParLet{id, +binds, body}:
      +cb = count_go(body, target, NatVal{0n}, SeqNil{})
      count_go(binds, target, combine_add(Bool.pick(Expr, is_zero(cb), NatVal{0n}, ParLet{id, binds, cb}), tail), SeqNil{})
    case Match{id, +scrut, arms}:
      +carms = count_go(arms, target, NatVal{0n}, ArmNil{})
      combine_add(count_go(scrut, target, NatVal{0n}, SeqNil{}),
        combine_add(Bool.pick(Expr, all_arms_zero(carms), NatVal{0n}, Match{id, scrut, carms}), tail))
    case SeqNil{}:
      fold_add(acc, tail)
    case SeqCons{h, t}:
      count_go(t, target, tail, SeqCons{count_go(h, target, NatVal{0n}, SeqNil{}), acc})
    case BindNil{}:
      fold_add(acc, tail)
    case BindCons{_, _, val, rest}:
      count_go(rest, target, tail, SeqCons{count_go(val, target, NatVal{0n}, SeqNil{}), acc})
    case ArmNil{}:
      rev_arms(acc, ArmNil{})
    case ArmCons{arm_id, tag, body, rest}:
      count_go(rest, target, NatVal{0n}, ArmCons{arm_id, tag, count_go(body, target, NatVal{0n}, SeqNil{}), acc})

def count_expr(e: Expr, target: Nat) -> Expr:
  count_go(e, target, NatVal{0n}, SeqNil{})

def call_count_body(body: Expr, target: Nat) -> Expr:
  Add{0n, NatVal{1n}, count_expr(body, target)}

# --- Collision-free guard naming (`condition`) ---

def fits_try(fuel: List<&2, String>, hit: Bool, +tset: StrSet, +cand: String) -> String:
  match fuel hit:
    case _ False{}:
      cand
    case Nil{} True{}:
      cand
    case _ <> rest True{}:
      +next = String.append(cand, "_here")
      fits_try(rest, sset_has(tset, next), tset, next)

def fresh_fits_name.in(+tset: StrSet, fuel: List<&2, String>, base: String) -> String:
  +cand = String.append(base, "_fits")
  fits_try(fuel, sset_has(tset, cand), tset, cand)

def fresh_fits_name(+taken: List<&2, String>, base: String) -> String:
  fresh_fits_name.in(sset_from_list(taken, STip{}), taken, base)

# --- Full module guard derivation ---

def rev_guards.go(xs: List<&2, GuardDef>, acc: List<&2, GuardDef>) -> List<&2, GuardDef>:
  match xs:
    case Nil{}:
      acc
    case h <> t:
      rev_guards.go(t, h <> acc)

def build_guards.one(
  keep: Bool,
  fn: Nat,
  antt_name: String,
  body: Expr,
  needed: NatTree,
  +tset: StrSet,
  +fuel: List<&2, String>,
  acc: List<&2, GuardDef>
) -> BuildState:
  match keep:
    case True{}:
      +gname = fresh_fits_name.in(tset, fuel, antt_name)
      BuildState{sset_ins(tset, gname), gname <> fuel, GuardDef{fn, gname, fits_expr(body, needed)} <> acc}
    case False{}:
      BuildState{tset, fuel, acc}

def build_guards.go(defs: List<&2, Def>, st: BuildState, +needed: NatTree) -> List<&2, GuardDef>:
  match defs st:
    case Nil{} BuildState{_, _, acc}:
      rev_guards.go(acc, Nil{})
    case Def{+fn, antt_name, body} <> rest BuildState{tset, fuel, acc}:
      build_guards.go(rest, build_guards.one(nat_has(needed, fn), fn, antt_name, body, needed, tset, fuel, acc), needed)

def build_guards(defs: List<&2, Def>, needed: NatTree, +taken: List<&2, String>) -> List<&2, GuardDef>:
  match needed:
    case NTip{}:
      Nil{}
    case NNode{c, l, k, r}:
      build_guards.go(defs, BuildState{sset_from_list(taken, STip{}), taken, Nil{}}, NNode{c, l, k, r})

def derive_preconditions(+defs: List<&2, Def>, taken: List<&2, String>) -> List<&2, GuardDef>:
  build_guards(defs, compute_needed(defs), taken)
