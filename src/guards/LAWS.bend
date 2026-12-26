import Base
import ./preconditions.bend as P

# Independent specification and universal theorems for src/guards/preconditions.bend.
#
# Every law here quantifies over every program, expression, environment, call
# depth, semantic interpretation (constructors, parameter bindings, pattern
# bindings, and pure primitive tables), and name table — no finite enumeration,
# no @unsafe, no axioms.

# --- Exact unbounded binary natural numbers (LSB-first) ---

type Bin is Data:
  BZ{}
  B0{rest: Bin}
  B1{rest: Bin}

def bin_succ(n: Bin) -> Bin:
  match n:
    case BZ{}:
      B1{BZ{}}
    case B0{r}:
      B1{r}
    case B1{r}:
      B0{bin_succ(r)}

def bin_add_c(a: Bin, b: Bin, c: Bool) -> Bin:
  match a b c:
    case BZ{} y False{}:
      y
    case BZ{} y True{}:
      bin_succ(y)
    case x BZ{} False{}:
      x
    case x BZ{} True{}:
      bin_succ(x)
    case B0{x} B0{y} False{}:
      B0{bin_add_c(x, y, False{})}
    case B0{x} B0{y} True{}:
      B1{bin_add_c(x, y, False{})}
    case B0{x} B1{y} False{}:
      B1{bin_add_c(x, y, False{})}
    case B0{x} B1{y} True{}:
      B0{bin_add_c(x, y, True{})}
    case B1{x} B0{y} False{}:
      B1{bin_add_c(x, y, False{})}
    case B1{x} B0{y} True{}:
      B0{bin_add_c(x, y, True{})}
    case B1{x} B1{y} False{}:
      B0{bin_add_c(x, y, True{})}
    case B1{x} B1{y} True{}:
      B1{bin_add_c(x, y, True{})}

def bin_add(a: Bin, b: Bin) -> Bin:
  bin_add_c(a, b, False{})

def bin_mul(a: Bin, +b: Bin) -> Bin:
  match a:
    case BZ{}:
      BZ{}
    case B0{x}:
      B0{bin_mul(x, b)}
    case B1{x}:
      bin_add(b, B0{bin_mul(x, b)})

def bin_is_zero(n: Bin) -> Bool:
  match n:
    case BZ{}:
      True{}
    case B0{r}:
      bin_is_zero(r)
    case B1{_}:
      False{}

def cmp_then(high: Cmp, low: Cmp) -> Cmp:
  match high:
    case LT{}:
      LT{}
    case EQ{}:
      low
    case GT{}:
      GT{}

def bin_cmp(a: Bin, b: Bin) -> Cmp:
  match a b:
    case BZ{} y:
      Bool.pick(Cmp, bin_is_zero(y), EQ{}, LT{})
    case x BZ{}:
      Bool.pick(Cmp, bin_is_zero(x), EQ{}, GT{})
    case B0{x} B0{y}:
      bin_cmp(x, y)
    case B0{x} B1{y}:
      cmp_then(bin_cmp(x, y), LT{})
    case B1{x} B0{y}:
      cmp_then(bin_cmp(x, y), GT{})
    case B1{x} B1{y}:
      bin_cmp(x, y)

def bin_lt(a: Bin, b: Bin) -> Bool:
  Cmp.is_lt(bin_cmp(a, b))

def bin_eq(a: Bin, b: Bin) -> Bool:
  Cmp.is_eq(bin_cmp(a, b))

def bin_pow2(k: Nat) -> Bin:
  match k:
    case 0n:
      B1{BZ{}}
    case 1n+p:
      B0{bin_pow2(p)}

def nat_to_bin(n: Nat) -> Bin:
  match n:
    case 0n:
      BZ{}
    case 1n+p:
      bin_succ(nat_to_bin(p))

# The exact u64 overflow boundary: 2^64.
def U64_LIMIT() -> Bin:
  bin_pow2(64n)

# --- Well-formed source expressions (sorted Expr / Seq / Bind / Arm, no DerivedCall) ---

type NodeKind is Data:
  KExpr{}
  KSeq{}
  KBind{}
  KArm{}

def is_source_kind(e: P.Expr, k: NodeKind) -> Bool:
  match e k:
    case P.BoolVal{_} KExpr{}:
      True{}
    case P.NatVal{_} KExpr{}:
      True{}
    case P.Pow2{_} KExpr{}:
      True{}
    case P.Leaf{_} KExpr{}:
      True{}
    case P.Add{_, a, b} KExpr{}:
      Bool.and(is_source_kind(a, KExpr{}), is_source_kind(b, KExpr{}))
    case P.Mul{_, a, b} KExpr{}:
      Bool.and(is_source_kind(a, KExpr{}), is_source_kind(b, KExpr{}))
    case P.Lt{a, b} KExpr{}:
      Bool.and(is_source_kind(a, KExpr{}), is_source_kind(b, KExpr{}))
    case P.And{a, b} KExpr{}:
      Bool.and(is_source_kind(a, KExpr{}), is_source_kind(b, KExpr{}))
    case P.OpApp{_, args} KExpr{}:
      is_source_kind(args, KSeq{})
    case P.Call{_, _, args} KExpr{}:
      is_source_kind(args, KSeq{})
    case P.Impossible{_} KExpr{}:
      True{}
    case P.If{_, c, t, f} KExpr{}:
      Bool.and(is_source_kind(c, KExpr{}), Bool.and(is_source_kind(t, KExpr{}), is_source_kind(f, KExpr{})))
    case P.Let{_, _, v, b} KExpr{}:
      Bool.and(is_source_kind(v, KExpr{}), is_source_kind(b, KExpr{}))
    case P.ParLet{_, bs, b} KExpr{}:
      Bool.and(is_source_kind(bs, KBind{}), is_source_kind(b, KExpr{}))
    case P.Match{_, s, arms} KExpr{}:
      Bool.and(is_source_kind(s, KExpr{}), is_source_kind(arms, KArm{}))
    case P.SeqNil{} KSeq{}:
      True{}
    case P.SeqCons{h, t} KSeq{}:
      Bool.and(is_source_kind(h, KExpr{}), is_source_kind(t, KSeq{}))
    case P.BindNil{} KBind{}:
      True{}
    case P.BindCons{_, _, v, r} KBind{}:
      Bool.and(is_source_kind(v, KExpr{}), is_source_kind(r, KBind{}))
    case P.ArmNil{} KArm{}:
      True{}
    case P.ArmCons{_, _, b, r} KArm{}:
      Bool.and(is_source_kind(b, KExpr{}), is_source_kind(r, KArm{}))
    case _ _:
      False{}

def is_source(e: P.Expr) -> Bool:
  is_source_kind(e, KExpr{})

def prog_is_source(prog: List<&2, P.Def>) -> Bool:
  match prog:
    case Nil{}:
      True{}
    case P.Def{_, _, body} <> rest:
      Bool.and(is_source(body), prog_is_source(rest))

# --- Lookups ---

def def_lookup(prog: List<&2, P.Def>, +fn: Nat) -> Maybe<&2, P.Def>:
  match prog:
    case Nil{}:
      None{}
    case P.Def{+f, name, body} <> rest:
      Bool.pick(Maybe<&2, P.Def>, Nat.is_eq(f, fn), Some{P.Def{f, name, body}}, def_lookup(rest, fn))

def guard_lookup(gs: List<&2, P.GuardDef>, +fn: Nat) -> Maybe<&2, P.GuardDef>:
  match gs:
    case Nil{}:
      None{}
    case P.GuardDef{+f, name, body} <> rest:
      Bool.pick(Maybe<&2, P.GuardDef>, Nat.is_eq(f, fn), Some{P.GuardDef{f, name, body}}, guard_lookup(rest, fn))

# --- Independent operational semantics ---

type Val is Data:
  VNat{n: Bin}
  VBool{b: Bool}
  VCon{tag: Nat, fields: Val}
  VNil{}
  VCons{head: Val, tail: Val}

def val_eq(a: Val, b: Val) -> Bool:
  match a b:
    case VNat{x} VNat{y}:
      bin_eq(x, y)
    case VBool{x} VBool{y}:
      Cmp.is_eq(Bool.cmp(x, y))
    case VCon{t1, f1} VCon{t2, f2}:
      Bool.and(Nat.is_eq(t1, t2), val_eq(f1, f2))
    case VNil{} VNil{}:
      True{}
    case VCons{h1, t1} VCons{h2, t2}:
      Bool.and(val_eq(h1, h2), val_eq(t1, t2))
    case _ _:
      False{}

def as_nat(v: Val) -> Bin:
  match v:
    case VNat{n}:
      n
    case _:
      BZ{}

def as_bool(v: Val) -> Bool:
  match v:
    case VBool{b}:
      b
    case _:
      False{}

def as_tag(v: Val) -> Nat:
  match v:
    case VCon{t, _}:
      t
    case _:
      0n

def as_fields(v: Val) -> Val:
  match v:
    case VCon{_, fs}:
      fs
    case _:
      VNil{}

type Env is Data:
  EnvNil{}
  EnvCons{id: Nat, val: Val, rest: Env}

def env_get(env: Env, +x: Nat) -> Val:
  match env:
    case EnvNil{}:
      VNat{BZ{}}
    case EnvCons{id, v, rest}:
      Bool.pick(Val, Nat.is_eq(id, x), v, env_get(rest, x))

def bind_vars(vars: List<&2, Nat>, vals: Val, env: Env) -> Env:
  match vars vals:
    case Nil{} _:
      env
    case v <> vr VCons{h, t}:
      EnvCons{v, h, bind_vars(vr, t, env)}
    case _ _:
      env

type OpRule is Data:
  OpRule{id: Nat, args: Val, out: Val}

type BindRule is Data:
  BindRule{id: Nat, vars: List<&2, Nat>}

type Sem is Data:
  Sem{ops: List<&2, OpRule>, call_params: List<&2, BindRule>, arm_binds: List<&2, BindRule>}

def lookup_op(rules: List<&2, OpRule>, +id: Nat, +args: Val) -> Val:
  match rules:
    case Nil{}:
      VCon{id, args}
    case OpRule{rid, rargs, out} <> rest:
      Bool.pick(Val, Bool.and(Nat.is_eq(rid, id), val_eq(rargs, args)), out, lookup_op(rest, id, args))

def lookup_binds(rules: List<&2, BindRule>, +id: Nat) -> List<&2, Nat>:
  match rules:
    case Nil{}:
      Nil{}
    case BindRule{rid, vars} <> rest:
      Bool.pick(List<&2, Nat>, Nat.is_eq(rid, id), vars, lookup_binds(rest, id))

def sem_op(sem: Sem, id: Nat, args: Val) -> Val:
  Sem{ops, _, _} = sem
  lookup_op(ops, id, args)

def sem_call_env(sem: Sem, fn: Nat, args: Val) -> Env:
  Sem{_, cparams, _} = sem
  bind_vars(lookup_binds(cparams, fn), args, EnvNil{})

def sem_arm_env(sem: Sem, arm_id: Nat, sv: Val, env: Env) -> Env:
  Sem{_, _, abinds} = sem
  bind_vars(lookup_binds(abinds, arm_id), as_fields(sv), env)

def arm_matches(+tag: Nat, sv: Val) -> Bool:
  Bool.or(Nat.is_eq(tag, 0n), Nat.is_eq(tag, as_tag(sv)))

type EvalRes is Data:
  RVal{v: Val}
  REnv{env: Env}

def res_val(r: EvalRes) -> Val:
  match r:
    case RVal{v}:
      v
    case _:
      VBool{True{}}

def res_env(r: EvalRes) -> Env:
  match r:
    case REnv{env}:
      env
    case _:
      EnvNil{}

def maybe_def_eval(
  m: Maybe<&2, P.Def>,
  sem: Sem,
  fn: Nat,
  vs: Val,
  run: P.Expr -> Env -> Val
) -> Val:
  match m:
    case None{}:
      VBool{True{}}
    case Some{P.Def{_, _, body}}:
      run(body, sem_call_env(sem, fn, vs))

def maybe_guard_eval(
  m: Maybe<&2, P.GuardDef>,
  sem: Sem,
  fn: Nat,
  vs: Val,
  run: P.Expr -> Env -> Val
) -> Val:
  match m:
    case None{}:
      VBool{True{}}
    case Some{P.GuardDef{_, _, body}}:
      run(body, sem_call_env(sem, fn, vs))

# Standard big-step evaluator (fuel-indexed on call depth, lexicographic on (fuel, e)).
# Used both for source expressions (with guards = Nil{}) and generated guard expressions.
def eval_go(
  +fuel: Nat,
  e: P.Expr,
  +prog: List<&2, P.Def>,
  +guards: List<&2, P.GuardDef>,
  +sem: Sem,
  +env: Env,
  +scrut: Val
) -> EvalRes:
  match fuel e:
    case _ P.BoolVal{b}:
      RVal{VBool{b}}
    case _ P.NatVal{n}:
      RVal{VNat{nat_to_bin(n)}}
    case _ P.Pow2{bits}:
      RVal{VNat{bin_pow2(bits)}}
    case _ P.Leaf{id}:
      RVal{env_get(env, id)}
    case _ P.Add{_, a, b}:
      RVal{VNat{bin_add(as_nat(res_val(eval_go(fuel, a, prog, guards, sem, env, scrut))),
                        as_nat(res_val(eval_go(fuel, b, prog, guards, sem, env, scrut))))}}
    case _ P.Mul{_, a, b}:
      RVal{VNat{bin_mul(as_nat(res_val(eval_go(fuel, a, prog, guards, sem, env, scrut))),
                        as_nat(res_val(eval_go(fuel, b, prog, guards, sem, env, scrut))))}}
    case _ P.Lt{a, b}:
      RVal{VBool{bin_lt(as_nat(res_val(eval_go(fuel, a, prog, guards, sem, env, scrut))),
                        as_nat(res_val(eval_go(fuel, b, prog, guards, sem, env, scrut))))}}
    case _ P.And{a, b}:
      RVal{VBool{Bool.and(as_bool(res_val(eval_go(fuel, a, prog, guards, sem, env, scrut))),
                          as_bool(res_val(eval_go(fuel, b, prog, guards, sem, env, scrut))))}}
    case _ P.OpApp{id, args}:
      RVal{sem_op(sem, id, res_val(eval_go(fuel, args, prog, guards, sem, env, scrut)))}
    case 0n P.Call{_, _, _}:
      RVal{VBool{True{}}}
    case 1n+p P.Call{_, +fn, args}:
      +vs = res_val(eval_go(1n+p, args, prog, guards, sem, env, scrut))
      RVal{maybe_def_eval(def_lookup(prog, fn), sem, fn, vs,
        body => ce => res_val(eval_go(p, body, prog, guards, sem, ce, VNil{})))}
    case 0n P.DerivedCall{_, _, _}:
      RVal{VBool{True{}}}
    case 1n+p P.DerivedCall{_, +fn, args}:
      +vs = res_val(eval_go(1n+p, args, prog, guards, sem, env, scrut))
      RVal{maybe_guard_eval(guard_lookup(guards, fn), sem, fn, vs,
        body => ce => res_val(eval_go(p, body, prog, guards, sem, ce, VNil{})))}
    case _ P.Impossible{_}:
      RVal{VBool{False{}}}
    case _ P.If{_, cond, yes, no}:
      Bool.pick(EvalRes, as_bool(res_val(eval_go(fuel, cond, prog, guards, sem, env, scrut))),
        eval_go(fuel, yes, prog, guards, sem, env, scrut),
        eval_go(fuel, no, prog, guards, sem, env, scrut))
    case _ P.Let{_, var_id, val, body}:
      +v = res_val(eval_go(fuel, val, prog, guards, sem, env, scrut))
      eval_go(fuel, body, prog, guards, sem, EnvCons{var_id, v, env}, scrut)
    case _ P.ParLet{_, binds, body}:
      +env2 = res_env(eval_go(fuel, binds, prog, guards, sem, env, scrut))
      eval_go(fuel, body, prog, guards, sem, env2, scrut)
    case _ P.Match{_, s, arms}:
      +sv = res_val(eval_go(fuel, s, prog, guards, sem, env, scrut))
      eval_go(fuel, arms, prog, guards, sem, env, sv)
    case _ P.SeqNil{}:
      RVal{VNil{}}
    case _ P.SeqCons{h, t}:
      RVal{VCons{res_val(eval_go(fuel, h, prog, guards, sem, env, scrut)),
                 res_val(eval_go(fuel, t, prog, guards, sem, env, scrut))}}
    case _ P.BindNil{}:
      REnv{env}
    case _ P.BindCons{_, var_id, val, rest}:
      +v = res_val(eval_go(fuel, val, prog, guards, sem, env, scrut))
      REnv{EnvCons{var_id, v, res_env(eval_go(fuel, rest, prog, guards, sem, env, scrut))}}
    case _ P.ArmNil{}:
      RVal{VBool{True{}}}
    case _ P.ArmCons{arm_id, tag, body, rest}:
      Bool.pick(EvalRes, arm_matches(tag, scrut),
        eval_go(fuel, body, prog, guards, sem, sem_arm_env(sem, arm_id, scrut, env), scrut),
        eval_go(fuel, rest, prog, guards, sem, env, scrut))

def eval_expr(
  fuel: Nat,
  e: P.Expr,
  prog: List<&2, P.Def>,
  guards: List<&2, P.GuardDef>,
  sem: Sem,
  env: Env
) -> Val:
  res_val(eval_go(fuel, e, prog, guards, sem, env, VNil{}))

# --- Independent execution safety oracle ---
# Says directly: when running e on prog and env, every Add/Mul actually executed
# stays strictly below 2^64 (U64_LIMIT) and no Impossible branch is ever reached.

def maybe_def_safe(
  m: Maybe<&2, P.Def>,
  sem: Sem,
  fn: Nat,
  vs: Val,
  run: P.Expr -> Env -> Bool
) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{P.Def{_, _, body}}:
      run(body, sem_call_env(sem, fn, vs))

def exec_safe_go(
  +fuel: Nat,
  e: P.Expr,
  +prog: List<&2, P.Def>,
  +sem: Sem,
  +env: Env,
  +scrut: Val
) -> Bool:
  match fuel e:
    case _ P.BoolVal{_}:
      True{}
    case _ P.NatVal{_}:
      True{}
    case _ P.Pow2{_}:
      True{}
    case _ P.Leaf{_}:
      True{}
    case _ P.Add{_, +a, +b}:
      +sa = exec_safe_go(fuel, a, prog, sem, env, scrut)
      +sb = exec_safe_go(fuel, b, prog, sem, env, scrut)
      +va = as_nat(res_val(eval_go(fuel, a, prog, Nil{}, sem, env, scrut)))
      +vb = as_nat(res_val(eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))
      Bool.and(sa, Bool.and(sb, bin_lt(bin_add(va, vb), U64_LIMIT())))
    case _ P.Mul{_, +a, +b}:
      +sa = exec_safe_go(fuel, a, prog, sem, env, scrut)
      +sb = exec_safe_go(fuel, b, prog, sem, env, scrut)
      +va = as_nat(res_val(eval_go(fuel, a, prog, Nil{}, sem, env, scrut)))
      +vb = as_nat(res_val(eval_go(fuel, b, prog, Nil{}, sem, env, scrut)))
      Bool.and(sa, Bool.and(sb, bin_lt(bin_mul(va, vb), U64_LIMIT())))
    case _ P.Lt{a, b}:
      Bool.and(exec_safe_go(fuel, a, prog, sem, env, scrut),
               exec_safe_go(fuel, b, prog, sem, env, scrut))
    case _ P.And{a, b}:
      Bool.and(exec_safe_go(fuel, a, prog, sem, env, scrut),
               exec_safe_go(fuel, b, prog, sem, env, scrut))
    case _ P.OpApp{_, args}:
      exec_safe_go(fuel, args, prog, sem, env, scrut)
    case 0n P.Call{_, _, args}:
      exec_safe_go(0n, args, prog, sem, env, scrut)
    case 1n+p P.Call{_, +fn, +args}:
      +sargs = exec_safe_go(1n+p, args, prog, sem, env, scrut)
      +vs = res_val(eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))
      Bool.and(sargs, maybe_def_safe(def_lookup(prog, fn), sem, fn, vs,
        body => ce => exec_safe_go(p, body, prog, sem, ce, VNil{})))
    case _ P.DerivedCall{_, _, args}:
      exec_safe_go(fuel, args, prog, sem, env, scrut)
    case _ P.Impossible{_}:
      False{}
    case _ P.If{_, +cond, yes, no}:
      +sc = exec_safe_go(fuel, cond, prog, sem, env, scrut)
      +c = as_bool(res_val(eval_go(fuel, cond, prog, Nil{}, sem, env, scrut)))
      Bool.and(sc, Bool.pick(Bool, c,
        exec_safe_go(fuel, yes, prog, sem, env, scrut),
        exec_safe_go(fuel, no, prog, sem, env, scrut)))
    case _ P.Let{_, var_id, +val, body}:
      +sv = exec_safe_go(fuel, val, prog, sem, env, scrut)
      +v = res_val(eval_go(fuel, val, prog, Nil{}, sem, env, scrut))
      Bool.and(sv, exec_safe_go(fuel, body, prog, sem, EnvCons{var_id, v, env}, scrut))
    case _ P.ParLet{_, +binds, body}:
      +sbs = exec_safe_go(fuel, binds, prog, sem, env, scrut)
      +env2 = res_env(eval_go(fuel, binds, prog, Nil{}, sem, env, scrut))
      Bool.and(sbs, exec_safe_go(fuel, body, prog, sem, env2, scrut))
    case _ P.Match{_, +s, arms}:
      +ss = exec_safe_go(fuel, s, prog, sem, env, scrut)
      +sv = res_val(eval_go(fuel, s, prog, Nil{}, sem, env, scrut))
      Bool.and(ss, exec_safe_go(fuel, arms, prog, sem, env, sv))
    case _ P.SeqNil{}:
      True{}
    case _ P.SeqCons{h, t}:
      Bool.and(exec_safe_go(fuel, h, prog, sem, env, scrut),
               exec_safe_go(fuel, t, prog, sem, env, scrut))
    case _ P.BindNil{}:
      True{}
    case _ P.BindCons{_, _, val, rest}:
      Bool.and(exec_safe_go(fuel, val, prog, sem, env, scrut),
               exec_safe_go(fuel, rest, prog, sem, env, scrut))
    case _ P.ArmNil{}:
      True{}
    case _ P.ArmCons{arm_id, tag, body, rest}:
      Bool.pick(Bool, arm_matches(tag, scrut),
        exec_safe_go(fuel, body, prog, sem, sem_arm_env(sem, arm_id, scrut, env), scrut),
        exec_safe_go(fuel, rest, prog, sem, env, scrut))

def exec_safe(
  fuel: Nat,
  e: P.Expr,
  prog: List<&2, P.Def>,
  sem: Sem,
  env: Env
) -> Bool:
  exec_safe_go(fuel, e, prog, sem, env, VNil{})

# --- Independent recursive call-count semantics ---

def maybe_def_count(
  m: Maybe<&2, P.Def>,
  sem: Sem,
  fn: Nat,
  vs: Val,
  run: P.Expr -> Env -> Nat
) -> Nat:
  match m:
    case None{}:
      0n
    case Some{P.Def{_, _, body}}:
      run(body, sem_call_env(sem, fn, vs))

# Evaluates a Nat-valued call-count expression generated by P.count_expr / P.call_count_body.
def eval_count_go(
  +fuel: Nat,
  e: P.Expr,
  +target: Nat,
  +prog: List<&2, P.Def>,
  +sem: Sem,
  +env: Env,
  +scrut: Val
) -> Nat:
  match fuel e:
    case _ P.NatVal{n}:
      n
    case _ P.Add{_, a, b}:
      Nat.add(eval_count_go(fuel, a, target, prog, sem, env, scrut),
              eval_count_go(fuel, b, target, prog, sem, env, scrut))
    case 0n P.DerivedCall{_, _, _}:
      0n
    case 1n+p P.DerivedCall{_, +fn, args}:
      +vs = res_val(eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))
      maybe_def_count(def_lookup(prog, fn), sem, fn, vs,
        body => ce => eval_count_go(p, P.call_count_body(body, target), target, prog, sem, ce, VNil{}))
    case _ P.If{_, cond, yes, no}:
      Bool.pick(Nat, as_bool(res_val(eval_go(fuel, cond, prog, Nil{}, sem, env, scrut))),
        eval_count_go(fuel, yes, target, prog, sem, env, scrut),
        eval_count_go(fuel, no, target, prog, sem, env, scrut))
    case _ P.Let{_, var_id, val, body}:
      +v = res_val(eval_go(fuel, val, prog, Nil{}, sem, env, scrut))
      eval_count_go(fuel, body, target, prog, sem, EnvCons{var_id, v, env}, scrut)
    case _ P.ParLet{_, binds, body}:
      +env2 = res_env(eval_go(fuel, binds, prog, Nil{}, sem, env, scrut))
      eval_count_go(fuel, body, target, prog, sem, env2, scrut)
    case _ P.Match{_, s, arms}:
      +sv = res_val(eval_go(fuel, s, prog, Nil{}, sem, env, scrut))
      eval_count_go(fuel, arms, target, prog, sem, env, sv)
    case _ P.ArmCons{arm_id, tag, body, rest}:
      Bool.pick(Nat, arm_matches(tag, scrut),
        eval_count_go(fuel, body, target, prog, sem, sem_arm_env(sem, arm_id, scrut, env), scrut),
        eval_count_go(fuel, rest, target, prog, sem, env, scrut))
    case _ _:
      0n

def eval_count(
  fuel: Nat,
  e: P.Expr,
  target: Nat,
  prog: List<&2, P.Def>,
  sem: Sem,
  env: Env
) -> Nat:
  eval_count_go(fuel, e, target, prog, sem, env, VNil{})

# Directly counts recursive calls to `target` executed along the taken path.
def exec_calls_go(
  +fuel: Nat,
  e: P.Expr,
  +target: Nat,
  +prog: List<&2, P.Def>,
  +sem: Sem,
  +env: Env,
  +scrut: Val
) -> Nat:
  match fuel e:
    case _ P.Add{_, a, b}:
      Nat.add(exec_calls_go(fuel, a, target, prog, sem, env, scrut),
              exec_calls_go(fuel, b, target, prog, sem, env, scrut))
    case _ P.Mul{_, a, b}:
      Nat.add(exec_calls_go(fuel, a, target, prog, sem, env, scrut),
              exec_calls_go(fuel, b, target, prog, sem, env, scrut))
    case _ P.Lt{a, b}:
      Nat.add(exec_calls_go(fuel, a, target, prog, sem, env, scrut),
              exec_calls_go(fuel, b, target, prog, sem, env, scrut))
    case _ P.And{a, b}:
      Nat.add(exec_calls_go(fuel, a, target, prog, sem, env, scrut),
              exec_calls_go(fuel, b, target, prog, sem, env, scrut))
    case _ P.OpApp{_, args}:
      exec_calls_go(fuel, args, target, prog, sem, env, scrut)
    case 0n P.Call{_, _, args}:
      exec_calls_go(0n, args, target, prog, sem, env, scrut)
    case 1n+p P.Call{_, +fn, +args}:
      +cargs = exec_calls_go(1n+p, args, target, prog, sem, env, scrut)
      +vs = res_val(eval_go(1n+p, args, prog, Nil{}, sem, env, scrut))
      +self = Bool.pick(Nat, Nat.is_eq(fn, target),
        maybe_def_count(def_lookup(prog, fn), sem, fn, vs,
          body => ce => Nat.add(1n, exec_calls_go(p, body, target, prog, sem, ce, VNil{}))),
        0n)
      Nat.add(cargs, self)
    case _ P.DerivedCall{_, _, args}:
      exec_calls_go(fuel, args, target, prog, sem, env, scrut)
    case _ P.If{_, +cond, yes, no}:
      +cc = exec_calls_go(fuel, cond, target, prog, sem, env, scrut)
      +c = as_bool(res_val(eval_go(fuel, cond, prog, Nil{}, sem, env, scrut)))
      Nat.add(cc, Bool.pick(Nat, c,
        exec_calls_go(fuel, yes, target, prog, sem, env, scrut),
        exec_calls_go(fuel, no, target, prog, sem, env, scrut)))
    case _ P.Let{_, var_id, +val, body}:
      +cv = exec_calls_go(fuel, val, target, prog, sem, env, scrut)
      +v = res_val(eval_go(fuel, val, prog, Nil{}, sem, env, scrut))
      Nat.add(cv, exec_calls_go(fuel, body, target, prog, sem, EnvCons{var_id, v, env}, scrut))
    case _ P.ParLet{_, +binds, body}:
      +cbs = exec_calls_go(fuel, binds, target, prog, sem, env, scrut)
      +env2 = res_env(eval_go(fuel, binds, prog, Nil{}, sem, env, scrut))
      Nat.add(cbs, exec_calls_go(fuel, body, target, prog, sem, env2, scrut))
    case _ P.Match{_, +s, arms}:
      +cs = exec_calls_go(fuel, s, target, prog, sem, env, scrut)
      +sv = res_val(eval_go(fuel, s, prog, Nil{}, sem, env, scrut))
      Nat.add(cs, exec_calls_go(fuel, arms, target, prog, sem, env, sv))
    case _ P.SeqCons{h, t}:
      Nat.add(exec_calls_go(fuel, h, target, prog, sem, env, scrut),
              exec_calls_go(fuel, t, target, prog, sem, env, scrut))
    case _ P.BindCons{_, _, val, rest}:
      Nat.add(exec_calls_go(fuel, val, target, prog, sem, env, scrut),
              exec_calls_go(fuel, rest, target, prog, sem, env, scrut))
    case _ P.ArmCons{arm_id, tag, body, rest}:
      Bool.pick(Nat, arm_matches(tag, scrut),
        exec_calls_go(fuel, body, target, prog, sem, sem_arm_env(sem, arm_id, scrut, env), scrut),
        exec_calls_go(fuel, rest, target, prog, sem, env, scrut))
    case _ _:
      0n

def exec_calls(
  fuel: Nat,
  e: P.Expr,
  target: Nat,
  prog: List<&2, P.Def>,
  sem: Sem,
  env: Env
) -> Nat:
  exec_calls_go(fuel, e, target, prog, sem, env, VNil{})

# --- Name collision-freedom predicates ---

def guard_names(gs: List<&2, P.GuardDef>) -> List<&2, String>:
  match gs:
    case Nil{}:
      Nil{}
    case P.GuardDef{_, name, _} <> rest:
      name <> guard_names(rest)

def all_disjoint(xs: List<&2, String>, +taken: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case h <> t:
      Bool.and(Bool.not(P.str_in(taken, h)), all_disjoint(t, taken))

def no_dups(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case h <> +t:
      Bool.and(Bool.not(P.str_in(t, h)), no_dups(t))

# ===========================================================================
# THE UNIVERSAL THEOREMS
# ===========================================================================

# 1. Fixed-point closure: compute_needed misses no function whose body has
#    an Add, Mul, Impossible, or call to a needed function.
law needed_closed:
  for +prog: List<&2, P.Def>
  for +fn: Nat
  for name: String
  for +body: P.Expr
  for eq: {def_lookup(prog, fn) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>}
  for needs: {P.expr_needs(body, P.compute_needed(prog)) == True{} : Bool}
  {P.nat_has(P.compute_needed(prog), fn) == True{} : Bool}

# 2. Soundness of omitting guards: any function omitted by compute_needed is
#    unconditionally safe (never overflows u64, never reaches Impossible) for
#    every input environment, semantic interpretation, and call depth.
law unneeded_always_safe:
  for +fuel: Nat
  for +prog: List<&2, P.Def>
  for psrc: {prog_is_source(prog) == True{} : Bool}
  for +sem: Sem
  for +env: Env
  for +fn: Nat
  for name: String
  for +body: P.Expr
  for eq: {def_lookup(prog, fn) == Some{P.Def{fn, name, body}} : Maybe<&2, P.Def>}
  for omitted: {P.nat_has(P.compute_needed(prog), fn) == False{} : Bool}
  {exec_safe(fuel, body, prog, sem, env) == True{} : Bool}

# 3. Exact semantic equivalence of derived `_fits` guards (BOTH soundness AND
#    non-vacuity!): for every program, expression, input environment, semantic
#    interpretation, and call depth, evaluating the generated guard equals
#    `exec_safe` — true if and only if every executed Nat.add/Nat.mul stays
#    below 2^64 and no Impossible branch is ever reached.
law fits_exact:
  for +fuel: Nat
  for +prog: List<&2, P.Def>
  for psrc: {prog_is_source(prog) == True{} : Bool}
  for +taken: List<&2, String>
  for +sem: Sem
  for +env: Env
  for +e: P.Expr
  for esrc: {is_source(e) == True{} : Bool}
  {as_bool(eval_expr(fuel, P.fits_expr(e, P.compute_needed(prog)), prog, P.derive_preconditions(prog, taken), sem, env))
    == exec_safe(fuel, e, prog, sem, env) : Bool}

# 4. Exactness and positivity of `callCount`: evaluating the derived call count
#    gives the exact number of recursive calls to `target` along the taken path,
#    and the full call-count body is always at least 1.
law call_count_exact:
  for +fuel: Nat
  for +prog: List<&2, P.Def>
  for psrc: {prog_is_source(prog) == True{} : Bool}
  for +target: Nat
  for +sem: Sem
  for +env: Env
  for +e: P.Expr
  for esrc: {is_source(e) == True{} : Bool}
  {eval_count(fuel, P.count_expr(e, target), target, prog, sem, env)
    == exec_calls(fuel, e, target, prog, sem, env) : Nat}

law call_count_positive:
  for +fuel: Nat
  for +prog: List<&2, P.Def>
  for psrc: {prog_is_source(prog) == True{} : Bool}
  for +target: Nat
  for +sem: Sem
  for +env: Env
  for +e: P.Expr
  for esrc: {is_source(e) == True{} : Bool}
  {Nat.is_ge(eval_count(fuel, P.call_count_body(e, target), target, prog, sem, env), 1n) == True{} : Bool}

# 5. Guard naming never collides with any existing name in the module.
law fresh_fits_name_disjoint:
  for +taken: List<&2, String>
  for +base: String
  {P.str_in(taken, P.fresh_fits_name(taken, base)) == False{} : Bool}

# 6. All guard names produced by derive_preconditions are disjoint from `taken`
#    and pairwise distinct.
law derive_names_disjoint:
  for +defs: List<&2, P.Def>
  for +taken: List<&2, String>
  {all_disjoint(guard_names(P.derive_preconditions(defs, taken)), taken) == True{} : Bool}

law derive_names_unique:
  for +defs: List<&2, P.Def>
  for +taken: List<&2, String>
  {no_dups(guard_names(P.derive_preconditions(defs, taken))) == True{} : Bool}
