# Binary naturals (2^64 `_fits` bounds) and bitwise ops on Nat (spliced before table).
type Bits is Data:
  BZ{}
  B0{rest: Bits}
  B1{rest: Bits}
def bits_inc(b: Bits) -> Bits:
  match b:
    case BZ{}: B1{BZ{}}
    case B0{r}: B1{r}
    case B1{r}: B0{bits_inc(r)}
def bits_add(a: Bits, b: Bits) -> Bits:
  match a b:
    case BZ{} y: y
    case x BZ{}: x
    case B0{x} B0{y}: B0{bits_add(x, y)}
    case B0{x} B1{y}: B1{bits_add(x, y)}
    case B1{x} B0{y}: B1{bits_add(x, y)}
    case B1{x} B1{y}: B0{bits_inc(bits_add(x, y))}
def bits_mul10(+b: Bits) -> Bits:
  match b:
    case BZ{}: BZ{}
    case +x: bits_add(B0{x}, B0{B0{B0{x}}})
def nat_to_bits(n: Nat) -> Bits:
  match n:
    case 0n: BZ{}
    case 1n+p: bits_inc(nat_to_bits(p))
def dec_to_bits_go(s: String, acc: Bits) -> Maybe<&2, Bits>:
  match s:
    case SNil{}: Some{acc}
    case SCon{Chr{+u}, r}:
      Bool.pick(Maybe<&2, Bits>, Char.is_digit(Chr{u}), dec_to_bits_go(r, bits_add(bits_mul10(acc), nat_to_bits(Nat.sub(U32.to_nat(u), 48n)))), None{})
def dec_to_bits(s: String) -> Maybe<&2, Bits>:
  dec_to_bits_go(s, BZ{})
def pow2_bits(k: Nat) -> Bits:
  match k:
    case 0n: B1{BZ{}}
    case 1n+p: B0{pow2_bits(p)}
def bits_is_zero(b: Bits) -> Bool:
  match b:
    case BZ{}: True{}
    case B0{r}: bits_is_zero(r)
    case B1{_}: False{}
def cmp_step(hi: Cmp, lo: Cmp) -> Cmp:
  match hi:
    case LT{}: LT{}
    case GT{}: GT{}
    case EQ{}: lo
def bits_cmp(a: Bits, b: Bits) -> Cmp:
  match a:
    case BZ{}: Bool.pick(Cmp, bits_is_zero(b), EQ{}, LT{})
    case B0{x}:
      match b:
        case BZ{}: Bool.pick(Cmp, bits_is_zero(x), EQ{}, GT{})
        case B0{y}: bits_cmp(x, y)
        case B1{y}: cmp_step(bits_cmp(x, y), LT{})
    case B1{x}:
      match b:
        case BZ{}: GT{}
        case B0{y}: cmp_step(bits_cmp(x, y), GT{})
        case B1{y}: bits_cmp(x, y)
def bits_lt(a: Bits, b: Bits) -> Bool:
  Cmp.is_lt(bits_cmp(a, b))
def fits_u64(n: Nat) -> Bool:
  bits_lt(nat_to_bits(n), pow2_bits(64n))

type BitOp is Data:
  BAnd{}
  BOr{}
  BXor{}
def bit_apply(op: BitOp, a: Bool, b: Bool) -> Bool:
  match op:
    case BAnd{}: Bool.and(a, b)
    case BOr{}: Bool.or(a, b)
    case BXor{}: Bool.xor(a, b)
def odd(n: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+0n: True{}
    case 2n+p: odd(p)
def half(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+0n: 0n
    case 2n+p: 1n+half(p)
def bit_cons(b: Bool, r: Nat) -> Nat:
  match b:
    case True{}: 1n+Nat.double(r)
    case False{}: Nat.double(r)
def bit_go(k: Nat, +op: BitOp, +a: Nat, +b: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n+kp: bit_cons(bit_apply(op, odd(a), odd(b)), bit_go(kp, op, half(a), half(b)))
def bit_and(+a: Nat, +b: Nat) -> Nat:
  bit_go(Nat.max(a, b), BAnd{}, a, b)
def bit_or(+a: Nat, +b: Nat) -> Nat:
  bit_go(Nat.max(a, b), BOr{}, a, b)
def bit_xor(+a: Nat, +b: Nat) -> Nat:
  bit_go(Nat.max(a, b), BXor{}, a, b)

# --- TABLE ---
# Hardened operational semantics (spliced after per-crate table).
type Bind is Data:
  Bind{k: String, v: Val}
def only0(xs: List<&2, Val>, v: Val) -> Val:
  match xs:
    case Nil{}: v
    case _: Bad{}
def strict(v: Val, k: Val -> Val) -> Val:
  match v:
    case Bad{}: Bad{}
    case Ok{t, x}: k(Ok{t, x})
def digits_go(s: String, acc: Nat) -> Maybe<&2, Nat>:
  match s:
    case SNil{}: Some{acc}
    case SCon{Chr{+u}, r}:
      Bool.pick(Maybe<&2, Nat>, Char.is_digit(Chr{u}), digits_go(r, Nat.add(Nat.mul(acc, 10n), Nat.sub(U32.to_nat(u), 48n))), None{})
def parse_num(+s: String) -> Val:
  Bool.pick(Val, is_number(s),
    Bool.pick(Val, Nat.is_le(String.length(s), 5n),
      Maybe.default(&2, Val, Maybe.map(&2, Nat, Val, n => Ok{Num{}, n}, digits_go(s, 0n)), Bad{}),
      Maybe.default(&2, Val, Maybe.map(&2, Bits, Val, b => Ok{Big{}, b}, dec_to_bits(s)), Bad{})),
    Bad{})
def pick_val(b: Bool, t: Unit -> Val, f: Unit -> Val) -> Val:
  match b:
    case True{}: t(Unit{})
    case False{}: f(Unit{})
def pick_mb(-A: Data, b: Bool, t: Unit -> Maybe<&2, A>, f: Unit -> Maybe<&2, A>) -> Maybe<&2, A>:
  match b:
    case True{}: t(Unit{})
    case False{}: f(Unit{})
def look(env: List<&2, Bind>, +s: String, +xs: List<&2, Val>) -> Val:
  match env:
    case Nil{}: name(s, xs)
    case Bind{k, v} <> r: pick_val(String.eq(k, s), _ => only0(xs, v), _ => look(r, s, xs))
def bind_step(+k: String, v: Val, m: Maybe<&2, List<&2, Bind>>) -> Maybe<&2, List<&2, Bind>>:
  Maybe.map(&2, List<&2, Bind>, List<&2, Bind>, +e => Bool.pick(List<&2, Bind>, String.eq(k, "_"), e, Bind{k, v} <> e), m)
def bind(ks: List<&2, String>, vs: List<&2, Val>, env: List<&2, Bind>) -> Maybe<&2, List<&2, Bind>>:
  match ks vs:
    case Nil{} Nil{}: Some{env}
    case +k <> r v <> q: bind_step(k, v, bind(r, q, env))
    case _ _: None{}

type EvalMode is Data:
  EvExpr{xs: List<&2, Val>}
  EvArms{scrut: Maybe<&2, Open>}

def run_arm_match(m: Maybe<&2, List<&2, Bind>>, hit: List<&2, Bind> -> Val) -> Val:
  match m:
    case None{}: Bad{}
    case Some{e}: hit(e)
def eval_m(t: T, +env: List<&2, Bind>, +mode: EvalMode) -> Val:
  match t mode:
    case Nm{s} EvExpr{xs}: look(env, s, xs)
    case Nu{s} EvExpr{xs}: only0(xs, parse_num(s))
    case Ap{f, x} EvExpr{xs}: strict(eval_m(x, env, EvExpr{Nil{}}), vx => eval_m(f, env, EvExpr{vx <> xs}))
    case ApNl{f, x} EvExpr{xs}: strict(eval_m(x, env, EvExpr{Nil{}}), vx => eval_m(f, env, EvExpr{vx <> xs}))
    case Pa{u} EvExpr{xs}: eval_m(u, env, EvExpr{xs})
    case Op{o, x, y} EvExpr{xs}: only0(xs, op(o, eval_m(x, env, EvExpr{Nil{}}), eval_m(y, env, EvExpr{Nil{}})))
    case Le{v, _, x, u} EvExpr{xs}: strict(eval_m(x, env, EvExpr{Nil{}}), vx => eval_m(u, Bind{v, vx} <> env, EvExpr{xs}))
    case El{x, arms} EvExpr{xs}: only0(xs, eval_m(arms, env, EvArms{open(eval_m(x, env, EvExpr{Nil{}}))}))
    case Ar{c, vs, u, next} EvArms{Some{Open{+d, +fs}}}:
      pick_val(String.eq(c, d),
        _ => run_arm_match(bind(vs, fs, env), e => eval_m(u, e, EvExpr{Nil{}})),
        _ => eval_m(next, env, EvArms{Some{Open{d, fs}}}))
    case _ _: Bad{}
def eval(t: T, +env: List<&2, Bind>, +xs: List<&2, Val>) -> Val:
  eval_m(t, env, EvExpr{xs})

type Mode is Data:
  One{v: Val}
  Many{c: String, fs: List<&2, Val>}

def spine(m: Mode) -> Maybe<&2, Mode>:
  match m:
    case One{v}: Maybe.map(&2, Open, Mode, \{Open: c => fs => Many{c, List.reverse(&2, Val, fs)}}, open(v))
    case Many{c, fs}: Some{Many{c, fs}}
def last(m: Maybe<&2, Mode>, k: String -> Val -> List<&2, Val> -> Maybe<&2, List<&2, Bind>>) -> Maybe<&2, List<&2, Bind>>:
  match m:
    case Some{Many{c, Con{v, r}}}: k(c, v, r)
    case _: None{}
def same(s: String, m: Maybe<&2, Mode>, env: Maybe<&2, List<&2, Bind>>) -> Maybe<&2, List<&2, Bind>>:
  match m:
    case Some{Many{c, Nil{}}}: Bool.pick(Maybe<&2, List<&2, Bind>>, String.eq(s, c), env, None{})
    case _: None{}
def fit_name(+s: String, m: Mode, +e: List<&2, Bind>) -> Maybe<&2, List<&2, Bind>>:
  match m:
    case One{+v}: pick_mb(List<&2, Bind>, is_constructor(s), _ => same(s, spine(One{v}), Some{e}), _ => Some{Bool.pick(List<&2, Bind>, String.eq(s, "_"), e, Bind{s, v} <> e)})
    case Many{c, fs}: same(s, Some{Many{c, fs}}, Some{e})
def fit(p: T, m: Mode, env: Maybe<&2, List<&2, Bind>>) -> Maybe<&2, List<&2, Bind>>:
  match p env:
    case _ None{}: None{}
    case Pa{q} Some{e}: fit(q, m, Some{e})
    case Nm{s} Some{e}: fit_name(s, m, e)
    case Ap{f, x} Some{e}: last(spine(m), c => v => r => fit(f, Many{c, r}, fit(x, One{v}, Some{e})))
    case _ Some{_}: None{}
def decided_pat(p: T, +in_app: Bool) -> Bool:
  match p in_app:
    case Pa{q} b: decided_pat(q, b)
    case Nm{+s} False{}: Bool.pick(Bool, str_in(s, ["true", "false", "zero", "suc", "None", "Some", "[]"]), is_constructor(s), True{})
    case Nm{s} True{}: is_constructor(s)
    case Ap{f, x} _: Bool.and(decided_pat(f, True{}), decided_pat(x, False{}))
    case _ _: False{}
def decided(l: T) -> Bool:
  match l:
    case Pa{q}: decided(q)
    case Nm{_}: True{}
    case Ap{f, x}: Bool.and(decided(f), decided_pat(x, False{}))
    case _: False{}
def run_go(env: Maybe<&2, List<&2, Bind>>, r: T, other: Unit -> Val) -> Val:
  match env:
    case None{}: other(Unit{})
    case Some{e}: eval(r, e, Nil{})
def run_chk(ok: Bool, hit: Unit -> Val) -> Val:
  match ok:
    case False{}: Bad{}
    case True{}: hit(Unit{})
def run(es: List<&2, Eq>, +c: String, +fs: List<&2, Val>) -> Val:
  match es:
    case Nil{}: Bad{}
    case Eq{+l, r} <> rest: run_chk(decided(l), _ => run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run(rest, c, fs)))
def constructors_known(cs: List<&2, String>) -> Bool:
  List.all(&2, String, s => is_constructor(s), cs)
def open_name(m: Maybe<&2, Open>) -> String:
  Maybe.default(&2, String, Maybe.map(&2, Open, String, \{Open: c => _ => c}, m), "")
def apply_open(m: Maybe<&2, Open>) -> Val:
  Maybe.default(&2, Val, Maybe.map(&2, Open, Val, \{Open: c => fs => name(c, fs)}, m), Bad{})
