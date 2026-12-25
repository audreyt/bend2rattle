# A contract says nothing about an input that its guard rules out. So a guard may ask only
# that a sum or a product that the function computes stays below 2^64, and that a call meets
# the guard of its own function, each in the branch where the function does it.

type Sb is Data:
  Sb{v: String, t: T}
type Look is Data:
  Here{}
  Arm{c: String, xs: List<&2, T>, hole: T}
  Each{x: T}
type Did is Data:
  Does{t: T}
  Picks{c: T, a: T, b: T, env: List<&2, Sb>, dead: Bool}
  Opens{x: T, arms: T, env: List<&2, Sb>, dead: Bool}
type DeadAllow is Data:
  DeadAllow{fn: String, ops: List<&2, String>}
type Known is Data:
  Known{c: String, xs: List<&2, T>}

def t_eq(a: T, b: T) -> Bool:
  match a b:
    case Nm{s} Nm{r}: String.eq(s, r)
    case Nu{s} Nu{r}: String.eq(s, r)
    case Ap{f, x} Ap{g, y}: Bool.and(t_eq(f, g), t_eq(x, y))
    case Pa{x} Pa{y}: t_eq(x, y)
    case Op{o, x, y} Op{p, z, w}: Bool.and(String.eq(o, p), Bool.and(t_eq(x, z), t_eq(y, w)))
    case Le{v, _, x, t} Le{w, _, y, u}: Bool.and(String.eq(v, w), Bool.and(t_eq(x, y), t_eq(t, u)))
    case El{x, t} El{y, u}: Bool.and(t_eq(x, y), t_eq(t, u))
    case Ar{c, _, t, n} Ar{d, _, u, m}: Bool.and(String.eq(c, d), Bool.and(t_eq(t, u), t_eq(n, m)))
    case No{} No{}: True{}
    case _ _: False{}

def flat(t: T) -> T:
  match t:
    case Pa{u}: flat(u)
    case Ap{f, x}: Ap{flat(f), flat(x)}
    case ApNl{f, x}: Ap{flat(f), flat(x)}
    case Op{o, x, y}: Op{o, flat(x), flat(y)}
    case Le{v, ty, x, u}: Le{v, ty, flat(x), flat(u)}
    case El{x, arms}: El{flat(x), flat(arms)}
    case Ar{c, vs, u, n}: Ar{c, vs, flat(u), flat(n)}
    case u: u

# --- A term without lets. An arm has fields of its scrutinee for its variables. ---

def sb_look(env: List<&2, Sb>, +s: String) -> T:
  match env:
    case Nil{}: Nm{s}
    case Sb{v, t} <> r: Bool.pick(T, String.eq(v, s), t, sb_look(r, s))
def sb_bind(vs: List<&2, String>, xs: List<&2, T>, +hole: T, env: List<&2, Sb>) -> List<&2, Sb>:
  match vs xs:
    case Nil{} _: env
    case v <> r Nil{}: Sb{v, hole} <> sb_bind(r, Nil{}, Pa{hole}, env)
    case v <> r x <> q: Sb{v, x} <> sb_bind(r, q, hole, env)
def field(c: String, x: T) -> T:
  Le{c, None{}, x, No{}}
def known(t: T, xs: List<&2, T>) -> Maybe<&2, Known>:
  match t:
    case Nm{+s}: Bool.pick(Maybe<&2, Known>, is_constructor(s), Some{Known{s, xs}}, None{})
    case Ap{f, x}: known(f, x <> xs)
    case _: None{}
def opened(-A: Data, m: Maybe<&2, Known>, yes: String -> List<&2, T> -> A, no: Unit -> A) -> A:
  match m:
    case None{}: no(Unit{})
    case Some{Known{c, xs}}: yes(c, xs)
def pick_t(b: Bool, t: Unit -> T, f: Unit -> T) -> T:
  match b:
    case True{}: t(Unit{})
    case False{}: f(Unit{})
def plain(t: T, +env: List<&2, Sb>, look: Look) -> T:
  match t look:
    case Nm{s} Here{}: sb_look(env, s)
    case Nu{s} Here{}: Nu{s}
    case Ap{f, x} Here{}: Ap{plain(f, env, Here{}), plain(x, env, Here{})}
    case Op{o, x, y} Here{}: Op{o, plain(x, env, Here{}), plain(y, env, Here{})}
    case Le{v, _, x, u} Here{}: plain(u, Sb{v, plain(x, env, Here{})} <> env, Here{})
    case El{x, +arms} Here{}:
      +px = plain(x, env, Here{})
      opened(T, known(px, []), c => xs => plain(arms, env, Arm{c, xs, No{}}), _ => El{px, plain(arms, env, Each{px})})
    case Ar{+c, +vs, +u, +n} Arm{+d, +xs, +hole}:
      pick_t(String.eq(c, d), _ => plain(u, sb_bind(vs, xs, hole, env), Here{}), _ => plain(n, env, Arm{d, xs, hole}))
    case Ar{+c, vs, u, n} Each{+x}: Ar{c, [], plain(u, sb_bind(vs, [], field(c, x), env), Here{}), plain(n, env, Each{x})}
    case _ _: No{}

# --- What a body computes in any case, so not what is in a branch ---

def head(t: T) -> String:
  match t:
    case Nm{s}: s
    case Ap{f, _}: head(f)
    case _: ""
def dead_ops(ds: List<&2, DeadAllow>, +f: String) -> List<&2, String>:
  match ds:
    case Nil{}: []
    case DeadAllow{name, ops} <> r: Bool.pick(List<&2, String>, String.eq(name, f), ops, dead_ops(r, f))
def dead_nonempty(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: False{}
    case _ <> _: True{}
def dead_ok(in_dead: Bool, dead: List<&2, String>, t: T) -> Bool:
  match in_dead:
    case False{}: True{}
    case True{}:
      match t:
        case Op{o, _, _}: str_in(o, dead)
        case u: str_in(head(u), dead)
def add_did(in_dead: Bool, dead: List<&2, String>, +t: T, +acc: List<&2, Did>) -> List<&2, Did>:
  Bool.pick(List<&2, Did>, dead_ok(in_dead, dead, t), Does{t} <> acc, acc)
def choice(f: T) -> Bool:
  match f:
    case Ap{Nm{s}, c}: String.eq(s, "cond")
    case Ap{Ap{Nm{s}, c}, a}: String.eq(s, "cond")
    case _: False{}
def does(+f: T, +x: T, +env: List<&2, Sb>, +in_dead: Bool, +dead: List<&2, String>, +acc: List<&2, Did>) -> List<&2, Did>:
  match f:
    case Nm{+s}:
      +rest = Bool.pick(List<&2, Did>, String.eq(s, "suc"), add_did(in_dead, dead, Op{"+", plain(x, env, Here{}), Nu{"1"}}, acc), acc)
      add_did(in_dead, dead, plain(Ap{Nm{s}, x}, env, Here{}), rest)
    case Ap{Ap{Nm{+s}, +c}, +a}:
      Bool.pick(List<&2, Did>, String.eq(s, "cond"),
        Picks{plain(c, env, Here{}), a, x, env, in_dead} <> acc,
        add_did(in_dead, dead, plain(Ap{Ap{Ap{Nm{s}, c}, a}, x}, env, Here{}), acc))
    case +g: add_did(in_dead, dead, plain(Ap{g, x}, env, Here{}), acc)
def pick_did(b: Bool, t: Unit -> List<&2, Did>, f: Unit -> List<&2, Did>) -> List<&2, Did>:
  match b:
    case True{}: t(Unit{})
    case False{}: f(Unit{})
def uses_var(t: T, +v: String) -> Bool:
  match t:
    case Nm{s}: String.eq(v, s)
    case Pa{u}: uses_var(u, v)
    case Ap{f, x}: Bool.or(uses_var(f, v), uses_var(x, v))
    case ApNl{f, x}: Bool.or(uses_var(f, v), uses_var(x, v))
    case Op{_, x, y}: Bool.or(uses_var(x, v), uses_var(y, v))
    case Le{+w, _, x, +u}:
      Bool.or(
        Bool.and(uses_var(u, w), uses_var(x, v)),
        Bool.and(Bool.not(String.eq(v, w)), uses_var(u, v)))
    case El{x, arms}: Bool.or(uses_var(x, v), uses_var(arms, v))
    case Ar{_, vs, u, n}: Bool.or(Bool.and(Bool.not(str_in(v, vs)), uses_var(u, v)), uses_var(n, v))
    case _: False{}
def found(t: T, +env: List<&2, Sb>, look: Look, +in_dead: Bool, +dead: List<&2, String>, +acc: List<&2, Did>) -> List<&2, Did>:
  match t look:
    case Nm{s} Here{}: add_did(in_dead, dead, sb_look(env, s), acc)
    case Ap{+f, +x} Here{}: does(f, x, env, in_dead, dead, found(f, env, Here{}, in_dead, dead, pick_did(choice(f), _ => acc, _ => found(x, env, Here{}, in_dead, dead, acc))))
    case Op{+o, +x, +y} Here{}: add_did(in_dead, dead, plain(Op{o, x, y}, env, Here{}), found(x, env, Here{}, in_dead, dead, found(y, env, Here{}, in_dead, dead, acc)))
    case Le{+v, _, +x, +u} Here{}:
      pick_did(uses_var(u, v),
        _ => found(x, env, Here{}, in_dead, dead, found(u, Sb{v, plain(x, env, Here{})} <> env, Here{}, in_dead, dead, acc)),
        _ => pick_did(dead_nonempty(dead),
          _ => found(x, env, Here{}, True{}, dead, found(u, Sb{v, plain(x, env, Here{})} <> env, Here{}, in_dead, dead, acc)),
          _ => found(u, env, Here{}, in_dead, dead, acc)))
    case El{+x, +arms} Here{}:
      +px = plain(x, env, Here{})
      found(x, env, Here{}, in_dead, dead, opened(List<&2, Did>, known(px, []), c => xs => found(arms, env, Arm{c, xs, No{}}, in_dead, dead, acc), _ => Opens{px, arms, env, in_dead} <> acc))
    case Ar{c, +vs, +u, +n} Arm{+d, +xs, +hole}:
      pick_did(String.eq(c, d), _ => found(u, sb_bind(vs, xs, hole, env), Here{}, in_dead, dead, acc), _ => found(n, env, Arm{d, xs, hole}, in_dead, dead, acc))
    case _ _: acc

# --- Does the guard ask only for that? ---

def in_did(did: List<&2, Did>, +t: T) -> Bool:
  match did:
    case Nil{}: False{}
    case Does{u} <> r: Bool.or(t_eq(t, u), in_did(r, t))
    case _ <> r: in_did(r, t)
def picked(did: List<&2, Did>, +c: T, +yes: Bool, +dead: List<&2, String>) -> List<&2, Did>:
  match did:
    case Nil{}: []
    case Picks{d, a, b, env, ddead} <> r:
      +rest = picked(r, c, yes, dead)
      Bool.pick(List<&2, Did>, t_eq(c, d), found(Bool.pick(T, yes, a, b), env, Here{}, ddead, dead, rest), rest)
    case _ <> r: picked(r, c, yes, dead)
def opens(did: List<&2, Did>, +x: T) -> List<&2, Did>:
  match did:
    case Nil{}: []
    case Opens{+y, arms, env, ddead} <> r:
      +rest = opens(r, x)
      Bool.pick(List<&2, Did>, t_eq(x, y), Opens{y, arms, env, ddead} <> rest, rest)
    case _ <> r: opens(r, x)
def in_arm(did: List<&2, Did>, +c: String, +dead: List<&2, String>) -> List<&2, Did>:
  match did:
    case Nil{}: []
    case Opens{x, arms, env, ddead} <> r: found(arms, env, Arm{c, [], field(c, x)}, ddead, dead, in_arm(r, c, dead))
    case _ <> r: in_arm(r, c, dead)
def fits_heres(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c0, SCon{c1, SCon{c2, SCon{c3, SCon{c4, r}}}}}:
      Bool.and(Char.is_eq(c0, '_'), Bool.and(Char.is_eq(c1, 'h'), Bool.and(Char.is_eq(c2, 'e'), Bool.and(Char.is_eq(c3, 'r'), Bool.and(Char.is_eq(c4, 'e'), fits_heres(r))))))
    case _: False{}
def fits_tail(s: String) -> Bool:
  match s:
    case SCon{c0, SCon{c1, SCon{c2, SCon{c3, SCon{c4, r}}}}}:
      Bool.and(Char.is_eq(c0, '_'), Bool.and(Char.is_eq(c1, 'f'), Bool.and(Char.is_eq(c2, 'i'), Bool.and(Char.is_eq(c3, 't'), Bool.and(Char.is_eq(c4, 's'), fits_heres(r))))))
    case _: False{}
def dec_digit(+c: Char) -> Nat:
  Bool.pick(Nat, Char.is_eq(c, '1'), 1n,
  Bool.pick(Nat, Char.is_eq(c, '2'), 2n,
  Bool.pick(Nat, Char.is_eq(c, '3'), 3n,
  Bool.pick(Nat, Char.is_eq(c, '4'), 4n,
  Bool.pick(Nat, Char.is_eq(c, '5'), 5n,
  Bool.pick(Nat, Char.is_eq(c, '6'), 6n,
  Bool.pick(Nat, Char.is_eq(c, '7'), 7n,
  Bool.pick(Nat, Char.is_eq(c, '8'), 8n,
  Bool.pick(Nat, Char.is_eq(c, '9'), 9n, 0n)))))))))
def dec_cons(+d: Nat, r: List<&2, Nat>) -> List<&2, Nat>:
  match r:
    case Nil{}: Bool.pick(List<&2, Nat>, Nat.is_eq(d, 0n), Nil{}, [d])
    case x <> xs: d <> (x <> xs)
def dec_str(s: String, acc: List<&2, Nat>) -> List<&2, Nat>:
  match s:
    case SNil{}: acc
    case SCon{c, r}: dec_str(r, dec_cons(dec_digit(c), acc))
def dec_u64_lim() -> List<&2, Nat>:
  [6n, 1n, 6n, 1n, 5n, 5n, 9n, 0n, 7n, 3n, 7n, 0n, 4n, 4n, 7n, 6n, 4n, 4n, 8n, 1n]
def dec_lt_go(a: List<&2, Nat>, b: List<&2, Nat>, acc: Bool) -> Bool:
  match a b:
    case Nil{} Nil{}: acc
    case Nil{} _ <> _: True{}
    case _ <> _ Nil{}: False{}
    case +x <> r +y <> q: dec_lt_go(r, q, Bool.pick(Bool, Nat.is_eq(x, y), acc, Nat.is_lt(x, y)))
def dec_lt_u64(a: List<&2, Nat>) -> Bool:
  dec_lt_go(a, dec_u64_lim(), False{})
def dec_add(a: List<&2, Nat>, b: List<&2, Nat>, +carry: Nat) -> List<&2, Nat>:
  match a b:
    case Nil{} Nil{}: Bool.pick(List<&2, Nat>, Nat.is_eq(carry, 0n), Nil{}, [carry])
    case x <> r Nil{}:
      +s = Nat.add(x, carry)
      +over = Nat.is_ge(s, 10n)
      dec_cons(Bool.pick(Nat, over, Nat.sub(s, 10n), s), dec_add(r, Nil{}, Bool.pick(Nat, over, 1n, 0n)))
    case Nil{} y <> q:
      +s = Nat.add(y, carry)
      +over = Nat.is_ge(s, 10n)
      dec_cons(Bool.pick(Nat, over, Nat.sub(s, 10n), s), dec_add(Nil{}, q, Bool.pick(Nat, over, 1n, 0n)))
    case x <> r y <> q:
      +s = Nat.add(Nat.add(x, y), carry)
      +over = Nat.is_ge(s, 10n)
      dec_cons(Bool.pick(Nat, over, Nat.sub(s, 10n), s), dec_add(r, q, Bool.pick(Nat, over, 1n, 0n)))
def dec_mul_d(a: List<&2, Nat>, +d: Nat, +carry: Nat) -> List<&2, Nat>:
  match a:
    case Nil{}: Bool.pick(List<&2, Nat>, Nat.is_eq(carry, 0n), Nil{}, [carry])
    case x <> r:
      +p = Nat.add(Nat.mul(x, d), carry)
      +q = Nat.div(p, 10n)
      dec_cons(Nat.sub(p, Nat.mul(q, 10n)), dec_mul_d(r, d, q))
def dec_mul(a: List<&2, Nat>, +b: List<&2, Nat>) -> List<&2, Nat>:
  match a:
    case Nil{}: Nil{}
    case +d <> r:
      +tail = dec_mul(r, b)
      +hi = Bool.pick(List<&2, Nat>, dec_lt_u64(tail), dec_cons(0n, tail), dec_u64_lim())
      Bool.pick(List<&2, Nat>, Nat.is_eq(d, 0n), hi, dec_add(dec_mul_d(b, d, 0n), hi, 0n))
def min_dec(t: T) -> List<&2, Nat>:
  match t:
    case Nu{s}: dec_str(s, Nil{})
    case Pa{u}: min_dec(u)
    case Ap{Nm{s}, x}: Bool.pick(List<&2, Nat>, String.eq(s, "suc"), dec_add(min_dec(x), [1n], 0n), Nil{})
    case Op{+o, x, y}:
      +a = min_dec(x)
      +b = min_dec(y)
      Bool.pick(List<&2, Nat>, String.eq(o, "+"), dec_add(a, b, 0n),
        Bool.pick(List<&2, Nat>, String.eq(o, "*"), dec_mul(a, b), Nil{}))
    case _: Nil{}
def nums_lt_u64(t: T) -> Bool:
  match t:
    case Nu{s}: dec_lt_u64(dec_str(s, Nil{}))
    case Pa{u}: nums_lt_u64(u)
    case Ap{f, x}: Bool.and(nums_lt_u64(f), nums_lt_u64(x))
    case ApNl{f, x}: Bool.and(nums_lt_u64(f), nums_lt_u64(x))
    case Op{_, x, y}: Bool.and(nums_lt_u64(x), nums_lt_u64(y))
    case Le{_, _, x, u}: Bool.and(nums_lt_u64(x), nums_lt_u64(u))
    case El{x, arms}: Bool.and(nums_lt_u64(x), nums_lt_u64(arms))
    case Ar{_, _, u, n}: Bool.and(nums_lt_u64(u), nums_lt_u64(n))
    case _: True{}
def u64_plausible(+s: T) -> Bool:
  Bool.and(nums_lt_u64(s), dec_lt_u64(min_dec(s)))
def owner_go(s: String) -> Maybe<&2, String>:
  match s:
    case SNil{}: None{}
    case SCon{+c, +r}: Bool.pick(Maybe<&2, String>, fits_tail(SCon{c, r}), Some{""}, Maybe.map(&2, String, String, x => SCon{c, x}, owner_go(r)))
def owner(s: String) -> String:
  Maybe.default(&2, String, owner_go(s), "")
def of_owner(t: T) -> T:
  match t:
    case Nm{s}: Nm{owner(s)}
    case Ap{f, x}: Ap{of_owner(f), x}
    case x: x
def grows(t: T) -> Bool:
  match t:
    case Op{o, _, _}: str_in(o, ["+", "*"])
    case _: False{}
def call_met(+t: T, +did: List<&2, Did>, guards: List<&2, String>) -> Bool:
  Bool.and(str_in(head(t), guards), in_did(did, of_owner(t)))
def met(t: T, +did: List<&2, Did>, +guards: List<&2, String>) -> Bool:
  match t:
    case Ap{Ap{Nm{+f}, +s}, Nu{+n}}:
      Bool.pick(Bool, String.eq(f, "ltb"), Bool.and(String.eq(n, "18446744073709551616"), Bool.and(grows(s), Bool.and(u64_plausible(s), in_did(did, s)))), call_met(Ap{Ap{Nm{f}, s}, Nu{n}}, did, guards))
    case +g: call_met(g, did, guards)
def asks(t: T, +env: List<&2, Sb>, look: Look, +did: List<&2, Did>, +guards: List<&2, String>, +dead: List<&2, String>) -> Bool:
  match t look:
    case Nm{+s} Here{}: Bool.or(str_in(s, ["true", "false"]), met(sb_look(env, s), did, guards))
    case Le{v, _, x, u} Here{}: asks(u, Sb{v, plain(x, env, Here{})} <> env, Here{}, did, guards, dead)
    case Op{o, x, y} Here{}: Bool.and(String.eq(o, "&&"), Bool.and(asks(x, env, Here{}, did, guards, dead), asks(y, env, Here{}, did, guards, dead)))
    case Ap{Ap{Ap{Nm{+f}, +c}, +a}, +b} Here{}:
      +pc = plain(c, env, Here{})
      Bool.pick(Bool, String.eq(f, "cond"),
        Bool.and(asks(a, env, Here{}, picked(did, pc, True{}, dead), guards, dead), asks(b, env, Here{}, picked(did, pc, False{}, dead), guards, dead)),
        met(plain(Ap{Ap{Ap{Nm{f}, c}, a}, b}, env, Here{}), did, guards))
    case Ap{f, x} Here{}: met(plain(Ap{f, x}, env, Here{}), did, guards)
    case El{x, +arms} Here{}:
      +px = plain(x, env, Here{})
      opened(Bool, known(px, []), c => xs => asks(arms, env, Arm{c, xs, No{}}, did, guards, dead), _ => asks(arms, env, Each{px}, opens(did, px), guards, dead))
    case Ar{c, +vs, +u, +n} Arm{+d, +xs, +hole}:
      Bool.pick(Bool, String.eq(c, d), asks(u, sb_bind(vs, xs, hole, env), Here{}, did, guards, dead), asks(n, env, Arm{d, xs, hole}, did, guards, dead))
    case Ar{+c, vs, u, n} Each{+x}:
      Bool.and(asks(u, sb_bind(vs, [], field(c, x), env), Here{}, in_arm(did, c, dead), guards, dead), asks(n, env, Each{x}, did, guards, dead))
    case No{} Each{_}: True{}
    case _ _: False{}

# --- The equations of a guard and of its function that have an input in common ---

def bare(l: T) -> T:
  match l:
    case Ap{f, x}: Ap{bare(f), x}
    case _: Nu{""}
def meet(p: T, q: T) -> T:
  match p q:
    case Nu{a} Nu{b}: Nu{a}
    case Ap{f, x} Ap{g, y}: Ap{meet(f, g), meet(x, y)}
    case Nm{+s} Nm{+r}: Bool.pick(T, is_constructor(s), Bool.pick(T, Bool.or(String.eq(s, r), Bool.not(is_constructor(r))), Nm{s}, No{}), Nm{r})
    case Nm{s} +q: Bool.pick(T, is_constructor(s), No{}, q)
    case +p Nm{s}: Bool.pick(T, is_constructor(s), No{}, p)
    case _ _: No{}
def meets(t: T) -> Bool:
  match t:
    case No{}: False{}
    case Ap{f, x}: Bool.and(meets(f), meets(x))
    case _: True{}
def inputs(t: T, +hole: T) -> T:
  match t:
    case Nm{+s}: Bool.pick(T, is_constructor(s), Nm{s}, hole)
    case Ap{f, x}: Ap{inputs(f, Op{"<", hole, No{}}), inputs(x, Op{">", hole, No{}})}
    case x: x
def named(p: T, t: T, +env: List<&2, Sb>) -> List<&2, Sb>:
  match p t:
    case Nm{+s} +t: Bool.pick(List<&2, Sb>, is_constructor(s), env, Sb{s, t} <> env)
    case Ap{f, x} Ap{g, y}: named(f, g, named(x, y, env))
    case _ _: env
def pair_ok(+l: T, g: T, +m: T, b: T, +guards: List<&2, String>, +dead: List<&2, String>) -> Bool:
  +both = meet(l, m)
  +t = inputs(both, Nu{"#"})
  Bool.or(Bool.not(meets(both)), asks(g, named(l, t, []), Here{}, found(b, named(m, t, []), Here{}, False{}, dead, []), guards, dead))
def eq_ok(g: Eq, +m: T, b: T, +guards: List<&2, String>, +dead: List<&2, String>) -> Bool:
  match g:
    case Eq{l, t}: pair_ok(bare(flat(l)), flat(t), m, b, guards, dead)
def rows_ok(+g: Eq, es: List<&2, Eq>, +guards: List<&2, String>, +dead: List<&2, String>) -> Bool:
  match es:
    case Nil{}: True{}
    case Eq{m, b} <> r: Bool.and(eq_ok(g, bare(flat(m)), flat(b), guards, dead), rows_ok(g, r, guards, dead))
def eqs_ok(gs: List<&2, Eq>, +es: List<&2, Eq>, +guards: List<&2, String>, +dead: List<&2, String>) -> Bool:
  match gs:
    case Nil{}: True{}
    case +g <> r: Bool.and(rows_ok(g, es, guards, dead), eqs_ok(r, es, guards, dead))
def same_inputs(gs: List<&2, String>, fs: List<&2, String>) -> Bool:
  match gs fs:
    case Con{g, Nil{}} Con{f, Nil{}}: String.eq(g, "Bool")
    case Con{g, r} Con{f, q}: Bool.and(String.eq(g, f), same_inputs(r, q))
    case _ _: False{}
def inputs_ok(gs: Maybe<&2, List<&2, String>>, fs: Maybe<&2, List<&2, String>>) -> Bool:
  match gs fs:
    case Some{a} Some{b}: same_inputs(a, b)
    case _ _: False{}
def guard_ok(+sf: SpecFile, +name: String, +guards: List<&2, String>, +allowed: List<&2, DeadAllow>) -> Bool:
  +f = owner(name)
  Bool.and(inputs_ok(def_sig(sf, name), def_sig(sf, f)), eqs_ok(def_eqs(sf, name), def_eqs(sf, f), guards, dead_ops(allowed, f)))
def guards_of(ds: List<&2, DefDecl>, +defs: List<&2, String>, +functions: List<&2, String>) -> List<&2, String>:
  match ds:
    case Nil{}: []
    case DefDecl{_, +name, _, _} <> r:
      +rest = guards_of(r, defs, functions)
      Bool.pick(List<&2, String>, Bool.and(str_in(owner(name), defs), Bool.not(str_in(name, functions))), name <> rest, rest)
def all_guards_ok(names: List<&2, String>, +sf: SpecFile, +guards: List<&2, String>, +allowed: List<&2, DeadAllow>) -> Bool:
  match names:
    case Nil{}: True{}
    case name <> r: Bool.and(guard_ok(sf, name, guards, allowed), all_guards_ok(r, sf, guards, allowed))
def guard_owners(names: List<&2, String>) -> List<&2, String>:
  match names:
    case Nil{}: []
    case name <> r: owner(name) <> guard_owners(r)
def guards_ok_dead(+sf: SpecFile, functions: List<&2, String>, required: List<&2, String>, +allowed: List<&2, DeadAllow>) -> Bool:
  +guards = guards_of(file_defs(sf), all_def_names(file_defs(sf)), functions)
  Bool.and(no_dups(guard_owners(guards)), Bool.and(all_str_in(required, guards), all_guards_ok(guards, sf, guards, allowed)))
def guards_ok(+sf: SpecFile, functions: List<&2, String>, required: List<&2, String>) -> Bool:
  guards_ok_dead(sf, functions, required, [])

# --- A guard may be false only where the types leave no input ---
# no_false gives such an answer no value. For each guard that rules_out names, the proof file
# shows that it still has one for the inputs of the original function.

def no_false(t: T) -> T:
  match t:
    case Nm{+s}: pick_t(String.eq(s, "false"), _ => No{}, _ => Nm{s})
    case Pa{u}: Pa{no_false(u)}
    case Op{+o, +x, +y}: pick_t(String.eq(o, "&&"), _ => Op{o, no_false(x), no_false(y)}, _ => Op{o, x, y})
    case Le{v, ty, x, u}: Le{v, ty, x, no_false(u)}
    case El{x, arms}: El{x, no_false(arms)}
    case Ar{c, vs, u, n}: Ar{c, vs, no_false(u), no_false(n)}
    case Ap{+f, +x}: pick_t(String.eq(head(flat(f)), "cond"), _ => Ap{no_false(f), no_false(x)}, _ => Ap{f, x})
    case ApNl{+f, +x}: pick_t(String.eq(head(flat(f)), "cond"), _ => ApNl{no_false(f), no_false(x)}, _ => ApNl{f, x})
    case u: u
def no_false_eqs(es: List<&2, Eq>) -> List<&2, Eq>:
  match es:
    case Nil{}: []
    case Eq{l, r} <> q: Eq{l, no_false(r)} <> no_false_eqs(q)
def loses(es: List<&2, Eq>) -> Bool:
  match es:
    case Nil{}: False{}
    case Eq{_, +r} <> q: Bool.or(Bool.not(t_eq(flat(r), flat(no_false(r)))), loses(q))
def rules_out_go(names: List<&2, String>, +sf: SpecFile) -> List<&2, String>:
  match names:
    case Nil{}: []
    case +name <> r:
      +rest = rules_out_go(r, sf)
      Bool.pick(List<&2, String>, loses(def_eqs(sf, name)), name <> rest, rest)
def rules_out(+sf: SpecFile, functions: List<&2, String>) -> List<&2, String>:
  rules_out_go(guards_of(file_defs(sf), all_def_names(file_defs(sf)), functions), sf)
