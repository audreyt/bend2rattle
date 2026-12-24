# One-tree trusted core for verifying `src/laws.rt` against `LAWS.bend`.
#
# One syntax tree on each side prints the exact text (`show_rt`, `show_bend`),
# proves the text parses back as that same tree (`rt_reads`, `bend_reads`),
# and defines the proposition (`says_rt`, `says_bend`) parameterized by an
# abstract function table `ops: Ops` so true-by-computing laws cannot collapse.

import Base

# ---------------------------------------------------------------------------
# 1. Token-free whitespace, string helpers, and proof-carrying pair
# ---------------------------------------------------------------------------

type Sep is Data:
  Em{}
  Sp{n: Nat}
  Nl{n: Nat}

def cat(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}: ""
    case x <> r: String.append(x, cat(r))

def spaces(n: Nat) -> String:
  match n:
    case 0n: ""
    case 1n+p: String.append(" ", spaces(p))

def show_sep(s: Sep) -> String:
  match s:
    case Em{}: ""
    case Sp{n}: spaces(n)
    case Nl{n}: String.append("\n", spaces(n))

def sep_words(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}: ""
    case x <> Nil{}: x
    case x <> r: cat([x, " ", sep_words(r)])

def digits(s: String, acc: Nat) -> Nat:
  match s:
    case SNil{}: acc
    case SCon{Chr{c}, r}: digits(r, Nat.add(Nat.mul(acc, 10n), Nat.sub(U32.to_nat(c), 48n)))

# Proof-carrying pair for records with an erased invariant (e.g. Booking).
type EPair<-A: Type, -B: Type> is Type:
  EPair{-wit: A, val: B}

def epair(-A: Type, -B: Type) -> Type:
  EPair<A, B>

def epair_val(-A: Type, -B: Type, p: EPair<A, B>) -> B:
  match p:
    case EPair{w, v}: v

# ---------------------------------------------------------------------------
# 2. Syntax tree and exact printer for `src/laws.rt`
# ---------------------------------------------------------------------------

type T is Data:
  Nm{s: String}
  Nu{s: String}
  Ap{f: T, sep: Sep, x: T}
  Pa{t: T}
  Op{o: String, s1: Sep, x: T, s2: Sep, y: T}

def show_t(t: T) -> String:
  match t:
    case Nm{s}: s
    case Nu{s}: s
    case Ap{f, sep, x}: cat([show_t(f), show_sep(sep), show_t(x)])
    case Pa{u}: cat(["(", show_t(u), ")"])
    case Op{o, s1, x, s2, y}: cat([show_t(x), show_sep(s1), o, show_sep(s2), show_t(y)])

type Cl is Data:
  CEq{l: T, s1: Sep, s2: Sep, r: T}
  CNe{l: T, s1: Sep, s2: Sep, r: T}
  COr{a: Cl, s1: Sep, s2: Sep, b: Cl}
  CPa{c: Cl}

def show_cl(c: Cl) -> String:
  match c:
    case CEq{l, s1, s2, r}: cat([show_t(l), show_sep(s1), "≡", show_sep(s2), show_t(r)])
    case CNe{l, s1, s2, r}: cat([show_t(l), show_sep(s1), "≢", show_sep(s2), show_t(r)])
    case COr{a, s1, s2, b}: cat([show_cl(a), show_sep(s1), "⊎", show_sep(s2), show_cl(b)])
    case CPa{u}: cat(["(", show_cl(u), ")"])

type Law is Data:
  LClaim{c: Cl}
  LFor{vs: List<&2, String>, ty: String, s_arrow: Sep, rest: Law}
  LCond{c: Cl, s1: Sep, s2: Sep, rest: Law}

def show_law(l: Law) -> String:
  match l:
    case LClaim{c}: show_cl(c)
    case LFor{vs, ty, sa, rest}: cat(["(", sep_words(vs), " : ", ty, ") →", show_sep(sa), show_law(rest)])
    case LCond{c, s1, s2, rest}: cat([show_cl(c), show_sep(s1), "→", show_sep(s2), show_law(rest)])

type RtLaw is Data:
  RtLaw{name: String, s1: Sep, s2: Sep, label: Maybe<&2, String>, lead: Sep, body: Law, trail: Sep, s3: Sep}

def show_label(l: Maybe<&2, String>) -> String:
  match l:
    case None{}: ""
    case Some{s}: cat([s, " "])

def show_rt(r: RtLaw) -> String:
  match r:
    case RtLaw{name, s1, s2, label, lead, body, trail, s3}:
      cat(["#[total]", show_sep(s1), "pub fn ", name, "()", show_sep(s2), "ensures ", show_label(label), "{", show_sep(lead), show_law(body), show_sep(trail), "}", show_sep(s3), "{}"])

# ---------------------------------------------------------------------------
# 3. Syntax tree and exact printer for `LAWS.bend`
# ---------------------------------------------------------------------------

type BQ is Data:
  BQ0{}
  BQ1{}
  BQ2{}

def show_bq(q: BQ) -> String:
  match q:
    case BQ0{}: "-"
    case BQ1{}: ""
    case BQ2{}: "+"

def show_tpls(ts: List<&2, String>) -> String:
  match ts:
    case Nil{}: ""
    case t <> Nil{}: cat(["~", t, ","])
    case t <> r: cat(["~", t, ", ", show_tpls(r)])

# Term and argument list nodes combined to avoid mutual recursion in Bend.
type BT is Data:
  BVar{s: String}
  BNat{s: String}
  BStr{s: String}
  BSucc{x: BT}
  BCons{h: BT, s1: Sep, s2: Sep, t: BT}
  BCon{name: String, args: BT}
  BCall{name: String, tpls: List<&2, String>, args: BT}
  BList{items: BT}
  BTNil{}
  BTOne{pre: Sep, x: BT}
  BTMore{pre: Sep, x: BT, rest: BT}

def show_bt(t: BT) -> String:
  match t:
    case BVar{s}: s
    case BNat{s}: cat([s, "n"])
    case BStr{s}: cat(["\"", s, "\""])
    case BSucc{x}: cat(["1n+", show_bt(x)])
    case BCons{h, s1, s2, tl}: cat([show_bt(h), show_sep(s1), "<>", show_sep(s2), show_bt(tl)])
    case BCon{name, args}: cat([name, "{", show_bt(args), "}"])
    case BCall{name, tpls, args}: cat([name, "(", show_tpls(tpls), show_bt(args), ")"])
    case BList{items}: cat(["[", show_bt(items), "]"])
    case BTNil{}: ""
    case BTOne{pre, x}: cat([show_sep(pre), show_bt(x)])
    case BTMore{pre, x, rest}: cat([show_sep(pre), show_bt(x), ",", show_bt(rest)])

type BProp is Data:
  BPEq{l: BT, s1: Sep, s2: Sep, r: BT, s3: Sep, s4: Sep, ty: String}
  BPNe{l: BT, s1: Sep, s2: Sep, r: BT, s3: Sep, s4: Sep, ty: String}
  BPAnd{a: BProp, s1: Sep, s2: Sep, b: BProp}
  BPOrBar{a: BProp, s1: Sep, s2: Sep, b: BProp}
  BPOrCall{a: BProp, s1: Sep, b: BProp}
  BPPred{name: String, args: BT}

def show_bprop(p: BProp) -> String:
  match p:
    case BPEq{l, s1, s2, r, s3, s4, ty}:
      cat(["{", show_bt(l), show_sep(s1), "==", show_sep(s2), show_bt(r), show_sep(s3), ":", show_sep(s4), ty, "}"])
    case BPNe{l, s1, s2, r, s3, s4, ty}:
      cat(["{", show_bt(l), show_sep(s1), "!=", show_sep(s2), show_bt(r), show_sep(s3), ":", show_sep(s4), ty, "}"])
    case BPAnd{a, s1, s2, b}: cat([show_bprop(a), show_sep(s1), "&", show_sep(s2), show_bprop(b)])
    case BPOrBar{a, s1, s2, b}: cat([show_bprop(a), show_sep(s1), "|", show_sep(s2), show_bprop(b)])
    case BPOrCall{a, s1, b}: cat(["Or(", show_bprop(a), ",", show_sep(s1), show_bprop(b), ")"])
    case BPPred{name, args}: cat([name, "(", show_bt(args), ")"])

type BLaw is Data:
  BLawEnd{lead: Sep, prop: BProp}
  BLawForVal{q: BQ, name: String, ty: String, rest: BLaw}
  BLawForProp{q: BQ, name: String, prop: BProp, rest: BLaw}

def show_blaw(b: BLaw) -> String:
  match b:
    case BLawEnd{lead, prop}: cat([show_sep(lead), show_bprop(prop)])
    case BLawForVal{q, name, ty, rest}: cat(["  for ", show_bq(q), name, ": ", ty, "\n", show_blaw(rest)])
    case BLawForProp{q, name, prop, rest}: cat(["  for ", show_bq(q), name, ": ", show_bprop(prop), "\n", show_blaw(rest)])

type BendLaw is Data:
  BendLaw{name: String, body: BLaw}

def show_bend(b: BendLaw) -> String:
  match b:
    case BendLaw{name, body}: cat(["law ", name, ":\n", show_blaw(body)])

# ---------------------------------------------------------------------------
# 4. Parseability: printed text reads back as the exact same syntax tree
# ---------------------------------------------------------------------------

def str_in(+s: String, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: False{}
    case x <> r: Bool.or(String.eq(s, x), str_in(s, r))

def is_id_char(+c: Char) -> Bool:
  Bool.or(Char.is_alpha(c), Bool.or(Char.is_digit(c), Char.is_eq(c, Chr{95})))

def is_ident_go(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c, r}: Bool.and(is_id_char(c), is_ident_go(r))

def all_digits(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c, r}: Bool.and(Char.is_digit(c), all_digits(r))

def is_number(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{+c, +r}:
      Bool.and(Char.is_digit(c), Bool.and(all_digits(r), Bool.or(Bool.not(Char.is_eq(c, '0')), String.eq(r, ""))))

def is_bend_rest(s: String, +dot: Bool) -> Bool:
  match s:
    case SNil{}: Bool.not(dot)
    case SCon{+c, r}:
      Bool.and(Bool.or(is_id_char(c), Bool.and(Bool.not(dot), Char.is_eq(c, '.'))), is_bend_rest(r, Char.is_eq(c, '.')))

def is_bend_name(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{c, r}: Bool.and(Char.is_alpha(c), is_bend_rest(r, False{}))

def is_name(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{+c, +r}:
      Bool.and(Char.is_alpha(c), Bool.and(is_ident_go(r), Bool.not(str_in(SCon{c, r}, ["let", "in", "elim"]))))

def is_rt_ref(+s: String) -> Bool:
  Bool.and(is_bend_name(s), Bool.not(str_in(s, ["let", "in", "elim"])))

def are_names_go(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> r: Bool.and(is_name(x), are_names_go(r))

def are_names(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: False{}
    case x <> r: Bool.and(is_name(x), are_names_go(r))

def is_gap(s: Sep) -> Bool:
  match s:
    case Em{}: False{}
    case Sp{n}: Nat.is_gt(n, 0n)
    case Nl{_}: True{}

# AnTT operator precedence (0 = not an operator). Only `∷` and `^` group right.
def level(+o: String) -> Nat:
  Bool.pick(Nat, String.eq(o, "||"), 1n,
  Bool.pick(Nat, String.eq(o, "&&"), 2n,
  Bool.pick(Nat, str_in(o, ["+", "-"]), 3n,
  Bool.pick(Nat, String.eq(o, "∷"), 4n,
  Bool.pick(Nat, str_in(o, ["*", "/", "%"]), 5n,
  Bool.pick(Nat, String.eq(o, "^"), 6n, 0n))))))

def left_level(+o: String) -> Nat:
  Bool.pick(Nat, str_in(o, ["∷", "^"]), 1n+level(o), level(o))

def right_level(+o: String) -> Nat:
  Bool.pick(Nat, str_in(o, ["∷", "^"]), level(o), 1n+level(o))

# A character of a text is below 2^32: the crate table keeps only 32 bits of it.
def is_char_code(t: T) -> Bool:
  match t:
    case Pa{u}: is_char_code(u)
    case Nu{s}: Nat.is_le(String.length(s), 9n)
    case _: False{}

def char_fits(f: T, x: T) -> Bool:
  match f:
    case Pa{u}: char_fits(u, x)
    case Nm{s}: Bool.or(Bool.not(str_in(s, ["SCon", "specs.SCon"])), is_char_code(x))
    case _: True{}

def term_reads(t: T, +at: Nat) -> Bool:
  match t:
    case Nm{+s}: Bool.or(is_rt_ref(s), String.eq(s, "[]"))
    case Nu{s}: is_number(s)
    case Pa{u}: term_reads(u, 0n)
    case Ap{+f, sep, +x}:
      Bool.and(Bool.and(char_fits(f, x), Bool.and(is_gap(sep), Nat.is_le(at, 7n))), Bool.and(term_reads(f, 7n), term_reads(x, 8n)))
    case Op{+o, s1, x, s2, y}:
      Bool.and(Bool.and(is_gap(s1), is_gap(s2)),
      Bool.and(Bool.and(Nat.is_gt(level(o), 0n), Nat.is_le(at, level(o))),
      Bool.and(term_reads(x, left_level(o)), term_reads(y, right_level(o)))))

def claim_reads(c: Cl, +alone: Bool) -> Bool:
  match c:
    case CEq{l, s1, s2, r}: Bool.and(Bool.and(is_gap(s1), is_gap(s2)), Bool.and(term_reads(l, 1n), term_reads(r, 1n)))
    case CNe{l, s1, s2, r}: Bool.and(Bool.and(is_gap(s1), is_gap(s2)), Bool.and(term_reads(l, 1n), term_reads(r, 1n)))
    case COr{a, s1, s2, b}:
      Bool.and(Bool.and(alone, Bool.and(is_gap(s1), is_gap(s2))), Bool.and(claim_reads(a, False{}), claim_reads(b, False{})))
    case CPa{u}: claim_reads(u, True{})

def law_reads(l: Law) -> Bool:
  match l:
    case LClaim{c}: claim_reads(c, True{})
    case LFor{vs, +ty, sa, rest}:
      Bool.and(Bool.and(are_names(vs), Bool.or(String.eq(ty, "ℕ"), is_rt_ref(ty))), Bool.and(is_gap(sa), law_reads(rest)))
    case LCond{c, s1, s2, rest}:
      Bool.and(Bool.and(is_gap(s1), is_gap(s2)), Bool.and(claim_reads(c, True{}), law_reads(rest)))

def label_reads(l: Maybe<&2, String>) -> Bool:
  match l:
    case None{}: True{}
    case Some{s}: is_name(s)

def rt_reads(r: RtLaw) -> Bool:
  match r:
    case RtLaw{name, s1, s2, label, _, body, _, _}:
      Bool.and(Bool.and(is_name(name), Bool.and(label_reads(label), Bool.and(is_gap(s1), is_gap(s2)))), law_reads(body))

def are_bend_names(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> r: Bool.and(is_bend_name(x), are_bend_names(r))

# Type text without (), {}, `:`, `->`, `|` or line breaks cannot hide a condition.
def is_type_rest(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{+c, r}:
      Bool.and(
        Bool.or(is_id_char(c), Bool.or(Char.is_eq(c, '.'), Bool.or(Char.is_eq(c, ' '), Bool.or(Char.is_eq(c, ','),
        Bool.or(Char.is_eq(c, '&'), Bool.or(Char.is_eq(c, '<'), Char.is_eq(c, '>'))))))),
        is_type_rest(r))

def is_bend_type(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{43}, +r}:
      Bool.and(Bool.or(String.starts_with(r, "List<"), String.starts_with(r, "Maybe<")), is_type_rest(r))
    case SCon{c, r}: Bool.and(Char.is_alpha(c), is_type_rest(r))

def is_plain(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{+c, r}:
      Bool.and(Bool.not(Bool.or(Char.is_eq(c, Chr{34}), Bool.or(Char.is_eq(c, Chr{92}), Char.is_eq(c, Chr{10})))), is_plain(r))

def are_items(t: BT) -> Bool:
  match t:
    case BTNil{}: True{}
    case BTOne{_, _}: True{}
    case BTMore{_, _, _}: True{}
    case _: False{}

def is_empty(t: BT) -> Bool:
  match t:
    case BTNil{}: True{}
    case _: False{}

def is_cons(t: BT) -> Bool:
  match t:
    case BCons{_, _, _, _}: True{}
    case _: False{}

def is_atom(+t: BT) -> Bool:
  Bool.not(Bool.or(are_items(t), is_cons(t)))

def bt_reads(t: BT) -> Bool:
  match t:
    case BVar{s}: is_bend_name(s)
    case BNat{s}: is_number(s)
    case BStr{s}: is_plain(s)
    case BSucc{+x}: Bool.and(is_atom(x), bt_reads(x))
    case BCons{+h, _, _, +tl}: Bool.and(Bool.and(is_atom(h), bt_reads(h)), Bool.and(Bool.not(are_items(tl)), bt_reads(tl)))
    case BCon{name, +args}: Bool.and(is_bend_name(name), Bool.and(are_items(args), bt_reads(args)))
    case BCall{name, tpls, +args}: Bool.and(Bool.and(is_bend_name(name), are_bend_names(tpls)), Bool.and(are_items(args), bt_reads(args)))
    case BList{+items}: Bool.and(are_items(items), bt_reads(items))
    case BTNil{}: True{}
    case BTOne{_, +x}: Bool.and(Bool.not(are_items(x)), bt_reads(x))
    case BTMore{_, +x, +rest}:
      Bool.and(Bool.and(Bool.not(are_items(x)), bt_reads(x)),
      Bool.and(Bool.and(are_items(rest), Bool.not(is_empty(rest))), bt_reads(rest)))

def is_operand(p: BProp) -> Bool:
  match p:
    case BPAnd{_, _, _, _}: False{}
    case BPOrBar{_, _, _, _}: False{}
    case _: True{}

def bprop_reads(p: BProp) -> Bool:
  match p:
    case BPEq{+l, _, _, +r, _, _, ty}:
      Bool.and(is_bend_type(ty), Bool.and(Bool.and(Bool.not(are_items(l)), bt_reads(l)), Bool.and(Bool.not(are_items(r)), bt_reads(r))))
    case BPNe{+l, _, _, +r, _, _, ty}:
      Bool.and(is_bend_type(ty), Bool.and(Bool.and(Bool.not(are_items(l)), bt_reads(l)), Bool.and(Bool.not(are_items(r)), bt_reads(r))))
    case BPAnd{+a, _, _, b}: Bool.and(is_operand(a), Bool.and(bprop_reads(a), bprop_reads(b)))
    case BPOrBar{+a, _, _, b}: Bool.and(is_operand(a), Bool.and(bprop_reads(a), bprop_reads(b)))
    case BPOrCall{a, _, b}: Bool.and(bprop_reads(a), bprop_reads(b))
    case BPPred{+name, +args}:
      Bool.and(Bool.and(is_bend_name(name), Bool.not(String.eq(name, "Or"))), Bool.and(are_items(args), bt_reads(args)))

def blaw_reads(b: BLaw) -> Bool:
  match b:
    case BLawEnd{lead, prop}: Bool.and(is_gap(lead), bprop_reads(prop))
    case BLawForVal{_, name, ty, rest}: Bool.and(Bool.and(is_name(name), is_bend_type(ty)), blaw_reads(rest))
    case BLawForProp{_, name, prop, rest}: Bool.and(Bool.and(is_name(name), bprop_reads(prop)), blaw_reads(rest))

def bend_reads(b: BendLaw) -> Bool:
  match b:
    case BendLaw{name, body}: Bool.and(is_name(name), blaw_reads(body))

# ---------------------------------------------------------------------------
# 5. Parametric meaning of both trees over an abstract `ops: Ops`
# ---------------------------------------------------------------------------

type Val<-Ty: Data, -El: Ty -> Type> is Data:
  Val{t: Ty, -v: El(t)}

type Bind<-Ty: Data, -El: Ty -> Type> is Data:
  Bind{k: String, v: Val<Ty, El>}

type BRes<-Ty: Data, -El: Ty -> Type> is Data:
  BOne{v: Val<Ty, El>}
  BArgs{vs: List<&2, Val<Ty, El>>}

def guard_ok(ok: Bool, T: Type) -> Type:
  match ok:
    case True{}: T
    case False{}: Empty

def look_env(-Ty: Data, -El: Ty -> Type, env: List<&2, Bind<Ty, El>>, +s: String) -> Maybe<&2, Val<Ty, El>>:
  match env:
    case Nil{}: None{}
    case Bind{k, v} <> r: Bool.pick(Maybe<&2, Val<Ty, El>>, String.eq(k, s), Some{v}, look_env(Ty, El, r, s))

# ---- AnTT (`src/laws.rt`) semantics ----

def eval_name_res(
  ~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type, ~bad: @-ops: Ops -> Val<Ty, El(ops)>,
  ~call_name: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> (Val<Ty, El(ops)> -> Type) -> Type,
  +ops: Ops, m: Maybe<&2, Val<Ty, El(ops)>>, +s: String, +xs: List<&2, Val<Ty, El(ops)>>, k: Val<Ty, El(ops)> -> Type
) -> Type:
  match m:
    case Some{v}:
      match xs:
        case Nil{}: k(v)
        case _: k(bad(ops))
    case None{}: call_name(ops, s, xs, k)

def eval_rt(
  ~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type, ~bad: @-ops: Ops -> Val<Ty, El(ops)>,
  ~mk_num: @-ops: Ops -> Nat -> Val<Ty, El(ops)>,
  ~call_name: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> (Val<Ty, El(ops)> -> Type) -> Type,
  ~op_val: @+ops: Ops -> @+o: String -> @+x: Val<Ty, El(ops)> -> @+y: Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  +ops: Ops, t: T, +env: List<&2, Bind<Ty, El(ops)>>, +xs: List<&2, Val<Ty, El(ops)>>, k: Val<Ty, El(ops)> -> Type
) -> Type:
  match t:
    case Nm{+s}: eval_name_res(~Ops, ~Ty, ~El, ~bad, ~call_name, ops, look_env(Ty, El(ops), env, s), s, xs, k)
    case Nu{s}:
      match xs:
        case Nil{}: k(mk_num(ops, digits(s, 0n)))
        case _: k(bad(ops))
    case Ap{f, _, x}:
      eval_rt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~call_name, ~op_val, ops, x, env, Nil{},
        vx => eval_rt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~call_name, ~op_val, ops, f, env, vx <> xs, k))
    case Pa{u}: eval_rt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~call_name, ~op_val, ops, u, env, xs, k)
    case Op{o, _, x, _, y}:
      match xs:
        case Nil{}:
          eval_rt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~call_name, ~op_val, ops, x, env, Nil{},
            vx => eval_rt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~call_name, ~op_val, ops, y, env, Nil{},
              vy => k(op_val(ops, o, vx, vy))))
        case _: k(bad(ops))

def eval_lit(
  ~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type, ~bad: @-ops: Ops -> Val<Ty, El(ops)>,
  ~mk_num: @-ops: Ops -> Nat -> Val<Ty, El(ops)>,
  ~name_val: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  ~op_val: @+ops: Ops -> @+o: String -> @+x: Val<Ty, El(ops)> -> @+y: Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  +ops: Ops, t: T, +xs: List<&2, Val<Ty, El(ops)>>
) -> Val<Ty, El(ops)>:
  match t:
    case Nm{s}: name_val(ops, s, xs)
    case Nu{s}:
      match xs:
        case Nil{}: mk_num(ops, digits(s, 0n))
        case _: bad(ops)
    case Ap{f, _, x}:
      eval_lit(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~name_val, ~op_val, ops, f,
        eval_lit(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~name_val, ~op_val, ops, x, Nil{}) <> xs)
    case Pa{u}: eval_lit(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~name_val, ~op_val, ops, u, xs)
    case Op{o, _, x, _, y}:
      match xs:
        case Nil{}:
          op_val(ops, o,
            eval_lit(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~name_val, ~op_val, ops, x, Nil{}),
            eval_lit(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~name_val, ~op_val, ops, y, Nil{}))
        case _: bad(ops)

def says_cl(
  ~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type, ~bad: @-ops: Ops -> Val<Ty, El(ops)>,
  ~mk_num: @-ops: Ops -> Nat -> Val<Ty, El(ops)>,
  ~same: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Type,
  ~diff: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Type,
  ~call_name: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> (Val<Ty, El(ops)> -> Type) -> Type,
  ~op_val: @+ops: Ops -> @+o: String -> @+x: Val<Ty, El(ops)> -> @+y: Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  +ops: Ops, c: Cl, +env: List<&2, Bind<Ty, El(ops)>>
) -> Type:
  match c:
    case CPa{u}: says_cl(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~same, ~diff, ~call_name, ~op_val, ops, u, env)
    case COr{a, _, _, b}:
      Or(says_cl(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~same, ~diff, ~call_name, ~op_val, ops, a, env),
         says_cl(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~same, ~diff, ~call_name, ~op_val, ops, b, env))
    case CEq{l, _, _, r}:
      eval_rt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~call_name, ~op_val, ops, l, env, Nil{},
        vl => eval_rt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~call_name, ~op_val, ops, r, env, Nil{}, vr => same(ops, vl, vr)))
    case CNe{l, _, _, r}:
      eval_rt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~call_name, ~op_val, ops, l, env, Nil{},
        vl => eval_rt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~call_name, ~op_val, ops, r, env, Nil{}, vr => diff(ops, vl, vr)))

def bind_rt_vars(
  ~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type,
  +ops: Ops, vs: List<&2, String>, +ty: Ty, +env: List<&2, Bind<Ty, El(ops)>>, k: List<&2, Bind<Ty, El(ops)>> -> Type
) -> Type:
  match vs:
    case Nil{}: k(env)
    case +v <> more:
      guard_ok(is_name(v), @x: El(ops, ty) -> bind_rt_vars(~Ops, ~Ty, ~El, ops, more, ty, Bind{v, Val{ty, x}} <> env, k))

def cond_arrow(qs: List<&2, Bool>, -A: Type, k: List<&2, Bool> -> Type) -> Type:
  match qs:
    case Nil{}: @h: A -> k(Nil{})
    case False{} <> more: @h: A -> k(more)
    case True{} <> more: @-h: A -> k(more)

def says_law(
  ~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type, ~is_bad: Ty -> Bool, ~bad: @-ops: Ops -> Val<Ty, El(ops)>,
  ~mk_num: @-ops: Ops -> Nat -> Val<Ty, El(ops)>, ~rt_ty: @+s: String -> Ty,
  ~same: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Type,
  ~diff: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Type,
  ~call_name: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> (Val<Ty, El(ops)> -> Type) -> Type,
  ~op_val: @+ops: Ops -> @+o: String -> @+x: Val<Ty, El(ops)> -> @+y: Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  +ops: Ops, l: Law, +env: List<&2, Bind<Ty, El(ops)>>, qs: List<&2, Bool>
) -> Type:
  match l:
    case LClaim{c}: says_cl(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~same, ~diff, ~call_name, ~op_val, ops, c, env)
    case LFor{vs, +ty, _, rest}:
      guard_ok(Bool.not(is_bad(rt_ty(ty))),
        bind_rt_vars(~Ops, ~Ty, ~El, ops, vs, rt_ty(ty), env,
          env2 => says_law(~Ops, ~Ty, ~El, ~is_bad, ~bad, ~mk_num, ~rt_ty, ~same, ~diff, ~call_name, ~op_val, ops, rest, env2, qs)))
    case LCond{c, _, _, rest}:
      cond_arrow(qs,
        says_cl(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~same, ~diff, ~call_name, ~op_val, ops, c, env),
        qs2 => says_law(~Ops, ~Ty, ~El, ~is_bad, ~bad, ~mk_num, ~rt_ty, ~same, ~diff, ~call_name, ~op_val, ops, rest, env, qs2))

def says_rt(
  ~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type, ~is_bad: Ty -> Bool, ~bad: @-ops: Ops -> Val<Ty, El(ops)>,
  ~mk_num: @-ops: Ops -> Nat -> Val<Ty, El(ops)>, ~rt_ty: @+s: String -> Ty,
  ~same: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Type,
  ~diff: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Type,
  ~call_name: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> (Val<Ty, El(ops)> -> Type) -> Type,
  ~op_val: @+ops: Ops -> @+o: String -> @+x: Val<Ty, El(ops)> -> @+y: Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  +ops: Ops, r: RtLaw, qs: List<&2, Bool>
) -> Type:
  match r:
    case RtLaw{_, _, _, _, _, body, _, _}:
      says_law(~Ops, ~Ty, ~El, ~is_bad, ~bad, ~mk_num, ~rt_ty, ~same, ~diff, ~call_name, ~op_val, ops, body, Nil{}, qs)

# ---- Bend (`LAWS.bend`) semantics ----

def as_one(~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type, ~bad: @-ops: Ops -> Val<Ty, El(ops)>, -ops: Ops, r: BRes<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match r:
    case BOne{v}: v
    case BArgs{_}: bad(ops)

def as_args(-Ty: Data, -El: Ty -> Type, r: BRes<Ty, El>) -> List<&2, Val<Ty, El>>:
  match r:
    case BArgs{vs}: vs
    case BOne{_}: Nil{}

def tpl_key(ts: List<&2, String>) -> String:
  match ts:
    case Nil{}: ""
    case t <> r: cat(["~", t, tpl_key(r)])

def look_bvar(~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type, ~bad: @-ops: Ops -> Val<Ty, El(ops)>, -ops: Ops, m: Maybe<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match m:
    case Some{v}: v
    case None{}: bad(ops)

def eval_bt(
  ~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type, ~bad: @-ops: Ops -> Val<Ty, El(ops)>,
  ~mk_num: @-ops: Ops -> Nat -> Val<Ty, El(ops)>, ~bend_succ: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  ~bend_str: @-ops: Ops -> String -> Val<Ty, El(ops)>,
  ~bend_cons: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  ~bend_list: @-ops: Ops -> List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  ~bend_ctr: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  ~bend_call: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  +ops: Ops, t: BT, +env: List<&2, Bind<Ty, El(ops)>>
) -> BRes<Ty, El(ops)>:
  match t:
    case BVar{s}: BOne{look_bvar(~Ops, ~Ty, ~El, ~bad, ops, look_env(Ty, El(ops), env, s))}
    case BNat{s}: BOne{mk_num(ops, digits(s, 0n))}
    case BStr{s}: BOne{bend_str(ops, s)}
    case BSucc{x}:
      BOne{bend_succ(ops, as_one(~Ops, ~Ty, ~El, ~bad, ops, eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, x, env)))}
    case BCons{h, _, _, tl}:
      BOne{bend_cons(ops,
        as_one(~Ops, ~Ty, ~El, ~bad, ops, eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, h, env)),
        as_one(~Ops, ~Ty, ~El, ~bad, ops, eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, tl, env)))}
    case BCon{name, args}:
      BOne{bend_ctr(ops, name, as_args(Ty, El(ops), eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, args, env)))}
    case BCall{name, tpls, args}:
      BOne{bend_call(ops, cat([name, tpl_key(tpls)]), as_args(Ty, El(ops), eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, args, env)))}
    case BList{items}:
      BOne{bend_list(ops, as_args(Ty, El(ops), eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, items, env)))}
    case BTNil{}: BArgs{Nil{}}
    case BTOne{_, x}:
      BArgs{[as_one(~Ops, ~Ty, ~El, ~bad, ops, eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, x, env))]}
    case BTMore{_, x, rest}:
      BArgs{
        as_one(~Ops, ~Ty, ~El, ~bad, ops, eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, x, env))
        <> as_args(Ty, El(ops), eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, rest, env))}

def says_bprop(
  ~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type, ~bad: @-ops: Ops -> Val<Ty, El(ops)>,
  ~mk_num: @-ops: Ops -> Nat -> Val<Ty, El(ops)>, ~bend_succ: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  ~bend_ty: @+s: String -> Ty,
  ~same_at: @-ops: Ops -> Ty -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Type,
  ~diff_at: @-ops: Ops -> Ty -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Type,
  ~bend_str: @-ops: Ops -> String -> Val<Ty, El(ops)>,
  ~bend_cons: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  ~bend_list: @-ops: Ops -> List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  ~bend_ctr: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  ~bend_call: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  ~bend_pred: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> Type,
  +ops: Ops, p: BProp, +env: List<&2, Bind<Ty, El(ops)>>
) -> Type:
  match p:
    case BPEq{l, _, _, r, _, _, +ty}:
      same_at(ops, bend_ty(ty),
        as_one(~Ops, ~Ty, ~El, ~bad, ops, eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, l, env)),
        as_one(~Ops, ~Ty, ~El, ~bad, ops, eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, r, env)))
    case BPNe{l, _, _, r, _, _, +ty}:
      diff_at(ops, bend_ty(ty),
        as_one(~Ops, ~Ty, ~El, ~bad, ops, eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, l, env)),
        as_one(~Ops, ~Ty, ~El, ~bad, ops, eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, r, env)))
    case BPAnd{a, _, _, b}:
      Pair(says_bprop(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_ty, ~same_at, ~diff_at, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ~bend_pred, ops, a, env),
           says_bprop(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_ty, ~same_at, ~diff_at, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ~bend_pred, ops, b, env))
    case BPOrBar{a, _, _, b}:
      Or(says_bprop(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_ty, ~same_at, ~diff_at, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ~bend_pred, ops, a, env),
         says_bprop(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_ty, ~same_at, ~diff_at, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ~bend_pred, ops, b, env))
    case BPOrCall{a, _, b}:
      Or(says_bprop(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_ty, ~same_at, ~diff_at, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ~bend_pred, ops, a, env),
         says_bprop(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_ty, ~same_at, ~diff_at, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ~bend_pred, ops, b, env))
    case BPPred{name, args}:
      bend_pred(ops, name, as_args(Ty, El(ops), eval_bt(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ops, args, env)))

def for_bend_ty_q(
  ~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type,
  +ops: Ops, q: BQ, +ty: Ty, +v: String, +env: List<&2, Bind<Ty, El(ops)>>, k: List<&2, Bind<Ty, El(ops)>> -> Type
) -> Type:
  match q:
    case BQ0{}: @-x: El(ops, ty) -> k(Bind{v, Val{ty, x}} <> env)
    case _: @x: El(ops, ty) -> k(Bind{v, Val{ty, x}} <> env)

def for_bend_prop_q(q: BQ, -A: Type, -B: Type) -> Type:
  match q:
    case BQ0{}: @-h: A -> B
    case _: @h: A -> B

def says_blaw(
  ~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type, ~is_bad: Ty -> Bool, ~bad: @-ops: Ops -> Val<Ty, El(ops)>,
  ~mk_num: @-ops: Ops -> Nat -> Val<Ty, El(ops)>, ~bend_succ: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  ~bend_ty: @+s: String -> Ty,
  ~same_at: @-ops: Ops -> Ty -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Type,
  ~diff_at: @-ops: Ops -> Ty -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Type,
  ~bend_str: @-ops: Ops -> String -> Val<Ty, El(ops)>,
  ~bend_cons: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  ~bend_list: @-ops: Ops -> List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  ~bend_ctr: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  ~bend_call: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  ~bend_pred: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> Type,
  +ops: Ops, b: BLaw, +env: List<&2, Bind<Ty, El(ops)>>
) -> Type:
  match b:
    case BLawEnd{_, prop}:
      says_bprop(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_ty, ~same_at, ~diff_at, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ~bend_pred, ops, prop, env)
    case BLawForVal{q, +name, +ty, rest}:
      guard_ok(Bool.and(Bool.not(is_bad(bend_ty(ty))), is_name(name)),
        for_bend_ty_q(~Ops, ~Ty, ~El, ops, q, bend_ty(ty), name, env,
          env2 => says_blaw(~Ops, ~Ty, ~El, ~is_bad, ~bad, ~mk_num, ~bend_succ, ~bend_ty, ~same_at, ~diff_at, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ~bend_pred, ops, rest, env2)))
    case BLawForProp{q, name, prop, rest}:
      guard_ok(is_name(name),
        for_bend_prop_q(q,
          says_bprop(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~bend_succ, ~bend_ty, ~same_at, ~diff_at, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ~bend_pred, ops, prop, env),
          says_blaw(~Ops, ~Ty, ~El, ~is_bad, ~bad, ~mk_num, ~bend_succ, ~bend_ty, ~same_at, ~diff_at, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ~bend_pred, ops, rest, env)))

def says_bend(
  ~Ops: Data, ~Ty: Data, ~El: Ops -> Ty -> Type, ~is_bad: Ty -> Bool, ~bad: @-ops: Ops -> Val<Ty, El(ops)>,
  ~mk_num: @-ops: Ops -> Nat -> Val<Ty, El(ops)>, ~bend_succ: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  ~bend_ty: @+s: String -> Ty,
  ~same_at: @-ops: Ops -> Ty -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Type,
  ~diff_at: @-ops: Ops -> Ty -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Type,
  ~bend_str: @-ops: Ops -> String -> Val<Ty, El(ops)>,
  ~bend_cons: @-ops: Ops -> Val<Ty, El(ops)> -> Val<Ty, El(ops)> -> Val<Ty, El(ops)>,
  ~bend_list: @-ops: Ops -> List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  ~bend_ctr: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  ~bend_call: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> Val<Ty, El(ops)>,
  ~bend_pred: @+ops: Ops -> @+s: String -> @+xs: List<&2, Val<Ty, El(ops)>> -> Type,
  +ops: Ops, b: BendLaw
) -> Type:
  match b:
    case BendLaw{_, body}:
      says_blaw(~Ops, ~Ty, ~El, ~is_bad, ~bad, ~mk_num, ~bend_succ, ~bend_ty, ~same_at, ~diff_at, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ~bend_pred, ops, body, Nil{})

# ---------------------------------------------------------------------------
# 6. Built-in arithmetic lemmas for concrete instantiation at `real_ops()`
# ---------------------------------------------------------------------------

law succ:
  for n: Nat
  {Nat.add(n, 1n) == 1n+n : Nat}
def succ(n):
  match n:
    case 0n: {==}
    case 1n+p:
      %succ(p) : {1n+Nat.add(p, 1n) == 1n+_ : Nat}
      {==}

law ge_eq_le:
  for a: Nat
  for b: Nat
  {Nat.is_ge(a, b) == Nat.is_le(b, a) : Bool}
def ge_eq_le(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: ge_eq_le(p, q)

law cast_ge_to_le:
  for +a: Nat
  for +b: Nat
  for -c: Bool
  for e: {Nat.is_ge(a, b) == c : Bool}
  {Nat.is_le(b, a) == c : Bool}
def cast_ge_to_le(a, b, c, e):
  %ge_eq_le(a, b) : {_ == c : Bool}
  e

law cast_le_to_ge:
  for +a: Nat
  for +b: Nat
  for -c: Bool
  for e: {Nat.is_le(b, a) == c : Bool}
  {Nat.is_ge(a, b) == c : Bool}
def cast_le_to_ge(a, b, c, e):
  %Equal.sym(Bool, Nat.is_ge(a, b), Nat.is_le(b, a), ge_eq_le(a, b)) : {_ == c : Bool}
  e
