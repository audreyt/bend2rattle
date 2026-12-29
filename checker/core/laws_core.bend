# Laws (spliced after syntax.bend): src/laws.rt against LAWS.bend.
# One tree on each side prints the exact text and reads back as itself, and gives the
# proposition over an abstract table `ops: Ops`, so that a law which is true by
# computing cannot stand for another one.

# --- src/laws.rt: claims over the terms of syntax.bend. A run of blanks counts as one. ---

type Cl is Data:
  CEq{l: T, r: T}
  CNe{l: T, r: T}
  COr{a: Cl, b: Cl}
  CPa{c: Cl}
type Law is Data:
  LClaim{c: Cl}
  LFor{vs: List<&2, String>, ty: String, rest: Law}
  LCond{c: Cl, rest: Law}
type RtLaw is Data:
  RtLaw{name: String, label: Maybe<&2, String>, body: Law}

def cat(xs: List<&2, String>) -> String:
  String.concat(xs)
def show_cl(c: Cl) -> String:
  match c:
    case CEq{l, r}: show_to(l, String.append(" ≡ ", show_to(r, "")))
    case CNe{l, r}: show_to(l, String.append(" ≢ ", show_to(r, "")))
    case COr{a, b}: cat([show_cl(a), " ⊎ ", show_cl(b)])
    case CPa{u}: cat(["(", show_cl(u), ")"])
def show_law(l: Law) -> String:
  match l:
    case LClaim{c}: show_cl(c)
    case LFor{vs, ty, rest}: cat(["(", String.join(vs, " "), " : ", ty, ") → ", show_law(rest)])
    case LCond{c, rest}: cat([show_cl(c), " → ", show_law(rest)])
def show_label(l: Maybe<&2, String>) -> String:
  match l:
    case None{}: ""
    case Some{s}: String.append(s, " ")
def show_rt(r: RtLaw) -> String:
  RtLaw{name, label, body} = r
  cat(["#[total] pub fn ", name, "() ensures ", show_label(label), "{ ", show_law(body), " } {} "])
def one_blank(s: String, +after: Bool) -> String:
  match s after:
    case SNil{} _: ""
    case SCon{' ', r} True{}: one_blank(r, True{})
    case SCon{' ', r} False{}: SCon{' ', one_blank(r, True{})}
    case SCon{'\n', r} True{}: one_blank(r, True{})
    case SCon{'\n', r} False{}: SCon{' ', one_blank(r, True{})}
    case SCon{c, r} _: SCon{c, one_blank(r, False{})}

# A character of a text is below 2^32: the crate table keeps only 32 bits of it.
def is_char_code(t: T) -> Bool:
  match t:
    case Pa{u}: is_char_code(u)
    case Nu{s}: Nat.is_le(String.length(s), 9n)
    case _: False{}
def is_scon(f: T) -> Bool:
  match f:
    case Pa{u}: is_scon(u)
    case Nm{s}: str_in(s, ["SCon", "specs.SCon"])
    case _: False{}
def law_unwrap(t: T) -> T:
  match t:
    case Pa{u}: law_unwrap(u)
    case other: other
def bound_var(t: T) -> String:
  match t:
    case Nm{s}: s
    case _: ""
def bound_args(f: T, n: T) -> String:
  match f n:
    case Ap{Nm{f}, x} Nu{max}:
      Bool.pick(String, Bool.and(String.eq(f, "leb"), String.eq(max, "4294967295")), bound_var(law_unwrap(x)), "")
    case _ _: ""
def bound_lhs(t: T, r: T) -> String:
  match t r:
    case Ap{f, n} Nm{"true"}: bound_args(law_unwrap(f), law_unwrap(n))
    case _ _: ""
def bound_name(c: Cl) -> String:
  match c:
    case CPa{p}: bound_name(p)
    case CEq{l, r}: bound_lhs(law_unwrap(l), law_unwrap(r))
    case _: ""
def char_head(t: T, key: String) -> Bool:
  match t:
    case Nm{s}: String.eq(s, key)
    case u: is_char_code(u)
def chars_in(t: T, +key: String) -> Bool:
  match t:
    case Ap{+f, +x}: Bool.and(Bool.or(Bool.not(is_scon(f)), char_head(law_unwrap(x), key)), Bool.and(chars_in(f, key), chars_in(x, key)))
    case Pa{u}: chars_in(u, key)
    case Op{_, x, y}: Bool.and(chars_in(x, key), chars_in(y, key))
    case Le{name, Some{"ℕ"}, x, u}:
      Bool.and(chars_in(x, key), chars_in(u, Bool.pick(String, String.eq(name, key), "", key)))
    case Nm{_}: True{}
    case Nu{_}: True{}
    case _: False{}
def chars_fit(t: T) -> Bool:
  chars_in(t, "")
def side_in(+t: T, key: String) -> Bool:
  Bool.and(chars_in(t, key), reads(t, Level{1n}, False{}, False{}))
def side_reads(t: T) -> Bool:
  side_in(t, "")
def claim_reads(c: Cl, +alone: Bool, +key: String) -> Bool:
  match c:
    case CEq{l, r}: Bool.and(side_in(l, key), side_in(r, key))
    case CNe{l, r}: Bool.and(side_in(l, key), side_in(r, key))
    case COr{a, b}: Bool.and(alone, Bool.and(claim_reads(a, False{}, key), claim_reads(b, False{}, key)))
    case CPa{u}: claim_reads(u, True{}, key)
def are_names(+xs: List<&2, String>) -> Bool:
  Bool.and(Bool.not(List.is_empty(&2, String, xs)), List.all(&2, String, x => is_name(x), xs))
def law_reads(l: Law, +key: String) -> Bool:
  match l:
    case LClaim{c}: claim_reads(c, True{}, key)
    case LFor{+vs, ty, rest}: Bool.and(are_names(vs), Bool.and(is_type(ty), law_reads(rest, "")))
    case LCond{+c, rest}:
      +v = bound_name(c)
      Bool.and(claim_reads(c, True{}, key), law_reads(rest, Bool.pick(String, is_name(v), v, key)))
def is_rt_law(r: RtLaw) -> Bool:
  RtLaw{name, label, body} = r
  Bool.and(Bool.and(is_name(name), Maybe.default(&2, Bool, Maybe.map(&2, String, Bool, s => is_name(s), label), True{})), law_reads(body, ""))

# --- All of src/laws.rt: notes, imports and laws (after the items of contracts.bend) ---
# A name that a law uses has to mean what it means in the specification of this crate. So
# only that one is imported, with no other name for anything, and the pinned modules.

type Part is Data:
  Note{s: String}
  Uses{imp: Imp}
  Specs{crate: String, rows: List<&2, List<&2, String>>}
  Has{k: KItem}
def show_rows(rs: List<&2, List<&2, String>>) -> List<&2, String>:
  match rs:
    case Nil{}: ["};", ""]
    case r <> Nil{}: String.append("        ", String.join(r, ", ")) <> ["};", ""]
    case r <> q: cat(["        ", String.join(r, ", "), ","]) <> show_rows(q)
def show_part(p: Part) -> List<&2, String>:
  match p:
    case Note{s}: [s]
    case Uses{imp}: [cat(["ghost { ", show_imp(imp), " };"])]
    case Specs{crate, rows}: "ghost {" <> cat(["    from Rattle.", crate, ".specs use"]) <> show_rows(rows)
    case Has{k}: show_kitem(k)
def show_parts(ps: List<&2, Part>) -> List<&2, String>:
  match ps:
    case Nil{}: []
    case p <> r: List.append(&2, String, show_part(p), show_parts(r))
def part_ok(p: Part, +crate: String) -> Bool:
  match p:
    case Note{+s}: Bool.or(String.eq(s, ""), is_note(s))
    case Uses{imp}: imp_is_pinned(imp)
    case Specs{c, rows}: Bool.and(String.eq(c, crate), List.all(&2, List<&2, String>, r => all_names(r), rows))
    case Has{KLaw{note, rust, label, claim}}: law_ok(note, rust, label, claim)
    case Has{_}: False{}
def laws_in(ps: List<&2, Part>) -> List<&2, KItem>:
  match ps:
    case Nil{}: []
    case Has{k} <> r: k <> laws_in(r)
    case _ <> r: laws_in(r)
def all_parts_ok(ps: List<&2, Part>, +crate: String) -> Bool:
  match ps:
    case Nil{}: True{}
    case p <> r: Bool.and(part_ok(p, crate), all_parts_ok(r, crate))
def parts_ok(+ps: List<&2, Part>, crate: String) -> Bool:
  Bool.and(no_dups(rust_names(laws_in(ps))), all_parts_ok(ps, crate))
# The text of a law in a file, with one blank for many.
def law_text(ks: List<&2, KItem>, +name: String) -> String:
  match ks:
    case Nil{}: ""
    case KLaw{_, +rust, label, claim} <> r:
      Bool.pick(String, String.eq(rust, name), one_blank(unlines(show_kitem(KLaw{[], rust, label, claim})), False{}), law_text(r, name))
    case _ <> r: law_text(r, name)

# --- specs/Lib.antt: imports and `pub data` blocks, with other lines checked not to hide either ---

type SpecPart is Data:
  SImp{imp: Imp}
  SData{d: DataDecl}
  SMut{ds: List<&2, DataDecl>}
  SOther{line: String}

# The binder refers to the pinned import, not a local ADT with the same name.
def is_float_import(mod: String, alias: String) -> Bool:
  Bool.and(String.eq(mod, "RattleIeee.Float"), String.eq(alias, "b2r_float"))
def float_spec_import(ps: List<&2, SpecPart>) -> Bool:
  match ps:
    case Nil{}: False{}
    case SImp{ImpUse{mod, alias}} <> r: Bool.or(is_float_import(mod, alias), float_spec_import(r))
    case _ <> r: float_spec_import(r)
def float_law_import(ps: List<&2, Part>) -> Bool:
  match ps:
    case Nil{}: False{}
    case Uses{ImpUse{mod, alias}} <> r: Bool.or(is_float_import(mod, alias), float_law_import(r))
    case _ <> r: float_law_import(r)
def float_kernel_import(ks: List<&2, KItem>) -> Bool:
  match ks:
    case Nil{}: False{}
    case KGhost{mod, alias} <> r: Bool.or(is_float_import(mod, alias), float_kernel_import(r))
    case _ <> r: float_kernel_import(r)

def show_spec_part(p: SpecPart) -> List<&2, String>:
  match p:
    case SImp{imp}: [show_imp(imp)]
    case SData{d}: show_data(d, "")
    case SMut{ds}: "mutual" <> show_mut_datas(ds, True{})
    case SOther{line}: [line]
def show_spec_parts(ps: List<&2, SpecPart>) -> List<&2, String>:
  match ps:
    case Nil{}: []
    case p <> r: List.append(&2, String, show_spec_part(p), show_spec_parts(r))
def trim_sp(s: String) -> String:
  match s:
    case SCon{' ', r}: trim_sp(r)
    case _: s
def plain_spec_chars(s: String, +dash: Bool) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c, r}:
      match c:
        case '\n': False{}
        case '\r': False{}
        case '\t': False{}
        case '{': False{}
        case '}': False{}
        case '-': Bool.pick(Bool, dash, False{}, plain_spec_chars(r, True{}))
        case _: plain_spec_chars(r, False{})
def is_reserved_go(t: String) -> Bool:
  match t:
    case SCon{'d', r}: String.starts_with(r, "ata ")
    case SCon{'a', r}: String.starts_with(r, "xiom ")
    case SCon{'m', +r}: Bool.or(String.eq(r, "utual"), Bool.or(String.starts_with(r, "utual "), String.starts_with(r, "odule ")))
    case SCon{'f', r}: String.starts_with(r, "rom ")
    case SCon{'u', r}: String.starts_with(r, "se ")
    case SCon{'i', r}: String.starts_with(r, "mport ")
    case SCon{'o', r}: String.starts_with(r, "pen ")
    case SCon{'p', +r}:
      Bool.and(String.starts_with(r, "ub "),
        Bool.or(String.starts_with(trim_sp(String.drop(r, 3n)), "data "),
                String.starts_with(trim_sp(String.drop(r, 3n)), "axiom ")))
    case _: False{}
def is_reserved_spec_line(s: String) -> Bool:
  is_reserved_go(trim_sp(s))
def spec_part_ok(p: SpecPart) -> Bool:
  match p:
    case SImp{imp}: imp_is_pinned(imp)
    case SData{_}: True{}
    case SMut{_}: True{}
    case SOther{+line}: Bool.and(plain_spec_chars(line, False{}), Bool.not(is_reserved_spec_line(line)))
def spec_part_datas(ps: List<&2, SpecPart>) -> List<&2, DataDecl>:
  match ps:
    case Nil{}: Nil{}
    case SData{d} <> r: d <> spec_part_datas(r)
    case SMut{ds} <> r: List.append(&2, DataDecl, ds, spec_part_datas(r))
    case _ <> r: spec_part_datas(r)
def all_spec_parts_ok(ps: List<&2, SpecPart>) -> Bool:
  match ps:
    case Nil{}: True{}
    case p <> r: Bool.and(spec_part_ok(p), all_spec_parts_ok(r))
def ctor_decl_ok(c: CtorDecl) -> Bool:
  CtorDecl{cn, fs, res} = c
  Bool.and(is_name(cn), Bool.and(is_name(res), List.all(&2, String, f => is_type(f), fs)))
def data_decl_ok(d: DataDecl) -> Bool:
  DataDecl{+name, +cs} = d
  Bool.and(is_name(name), Bool.and(data_return_ok(DataDecl{name, cs}), List.all(&2, CtorDecl, c => ctor_decl_ok(c), cs)))
def spec_parts_ok(+ps: List<&2, SpecPart>) -> Bool:
  +ds = spec_part_datas(ps)
  Bool.and(all_spec_parts_ok(ps),
    Bool.and(List.all(&2, DataDecl, d => data_decl_ok(d), ds),
      no_dups("Bool" <> "ℕ" <> List.append(&2, String, all_data_names(ds), "true" <> "false" <> all_ctor_names(ds)))))

# --- LAWS.bend: a tree with each blank of the text ---

type Sep is Data:
  Em{}
  Sp{n: Nat}
  Nl{n: Nat}
def spaces(n: Nat) -> String:
  match n:
    case 0n: ""
    case 1n+p: String.append(" ", spaces(p))

def show_sep(s: Sep) -> String:
  match s:
    case Em{}: ""
    case Sp{n}: spaces(n)
    case Nl{n}: String.append("\n", spaces(n))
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

type Instance is Data:
  Templates{ts: List<&2, String>}
  StaticArgs{values: List<&2, String>}
  ErasedNames{index: String, gap: Sep, witness: String}
  ErasedRefl{digits: String, gap: Sep}
  PickOf{pre: Sep, ty: String}
  ListOf{pre: Sep, shared: Bool, gap: Sep, ty: String}
def list_quant(shared: Bool) -> String:
  Bool.pick(String, shared, "&2", "&1")
def show_instance(i: Instance) -> String:
  match i:
    case Templates{ts}: show_tpls(ts)
    case StaticArgs{values}: String.append(String.join(values, ", "), ",")
    case ErasedNames{i, gap, h}: cat([i, ",", show_sep(gap), h, ","])
    case ErasedRefl{n, gap}: cat([n, "n,", show_sep(gap), "{==},"])
    case PickOf{pre, ty}: cat([show_sep(pre), ty, ","])
    case ListOf{pre, shared, gap, ty}: cat([show_sep(pre), list_quant(shared), ",", show_sep(gap), ty, ","])

# Term and argument list nodes combined to avoid mutual recursion in Bend.
type BT is Data:
  BVar{s: String}
  BNat{s: String}
  BWord{s: String}
  BStr{s: String}
  BQuoted{spelling: String, value: String}
  BChar{spelling: String, value: Char}
  BSucc{x: BT}
  BCons{h: BT, s1: Sep, s2: Sep, t: BT}
  BAppend{l: BT, s1: Sep, s2: Sep, r: BT}
  BParen{pre: Sep, x: BT, post: Sep}
  BLet{name: String, value: BT, gap: Sep, body: BT}
  BCon{name: String, args: BT}
  BCall{name: String, inst: Instance, args: BT}
  BList{items: BT}
  BTNil{}
  BTOne{pre: Sep, x: BT}
  BTMore{pre: Sep, x: BT, rest: BT}

def show_bt(t: BT) -> String:
  match t:
    case BVar{s}: s
    case BNat{s}: cat([s, "n"])
    case BWord{s}: s
    case BStr{s}: cat(["\"", s, "\""])
    case BQuoted{s, _}: s
    case BChar{s, _}: cat(["'", s, "'"])
    case BSucc{x}: cat(["1n+", show_bt(x)])
    case BCons{h, s1, s2, tl}: cat([show_bt(h), show_sep(s1), "<>", show_sep(s2), show_bt(tl)])
    case BAppend{l, s1, s2, r}: cat([show_bt(l), show_sep(s1), "++", show_sep(s2), show_bt(r)])
    case BParen{pre, x, post}: cat(["(", show_sep(pre), show_bt(x), show_sep(post), ")"])
    case BLet{name, value, gap, body}: cat(["+", name, " = ", show_bt(value), ";", show_sep(gap), show_bt(body)])
    case BCon{name, args}: cat([name, "{", show_bt(args), "}"])
    case BCall{name, inst, args}: cat([name, "(", show_instance(inst), show_bt(args), ")"])
    case BList{items}: cat(["[", show_bt(items), "]"])
    case BTNil{}: ""
    case BTOne{pre, x}: cat([show_sep(pre), show_bt(x)])
    case BTMore{pre, x, rest}: cat([show_sep(pre), show_bt(x), ",", show_bt(rest)])

type BProp is Data:
  BPLet{name: String, value: BT, body: BProp}
  BPEq{s0: Sep, l: BT, s1: Sep, s2: Sep, r: BT, s3: Sep, s4: Sep, ty: String, s5: Sep}
  BPNe{s0: Sep, l: BT, s1: Sep, s2: Sep, r: BT, s3: Sep, s4: Sep, ty: String, s5: Sep}
  BPAnd{a: BProp, s1: Sep, s2: Sep, b: BProp}
  BPOrBar{a: BProp, s1: Sep, s2: Sep, b: BProp}
  BPOrCall{a: BProp, s1: Sep, b: BProp}
  BPPred{name: String, args: BT}

def show_bprop(p: BProp) -> String:
  match p:
    case BPLet{name, value, body}: cat(["+", name, " = ", show_bt(value), "\n  ", show_bprop(body)])
    case BPEq{s0, l, s1, s2, r, s3, s4, ty, s5}:
      cat(["{", show_sep(s0), show_bt(l), show_sep(s1), "==", show_sep(s2), show_bt(r), show_sep(s3), ":", show_sep(s4), ty, show_sep(s5), "}"])
    case BPNe{s0, l, s1, s2, r, s3, s4, ty, s5}:
      cat(["{", show_sep(s0), show_bt(l), show_sep(s1), "!=", show_sep(s2), show_bt(r), show_sep(s3), ":", show_sep(s4), ty, show_sep(s5), "}"])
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

def is_id_char(+c: Char) -> Bool:
  Bool.or(Char.is_alpha(c), Bool.or(Char.is_digit(c), Char.is_eq(c, Chr{95})))

def is_bend_rest(s: String, +dot: Bool) -> Bool:
  match s:
    case SNil{}: Bool.not(dot)
    case SCon{+c, r}:
      Bool.and(Bool.or(is_id_char(c), Bool.and(Bool.not(dot), Char.is_eq(c, '.'))), is_bend_rest(r, Char.is_eq(c, '.')))

def is_bend_name(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{c, r}: Bool.and(Char.is_alpha(c), is_bend_rest(r, False{}))

def is_gap(s: Sep) -> Bool:
  match s:
    case Em{}: False{}
    case Sp{n}: Nat.is_gt(n, 0n)
    case Nl{_}: True{}

def pat_reads(t: T, +at: Nat) -> Bool:
  match t:
    case Nm{s}: is_name(s)
    case Pa{u}: pat_reads(u, 0n)
    case Ap{f, x}: Bool.and(Nat.is_le(at, 7n), Bool.and(pat_reads(f, 7n), pat_reads(x, 8n)))
    case _: False{}

def lim_eq_reads(e: Eq) -> Bool:
  Eq{lhs, rhs} = e
  Bool.and(pat_reads(lhs, 7n), side_reads(rhs))

# The same lines that the file proof printed, not a second copy of an equation.
def spec_line(lines: List<&2, String>, n: Nat) -> String:
  match lines n:
    case Nil{} _: ""
    case s <> _ 0n: s
    case _ <> rest 1n+p: spec_line(rest, p)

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

def static_value(+s: String) -> Bool:
  Bool.or(str_in(s, ["&1", "&2"]), is_bend_name(s))
def static_arg(s: String) -> Bool:
  match s:
    case SCon{'~', r}: static_value(r)
    case SNil{}: False{}
    case SCon{c, r}: static_value(SCon{c, r})
def instance_reads(name: String, i: Instance) -> Bool:
  match i:
    case Templates{ts}: Bool.and(Bool.not(String.eq(name, "Bool.pick")), List.all(&2, String, x => is_bend_name(x), ts))
    case StaticArgs{+values}: Bool.and(Bool.not(List.is_empty(&2, String, values)), List.all(&2, String, x => static_arg(x), values))
    case ErasedNames{i, _, h}: Bool.and(is_bend_name(i), is_bend_name(h))
    case ErasedRefl{n, _}: is_number(n)
    case PickOf{_, ty}: Bool.and(String.eq(name, "Bool.pick"), is_bend_type(ty))
    case ListOf{_, _, _, ty}: Bool.and(String.starts_with(name, "List."), is_bend_type(ty))

# The spelling includes the escape, not the surrounding single quotes.
# Recompute it from the value, including optional zero padding in hex.
def char_hex_ok(s: String, +digits: String) -> Bool:
  match s:
    case SCon{'0', r}: char_hex_ok(r, digits)
    case rest: String.eq(String.to_lower(rest), String.append(digits, "}"))

def char_spelling(+s: String, +c: Char) -> Bool:
  match s:
    case SCon{'\\', SCon{'u', SCon{'{', +rest}}}:
      Bool.and(Nat.is_le(String.length(rest), 7n),
        Bool.and(Bool.not(String.eq(rest, "}")), char_hex_ok(rest, U32.hex(Char.to_u32(c)))))
    case "\\\"": Char.is_eq(c, '"')
    case text: String.eq(text, Char.quote(39, c))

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

# Both operators have precedence 5 and associate to the right. A bare
# infix tree cannot be the left operand of either, even if its text fits.
def is_infix(t: BT) -> Bool:
  match t:
    case BCons{_, _, _, _}: True{}
    case BAppend{_, _, _, _}: True{}
    case _: False{}

# A bare statement can start a parenthesized body or follow another
# statement, but cannot be an operand, argument, or initializer.
def is_term(t: BT) -> Bool:
  match t:
    case BLet{_, _, _, _}: False{}
    case x: Bool.not(are_items(x))
def is_atom(+t: BT) -> Bool:
  Bool.and(is_term(t), Bool.not(is_infix(t)))

def local_name(+s: String) -> Bool:
  Bool.and(is_bend_name(s), Bool.not(String.contains(s, ".")))

def plain_char(+c: Char) -> Bool:
  Bool.not(Bool.or(Char.is_eq(c, '"'), Bool.or(Char.is_eq(c, '\\'), Char.is_eq(c, '\n'))))
def bt_reads(t: BT) -> Bool:
  match t:
    case BVar{s}: is_bend_name(s)
    case BNat{s}: is_number(s)
    case BWord{+s}: Bool.and(is_number(s), Nat.is_le(String.length(s), 10n))
    case BStr{s}: List.all(&2, Char, c => plain_char(c), String.to_list(s))
    case BQuoted{s, v}: String.eq(s, String.quote(v))
    case BChar{s, c}: char_spelling(s, c)
    case BSucc{+x}: Bool.and(is_atom(x), bt_reads(x))
    case BCons{+h, _, _, +tl}: Bool.and(Bool.and(is_atom(h), bt_reads(h)), Bool.and(is_term(tl), bt_reads(tl)))
    case BAppend{+l, _, _, +r}: Bool.and(Bool.and(is_atom(l), bt_reads(l)), Bool.and(is_term(r), bt_reads(r)))
    case BParen{_, +x, _}: Bool.and(Bool.not(are_items(x)), bt_reads(x))
    case BLet{name, +value, _, +body}:
      Bool.and(local_name(name), Bool.and(Bool.and(is_term(value), bt_reads(value)), Bool.and(Bool.not(are_items(body)), bt_reads(body))))
    case BCon{name, +args}: Bool.and(is_bend_name(name), Bool.and(are_items(args), bt_reads(args)))
    case BCall{+name, inst, +args}: Bool.and(Bool.and(is_bend_name(name), instance_reads(name, inst)), Bool.and(are_items(args), bt_reads(args)))
    case BList{+items}: Bool.and(are_items(items), bt_reads(items))
    case BTNil{}: True{}
    case BTOne{_, +x}: Bool.and(is_term(x), bt_reads(x))
    case BTMore{_, +x, +rest}:
      Bool.and(Bool.and(is_term(x), bt_reads(x)),
      Bool.and(Bool.and(are_items(rest), Bool.not(is_empty(rest))), bt_reads(rest)))

def is_operand(p: BProp) -> Bool:
  match p:
    case BPLet{_, _, _}: False{}
    case BPAnd{_, _, _, _}: False{}
    case BPOrBar{_, _, _, _}: False{}
    case _: True{}

def bprop_reads(p: BProp) -> Bool:
  match p:
    case BPLet{name, +value, body}:
      Bool.and(local_name(name), Bool.and(Bool.and(is_term(value), bt_reads(value)), bprop_reads(body)))
    case BPEq{_, +l, _, _, +r, _, _, ty, _}:
      Bool.and(is_bend_type(ty), Bool.and(Bool.and(is_term(l), bt_reads(l)), Bool.and(is_term(r), bt_reads(r))))
    case BPNe{_, +l, _, _, +r, _, _, ty, _}:
      Bool.and(is_bend_type(ty), Bool.and(Bool.and(is_term(l), bt_reads(l)), Bool.and(is_term(r), bt_reads(r))))
    case BPAnd{+a, _, _, b}: Bool.and(is_operand(a), Bool.and(bprop_reads(a), bprop_reads(b)))
    case BPOrBar{+a, _, _, b}: Bool.and(is_operand(a), Bool.and(bprop_reads(a), bprop_reads(b)))
    case BPOrCall{a, _, b}: Bool.and(bprop_reads(a), bprop_reads(b))
    case BPPred{+name, +args}:
      Bool.and(Bool.and(is_bend_name(name), Bool.not(String.eq(name, "Or"))), Bool.and(are_items(args), bt_reads(args)))

def blaw_reads(b: BLaw) -> Bool:
  match b:
    case BLawEnd{lead, prop}: Bool.and(is_gap(lead), bprop_reads(prop))
    case BLawForVal{_, name, ty, rest}: Bool.and(Bool.and(is_bend_name(name), is_bend_type(ty)), blaw_reads(rest))
    case BLawForProp{_, name, prop, rest}: Bool.and(Bool.and(is_bend_name(name), bprop_reads(prop)), blaw_reads(rest))

def is_bend_law(b: BendLaw) -> Bool:
  match b:
    case BendLaw{name, body}: Bool.and(is_bend_name(name), blaw_reads(body))

# --- Values. The crate table that follows says what Ops, Ty and El are. ---

type Val<-Ty: Data, -El: Ty -> Type> is Data:
  Val{t: Ty, -v: El(t)}

type Bind<-Ty: Data, -El: Ty -> Type> is Data:
  Bind{k: String, v: Val<Ty, El>}
def bad_prop(loose: Bool) -> Type:
  match loose:
    case True{}: Unit
    case False{}: Empty
def guard_prop(ok: Bool, loose: Bool, T: Type) -> Type:
  match ok:
    case True{}: T
    case False{}: bad_prop(loose)

def look_env(-Ty: Data, -El: Ty -> Type, env: List<&2, Bind<Ty, El>>, +s: String) -> Maybe<&2, Val<Ty, El>>:
  match env:
    case Nil{}: None{}
    case Bind{k, v} <> r: Bool.pick(Maybe<&2, Val<Ty, El>>, String.eq(k, s), Some{v}, look_env(Ty, El, r, s))
# Proof-carrying pair for records with an erased invariant (e.g. Booking).
type EPair<-A: Type, -B: Type> is Type:
  EPair{-wit: A, val: B}

def epair(-A: Type, -B: Type) -> Type:
  EPair<A, B>

def epair_val(-A: Type, -B: Type, p: EPair<A, B>) -> B:
  match p:
    case EPair{w, v}: v

type LV<-A: Data, -N: Data> is Data:
  LBad{}
  LNum{-n: N}
  LBoo{-b: Bool}
  LVal{v: A}

def digits(s: String, acc: Nat) -> Nat:
  match s:
    case SNil{}: acc
    case SCon{Chr{c}, r}: digits(r, Nat.add(Nat.mul(acc, 10n), Nat.sub(U32.to_nat(c), 48n)))

# A shortcut must prove its Nat is the decoding of these very digits.
# Without an entry, the ordinary decimal interpreter still applies.
type LawNat is Data:
  LawNat{text: String, value: Nat, -meaning: {digits(text, 0n) == value : Nat}}
type LawWord is Data:
  LawWord{text: String, value: U32, -meaning: {digits(text, 0n) == U32.to_nat(value) : Nat}}

# --- What src/laws.rt says ---

# Neither Ch nor W32 is the domain of a target binder.
def char_type() -> {El(real_ops(), Ch{}) == Char : Type}: {==}
def char_source() -> {bend_type_of("Char") == Ch{} : Ty}: {==}
def char_binder() -> {rt_type_of("ℕ") == Num{} : Ty}: {==}
def word_type() -> {El(real_ops(), W32{}) == U32 : Type}: {==}
def word_source() -> {bend_type_of("U32") == W32{} : Ty}: {==}
def word_target() -> {ty_name(W32{}) == "ℕ" : String}: {==}

def law_word(-ops: Ops, +s: String, ws: List<&2, LawWord>) -> Val<Ty, El(ops)>:
  match ws:
    case Nil{}: bad(ops)
    case LawWord{text, x, _} <> rest:
      Bool.pick(Val<Ty, El(ops)>, String.eq(s, text), Val{W32{}, x}, law_word(ops, s, rest))

def law_digits(+s: String, ns: List<&2, LawNat>) -> Nat:
  match ns:
    case Nil{}: digits(s, 0n)
    case LawNat{text, value, _} <> rest:
      Bool.pick(Nat, String.eq(s, text), value, law_digits(s, rest))

def eval_name(+ops: Ops, m: Maybe<&2, Val<Ty, El(ops)>>, +s: String, +xs: List<&2, Val<Ty, El(ops)>>, k: Val<Ty, El(ops)> -> Type) -> Type:
  match m xs:
    case Some{v} Nil{}: k(v)
    case Some{_} _: k(bad(ops))
    case None{} +xs: call_name(ops, s, xs, k)
# A decimal literal in a character slot must fit before conversion. Use
# binary digits, not a unary chain of U32.inc for a large code point.
def rt_char(-ops: Ops, t: T) -> Val<Ty, El(ops)>:
  match t:
    case Pa{x}: rt_char(ops, x)
    case Nu{+s}: Bool.pick(Val<Ty, El(ops)>, is_char_code(Nu{s}), Val{Ch{}, B.char_from_bin(B.dec_to_bin(s))}, bad(ops))
    case _: bad(ops)

def rt_arg(-ops: Ops, head: Bool, t: T, v: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match head t:
    case False{} _: v
    case True{} Nm{_}: v
    case True{} u: rt_char(ops, u)
def rt_digits(-ops: Ops, +s: String) -> Val<Ty, El(ops)>:
  Bool.pick(Val<Ty, El(ops)>, direct_word(), law_word(ops, s, law_words()),
    Bool.pick(Val<Ty, El(ops)>, direct_char(), rt_char(ops, Nu{s}), mk_num(ops, law_digits(s, law_nats()))))

# Inspect the initializer even if the body ignores the local. Pass the
# affine continuation to just one branch; a type error is not a binding.
def rt_local(-ops: Ops, v: Val<Ty, El(ops)>,
  body: Val<Ty, El(ops)> -> (Val<Ty, El(ops)> -> Type) -> Type,
  k: Val<Ty, El(ops)> -> Type) -> Type:
  match v:
    case Val{Num{}, n}: body(Val{Num{}, n}, k)
    case _: k(bad(ops))

def eval_rt(+ops: Ops, t: T, +env: List<&2, Bind<Ty, El(ops)>>, +xs: List<&2, Val<Ty, El(ops)>>, k: Val<Ty, El(ops)> -> Type) -> Type:
  match t xs:
    case Nm{+s} +xs: eval_name(ops, look_env(Ty, El(ops), env, s), s, xs, k)
    case Nu{s} Nil{}: k(rt_digits(ops, s))
    case Ap{+f, +x} +xs: eval_rt(ops, x, env, Nil{}, vx =>
      eval_rt(ops, f, env, rt_arg(ops, is_scon(f), law_unwrap(x), vx) <> xs, k))
    case Pa{u} +xs: eval_rt(ops, u, env, xs, k)
    case Op{o, x, y} Nil{}: eval_rt(ops, x, env, Nil{}, vx => eval_rt(ops, y, env, Nil{}, vy => k(op_val(ops, o, vx, vy))))
    case Le{name, Some{"ℕ"}, x, u} Nil{}:
      eval_rt(ops, x, env, Nil{}, vx =>
        rt_local(ops, vx, v => next => eval_rt(ops, u, Bind{name, v} <> env, Nil{}, next), k))
    case _ _: k(bad(ops))

def eval_lit(+ops: Ops, t: T, +xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match t xs:
    case Nm{s} xs: name_val(ops, s, xs)
    case Nu{s} Nil{}: mk_num(ops, digits(s, 0n))
    case Ap{+f, +x} xs: eval_lit(ops, f, Bool.pick(Val<Ty, El(ops)>, is_scon(f), rt_char(ops, x), eval_lit(ops, x, Nil{})) <> xs)
    case Pa{u} xs: eval_lit(ops, u, xs)
    case Op{o, x, y} Nil{}: op_val(ops, o, eval_lit(ops, x, Nil{}), eval_lit(ops, y, Nil{}))
    case _ _: bad(ops)
def says_cl(+ops: Ops, +loose: Bool, c: Cl, +env: List<&2, Bind<Ty, El(ops)>>) -> Type:
  match c:
    case CPa{u}: says_cl(ops, loose, u, env)
    case COr{a, b}: Or(says_cl(ops, loose, a, env), says_cl(ops, loose, b, env))
    case CEq{l, r}: eval_rt(ops, l, env, Nil{}, vl => eval_rt(ops, r, env, Nil{}, vr => same_val(ops, loose, vl, vr)))
    case CNe{l, r}: eval_rt(ops, l, env, Nil{}, vl => eval_rt(ops, r, env, Nil{}, vr => diff_val(ops, loose, vl, vr)))
def bind_vars(+ops: Ops, vs: List<&2, String>, +ty: Ty, +env: List<&2, Bind<Ty, El(ops)>>, k: List<&2, Bind<Ty, El(ops)>> -> Type) -> Type:
  match vs:
    case Nil{}: k(env)
    case v <> more: @x: El(ops, ty) -> bind_vars(ops, more, ty, Bind{v, Val{ty, x}} <> env, k)

type CQ is Data:
  CUser{}
  CErased{}
  CLimit{}
  CScalar{key: String, char: Bool}

type LBind<-Ty: Data, -El: Ty -> Type> is Data:
  LBind{k: String, v: LV<Val<Ty, El>, B.Bin>}

def look_lv(-Ty: Data, -El: Ty -> Type, env: List<&2, LBind<Ty, El>>, +s: String) -> Maybe<&2, LV<Val<Ty, El>, B.Bin>>:
  match env:
    case Nil{}: None{}
    case LBind{k, v} <> r: Bool.pick(Maybe<&2, LV<Val<Ty, El>, B.Bin>>, String.eq(k, s), Some{v}, look_lv(Ty, El, r, s))

def env_lv(-ops: Ops, env: List<&2, Bind<Ty, El(ops)>>) -> List<&2, LBind<Ty, El(ops)>>:
  match env:
    case Nil{}: Nil{}
    case Bind{k, v} <> r: LBind{k, val_lv(ops, v)} <> env_lv(ops, r)

def lim_op(-Ty: Data, -El: Ty -> Type, +o: String, x: LV<Val<Ty, El>, B.Bin>, y: LV<Val<Ty, El>, B.Bin>) -> LV<Val<Ty, El>, B.Bin>:
  match x y:
    case LBoo{a} LBoo{b}:
      Bool.pick(LV<Val<Ty, El>, B.Bin>, String.eq(o, "&&"), LBoo{Bool.and(a, b)},
      Bool.pick(LV<Val<Ty, El>, B.Bin>, String.eq(o, "||"), LBoo{Bool.or(a, b)}, LBad{}))
    case LNum{a} LNum{b}:
      Bool.pick(LV<Val<Ty, El>, B.Bin>, String.eq(o, "+"), LNum{B.bin_add(a, b)},
      Bool.pick(LV<Val<Ty, El>, B.Bin>, String.eq(o, "-"), LNum{B.bin_sub(a, b)},
      Bool.pick(LV<Val<Ty, El>, B.Bin>, String.eq(o, "*"), LNum{B.bin_mul(a, b)}, LBad{})))
    case _ _: LBad{}

def lim_prim(
  -ops: Ops, +s: String, +xs: List<&2, LV<Val<Ty, El(ops)>, B.Bin>>
) -> LV<Val<Ty, El(ops)>, B.Bin>:
  match xs:
    case Nil{}:
      Bool.pick(LV<Val<Ty, El(ops)>, B.Bin>, String.eq(s, "true"), LBoo{True{}},
      Bool.pick(LV<Val<Ty, El(ops)>, B.Bin>, String.eq(s, "false"), LBoo{False{}}, lim_call(ops, s, Nil{})))
    case Con{LBoo{a}, Nil{}}:
      Bool.pick(LV<Val<Ty, El(ops)>, B.Bin>, String.eq(s, "not"), LBoo{Bool.not(a)}, lim_call(ops, s, [LBoo{a}]))
    case Con{LNum{a}, Con{LNum{b}, Nil{}}}:
      Bool.pick(LV<Val<Ty, El(ops)>, B.Bin>, String.eq(s, "leb"), LBoo{B.bin_is_le(a, b)},
      Bool.pick(LV<Val<Ty, El(ops)>, B.Bin>, String.eq(s, "ltb"), LBoo{B.bin_is_lt(a, b)},
      Bool.pick(LV<Val<Ty, El(ops)>, B.Bin>, String.eq(s, "eqb"), LBoo{B.bin_is_eq(a, b)},
        lim_call(ops, s, [LNum{a}, LNum{b}]))))
    case rest: lim_call(ops, s, rest)

def eval_lim_res(
  -ops: Ops, m: Maybe<&2, LV<Val<Ty, El(ops)>, B.Bin>>, +s: String, +xs: List<&2, LV<Val<Ty, El(ops)>, B.Bin>>
) -> LV<Val<Ty, El(ops)>, B.Bin>:
  match m:
    case Some{v}:
      match xs:
        case Nil{}: v
        case _: LBad{}
    case None{}: lim_prim(ops, s, xs)

def eval_lim(
  -ops: Ops, t: T, +env: List<&2, LBind<Ty, El(ops)>>, +xs: List<&2, LV<Val<Ty, El(ops)>, B.Bin>>
) -> LV<Val<Ty, El(ops)>, B.Bin>:
  match t:
    case Nm{+s}: eval_lim_res(ops, look_lv(Ty, El(ops), env, s), s, xs)
    case Nu{s}:
      match xs:
        case Nil{}: LNum{B.dec_to_bin(s)}
        case _: LBad{}
    case Pa{u}: eval_lim(ops, u, env, xs)
    case Ap{f, x}:
      eval_lim(ops, f, env,
        eval_lim(ops, x, env, Nil{}) <> xs)
    case Op{o, x, y}:
      match xs:
        case Nil{}:
          lim_op(Ty, El(ops), o,
            eval_lim(ops, x, env, Nil{}),
            eval_lim(ops, y, env, Nil{}))
        case _: LBad{}
    case _: LBad{}

def is_some_lv(-Ty: Data, -El: Ty -> Type, m: Maybe<&2, LV<Val<Ty, El>, B.Bin>>) -> Bool:
  match m:
    case Some{_}: True{}
    case None{}: False{}

def has_bound_var(-Ty: Data, -El: Ty -> Type, t: T, +env: List<&2, LBind<Ty, El>>) -> Bool:
  match t:
    case Nm{s}: is_some_lv(Ty, El, look_lv(Ty, El, env, s))
    case Nu{_}: False{}
    case Pa{u}: has_bound_var(Ty, El, u, env)
    case Ap{f, x}: Bool.or(has_bound_var(Ty, El, f, env), has_bound_var(Ty, El, x, env))
    case Op{_, x, y}: Bool.or(has_bound_var(Ty, El, x, env), has_bound_var(Ty, El, y, env))
    case _: False{}

def lim_eq_ty(-Ty: Data, -El: Ty -> Type, loose: Bool, u: LV<Val<Ty, El>, B.Bin>, v: LV<Val<Ty, El>, B.Bin>) -> Type:
  match u v:
    case LBoo{a} LBoo{b}: {a == b : Bool}
    case LNum{a} LNum{b}: {a == b : B.Bin}
    case _ _: bad_prop(loose)

def says_lim_cl(
  -ops: Ops, +loose: Bool, c: Cl, +env: List<&2, Bind<Ty, El(ops)>>
) -> Type:
  match c:
    case CPa{u}: says_lim_cl(ops, loose, u, env)
    case CEq{+l, r}:
      +lenv = env_lv(ops, env)
      guard_prop(has_bound_var(Ty, El(ops), l, lenv), loose,
        lim_eq_ty(Ty, El(ops), loose,
          eval_lim(ops, l, lenv, Nil{}),
          eval_lim(ops, r, lenv, Nil{})))
    case _: bad_prop(loose)

# Decode only the named Nat, only inside its own exact range implication.
# The guard itself still runs over the original Nat through eval_lim.
def scalar_body(+ops: Ops, loose: Bool, +key: String, char: Bool, m: Maybe<&2, Val<Ty, El(ops)>>,
  env: List<&2, Bind<Ty, El(ops)>>, k: List<&2, Bind<Ty, El(ops)>> -> Type) -> Type:
  match m:
    case Some{Val{Num{}, n}}:
      k(Bind{key, Bool.pick(Val<Ty, El(ops)>, char, Val{Ch{}, B.char_from_bin(B.nat_to_bin(n))}, Val{W32{}, B.u32_from_bin(B.nat_to_bin(n))})} <> env)
    case _: bad_prop(loose)
def cond_arrow(+ops: Ops, +loose: Bool, c: Cl, +env: List<&2, Bind<Ty, El(ops)>>, qs: List<&2, CQ>, -U: Type, -L: Type,
  k: List<&2, Bind<Ty, El(ops)>> -> List<&2, CQ> -> Type) -> Type:
  match qs:
    case Nil{}: @h: U -> k(env, Nil{})
    case CUser{} <> more: @h: U -> k(env, more)
    case CErased{} <> more: @-h: U -> k(env, more)
    case CLimit{} <> more: @-h: L -> k(env, more)
    case CScalar{+key, char} <> more:
      guard_prop(Bool.and(is_name(key), String.eq(key, bound_name(c))), loose,
        @-h: L -> scalar_body(ops, loose, key, char, look_env(Ty, El(ops), env, key), env, e => k(e, more)))

def rt_ty_ok(+ty: String) -> Bool:
  +t = rt_type_of(ty)
  +n = ty_name(t)
  Bool.and(Bool.not(is_bad(t)), Bool.and(Bool.not(is_pr(t)), Bool.or(String.eq(ty, n), String.eq(ty, String.append("specs.", n)))))
def says_law(+ops: Ops, +loose: Bool, l: Law, +env: List<&2, Bind<Ty, El(ops)>>, qs: List<&2, CQ>) -> Type:
  match l:
    case LClaim{c}: says_cl(ops, loose, c, env)
    case LFor{vs, +ty, rest}: guard_prop(rt_ty_ok(ty), loose, bind_vars(ops, vs, rt_type_of(ty), env, e => says_law(ops, loose, rest, e, qs)))
    case LCond{+c, rest}:
      cond_arrow(ops, loose, c, env, qs, says_cl(ops, Bool.not(loose), c, env), says_lim_cl(ops, Bool.not(loose), c, env),
        e => q => says_law(ops, loose, rest, e, q))
def says_rt(+ops: Ops, r: RtLaw, qs: List<&2, CQ>, loose: Bool) -> Type:
  RtLaw{_, _, body} = r
  says_law(ops, loose, body, Nil{}, qs)

# --- What LAWS.bend says ---

def one_val(-ops: Ops, vs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match vs:
    case Con{v, Nil{}}: v
    case _: bad(ops)
def local_ok(-ops: Ops, v: Val<Ty, El(ops)>) -> Bool:
  match v:
    case Val{t, _}: Bool.not(is_bad(t))
def instance_key(i: Instance) -> String:
  match i:
    case Templates{ts}: List.foldr(&2, String, String, t => r => cat(["~", t, r]), ts, "")
    case StaticArgs{values}: String.append("#", String.join(values, "#"))
    # Only a proved index-independent operation gets this key. Keep the law's guard.
    case ErasedNames{_, _, _}: "#-"
    case ErasedRefl{_, _}: "#-"
    case PickOf{_, ty}: cat(["#", ty_name(bend_type_of(ty))])
    case ListOf{_, shared, _, ty}: cat(["#", list_quant(shared), "#", ty_name(bend_type_of(ty))])
# Closed numerals are literals. Otherwise use the abstract addition at
# every depth; real_succ and both concrete implications justify this step.
def numeral(t: BT) -> Bool:
  match t:
    case BNat{_}: True{}
    case BSucc{x}: numeral(x)
    case _: False{}
def bend_succ(+ops: Ops, literal: Bool, v: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:
  match literal v:
    case True{} Val{Num{}, n}: Val{Num{}, 1n+n}
    case False{} x: op_val(ops, "+", x, mk_num(ops, 1n))
    case _ _: bad(ops)
def expected(ts: List<&2, Ty>) -> Ty:
  match ts:
    case Nil{}: Bad{}
    case t <> _: t
def item_types(items: BT, +elem: Ty) -> List<&2, Ty>:
  match items:
    case BTOne{_, _}: [elem]
    case BTMore{_, _, r}: elem <> item_types(r, elem)
    case _: Nil{}
def bend_list(+ops: Ops, +ty: Ty, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match xs:
    case Nil{}: bend_ctr(ops, ty, "Nil", [])
    case x <> r: bend_ctr(ops, ty, "Con", [x, bend_list(ops, ty, r)])
# Propagate the context into each constructor, including [] and None{}.
# The enclosing call or equality still checks the resulting Val tags.
def eval_bt(+ops: Ops, t: BT, +env: List<&2, Bind<Ty, El(ops)>>, +ts: List<&2, Ty>) -> List<&2, Val<Ty, El(ops)>>:
  match t:
    case BVar{+s}: [Maybe.default(&2, Val<Ty, El(ops)>, look_env(Ty, El(ops), env, s), bad(ops))]
    case BNat{s}: [mk_num(ops, law_digits(s, law_nats()))]
    case BWord{s}: [law_word(ops, s, law_words())]
    case BStr{s}: [bend_str(ops, s)]
    case BQuoted{_, v}: [bend_str(ops, v)]
    case BChar{_, c}: [Val{Ch{}, c}]
    case BSucc{+x}: [bend_succ(ops, numeral(x), one_val(ops, eval_bt(ops, x, env, [Num{}])))]
    case BCons{h, _, _, tl}:
      +ty = expected(ts)
      [bend_ctr(ops, ty, "Con", [one_val(ops, eval_bt(ops, h, env, ctor_field_types(ty, "Con"))), one_val(ops, eval_bt(ops, tl, env, [ty]))])]
    case BAppend{l, _, _, r}:
      +params = bend_params("String.append")
      [bend_call(ops, "String.append", [one_val(ops, eval_bt(ops, l, env, params)), one_val(ops, eval_bt(ops, r, env, List.tail(&2, Ty, params)))])]
    case BParen{_, x, _}: eval_bt(ops, x, env, ts)
    case BLet{name, value, _, body}:
      +v = one_val(ops, eval_bt(ops, value, env, Nil{}))
      Bool.pick(List<&2, Val<Ty, El(ops)>>, local_ok(ops, v),
        eval_bt(ops, body, Bind{name, v} <> env, ts), [bad(ops)])
    case BCon{+name, args}:
      +ty = expected(ts)
      [bend_ctr(ops, ty, name, eval_bt(ops, args, env, ctor_field_types(ty, name)))]
    case BCall{name, inst, args}:
      +key = String.append(name, instance_key(inst))
      [bend_call(ops, key, eval_bt(ops, args, env, bend_params(key)))]
    case BList{+items}:
      +ty = expected(ts)
      [bend_list(ops, ty, eval_bt(ops, items, env, item_types(items, expected(ctor_field_types(ty, "Con")))))]
    case BTNil{}: Nil{}
    case BTOne{_, x}: [one_val(ops, eval_bt(ops, x, env, ts))]
    case BTMore{_, x, rest}: one_val(ops, eval_bt(ops, x, env, ts)) <> eval_bt(ops, rest, env, List.tail(&2, Ty, ts))
def says_bprop(+ops: Ops, +loose: Bool, p: BProp, +env: List<&2, Bind<Ty, El(ops)>>) -> Type:
  match p:
    case BPLet{name, value, body}:
      +v = one_val(ops, eval_bt(ops, value, env, Nil{}))
      guard_prop(local_ok(ops, v), loose, says_bprop(ops, loose, body, Bind{name, v} <> env))
    case BPEq{_, l, _, _, r, _, _, ty, _}:
      +t = bend_type_of(ty)
      same_val_at(ops, loose, t, one_val(ops, eval_bt(ops, l, env, [t])), one_val(ops, eval_bt(ops, r, env, [t])))
    case BPNe{_, l, _, _, r, _, _, ty, _}:
      +t = bend_type_of(ty)
      diff_val_at(ops, loose, t, one_val(ops, eval_bt(ops, l, env, [t])), one_val(ops, eval_bt(ops, r, env, [t])))
    case BPAnd{a, _, _, b}: Pair(says_bprop(ops, loose, a, env), says_bprop(ops, loose, b, env))
    case BPOrBar{a, _, _, b}: Or(says_bprop(ops, loose, a, env), says_bprop(ops, loose, b, env))
    case BPOrCall{a, _, b}: Or(says_bprop(ops, loose, a, env), says_bprop(ops, loose, b, env))
    case BPPred{+name, args}: bend_pred(ops, loose, name, eval_bt(ops, args, env, bend_params(name)))
def for_val(+ops: Ops, q: BQ, +ty: Ty, k: Val<Ty, El(ops)> -> Type) -> Type:
  match q:
    case BQ0{}: @-x: El(ops, ty) -> k(Val{ty, x})
    case _: @x: El(ops, ty) -> k(Val{ty, x})
def for_prop(q: BQ, -A: Type, -B: Type) -> Type:
  match q:
    case BQ0{}: @-h: A -> B
    case _: @h: A -> B
def says_blaw(+ops: Ops, +loose: Bool, b: BLaw, +env: List<&2, Bind<Ty, El(ops)>>) -> Type:
  match b:
    case BLawEnd{_, prop}: says_bprop(ops, loose, prop, env)
    case BLawForVal{q, name, +ty, rest}: guard_prop(Bool.not(is_bad(bend_type_of(ty))), loose, for_val(ops, q, bend_type_of(ty), v => says_blaw(ops, loose, rest, Bind{name, v} <> env)))
    case BLawForProp{q, _, prop, rest}: for_prop(q, says_bprop(ops, Bool.not(loose), prop, env), says_blaw(ops, loose, rest, env))
def says_bend(+ops: Ops, b: BendLaw, loose: Bool) -> Type:
  BendLaw{_, body} = b
  says_blaw(ops, loose, body, Nil{})

# --- ADT correspondence: each non-builtin Ty matches its `pub data` in specs/Lib.antt ---

type Boxed<-A: Type> is Data:
  Boxed{-val: A}
type AlgNil is Data:
  AlgNil{}
type AlgCons<-A: Type, -B: Data> is Data:
  AlgCons{-head: A, tail: B}
def ap_box(-A: Type, -B: Type, bf: Boxed<@-a: A -> B>, ba: Boxed<A>) -> Boxed<B>:
  match bf ba:
    case Boxed{f} Boxed{a}: Boxed{f(a)}
def bind_box(-R: Type, b: Boxed<R>, k: @-r: R -> Type) -> Type:
  match b:
    case Boxed{r}: k(r)
def field_ty_go(+ops: Ops, is_rec: Bool, R: Type, +ty: Ty) -> Type:
  match is_rec:
    case True{}: R
    case False{}: El(ops, ty)
# Word-only products store decoded fields. This never changes rt_type_of
# for a quantifier; the source and target constructor tables check the tags.
def field_code(+f: String) -> Ty:
  Bool.pick(Ty, Bool.and(direct_word(), String.eq(f, "ℕ")), W32{}, rt_type_of(f))
def ctor_alg(+ops: Ops, +dname: String, R: Type, fs: List<&2, String>) -> Type:
  match fs:
    case Nil{}: R
    case +f <> rest:
      @-x: field_ty_go(ops, String.eq(f, dname), R, field_code(f)) -> ctor_alg(ops, dname, R, rest)
def data_algs(+ops: Ops, +dname: String, R: Type, cs: List<&2, CtorDecl>) -> Data:
  match cs:
    case Nil{}: AlgNil
    case CtorDecl{_, fs, _} <> rest:
      AlgCons<ctor_alg(ops, dname, R, fs), data_algs(ops, dname, R, rest)>
def ctor_step_go(+ops: Ops, +dname: String, +ty: Ty, R: Type,
  -f: @x: El(ops, ty) -> Boxed<R>,
  +fn: String, rest: List<&2, String>,
  is_rec: Bool,
  -a: @-x: field_ty_go(ops, is_rec, R, field_code(fn)) -> ctor_alg(ops, dname, R, rest),
  -c: @-x: field_ty_go(ops, is_rec, El(ops, ty), field_code(fn)) -> ctor_alg(ops, dname, El(ops, ty), rest)) -> Type:
  match is_rec a c:
    case True{} a c:
      @x: El(ops, ty) -> bind_box(R, f(x), r => ctor_step(ops, dname, ty, R, f, rest, a(r), c(x)))
    case False{} a c:
      @x: El(ops, field_code(fn)) -> ctor_step(ops, dname, ty, R, f, rest, a(x), c(x))
def ctor_step(+ops: Ops, +dname: String, +ty: Ty, R: Type,
  -f: @x: El(ops, ty) -> Boxed<R>,
  fs: List<&2, String>,
  -a: ctor_alg(ops, dname, R, fs),
  -c: ctor_alg(ops, dname, El(ops, ty), fs)) -> Type:
  match fs a c:
    case Nil{} a c: {f(c) == Boxed{a} : Boxed<R>}
    case +fn <> rest a c:
      ctor_step_go(ops, dname, ty, R, f, fn, rest, String.eq(fn, dname), a, c)
def ctors_step(+ops: Ops, +dname: String, +ty: Ty, R: Type,
  -f: @x: El(ops, ty) -> Boxed<R>,
  cs: List<&2, CtorDecl>,
  algs: data_algs(ops, dname, R, cs),
  ins: data_algs(ops, dname, El(ops, ty), cs)) -> Type:
  match cs algs ins:
    case Nil{} _ _: Unit
    case CtorDecl{_, fs, _} <> rest AlgCons{a, as} AlgCons{c, cs_in}:
      Pair(ctor_step(ops, dname, ty, R, f, fs, a, c), ctors_step(ops, dname, ty, R, f, rest, as, cs_in))
def data_ctors_of(m: Maybe<&2, DataDecl>) -> List<&2, CtorDecl>:
  match m:
    case None{}: Nil{}
    case Some{DataDecl{_, cs}}: cs
def field_name_ok(+dname: String, +f: String) -> Bool:
  +t = field_code(f)
  Bool.or(String.eq(f, dname), Bool.and(Bool.not(is_bad(t)), Bool.and(Bool.not(is_pr(t)), String.eq(f, ty_name(t)))))
def ctor_fields_ok(+dname: String, fs: List<&2, String>) -> Bool:
  match fs:
    case Nil{}: True{}
    case f <> r: Bool.and(field_name_ok(dname, f), ctor_fields_ok(dname, r))
def ctors_fields_ok(+dname: String, cs: List<&2, CtorDecl>) -> Bool:
  match cs:
    case Nil{}: True{}
    case CtorDecl{_, fs, res} <> r: Bool.and(String.eq(res, dname), Bool.and(ctor_fields_ok(dname, fs), ctors_fields_ok(dname, r)))
def data_iso_go(+ops: Ops, m: Maybe<&2, DataDecl>, +dname: String, +ty: Ty,
  -fold: @-R: Type -> data_algs(ops, dname, R, data_ctors_of(m)) -> @x: El(ops, ty) -> Boxed<R>,
  ins: data_algs(ops, dname, El(ops, ty), data_ctors_of(m))) -> Type:
  match m fold ins:
    case None{} _ _: Empty
    case Some{DataDecl{_, +cs}} fold ins:
      guard_prop(Bool.and(Bool.not(is_bad(ty)), ctors_fields_ok(dname, cs)), False{},
        Pair(
          @-R: Type -> @algs: data_algs(ops, dname, R, cs) -> ctors_step(ops, dname, ty, R, fold(R, algs), cs, algs, ins),
          @x: El(ops, ty) -> {fold(El(ops, ty), ins, x) == Boxed{x} : Boxed<El(ops, ty)>}))
def data_iso(+ops: Ops, ds: List<&2, DataDecl>, +dname: String, +ty: Ty,
  -fold: @-R: Type -> data_algs(ops, dname, R, data_ctors_of(find_data_go(ds, dname))) -> @x: El(ops, ty) -> Boxed<R>,
  ins: data_algs(ops, dname, El(ops, ty), data_ctors_of(find_data_go(ds, dname)))) -> Type:
  data_iso_go(ops, find_data_go(ds, dname), dname, ty, fold, ins)
def data_pr_ok_go(+ops: Ops, m: Maybe<&2, DataDecl>, +dname: String, +ty: Ty,
  -fold: @-R: Type -> data_algs(ops, dname, R, data_ctors_of(m)) -> @x: El(ops, ty) -> Boxed<R>) -> Type:
  match m fold:
    case Some{DataDecl{_, Con{CtorDecl{_, +fs, +res}, Nil{}}}} _:
      guard_prop(Bool.and(Bool.not(is_bad(ty)), Bool.and(is_pr(ty), Bool.and(String.eq(res, dname), ctor_fields_ok(dname, fs)))), False{}, Unit)
    case _ _: Empty
def data_pr_ok(+ops: Ops, ds: List<&2, DataDecl>, +dname: String, +ty: Ty,
  -fold: @-R: Type -> data_algs(ops, dname, R, data_ctors_of(find_data_go(ds, dname))) -> @x: El(ops, ty) -> Boxed<R>) -> Type:
  data_pr_ok_go(ops, find_data_go(ds, dname), dname, ty, fold)
def data_is_text_go(m: Maybe<&2, DataDecl>) -> Bool:
  match m:
    case Some{DataDecl{_, Con{CtorDecl{nil, Nil{}, a}, Con{CtorDecl{cons, fs, b}, Nil{}}}}}:
      Bool.and(str_list_eq([nil, a, cons, b], ["SNil", "Text", "SCon", "Text"]), str_list_eq(fs, ["ℕ", "Text"]))
    case _: False{}
def data_is_text(ds: List<&2, DataDecl>) -> Bool:
  data_is_text_go(find_data_go(ds, "Text"))
def ctors_field_lists(cs: List<&2, CtorDecl>) -> List<&2, List<&2, String>>:
  match cs:
    case Nil{}: Nil{}
    case CtorDecl{_, fs, _} <> r: fs <> ctors_field_lists(r)
def str_lists_eq(a: List<&2, List<&2, String>>, b: List<&2, List<&2, String>>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case x <> r y <> q: Bool.and(str_list_eq(x, y), str_lists_eq(r, q))
    case _ _: False{}
def data_erased_go(m: Maybe<&2, DataDecl>, +dname: String, want: List<&2, List<&2, String>>) -> Bool:
  match m:
    case Some{DataDecl{_, +cs}}: Bool.and(ctors_fields_ok(dname, cs), str_lists_eq(ctors_field_lists(cs), want))
    case None{}: False{}
def data_erased_ok(ds: List<&2, DataDecl>, +ty: Ty, +dname: String, want: List<&2, List<&2, String>>) -> Bool:
  Bool.and(String.eq(ty_name(ty), dname), data_erased_go(find_data_go(ds, dname), dname, want))
