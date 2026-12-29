# src/kernel.rt as the translator writes it. Bend prints the whole file from these items, so
# nothing in it can go unread: a type together with how it stands for one of the specification,
# a function together with its contract, and a law. Only the bodies of functions and what a
# law claims are plain lines. laws_core.bend reads the claims. No line has a line break in it,
# so the lines give the text of the file.

type Member is Data:
  Member{name: String, params: List<&2, String>, types: List<&2, String>, tag: String}
type Shape is Data:
  Enum{}
  Struct{}
  Never{}
type KItem is Data:
  KLine{s: String}
  KGhost{mod: String, alias: String}
  KType{attrs: List<&2, String>, shape: Shape, name: String, rows: List<&2, Member>, any: Bool}
  KFn{public: Bool, note: List<&2, String>, rust: String, params: List<&2, Member>, ret: String, guard: Maybe<&2, String>, target: String, body: List<&2, String>}
  KClone{name: String, body: List<&2, String>}
  KLaw{note: List<&2, String>, rust: String, label: Maybe<&2, String>, claim: List<&2, String>}

def join(xs: List<&2, String>, +sep: String) -> String:
  match xs:
    case Nil{}: ""
    case x <> Nil{}: x
    case x <> r: String.append(x, String.append(sep, join(r, sep)))
def spaced(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}: ""
    case x <> r: String.append(" ", String.append(x, spaced(r)))
def held(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}: ""
    case x <> r: String.append(" (", String.append(x, String.append(")", held(r))))

# --- Printer ---

def show_variant(r: Member) -> String:
  match r:
    case Member{n, _, Nil{}, _}: String.concat(["    ", n, ","])
    case Member{n, _, ts, _}: String.concat(["    ", n, "(", join(ts, ", "), "),"])
def show_variants(rs: List<&2, Member>, rest: List<&2, String>) -> List<&2, String>:
  match rs:
    case Nil{}: rest
    case r <> q: show_variant(r) <> show_variants(q, rest)
def show_fields(ps: List<&2, String>, ts: List<&2, String>, rest: List<&2, String>) -> List<&2, String>:
  match ps ts:
    case p <> r t <> q: String.concat(["    pub ", p, ": ", t, ","]) <> show_fields(r, q, rest)
    case _ _: rest
def show_record(rs: List<&2, Member>, rest: List<&2, String>) -> List<&2, String>:
  match rs:
    case Con{Member{_, ps, ts, _}, _}: show_fields(ps, ts, rest)
    case _: rest
def show_model(r: Member, applied: Bool) -> String:
  match r:
    case Member{n, Nil{}, _, t}: String.concat(["    ghost ", n, " = { specs.", t, " };"])
    case Member{n, +ps, _, t}: String.concat(["    ghost ", n, " = { λ", spaced(ps), ". specs.", t, Bool.pick(String, applied, spaced(ps), ""), " };"])
def show_models(rs: List<&2, Member>, +applied: Bool, rest: List<&2, String>) -> List<&2, String>:
  match rs:
    case Nil{}: rest
    case r <> q: show_model(r, applied) <> show_models(q, applied, rest)
def model_of(+n: String, rs: List<&2, Member>, applied: Bool, any: Bool) -> List<&2, String>:
  +close = Bool.pick(List<&2, String>, any, [String.concat(["    ghost any = { specs.b2r_any_", n, " };"]), "}", ""], ["}", ""])
  "}" <> "" <> String.concat(["impl Model for ", n, " {"]) <> String.concat(["    ghost Value = { specs.", n, " };"]) <> show_models(rs, applied, close)
def show_type(s: Shape, +n: String, +rs: List<&2, Member>, any: Bool) -> List<&2, String>:
  match s:
    case Enum{}: String.concat(["pub enum ", n, " {"]) <> show_variants(rs, model_of(n, rs, True{}, any))
    case Struct{}: String.concat(["pub struct ", n, " {"]) <> show_record(rs, model_of(n, rs, True{}, any))
    case Never{}: String.concat(["pub struct ", n, " {"]) <> show_record(rs, model_of(n, rs, False{}, any))
def param_text(ps: List<&2, Member>) -> List<&2, String>:
  match ps:
    case Member{n, _, t <> _, _} <> r: String.concat([n, ": ", t]) <> param_text(r)
    case _: []
def param_names(ps: List<&2, Member>) -> List<&2, String>:
  match ps:
    case Member{n, _, _, _} <> r: n <> param_names(r)
    case _: []
def show_guard(g: Maybe<&2, String>, given: String, rest: List<&2, String>) -> List<&2, String>:
  match g:
    case None{}: rest
    case Some{f}: String.concat(["    requires fits { specs.", f, given, " ≡ true }"]) <> rest
def ends_with(ls: List<&2, String>, rest: List<&2, String>) -> List<&2, String>:
  match ls:
    case Nil{}: rest
    case l <> Nil{}: String.append(l, "}") <> rest
    case l <> r: l <> ends_with(r, rest)
def show_claim(label: Maybe<&2, String>, claim: List<&2, String>) -> List<&2, String>:
  match label claim:
    case _ Nil{}: []
    case None{} l <> r: ends_with(String.append("    ensures {", l) <> r, ["{}", ""])
    case Some{n} l <> r: ends_with(String.concat(["    ensures ", n, " {", l]) <> r, ["{}", ""])
def show_kitem(k: KItem) -> List<&2, String>:
  match k:
    case KLine{s}: [s]
    case KGhost{mod, alias}: [String.concat(["ghost { ", show_imp(ImpUse{mod, alias}), " };"])]
    case KType{attrs, s, n, rs, any}: List.append(&2, String, attrs, show_type(s, n, rs, any))
    case KFn{public, note, rust, +ps, ret, guard, target, body}:
      +given = held(param_names(ps))
      List.append(&2, String, note, "#[total]" <> String.concat([Bool.pick(String, public, "pub ", ""), "fn ", rust, "(", join(param_text(ps), ", "), ") -> ", ret]) <>
        show_guard(guard, given, String.concat(["    ensures def_eq { result ≡ specs.", target, given, " }"]) <> "{" <> List.append(&2, String, body, ["}", ""])))
    case KClone{n, body}: String.concat(["impl Clone for ", n, " {"]) <> List.append(&2, String, body, ["}", ""])
    case KLaw{note, rust, label, claim}: List.append(&2, String, note, "#[total]" <> String.concat(["pub fn ", rust, "()"]) <> show_claim(label, claim))
def show_kernel(ks: List<&2, KItem>) -> List<&2, String>:
  match ks:
    case Nil{}: []
    case k <> r: List.append(&2, String, show_kitem(k), show_kernel(r))

# --- What an item may hold ---
# A text in an item could close it and open another one. So names have the characters of a
# name, a type has no brace, and a body has neither a quote, a comment nor an attribute.

type Mark is Data:
  Safe{}
  Slash{}
  Star{}
  Semi{}
  Brace{}
  Closes{}
  Banned{}
def mark(c: Char) -> Mark:
  match c:
    case '{': Brace{}
    case '}': Closes{}
    case '/': Slash{}
    case '*': Star{}
    case ';': Semi{}
    case '"': Banned{}
    case '\'': Banned{}
    case '#': Banned{}
    case '\\': Banned{}
    case '\n': Banned{}
    case _: Safe{}
def closed(depth: Nat, k: Nat -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match depth:
    case 0n: None{}
    case 1n+d: k(d)
def step(m: Mark, slash: Bool, depth: Nat, k: Bool -> Nat -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m slash:
    case Safe{} _: k(False{}, depth)
    case Semi{} _: k(False{}, depth)
    case Slash{} False{}: k(True{}, depth)
    case Slash{} True{}: None{}
    case Star{} False{}: k(False{}, depth)
    case Star{} True{}: None{}
    case Brace{} _: k(False{}, 1n+depth)
    case Closes{} _: closed(depth, d => k(False{}, d))
    case Banned{} _: None{}
# How many braces are open after a line. None{} if it closes one more, or has a comment, a text or an attribute.
def braces(s: String, slash: Bool, depth: Nat) -> Maybe<&2, Nat>:
  match s:
    case SNil{}: Some{depth}
    case SCon{c, r}: step(mark(c), slash, depth, b => d => braces(r, b, d))
def body_ok(ls: List<&2, String>, depth: Maybe<&2, Nat>) -> Bool:
  match ls depth:
    case _ None{}: False{}
    case Nil{} Some{d}: Nat.is_eq(d, 0n)
    case l <> r Some{d}: body_ok(r, braces(l, False{}, d))
def no_brace(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{'{', _}: False{}
    case SCon{'}', _}: False{}
    case SCon{_, r}: no_brace(r)
def claim_ok(+ls: List<&2, String>) -> Bool:
  Bool.and(Bool.not(List.is_empty(&2, String, ls)), Bool.and(List.all(&2, String, l => no_brace(l), ls), body_ok(ls, Some{0n})))
def one_line(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{'\n', _}: False{}
    case SCon{_, r}: one_line(r)
def is_note(s: String) -> Bool:
  match s:
    case SCon{'/', SCon{'/', r}}: one_line(r)
    case _: False{}
def notes_ok(ls: List<&2, String>) -> Bool:
  List.all(&2, String, l => is_note(l), ls)
def law_ok(note: List<&2, String>, rust: String, label: Maybe<&2, String>, claim: List<&2, String>) -> Bool:
  Bool.and(Bool.and(notes_ok(note), is_name(rust)), Bool.and(Maybe.default(&2, Bool, Maybe.map(&2, String, Bool, l => is_name(l), label), True{}), claim_ok(claim)))
def is_letter(k: NameChar) -> Bool:
  match k:
    case Letter{}: True{}
    case _: False{}
def type_char(c: Char) -> Bool:
  match c:
    case '<': True{}
    case '>': True{}
    case '&': True{}
    case '[': True{}
    case ']': True{}
    case x: is_letter(name_char(x))
def rust_type_rest(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c, r}: Bool.and(type_char(c), rust_type_rest(r))
def rust_type(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{c, r}: Bool.and(type_char(c), rust_type_rest(r))
def all_rust_types(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> r: Bool.and(rust_type(x), all_rust_types(r))
def all_names(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> r: Bool.and(is_name(x), all_names(r))
def same_length(xs: List<&2, String>, ys: List<&2, String>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case _ <> r _ <> q: same_length(r, q)
    case _ _: False{}

def without_total(ls: List<&2, String>) -> List<&2, String>:
  match ls:
    case Nil{}: []
    case +l <> r:
      +rest = without_total(r)
      Bool.pick(List<&2, String>, String.eq(l, "    #[total]"), rest, l <> rest)
def rows_closed(rs: List<&2, Member>) -> Bool:
  match rs:
    case Nil{}: True{}
    case Member{n, +ps, ts, t} <> r:
      Bool.and(Bool.and(Bool.and(is_name(n), is_name(t)), Bool.and(Bool.and(all_names(ps), no_dups(ps)), all_rust_types(ts))), rows_closed(r))
def params_closed(ps: List<&2, Member>) -> Bool:
  match ps:
    case Nil{}: True{}
    case Member{n, Nil{}, Con{ty, Nil{}}, t} <> r: Bool.and(Bool.and(is_name(n), Bool.and(rust_type(ty), String.eq(t, ""))), params_closed(r))
    case _ <> _: False{}
def item_closed(k: KItem) -> Bool:
  match k:
    case KLine{s}: str_in(s, ["", "use core::marker::Model;", "use core::convert::Infallible;", "use core::num::MaybeNan;", "use core::num::casts::FloatCast;"])
    case KGhost{mod, alias}: imp_is_pinned(ImpUse{mod, alias})
    case KType{attrs, _, n, rs, _}: Bool.and(Bool.and(is_name(n), all_str_in(attrs, ["#[derive(Clone, Copy)]", "#[derive(Clone, Drop)]", "#[derive(Drop)]", "#[total]"])), rows_closed(rs))
    case KFn{_, note, rust, +ps, ret, guard, target, body}:
      Bool.and(Bool.and(notes_ok(note), Bool.and(all_names([rust, target, Maybe.default(&2, String, guard, "fits")]), rust_type(ret))),
        Bool.and(Bool.and(params_closed(ps), no_dups(param_names(ps))), body_ok(body, Some{0n})))
    case KClone{n, body}: Bool.and(is_name(n), body_ok(without_total(body), Some{0n}))
    case KLaw{note, rust, label, claim}: law_ok(note, rust, label, claim)
def rust_names(ks: List<&2, KItem>) -> List<&2, String>:
  match ks:
    case Nil{}: []
    case KFn{_, _, rust, _, _, _, _, _} <> r: rust <> rust_names(r)
    case KLaw{_, rust, _, _} <> r: rust <> rust_names(r)
    case _ <> r: rust_names(r)
# Ghost models can only follow the Rust imports, in the writer's order.
def ghost_rank(+alias: String) -> Nat:
  Bool.pick(Nat, String.eq(alias, "b2r_arith"), 1n,
  Bool.pick(Nat, String.eq(alias, "b2r_bits"), 2n,
  Bool.pick(Nat, String.eq(alias, "b2r_compare"), 3n,
  Bool.pick(Nat, String.eq(alias, "b2r_convert"), 4n,
  Bool.pick(Nat, String.eq(alias, "b2r_float"), 5n,
  Bool.pick(Nat, String.eq(alias, "b2r_integer"), 6n,
  Bool.pick(Nat, String.eq(alias, "b2r_numbers"), 7n,
  Bool.pick(Nat, String.eq(alias, "b2r_core"), 8n, 0n))))))))
def ghost_order_ok(ks: List<&2, KItem>, +last: Nat, +header: Bool) -> Bool:
  match ks:
    case Nil{}: True{}
    case KLine{""} <> r: ghost_order_ok(r, last, header)
    case KLine{_} <> r: Bool.and(Nat.is_eq(last, 0n), ghost_order_ok(r, last, header))
    case KGhost{_, alias} <> r:
      +rank = ghost_rank(alias)
      Bool.and(header, Bool.and(Nat.is_lt(last, rank), ghost_order_ok(r, rank, header)))
    case _ <> r: ghost_order_ok(r, last, False{})
def items_closed(+ks: List<&2, KItem>) -> Bool:
  Bool.and(no_dups(rust_names(ks)), Bool.and(ghost_order_ok(ks, 0n, True{}), List.all(&2, KItem, k => item_closed(k), ks)))

# --- An item and the specification ---

def snake_go(s: String, +prev: Bool) -> String:
  match s:
    case SNil{}: ""
    case SCon{+c, r}:
      +up = Char.is_upper(c)
      +low = Char.to_lower(c)
      +rest = snake_go(r, Bool.or(Char.is_lower(c), Char.is_digit(c)))
      Bool.pick(String, Bool.and(prev, up), SCon{'_', SCon{low, rest}}, SCon{low, rest})
def strip_tag(+p: Char, s: String) -> Maybe<&2, String>:
  match s:
    case SCon{c, SCon{'_', r}}: Bool.pick(Maybe<&2, String>, Char.is_eq(c, p), Some{r}, None{})
    case _: None{}
def has_num_suffix(full: String, base: String) -> Bool:
  match full base:
    case SCon{'_', +d} SNil{}: Bool.and(Bool.not(String.eq(d, "")), all_digits(d))
    case SCon{b, q} SCon{a, r}: Bool.and(Char.is_eq(a, b), has_num_suffix(q, r))
    case _ _: False{}
def rust_stem_ok(+r: String, +b: String, +rust: String, +target: String, +rnames: List<&2, String>, +fnames: List<&2, String>) -> Bool:
  Bool.or(String.eq(r, b),
    Bool.or(Bool.and(has_num_suffix(r, b), Bool.not(str_in(rust, fnames))),
      Bool.and(has_num_suffix(b, r), Bool.not(str_in(target, rnames)))))
def rust_fits_base(+rust: String, +b: String, +target: String, +rnames: List<&2, String>, +fnames: List<&2, String>) -> Bool:
  Bool.or(rust_stem_ok(rust, b, rust, target, rnames, fnames),
    Maybe.default(&2, Bool, Maybe.map(&2, String, Bool, r => rust_stem_ok(r, b, rust, target, rnames, fnames), strip_tag('b', rust)), False{}))
def rust_ok(+rust: String, +target: String, +rnames: List<&2, String>, +fnames: List<&2, String>) -> Bool:
  Bool.or(rust_fits_base(rust, snake_go(target, False{}), target, rnames, fnames),
    Maybe.default(&2, Bool, Maybe.map(&2, String, Bool, t => rust_fits_base(rust, snake_go(t, False{}), target, rnames, fnames), strip_tag('k', target)), False{}))

# AnTT uses one numeric type. The range table distinguishes Nat from U32 and Char.
def rust_matches(+rust: String, +ty: String, rg: Rg, field: Bool) -> Bool:
  match rg:
    case Whole{}: Bool.and(String.eq(ty, "ℕ"), String.eq(rust, "u64"))
    case Low{}: Bool.and(String.eq(ty, "ℕ"), String.eq(rust, "u32"))
    case Code{}: Bool.and(String.eq(ty, "ℕ"), String.eq(rust, "u32"))
    case _:
      Bool.pick(Bool, String.eq(ty, "Bool"), String.eq(rust, "bool"),
        Bool.pick(Bool, String.eq(ty, "b2r_float.Float"), String.eq(rust, "MaybeNan<f32>"),
          Bool.and(Bool.not(String.eq(ty, "ℕ")), Bool.or(String.eq(rust, ty),
            Bool.and(field, String.eq(rust, String.concat(["Box<", ty, ">"])))))))
def fields_ok(ts: List<&2, String>, fs: List<&2, String>, rs: List<&2, Rg>) -> Bool:
  match ts fs rs:
    case Nil{} Nil{} Nil{}: True{}
    case t <> ts f <> fs r <> rs: Bool.and(rust_matches(t, f, r, True{}), fields_ok(ts, fs, rs))
    case _ _ _: False{}
def row_ok(r: Member, c: CtorDecl, applied: Bool) -> Bool:
  match r c:
    case Member{_, ps, +ts, t} CtorDecl{+d, +fields, _}:
      Bool.and(String.eq(t, d), Bool.and(same_length(ps, ts), Bool.pick(Bool, applied, fields_ok(ts, fields, rg_fields(d)), same_length(fields, []))))
def rows_match(rs: List<&2, Member>, cs: List<&2, CtorDecl>, +applied: Bool) -> Bool:
  match rs cs:
    case Nil{} Nil{}: True{}
    case r <> q c <> d: Bool.and(row_ok(r, c, applied), rows_match(q, d, applied))
    case _ _: False{}
def named_as(rs: List<&2, Member>, n: String) -> Bool:
  match rs:
    case Con{Member{m, _, _, _}, Nil{}}: String.eq(m, n)
    case _: False{}
def never_as(rs: List<&2, Member>, n: String) -> Bool:
  match rs:
    case Con{Member{m, Con{p, Nil{}}, Con{ty, Nil{}}, _}, Nil{}}:
      Bool.and(String.eq(m, n), Bool.and(String.eq(p, "never"), String.eq(ty, "Infallible")))
    case _: False{}
def shape_ok(s: Shape, rs: List<&2, Member>, n: String) -> Bool:
  match s:
    case Enum{}: True{}
    case Struct{}: named_as(rs, n)
    case Never{}: never_as(rs, n)
def takes_fields(s: Shape) -> Bool:
  match s:
    case Never{}: False{}
    case _: True{}
def type_ok(d: Maybe<&2, DataDecl>, rs: List<&2, Member>, applied: Bool) -> Bool:
  match d:
    case Some{DataDecl{_, cs}}: rows_match(rs, cs, applied)
    case None{}: False{}
def params_ok(ps: List<&2, Member>, ret: String, sig: List<&2, String>, rs: List<&2, Rg>) -> Bool:
  match ps sig rs:
    case Nil{} Con{ty, Nil{}} Con{r, Nil{}}: rust_matches(ret, ty, r, False{})
    case Member{_, _, Con{t, Nil{}}, _} <> p ty <> q r <> rest:
      Bool.and(rust_matches(t, ty, r, False{}), params_ok(p, ret, q, rest))
    case _ _ _: False{}
def fits_sig(m: Maybe<&2, List<&2, String>>, ps: List<&2, Member>, ret: String, +name: String) -> Bool:
  match m:
    case Some{sig}: params_ok(ps, ret, sig, List.append(&2, Rg, rg_needs(name), [rg_gives(name)]))
    case None{}: False{}
def guard_is(g: Maybe<&2, String>, target: String, guards: List<&2, String>) -> Bool:
  match g:
    case None{}: True{}
    case Some{+f}: Bool.and(String.eq(owner(f), target), str_in(f, guards))
def kitem_ok(k: KItem, +sf: SpecFile, +guards: List<&2, String>, +rnames: List<&2, String>, +fnames: List<&2, String>) -> Bool:
  match k:
    case KType{_, +s, +n, +rs, _}: Bool.and(shape_ok(s, rs, n), type_ok(find_data_go(file_datas(sf), n), rs, takes_fields(s)))
    case KFn{_, _, rust, ps, ret, guard, +target, _}:
      Bool.and(rust_ok(rust, target, rnames, fnames), Bool.and(fits_sig(def_sig(sf, target), ps, ret, target), guard_is(guard, target, guards)))
    case _: True{}
def items_ok(ks: List<&2, KItem>, +sf: SpecFile, +guards: List<&2, String>, +rnames: List<&2, String>, +fnames: List<&2, String>) -> Bool:
  match ks:
    case Nil{}: True{}
    case k <> r: Bool.and(kitem_ok(k, sf, guards, rnames, fnames), items_ok(r, sf, guards, rnames, fnames))
# The functions that others can call, each with its name in Rust, and the guards that their contracts name.
def functions(ks: List<&2, KItem>) -> List<&2, String>:
  match ks:
    case Nil{}: []
    case KFn{True{}, _, _, _, _, _, target, _} <> r: target <> functions(r)
    case _ <> r: functions(r)
def required(ks: List<&2, KItem>) -> List<&2, String>:
  match ks:
    case Nil{}: []
    case KFn{_, _, _, _, _, Some{g}, _, _} <> r: g <> required(r)
    case _ <> r: required(r)
def kernel_ok(+ks: List<&2, KItem>, +sf: SpecFile) -> Bool:
  +fns = functions(ks)
  Bool.and(Bool.and(no_dups(fns), items_closed(ks)),
    items_ok(ks, sf, guards_of(file_defs(sf), all_def_names(file_defs(sf)), fns), rust_names(ks), fns))
