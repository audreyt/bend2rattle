# The F32 table (spliced into the per-crate table, before `name`).
# Base only declares the F32 operations, so Bend cannot compute them. Each row
# assumes that one exact AnTT tree, as in src/f32.ts, means one Bend operation.
# A proof writes an operation as `#add`, which no AnTT text can spell, and
# `f32_eqs` puts the AnTT tree back. That has to give the tree of the file.
type Row is Data:
  Row{op: String, tree: T, val: Val}

# --- The AnTT side ---

def f32_ap(xs: List<&2, T>, f: T) -> T:
  match xs:
    case Nil{}: f
    case x <> r: f32_ap(r, Ap{f, x})
def f32_tree(f: String, xs: List<&2, T>) -> T:
  Pa{f32_ap(xs, Nm{f})}
def f32_single() -> T:
  Nm{"b2r_float.binary32"}
def f32_of_bits(bits: T) -> T:
  f32_tree("b2r_float.canonicalize", [f32_tree("b2r_bits.of_bits", [f32_single(), bits])])
def f32_arith(f: String, a: T, b: T) -> T:
  f32_tree(f, [f32_single(), Pa{a}, Pa{b}])
def f32_whole(direction: String, a: T) -> T:
  f32_tree("b2r_arith.to_whole", [Nm{direction}, f32_single(), Pa{a}])
def f32_compare(f: String, a: T, b: T) -> T:
  f32_tree(f, [Pa{a}, Pa{b}])
def f32_is_nan(a: T) -> T:
  f32_tree("b2r_float.is_nan", [Pa{a}])
def f32_unless_nan(+a: T, t: T) -> T:
  f32_tree("cond", [f32_is_nan(a), Pa{a}, t])
def f32_wide(a: T) -> T:
  f32_tree("b2r_convert.rounded", [Nm{"b2r_float.binary64"}, Pa{a}])
def f32_narrow(t: T) -> T:
  f32_tree("b2r_convert.rounded", [f32_single(), t])
def f32_model(f: String, +a: T) -> T:
  f32_unless_nan(a, f32_narrow(f32_tree(f, [f32_wide(a)])))
def f32_model2(f: String, +a: T, +b: T) -> T:
  f32_unless_nan(a, f32_unless_nan(b, f32_narrow(f32_tree(f, [f32_wide(a), f32_wide(b)]))))
def f32_pow(+a: T, +b: T) -> T:
  +one = f32_of_bits(Nu{"1065353216"})
  f32_tree("cond", [
    Pa{Op{"||", f32_ap([Pa{a}, one], Nm{"b2r_compare.eq"}), f32_ap([Pa{b}, f32_of_bits(Nu{"0"})], Nm{"b2r_compare.eq"})}},
    one, f32_model2("b2r_core.power_model.powf", a, b)])
def f32_of_nat(a: T) -> T:
  f32_tree("b2r_convert.of_int", [f32_single(), f32_tree("b2r_integer.pos", [Pa{a}])])
def f32_to_u32(+a: T) -> T:
  f32_tree("cond", [
    f32_tree("b2r_compare.lt", [Pa{a}, f32_of_bits(Nu{"1333788672"})]),
    f32_tree("b2r_numbers.float_as_unsigned", [Nu{"32"}, Pa{a}]), Nu{"0"}])

# --- The Bend side ---

def f32_val1(xs: List<&2, Val>, k: F32 -> Val) -> Val:
  match xs:
    case Con{Ok{F32T{}, a}, Nil{}}: k(a)
    case _: Bad{}
def f32_val2(xs: List<&2, Val>, k: F32 -> F32 -> Val) -> Val:
  match xs:
    case Con{Ok{F32T{}, a}, Con{Ok{F32T{}, b}, Nil{}}}: k(a)(b)
    case _: Bad{}
def f32_bin(xs: List<&2, Val>, k: B.Bin -> Val) -> Val:
  match xs:
    case Con{Ok{Num{}, n}, Nil{}}: k(B.nat_to_bin(n))
    case Con{Ok{Big{}, b}, Nil{}}: k(b)
    case _: Bad{}
def f32_nat(xs: List<&2, Val>, k: Nat -> Val) -> Val:
  match xs:
    case Con{Ok{Num{}, n}, Nil{}}: k(n)
    case Con{Ok{Big{}, b}, Nil{}}: k(B.bin_to_nat(b))
    case _: Bad{}
def f32_f(x: F32) -> Val:
  Ok{F32T{}, x}
def f32_b(x: Bool) -> Val:
  Ok{Boo{}, x}
def f32_u(x: U32) -> Val:
  Ok{Big{}, B.u32_to_bin(x)}
# AnTT has one type for U32 and Nat. A number that no U32 holds is a Nat here.
def f32_of_bin(+b: B.Bin) -> F32:
  Bool.pick(F32, B.bin_is_lt(b, B.bin_pow2(32n)), U32.to_f32(B.u32_from_bin(b)), F32.from_nat(B.bin_to_nat(b)))
# The target has one NaN. Its bits are 0x7fc00000, and no other NaN is a value.
def f32_bits_known(+b: B.Bin) -> Bool:
  Bool.or(B.bin_is_eq(b, B.dec_to_bin("2143289344")),
    Bool.and(B.bin_is_lt(b, B.bin_pow2(32n)), B.bin_is_le(B.bin_mod(b, B.bin_pow2(31n)), B.dec_to_bin("2139095040"))))
def f32_from_bits(+b: B.Bin) -> Val:
  Bool.pick(Val, f32_bits_known(b), Ok{F32T{}, F32{B.word_from_bin(32n, b)}}, Bad{})

# --- The table ---

# AnTT writes `a > b` as `b < a`, and Bend cannot prove the two equal. So `<` has
# two rows, and `<=` too. The same goes for a U32 and a Nat that become an F32.
def f32_rows(+a: T, +b: T, +xs: List<&2, Val>) -> List<&2, Row>:
  [Row{"#lit", f32_of_bits(a), f32_bin(xs, n => f32_from_bits(n))},
   Row{"#add", f32_arith("b2r_arith.add", a, b), f32_val2(xs, x => y => f32_f(F32.add(x, y)))},
   Row{"#sub", f32_arith("b2r_arith.sub", a, b), f32_val2(xs, x => y => f32_f(F32.sub(x, y)))},
   Row{"#mul", f32_arith("b2r_arith.mul", a, b), f32_val2(xs, x => y => f32_f(F32.mul(x, y)))},
   Row{"#div", f32_arith("b2r_arith.div", a, b), f32_val2(xs, x => y => f32_f(F32.div(x, y)))},
   Row{"#mod", f32_arith("b2r_arith.rem", a, b), f32_val2(xs, x => y => f32_f(F32.mod(x, y)))},
   Row{"#neg", f32_tree("b2r_float.canonicalize", [f32_tree("b2r_float.neg", [Pa{a}])]), f32_val1(xs, x => f32_f(F32.neg(x)))},
   Row{"#abs", f32_tree("b2r_float.with_sign", [Nm{"false"}, Pa{a}]), f32_val1(xs, x => f32_f(F32.abs(x)))},
   Row{"#sqrt", f32_tree("b2r_arith.sqrt", [f32_single(), Pa{a}]), f32_val1(xs, x => f32_f(F32.sqrt(x)))},
   Row{"#floor", f32_whole("b2r_arith.toward_negative", a), f32_val1(xs, x => f32_f(F32.floor(x)))},
   Row{"#ceil", f32_whole("b2r_arith.toward_positive", a), f32_val1(xs, x => f32_f(F32.ceil(x)))},
   Row{"#trunc", f32_whole("b2r_arith.toward_zero", a), f32_val1(xs, x => f32_f(F32.trunc(x)))},
   Row{"#is_eq", f32_compare("b2r_compare.eq", a, b), f32_val2(xs, x => y => f32_b(F32.is_eq(x, y)))},
   Row{"#is_ne", f32_tree("not", [f32_compare("b2r_compare.eq", a, b)]), f32_val2(xs, x => y => f32_b(F32.is_ne(x, y)))},
   Row{"#is_lt", f32_compare("b2r_compare.lt", a, b), f32_val2(xs, x => y => f32_b(F32.is_lt(x, y)))},
   Row{"#is_le", f32_compare("b2r_compare.le", a, b), f32_val2(xs, x => y => f32_b(F32.is_le(x, y)))},
   Row{"#is_gt", f32_compare("b2r_compare.lt", b, a), f32_val2(xs, x => y => f32_b(F32.is_gt(x, y)))},
   Row{"#is_ge", f32_compare("b2r_compare.le", b, a), f32_val2(xs, x => y => f32_b(F32.is_ge(x, y)))},
   Row{"#of_u32", f32_of_nat(a), f32_bin(xs, n => f32_f(f32_of_bin(n)))},
   Row{"#of_nat", f32_of_nat(a), f32_nat(xs, n => f32_f(F32.from_nat(n)))},
   Row{"#to_u32", f32_to_u32(a), f32_val1(xs, x => f32_u(F32.to_u32(x)))},
   Row{"#exp", f32_model("b2r_core.exp_model.exp64", a), f32_val1(xs, x => f32_f(F32.exp(x)))},
   Row{"#log", f32_model("b2r_core.log_model.ln64", a), f32_val1(xs, x => f32_f(F32.log(x)))},
   Row{"#log2", f32_model("b2r_core.log_model.log2", a), f32_val1(xs, x => f32_f(F32.log2(x)))},
   Row{"#log10", f32_model("b2r_core.log_model.log10", a), f32_val1(xs, x => f32_f(F32.log10(x)))},
   Row{"#sin", f32_model("b2r_core.trig_model.sin", a), f32_val1(xs, x => f32_f(F32.sin(x)))},
   Row{"#cos", f32_model("b2r_core.trig_model.cos", a), f32_val1(xs, x => f32_f(F32.cos(x)))},
   Row{"#tan", f32_model("b2r_core.trig_model.tan", a), f32_val1(xs, x => f32_f(F32.tan(x)))},
   Row{"#asin", f32_model("b2r_core.arc_model.asin", a), f32_val1(xs, x => f32_f(F32.asin(x)))},
   Row{"#acos", f32_model("b2r_core.arc_model.acos", a), f32_val1(xs, x => f32_f(F32.acos(x)))},
   Row{"#atan", f32_model("b2r_core.arc_model.atan", a), f32_val1(xs, x => f32_f(F32.atan(x)))},
   Row{"#sinh", f32_model("b2r_core.exp_model.sinh", a), f32_val1(xs, x => f32_f(F32.sinh(x)))},
   Row{"#cosh", f32_model("b2r_core.exp_model.cosh", a), f32_val1(xs, x => f32_f(F32.cosh(x)))},
   Row{"#tanh", f32_model("b2r_core.exp_model.tanh", a), f32_val1(xs, x => f32_f(F32.tanh(x)))},
   Row{"#atan2", f32_model2("b2r_core.arc_model.atan2", a, b), f32_val2(xs, x => y => f32_f(F32.atan2(x, y)))},
   Row{"#pow", f32_pow(a, b), f32_val2(xs, x => y => f32_f(F32.pow(x, y)))}]

def f32_find(rows: List<&2, Row>, +s: String) -> Maybe<&2, Row>:
  match rows:
    case Nil{}: None{}
    case Row{+op, t, v} <> r: Bool.pick(Maybe<&2, Row>, String.eq(op, s), Some{Row{op, t, v}}, f32_find(r, s))
def f32_op(s: String) -> Bool:
  match s:
    case SCon{c, _}: Char.is_eq(c, '#')
    case SNil{}: False{}
def f32_name(s: String, xs: List<&2, Val>) -> Val:
  Maybe.default(&2, Val, Maybe.map(&2, Row, Val, \{Row: _ => _ => v => v}, f32_find(f32_rows(No{}, No{}, xs), s)), Bad{})

# --- From the operations back to the tree of the file ---

def f32_row_tree(+s: String, +a: T, +b: T, plain: T) -> T:
  Bool.pick(T, f32_op(s),
    Maybe.default(&2, T, Maybe.map(&2, Row, T, \{Row: _ => t => _ => t}, f32_find(f32_rows(a, b, Nil{}), s)), No{}), plain)
def f32_expr(t: T) -> T:
  match t:
    case Ap{Ap{Nm{+s}, x}, y}:
      +a = f32_expr(x)
      +b = f32_expr(y)
      f32_row_tree(s, a, b, Ap{Ap{Nm{s}, a}, b})
    case Ap{Nm{+s}, x}:
      +a = f32_expr(x)
      f32_row_tree(s, a, No{}, Ap{Nm{s}, a})
    case Ap{f, x}: Ap{f32_expr(f), f32_expr(x)}
    case ApNl{f, x}: ApNl{f32_expr(f), f32_expr(x)}
    case Pa{u}: Pa{f32_expr(u)}
    case Op{o, x, y}: Op{o, f32_expr(x), f32_expr(y)}
    case Le{v, ty, x, u}: Le{v, ty, f32_expr(x), f32_expr(u)}
    case El{x, arms}: El{f32_expr(x), f32_expr(arms)}
    case Ar{c, vs, u, next}: Ar{c, vs, f32_expr(u), f32_expr(next)}
    case u: u
def f32_eqs(es: List<&2, Eq>) -> List<&2, Eq>:
  match es:
    case Nil{}: Nil{}
    case Eq{l, r} <> rest: Eq{l, f32_expr(r)} <> f32_eqs(rest)

# --- Every name in a tree of the table has to mean what it means in its module ---

def f32_aliases() -> List<&2, String>:
  ["b2r_arith", "b2r_bits", "b2r_compare", "b2r_convert", "b2r_float", "b2r_integer", "b2r_numbers", "b2r_core"]
def f32_no_dot(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c, r}: Bool.and(Bool.not(Char.is_eq(c, '.')), f32_no_dot(r))
def f32_free(+s: String) -> Bool:
  Bool.and(f32_no_dot(s), Bool.not(str_in(s, List.append(&2, String, ["cond", "not"], f32_aliases()))))
def f32_local_free(+s: String) -> Bool:
  Bool.and(f32_free(s), Bool.not(str_in(s, ["true", "false"])))
def f32_all_free(ss: List<&2, String>) -> Bool:
  List.all(&2, String, s => f32_free(s), ss)
def f32_all_local_free(ss: List<&2, String>) -> Bool:
  List.all(&2, String, s => f32_local_free(s), ss)
def f32_inputs_free(l: T) -> Bool:
  match l:
    case Nm{s}: f32_free(s)
    case Ap{f, x}: Bool.and(f32_inputs_free(f), f32_inputs_free(x))
    case Pa{u}: f32_inputs_free(u)
    case _: False{}
def f32_locals_free(t: T) -> Bool:
  match t:
    case Ap{f, x}: Bool.and(f32_locals_free(f), f32_locals_free(x))
    case ApNl{f, x}: Bool.and(f32_locals_free(f), f32_locals_free(x))
    case Pa{u}: f32_locals_free(u)
    case Op{_, x, y}: Bool.and(f32_locals_free(x), f32_locals_free(y))
    case Le{v, _, x, u}: Bool.and(f32_local_free(v), Bool.and(f32_locals_free(x), f32_locals_free(u)))
    case El{x, arms}: Bool.and(f32_locals_free(x), f32_locals_free(arms))
    case Ar{_, vs, u, next}: Bool.and(f32_all_local_free(vs), Bool.and(f32_locals_free(u), f32_locals_free(next)))
    case _: True{}
def f32_eq_free(e: Eq) -> Bool:
  Eq{l, r} = e
  Bool.and(f32_inputs_free(l), f32_locals_free(r))
def f32_eqs_free(d: DefDecl) -> Bool:
  DefDecl{_, name, _, eqs} = d
  Bool.and(f32_free(name), List.all(&2, Eq, f32_eq_free, eqs))
def f32_def_free(+d: DefDecl) -> Bool:
  Bool.or(Bool.or(is_str_eq_def(d), is_str_empty_def(d)), f32_eqs_free(d))
def f32_names_ok(+sf: SpecFile) -> Bool:
  SpecFile{imps, _} = sf
  Bool.and(all_str_in(f32_aliases(), imported_names(imps)),
  Bool.and(f32_all_free(all_data_names(file_datas(sf))),
  Bool.and(f32_all_free(all_ctor_names(file_datas(sf))), List.all(&2, DefDecl, d => f32_def_free(d), file_defs(sf)))))
