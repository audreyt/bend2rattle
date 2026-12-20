import Base

def same(a: String, b: String) -> Bool:
  String.eq(a, b)

def cat(a: String, b: String) -> String:
  String.append(a, b)

def pick(b: Bool, x: String, y: String) -> String:
  match b:
    case False{}:
      y
    case True{}:
      x

def prelude() -> String:
  "#![dialect(Rust)]\nfn rt_eq(a: String, b: String) -> bool { a == b }\nfn rt_cat(mut a: String, b: String) -> String { a.push_str(b.as_str()); a }\nfn rt_empty(a: String) -> bool { a.is_empty() }\nfn rt_or(a: bool, b: bool) -> bool { a || b }\nfn rt_and(a: bool, b: bool) -> bool { a && b }\nfn rt_not(a: bool) -> bool { !a }\n"

def builtin(+w: String) -> String:
  pick(same(w, "String.eq"), "rt_eq", pick(same(w, "String.append"), "rt_cat", pick(same(w, "String.is_empty"), "rt_empty", pick(same(w, "Bool.pick"), "rt_pick", w))))

def callee(+w: String) -> String:
  pick(same(w, "Bool.or"), "rt_or", pick(same(w, "Bool.and"), "rt_and", pick(same(w, "Bool.not"), "rt_not", builtin(w))))

def marker(+w: String) -> String:
  pick(same(w, "Bool"), "false", pick(same(w, "String"), "String::new()", cat(w, ".clone()")))

def scalar(+w: String) -> String:
  pick(same(w, "True{}"), "true", pick(same(w, "False{}"), "false", pick(same(w, "++"), "+ &", marker(w))))

def expr(+w: String, +c: String) -> String:
  cat(pick(String.is_empty(w), "", pick(same(c, "("), callee(w), scalar(w))), c)

def ty(+w: String) -> String:
  pick(same(w, "Bool"), "bool", pick(same(w, "List<String>"), "&[String]", w))

def delimiter(+c: String) -> Bool:
  Bool.or(Bool.or(same(c, " "), same(c, "(")), Bool.or(same(c, ")"), Bool.or(same(c, ","), same(c, ":"))))

def block(+s: String, +w: String) -> String:
  pick(same(w, "import"), "base", pick(same(w, "def"), "def", pick(same(w, "match"), "match", pick(same(w, "case"), "case", pick(same(w, "type"), "enum", s)))))

def pattern(+w: String) -> String:
  pick(same(w, "Nil{}"), "[]", pick(same(w, "False{}"), "false", pick(same(w, "True{}"), "true", cat("[", w))))

def case_kind(+w: String) -> String:
  pick(Bool.or(same(w, "Nil{}"), same(w, "False{}")), "first", pick(same(w, "True{}"), "last", "head"))

def advance(+s: String, +w: String, c: String) -> String:
  pick(same(s, "case"), pick(same(c, ":"), "variant", case_kind(w)), pick(same(s, "head"), "tail", pick(same(s, "tail"), "last", pick(same(w, "->"), "return", block(s, w)))))

def syntax(+s: String, +w: String, +c: String) -> String:
  pick(same(s, "def"), cat(ty(w), c), pick(same(s, "return"), cat(ty(w), " {"), pick(same(s, "match"), cat(w, " {"), expr(w, c))))

def pat(+w: String) -> String:
  pick(same(w, "Nil{}"), "[]", pick(same(w, "False{}"), "false", pick(same(w, "True{}"), "true", w)))

def arm(+s: String, +w: String, +c: String) -> String:
  pick(same(s, "case"), pick(same(c, ":"), cat(pat(w), " =>"), pattern(w)), pick(same(s, "head"), ", ", pick(same(s, "tail"), cat(w, " @ ..] =>"), syntax(s, w, c))))

def keyword(+s: String, +w: String, +c: String) -> String:
  pick(same(w, "import"), cat(prelude(), "fn rt_pick<T>(_: T, b: bool, x: T, y: T) -> T { if b { x } else { y } }\n"), pick(same(w, "def"), "pub fn ", pick(same(w, "match"), "match ", pick(same(w, "case"), "", arm(s, w, c)))))

def enum_start(+w: String) -> String:
  cat("use self::", cat(w, cat("::*;\n#[derive(Clone, Copy)]\npub enum ", cat(w, " {\n"))))

def piece(+s: String, +w: String, +c: String) -> String:
  pick(same(s, "base"), "", pick(same(s, "enum"), enum_start(w), pick(String.is_empty(w), c, keyword(s, w, c))))

def suffix(+s: String) -> String:
  pick(same(s, "expr"), " }\n", pick(same(s, "arm_expr"), ",\n", "\n"))

def next_line(+s: String) -> String:
  pick(same(s, "return"), "expr", pick(Bool.or(same(s, "variant"), same(s, "last")), "arm_expr", pick(same(s, "arm_expr"), "arms", "start")))

def end_type(+s: String, +w: String, +code: Bool) -> String:
  pick(same(s, "type_line"), pick(code, "\n", "ctors"), pick(String.is_empty(w), pick(code, "}\n", "start"), pick(code, cat(w, ",\n"), "ctors")))

def end_code(+s: String, +w: String, +code: Bool) -> String:
  pick(same(s, "arms"), pick(code, "} }\n", "start"), pick(code, cat(piece(s, w, ""), suffix(s)), next_line(s)))

def finish(+s: String, +w: String, +code: Bool, +q: Bool) -> String:
  pick(q, "ERROR", pick(Bool.or(same(s, "ctors"), same(s, "type_line")), end_type(s, w, code), pick(same(s, "comment"), pick(code, "", "start"), end_code(s, w, code))))

def quote(+c: String, +q: Bool, escaped: Bool) -> String:
  pick(Bool.and(same(c, "\""), Bool.not(escaped)), pick(q, "\")", "String::from(\""), c)

def literal(+s: String, +w: String, +c: String, +q: Bool, escaped: Bool) -> String:
  pick(Bool.or(q, same(c, "\"")), quote(c, q, escaped), pick(delimiter(c), piece(s, w, c), ""))

def output(+s: String, +w: String, +c: String, +q: Bool, escaped: Bool) -> String:
  pick(Bool.or(same(s, "type_line"), Bool.or(same(s, "comment"), same(w, "type"))), "", literal(s, w, c, q, escaped))

def token(s: String, +w: String, +c: String, q: Bool) -> String:
  pick(Bool.or(q, Bool.or(delimiter(c), same(c, "\""))), "", pick(Bool.and(same(s, "case"), same(c, "+")), w, cat(w, c)))

def state(+s: String, +w: String, +c: String, +q: Bool) -> String:
  pick(Bool.or(same(s, "comment"), Bool.and(Bool.not(q), same(c, "#"))), "comment", pick(Bool.or(q, Bool.or(String.is_empty(w), Bool.not(delimiter(c)))), s, pick(same(s, "enum"), "type_line", advance(s, w, c))))

def flip(c: String, +q: Bool) -> Bool:
  Bool.not(String.eq(pick(q, "\"", ""), pick(same(c, "\""), "\"", "")))

def quoted(c: String, +q: Bool, +escaped: Bool) -> Bool:
  Bool.or(Bool.and(escaped, q), Bool.and(Bool.not(escaped), flip(c, q)))

def scan(xs: List<String>, +s: String, +w: String, +q: Bool, +escaped: Bool, +code: Bool) -> String:
  match xs:
    case Nil{}:
      finish(s, w, code, q)
    case +h <> t:
      cat(pick(code, output(s, w, h, q, escaped), ""), scan(t, state(s, w, h, q), token(s, w, h, q), quoted(h, q, escaped), Bool.and(Bool.not(escaped), same(h, "\\")), code))

def line(xs: List<String>, mode: String, code: Bool) -> String:
  scan(xs, mode, "", False{}, False{}, code)

def add_arg(+args: String, +arg: String) -> String:
  pick(String.is_empty(arg), args, pick(String.is_empty(args), arg, cat(args, cat(", ", arg))))

def arrows(+chain: String, +w: String) -> String:
  pick(String.is_empty(chain), ty(w), cat("fn(", cat(chain, cat(") -> ", ty(w)))))

def param(+label: String, +w: String, +chain: String) -> String:
  pick(same(w, "Type"), cat("_: ", label), pick(String.is_empty(w), "", cat(label, cat(": ", arrows(chain, w)))))

def generic(+gens: String) -> String:
  pick(String.is_empty(gens), "", cat("<", cat(gens, ">")))

def prototype(name: String, gens: String, args: String, result: String) -> String:
  cat("pub fn ", cat(name, cat(generic(gens), cat("(", cat(args, cat(") -> ", cat(ty(result), " {\n")))))))

def stop_arg(+h: String) -> Bool:
  Bool.or(same(h, ","), same(h, ")"))

def flag_char(+h: String) -> Bool:
  Bool.or(same(h, "+"), same(h, "-"))

def section(+part: String, +h: String) -> String:
  pick(same(h, "("), "param", pick(same(h, ")"), "result", pick(same(h, ":"), "type", pick(same(h, ","), "param", pick(Bool.and(same(part, "def"), same(h, " ")), "name", part)))))

def arrow(+part: String, +h: String) -> Bool:
  Bool.and(Bool.or(same(part, "type"), same(part, "arrow")), same(h, "-"))

def collect(+w: String, +h: String) -> String:
  pick(Bool.or(same(h, " "), flag_char(h)), w, pick(Bool.and(same(h, ">"), String.is_empty(w)), "", cat(w, h)))

def acc_word(+part: String, +w: String, +h: String) -> String:
  pick(Bool.and(same(part, "result"), same(h, ":")), w, pick(Bool.or(delimiter(h), arrow(part, h)), pick(Bool.and(same(h, " "), Bool.not(same(part, "def"))), w, ""), collect(w, h)))

def acc_chain(+part: String, +w: String, +h: String, +chain: String) -> String:
  pick(stop_arg(h), "", pick(arrow(part, h), add_arg(chain, ty(w)), chain))

def header(xs: List<String>, +part: String, +name: String, +label: String, +w: String, +chain: String, +gens: String, +args: String) -> String:
  match xs:
    case Nil{}:
      prototype(name, gens, args, w)
    case +h <> t:
      header(t, section(part, h), pick(same(h, "("), w, name), pick(same(h, ":"), w, label), acc_word(part, w, h), acc_chain(part, w, h, chain), pick(Bool.and(stop_arg(h), same(w, "Type")), add_arg(gens, cat(label, ": Clone")), gens), pick(stop_arg(h), add_arg(args, param(label, w, chain)), args))

def signature(xs: List<String>) -> String:
  header(xs, "def", "", "", "", "", "", "")
