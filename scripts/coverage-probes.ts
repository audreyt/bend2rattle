// not Bend: b2r's TypeScript probe inventory and fixture loader.
// allow: SIZE_OK — one data table for the syntax and program probes.
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { pathToFileURL } from "node:url";
import { importBend, resolveCompilerCache, type LTerm } from "../src/loader.ts";

export const lock = join(import.meta.dir, "..", "bend-compiler.lock.json");
export const { compilerDir, lock: pinned } = resolveCompilerCache(lock);
// Bend looks here for published packages, instead of among the user's own.
process.env.BEND_LIB = join(import.meta.dir, "packages");
const bend = await importBend(compilerDir);

// Probes that cannot be derived from a signature.

/** One probe per form of the Syntax Reference in `bend guide`. */
export const syntaxProbes: Record<string, string> = {
  "datatype": "type T is Data:\n  A{x: Nat}\n  B{}\ndef probe(t: T) -> Nat:\n  match t:\n    case A{x}:\n      x\n    case B{}:\n      0n",
  "datatype with parameters": "type Box<a, -A: Kind(a)> is Kind(a):\n  Box{x: A}\ndef probe(b: Box<&2, Nat>) -> Nat:\n  match b:\n    case Box{x}:\n      x",
  "recursive datatype": "type T is Data:\n  Leaf{}\n  Node{l: T, v: Nat, r: T}\ndef probe(t: T) -> Nat:\n  match t:\n    case Leaf{}:\n      0n\n    case Node{l, v, r}:\n      Nat.add(probe(l), Nat.add(v, probe(r)))",
  "indexed datatype": "type Vec<-n: Nat> is Data:\n  VNil{e: {n == 0n : Nat}}\n  VCon{-m: Nat, h: Nat, t: Vec<m>, e: {n == 1n+m : Nat}}\ndef probe(-n: Nat, v: Vec<n>) -> Nat:\n  match v:\n    case VNil{e}:\n      0n\n    case VCon{m, h, t, e}:\n      h",
  "datatype that holds functions": "type F is Type:\n  F{f: Nat -> Nat}\ndef probe(f: F, x: Nat) -> Nat:\n  match f:\n    case F{g}:\n      g(x)",
  "erased parameter": "def id(-A: Type, x: A) -> A:\n  x\ndef probe(x: Nat) -> Nat:\n  id(Nat, x)",
  "reusable parameter": "def probe(+x: Nat) -> Nat:\n  Nat.add(x, x)",
  "quantity parameter": "def first(a, -A: Kind(a), x: A, y: A) -> A:\n  x\ndef probe(x: Nat, y: Nat) -> Nat:\n  first(&1, Nat, x, y)",
  "template": "def twice(~f: Nat -> Nat, x: Nat) -> Nat:\n  f(f(x))\ndef probe(x: Nat) -> Nat:\n  twice(~(y => Nat.add(y, 1n)), x)",
  "function parameter": "def probe(f: Nat -> Nat, x: Nat) -> Nat:\n  f(x)",
  "function result": "def probe(k: Nat) -> Nat -> Nat:\n  x => Nat.add(x, k)",
  "partial application": "def add3(a: Nat, b: Nat, c: Nat) -> Nat:\n  Nat.add(a, Nat.add(b, c))\ndef probe(a: Nat, b: Nat) -> Nat -> Nat:\n  add3(a, b)",
  "dependent function type": "def T(b: Bool) -> Data:\n  match b:\n    case True{}:\n      Nat\n    case False{}:\n      Bool\ndef probe(b: Bool) -> T(b):\n  match b:\n    case True{}:\n      1n\n    case False{}:\n      False{}",
  "pair type and tuple": "def probe(a: Nat, b: Bool) -> Nat & Bool:\n  (a, b)",
  "dependent pair type": "def probe(+n: Nat) -> &m: Nat -> {m == n : Nat}:\n  (n, {==})",
  "sum type": "def probe(b: Bool) -> Nat | Bool:\n  match b:\n    case True{}:\n      Inl{1n}\n    case False{}:\n      Inr{False{}}",
  "equality as an argument": "def probe(+n: Nat, e: {n == 0n : Nat}) -> Nat:\n  n",
  "rewrite in a program": "def probe(+a: Nat, +b: Nat, e: {a == b : Nat}, v: Word(a)) -> Word(b):\n  %e : Word(_)\n  v",
  "empty match": "def probe(m: Maybe<&2, Empty>) -> Nat:\n  match m:\n    case None{}:\n      7n\n    case Some{e}:\n      match e:",
  "U32 literal": "def probe() -> U32:\n  42",
  "F32 literal": "def probe() -> F32:\n  1.5",
  "Nat literal": "def probe() -> Nat:\n  1440n",
  "Char literal": "def probe() -> Char:\n  'c'",
  "String literal": "def probe() -> String:\n  \"s\"",
  "list literal": "def probe(a: Nat, b: Nat) -> List<Nat>:\n  [a, b]",
  "cons": "def probe(h: Nat, t: List<Nat>) -> List<Nat>:\n  h <> t",
  "lambda applied": "def probe(a: Nat) -> Nat:\n  f = {x => Nat.add(x, 1n) : Nat -> Nat}\n  f(a)",
  "GPU call": "def f(x: Nat) -> Nat:\n  x\ndef probe(x: Nat) -> Nat:\n  f!(x)",
  "operators over U32": "def probe(+a: U32, +b: U32) -> U32:\n  (a + b * a - b / 3 % 5 : U32)",
  "bit operators": "def probe(+a: U32, +b: U32) -> U32:\n  ((a .&. b) .|. (a .^. b) : U32)",
  "shift operators": "def probe(+a: U32) -> U32:\n  ((a << 3n) >> 1n : U32)",
  "comparison operators": "def probe(+a: U32, +b: U32) -> Bool:\n  (a < b : U32)",
  "boolean operators": "def probe(a: Bool, b: Bool, c: Bool) -> Bool:\n  a && b || c",
  "string append operator": "def probe(a: String, b: String) -> String:\n  a ++ b",
  "annotation": "def probe() -> Nat:\n  {3n : Nat}",
  "array of n slots": "def probe(v: U32) -> Array<U32>:\n  [0 : U32*8n]",
  "array of 2^d slots": "def probe() -> Array<U32>:\n  [0 : U32^3n]",
  "array read": "def probe(a: Array<U32>, +i: U32) -> Array<U32> & U32:\n  a[i]",
  "array write": "def probe(a: Array<U32>, +i: U32, v: U32) -> Array<U32>:\n  a[i] <- v",
  "affine let": "def probe(a: Nat) -> Nat:\n  x = Nat.add(a, 1n)\n  x",
  "reusable let": "def probe(a: Nat) -> Nat:\n  +x = Nat.add(a, 1n)\n  Nat.add(x, x)",
  "destructuring let": "def probe(p: Nat & Nat) -> Nat:\n  (a, b) = p\n  Nat.add(a, b)",
  "parallel let": "def f(x: Nat) -> Nat:\n  Nat.add(x, 1n)\ndef probe(x: Nat, y: Nat) -> Nat:\n  a b = f(x) f(y)\n  Nat.add(a, b)",
  "match on several values": "def probe(a: Nat, b: Nat) -> Nat:\n  match a b:\n    case 0n y:\n      y\n    case 1n+x 0n:\n      x\n    case 1n+x 1n+y:\n      Nat.add(x, y)",
  "nested pattern and wildcard": "def probe(xs: List<Nat>) -> Nat:\n  match xs:\n    case Con{a, Con{b, _}}:\n      Nat.add(a, b)\n    case _:\n      0n",
  "string pattern": "def probe(s: String) -> Bool:\n  match s:\n    case SNil{}:\n      True{}\n    case SCon{_, _}:\n      False{}",
  "do block over IO": "def probe() -> IO(Unit):\n  do IO<Unit>:\n    IO.print(\"a\")\n    IO.print(\"b\")",
  "do block over Maybe": "def probe(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:\n  do Maybe<&2, Nat>:\n    x : Nat <- m\n    return Nat.add(x, 1n)",
  "recursion on Nat": "def probe(n: Nat) -> Nat:\n  match n:\n    case 0n:\n      0n\n    case 1n+p:\n      1n+(1n+probe(p))",
  "successor of a term": "def probe(n: Nat) -> Nat:\n  3n+Nat.max(n, 1n)",
  "unsafe def with a question mark": "def halve?(n: Nat, +acc: Nat) -> Nat:\n  match n:\n    case 0n:\n      acc\n    case 1n:\n      acc\n    case 1n+(1n+p):\n      halve(p, 1n+acc)\ndef probe(n: Nat) -> Nat:\n  halve(n, 0n)",
  "law for a template": "law twice:\n  for ~f: Nat -> Nat\n  for x: Nat\n  Nat\ndef twice(f, x):\n  f(f(x))\ndef probe(x: Nat) -> Nat:\n  twice(~(y => Nat.max(y, 3n)), x)",
  "recursion with an accumulator": "def probe(xs: List<Nat>, acc: Nat) -> Nat:\n  match xs:\n    case Nil{}:\n      acc\n    case Con{h, t}:\n      probe(t, Nat.add(acc, h))",
  "recursion on a later parameter": "def probe(k: Nat, n: Nat) -> Nat:\n  match n:\n    case 0n:\n      k\n    case 1n+p:\n      1n+probe(k, p)",
  "def that fills a law": "law f:\n  for x: Nat\n  Nat\ndef f(x):\n  Nat.max(x, 1n)\ndef probe(x: Nat) -> Nat:\n  f(x)",
  "law with a witness": "law next:\n  for +n: Nat\n  exs m: Nat\n  {m == 1n+n : Nat}\ndef next(n):\n  (1n+n, {==})\ndef probe(+n: Nat) -> &m: Nat -> {m == 1n+n : Nat}:\n  next(n)",
  "law with a condition": "law same:\n  for n: Nat where {n == n : Nat}\n  Nat\ndef same(n):\n  (m, e) = n\n  m\ndef probe(+n: Nat) -> Nat:\n  same((n, {==}))",
  "unsafe def": "@unsafe def halve(n: Nat, +acc: Nat) -> Nat:\n  match n:\n    case 0n:\n      acc\n    case 1n:\n      acc\n    case 1n+(1n+p):\n      halve(p, 1n+acc)\ndef probe(n: Nat) -> Nat:\n  halve(n, 0n)",
  "minimum of quantities": "def one(a, b, -A: Kind(a <&> b), x: A) -> List<a <&> b, A>:\n  [x]\ndef probe(x: Nat) -> List<&2, Nat>:\n  one(&2, &2, Nat, x)",
  "dependent function parameter": "def T(b: Bool) -> Data:\n  match b:\n    case True{}:\n      Nat\n    case False{}:\n      Bool\ndef probe(f: @b: Bool -> T(b), b: Bool) -> T(b):\n  f(b)",
  "function with an erased parameter": "def twice(~f: (@-n: Nat -> Nat -> Nat), x: Nat) -> Nat:\n  f(0n, f(1n, x))\ndef probe(x: Nat) -> Nat:\n  twice(~(n => y => Nat.max(y, 3n)), x)",
  "reusable datatype": "def probe(+xs: +List<Nat>) -> Nat & Nat:\n  (List.length(&2, Nat, xs), List.length(&2, Nat, xs))",
  "inequality as an argument": "def probe(+n: Nat, e: {n != 0n : Nat}) -> Nat:\n  n",
  "reusable lambda": "def once(~f: (@+n: Nat -> Nat), +x: Nat) -> Nat:\n  f(x)\ndef probe(+x: Nat) -> Nat:\n  once(~(+y => Nat.max(y, 3n)), x)",
  "named rewrite": "def probe(+a: Nat, +b: Nat, e: {a == b : Nat}, v: Word(a)) -> Word(b):\n  %h@e : Word(_)\n  v",
  "hole": "def probe(n: Nat) -> Nat:\n  ?TODO",
  "erased let": "def probe(+n: Nat) -> Nat:\n  -m = Nat.add(n, 1n)\n  n",
  "destructuring let of a constructor": "type P is Data:\n  P{a: Nat, b: Bool}\ndef probe(p: P) -> Nat:\n  P{a, b} = p\n  Bool.pick(Nat, b, a, 0n)",
  "let with a type in a do block": "def probe(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:\n  do Maybe<&2, Nat>:\n    x : Nat <- m\n    y : Nat = Nat.max(x, 2n)\n    return y",
  "operators over Nat": "def probe(+a: Nat, +b: Nat) -> Nat:\n  (a + b * 2n - 1n : Nat)",
  "lambda that matches": "def apply(f: Bool -> Nat, b: Bool) -> Nat:\n  f(b)\ndef probe(b: Bool) -> Nat:\n  apply({\\{True: 1n; \\{False: 2n; \\{}}} : Bool -> Nat}, b)",
  "let of a proof": "def probe(+n: Nat, v: Word(n)) -> Word(n):\n  e = {{==} : {n == n : Nat}}\n  %e : Word(_)\n  v",
  "law with an erased parameter": "law keep:\n  for -A: Type\n  for x: A\n  A\ndef keep(A, x):\n  x\ndef probe(n: Nat) -> Nat:\n  keep(Nat, n)",
  "quantity parameter with its type": "def first(-a: Quant, -A: Kind(a), x: A) -> A:\n  x\ndef probe(n: Nat) -> Nat:\n  first(&1, Nat, n)",
  "quantity zero": "def probe(xs: List<&0, Nat>) -> Nat:\n  List.length(&0, Nat, xs)",
  "other comparison operators": "def probe(+a: U32, +b: U32) -> Bool & Bool & Bool:\n  ((a <= b : U32), (a > b : U32), (a >= b : U32))",
  "patterns of different kinds in one case": "def probe(xs: List<Nat>, n: Nat) -> Nat:\n  match xs n:\n    case Con{x, _} 1n+p:\n      Nat.add(x, p)\n    case _ _:\n      0n",
  "reusable variable in a pattern": "type Box is Data:\n  Box{x: Nat}\ndef probe(b: Box) -> Nat:\n  match b:\n    case Box{+x}:\n      Nat.add(x, x)",
  "function kept in a variable": "def adder(k: Nat) -> Nat -> Nat:\n  x => Nat.add(x, k)\ndef probe(n: Nat) -> Nat:\n  f = adder(2n)\n  g = adder(5n)\n  g(f(n))",
  "parallel let of recursive calls": "def probe(+n: Nat) -> U32:\n  match n:\n    case 0n:\n      1\n    case 1n+p:\n      a b = probe(p) probe(p)\n      (a + b : U32)",
  "comments": "# On a line of its own.\ndef probe(n: Nat) -> Nat:\n  Nat.max(n, 1n) # After code.",
  "array write, then read": "def probe(v: U32) -> Array<U32> & U32:\n  a = [0 : U32*8n]\n  a[5] <- v\n  a[5]",
  "fields of a reusable value": "type Box is Data:\n  Box{x: Nat}\ndef probe(+b: Box) -> Nat:\n  match b:\n    case Box{x}:\n      Nat.add(x, x)",
  "function type as a type argument": "def first(a, -A: Kind(a), x: A) -> A:\n  x\ndef probe(f: Nat -> Nat, n: Nat) -> Nat:\n  g = first(&1, Nat -> Nat, f)\n  g(n)",
  "proof by induction": "law add_zero:\n  for n: Nat\n  {Nat.add(n, 0n) == n : Nat}\ndef add_zero(n):\n  match n:\n    case 0n:\n      {==}\n    case 1n+p:\n      %add_zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}\n      {==}\ndef probe(+n: Nat, v: Word(Nat.add(n, 0n))) -> Word(n):\n  %add_zero(n) : Word(_)\n  v",
  "return in a do block over IO": "def probe(name: String) -> IO(String):\n  do IO<String>:\n    IO.print(name)\n    return \"done\"",
  "case that falls back to a wider pattern": "def probe(xs: List<Bool>) -> Nat:\n  match xs:\n    case Nil{}:\n      0n\n    case Con{True{}, _}:\n      1n\n    case Con{_, rest}:\n      Nat.max(probe(rest), 2n)",
  "rewrite on one line": "def probe(+a: Nat, +b: Nat, e: {a == b : Nat}, v: Word(a)) -> Word(b):\n  %e : Word(_); v",
  "statements in parentheses": "def probe(a: Nat) -> Nat:\n  Nat.max(1n, (x = Nat.add(a, 1n); Nat.add(x, 2n)))",
  "statements in a lambda": "def twice(~f: Nat -> Nat, x: Nat) -> Nat:\n  f(f(x))\ndef probe(a: Nat) -> Nat:\n  twice(~(x =>\n    y = Nat.add(x, 1n)\n    Nat.max(y, 3n)), a)",
  "foreign effect": "def Clock.now() -> IO(U32):\n  import \"./clock.c\"\n  import \"./clock.js\"\ndef probe() -> IO(U32):\n  Clock.now()",
  "import of another file": "import ./other.bend as Other\n\ndef probe(n: Nat) -> Nat:\n  Other.f(n)",
  "import of a published package": "import 0x5e38b3ff933d6ffd03b7174387d6eaa5/other.bend as Other\n\ndef probe(n: Nat) -> Nat:\n  Other.f(n)",
  "import of a package by its name": "import bigger@1.0.0.0/other.bend as Other\n\ndef probe(n: Nat) -> Nat:\n  Other.f(n)",
  "dotted constructors with a shared suffix": readFileSync(join(import.meta.dir, "../examples/dotted-constructors/kernel.bend"), "utf8")
    .replace(/^import Base\r?\n\r?\n/, "").trimEnd(),
  "destructuring a dotted prelude name": `type Packet is Data:
  Wire.Copy{bit: Bool}

def probe(p: Packet) -> Bool:
  Wire.Copy{b} = p
  Bool.not(b)`,
  "reusable Nat let under a second let": `def probe(n: Nat) -> Nat:
  +x = Nat.add(n, 1n)
  +y = Nat.add(x, 1n)
  Nat.add(Nat.add(x, x), Nat.add(y, y))`,
  "reusable list of options inside an affine option": `def probe(batch: Maybe<&1, List<&2, Maybe<&2, Nat>>>) -> List<&2, Maybe<&2, Nat>>:
  match batch:
    case None{}:
      []
    case Some{+xs}:
      match xs:
        case Nil{}:
          []
        case Con{None{}, _}:
          Some{0n} <> xs
        case Con{Some{n}, _}:
          Some{n} <> xs`,
  "string patterns with a shared astral head and a bit 16 split": String.raw`def probe(s: String) -> String:
  match s:
    case "\u{10061}b": "L"
    case "\u{10061}\u{10062}": "H"
    case other: other`,
  "three live arguments after an erased bound at two indices": `def route(-i: Nat, -ok: {Nat.is_lt(i, 2n) == True{} : Bool}, b: Bool, x: Bool, y: Bool) -> Bool:
  Bool.pick(Bool, b, x, y)
def probe(+b: Bool, +x: Bool, +y: Bool) -> Bool & Bool:
  (route(Zero{}, {==}, b, x, y), route(Succ{Zero{}}, {==}, b, y, x))`,
  "a let between IO binds and a branch on the second reply": `def probe(earliest: Nat, reserve: Nat -> IO(Bool)) -> IO(Nat):
  do IO<Nat>:
    +now : Nat <- IO.now()
    +slot : Nat = Nat.max(now, earliest)
    ok : Bool <- reserve(slot)
    return Bool.pick(Nat, ok, slot, now)`,
  "opposite projections in a two-index datatype family": `type Steady is Data:
  Steady{}
type Delays is Data:
  Delays{rise: Nat, fall: Nat}
def Transition(a: Bool, b: Bool) -> Data:
  match a b:
    case False{} True{}: Delays
    case True{} False{}: Delays
    case _ _: Steady
def delay(a: Bool, b: Bool, d: Transition(a, b)) -> Nat:
  match a b:
    case False{} True{}:
      Delays{rise, fall} = d
      rise
    case True{} False{}:
      Delays{rise, fall} = d
      fall
    case _ _: 0n
def probe(+x: Nat, +y: Nat) -> Nat & Nat:
  (delay(False{}, True{}, Delays{x, y}), delay(True{}, False{}, Delays{x, y}))`,
  "curried closure applied through a matched field": `type Wrap is Type:
  Hold{f: Nat -> Nat -> Nat}
def make(k: Nat) -> Wrap:
  Hold{x => y => Nat.sub(k, Nat.sub(x, y))}
def call(w: Wrap, a: Nat, b: Nat) -> Nat:
  match w:
    case Hold{f}:
      f(a, b)
def probe(k: Nat, a: Nat, b: Nat) -> Nat:
  call(make(k), a, b)`,
  "caller binds an unpacked IO field": `type Job is Type:
  Hold{task: IO(Unit)}
def make(s: String) -> Job:
  Hold{IO.print(s)}
def unpack(job: Job) -> IO(Unit):
  Hold{task} = job
  task
def probe(s: String) -> IO(Unit):
  IO.bind(Unit, Unit, unpack(make(s)), u => IO.print("next"))`,
};

/** What a probe needs beside it, by file name. */
const probeFiles: Record<string, Readonly<Record<string, string>>> = {
  "module paths and constructors": {
    "lib/shapes.bend": `import Base
type Shape is Data:
  Square{n: Nat}
def side(x: Shape) -> Nat:
  match x:
    case Square{n}:
      Nat.max(n, 7n)
`,
    "lib_shapes.bend": `import Base
type Shape is Data:
  Square{n: Nat}
def side(x: Shape) -> Nat:
  match x:
    case Square{n}:
      Nat.min(n, 2n)
`,
  },
  "package and local path": {
    "other.bend": "import Base\n\ndef f(n: Nat) -> Nat:\n  Nat.min(n, 1n)\n",
  },
  "foreign and internal actions": {
    "first.js": "io_eff(CID(b2r.continue), () => 1);\n",
    "second.js": "io_eff(CID(B2rContinue), () => 2);\n",
  },
  "foreign effect": { "clock.js": "io_eff(CID(Clock.now), () => 7);\n" },
  "shared across requests": { "view.js": "io_eff(CID(view), () => 0);\n" },
  "import of another file": { "other.bend": "import Base\n\ndef f(n: Nat) -> Nat:\n  Nat.max(n, 1n)\n" },
  "opened library call inside U32 and closure": {
    "helper.bend": `import Base
type Box<-n: Nat> is Data:
  Box{x: Nat}
def get(-n: Nat, b: Box<n>) -> Nat:
  match b:
    case Box{x}: x
def bits(-n: Nat, w: Word(n)) -> Word(n):
  w
def apply(f: Box<1n> -> Nat, b: Box<1n>) -> Nat:
  f(b)
`,
  },
  "a program in several files": {
    "lib/shapes.bend": `import Base
import ../units.bend as Units

type Shape is Data:
  Square{side: Units.Size}
  Sum{a: Shape, b: Shape}

# Not used by the program, so not translated.
def pick(~A: Data, ~f: A -> A, x: A) -> A:
  f(x)

law larger:
  for a: Nat
  for b: Nat
  Nat

def side(s: Shape) -> Nat:
  match s:
    case Square{Units.Size{n}}:
      n
    case Sum{a, b}:
      Nat.max(side(a), side(b))
`,
    "units.bend": `import Base

type Size is Data:
  Size{n: Nat}

def ask(name: String) -> IO(Nat):
  import "./units.c"
  import "./units.js"
`,
    "units.js": "io_eff(CID(ask), () => 7n);\n",
  },
};

/** Template functions of Base, each with closed arguments. */
export const templateProbes: Record<string, string> = {
  "List.map": "def probe(xs: List<Nat>) -> List<Bool>:\n  List.map(~Nat, ~Bool, ~(x => Nat.is_eq(x, 0n)), xs)",
  "List.filter": "def probe(xs: List<&2, Nat>) -> List<&2, Nat>:\n  List.filter(~Nat, ~(x => Nat.is_lt(x, 3n)), xs)",
  "List.foldl": "def probe(xs: List<Nat>) -> Nat:\n  List.foldl(~&1, ~Nat, ~Nat, ~(b => a => Nat.add(b, a)), xs, 0n)",
  "List.foldr": "def probe(xs: List<Nat>) -> Nat:\n  List.foldr(~&1, ~Nat, ~Nat, ~(a => b => Nat.add(a, b)), xs, 0n)",
  "List.any": "def probe(xs: List<Nat>) -> Bool:\n  List.any(~&1, ~Nat, ~(x => Nat.is_eq(x, 0n)), xs)",
  "List.all": "def probe(xs: List<Nat>) -> Bool:\n  List.all(~&1, ~Nat, ~(x => Nat.is_eq(x, 0n)), xs)",
  "List.find": "def probe(xs: List<&2, Nat>) -> Maybe<&2, Nat>:\n  List.find(~Nat, ~(x => Nat.is_eq(x, 0n)), xs)",
  "List.contains": "def probe(xs: List<&2, Nat>, +x: Nat) -> Bool:\n  List.contains(~Nat, ~Nat.is_eq, xs, x)",
  "List.merge.go": "def probe(fuel: Nat, st: List<&2, Nat> & List<&2, Nat> & List<&2, Nat>) -> List<&2, Nat>:\n  List.merge.go(~Nat, ~Nat.is_le, fuel, st)", "List.sort.pass": "def probe(+n: Nat, runs: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:\n  List.sort.pass(~Nat, ~Nat.is_le, n, runs)", "List.sort.go": "def probe(fuel: Nat, +n: Nat, runs: List<&2, List<&2, Nat>>) -> List<&2, Nat>:\n  List.sort.go(~Nat, ~Nat.is_le, fuel, n, runs)",
  "List.sort": "def probe(+xs: List<&2, Nat>) -> List<&2, Nat>:\n  List.sort(~Nat, ~Nat.is_le, xs)",
  "List.for_each": "def probe(xs: List<String>) -> IO(Unit):\n  List.for_each(~&1, ~String, ~IO.print, xs)", "Maybe.show": "def probe(m: Maybe<&2, Nat>) -> String:\n  Maybe.show(~&2, ~Nat, ~Nat.show, m)", "List.show.go": "def probe(xs: List<&2, Nat>) -> String:\n  List.show.go(~&2, ~Nat, ~Nat.show, xs)", "List.show": "def probe(xs: List<&2, Nat>) -> String:\n  List.show(~&2, ~Nat, ~Nat.show, xs)",
  "Array.to_list.go": "def probe(a: Array<U32>, acc: List<U32>) -> List<U32>:\n  Array.to_list.go(~U32, a, acc)", "Array.to_list": "def probe(a: Array<U32>) -> List<U32>:\n  Array.to_list(~U32, a)",
  "Array.map": "def probe(a: Array<U32>) -> Array<U32>:\n  Array.map(~U32, ~U32, ~(x => (x + 1 : U32)), a)",
  "List.sort.pairs": "def probe(xs: List<&2, Nat>) -> List<&2, List<&2, Nat>>:\n  List.sort.pairs(~Nat, ~Nat.is_le, xs)",
  "Array.show": "def probe(a: Array<U32>) -> String:\n  Array.show(~U32, ~(s => x => s ++ U32.show(x)), a)",
  "Array.show.at": "def probe(a: Array<U32>) -> String:\n  Array.show.at(~U32, ~(s => x => s ++ U32.show(x)), Array.size(U32, a))",
  "Array.show.go": "def probe(n: Nat, +i: U32, s: String, r: Array<U32> & U32) -> String:\n  Array.show.go(~U32, ~(s => x => s ++ U32.show(x)), n, i, s, r)",
  "Array.write.go": "def probe(n: Nat, +i: U32, s: String, r: Array<U32> & U32) -> IO(Unit):\n  Array.write.go(~U32, ~(s => x => IO.write(s ++ U32.show(x))), n, i, s, r)",
  "Array.write.at": "def probe(a: Array<U32>) -> IO(Unit):\n  Array.write.at(~U32, ~(s => x => IO.write(s ++ U32.show(x))), Array.size(U32, a))",
  "Array.write": "def probe(a: Array<U32>) -> IO(Unit):\n  Array.write(~U32, ~(s => x => IO.write(s ++ U32.show(x))), a)",
  "Array.map.go": "def probe(+n: Nat, +i: U32, b: Array<U32>, r: Array<U32> & U32) -> Array<U32>:\n  Array.map.go(~U32, ~U32, ~(x => (x + 1 : U32)), n, i, b, r)",
  "Array.map.at": "def probe(v: U32, a: Array<U32>) -> Array<U32>:\n  Array.map.at(~U32, ~U32, ~(x => (x + 1 : U32)), v, Array.size(U32, a))",
  "Array.map.seed": "def probe(a: Array<U32>) -> Array<U32>:\n  Array.map.seed(~U32, ~U32, ~(x => (x + 1 : U32)), Array.get(U32, a, 0))",
  "App.loop": "def probe(fuel: Nat, w: Window, s: U32) -> IO(Unit):\n  App.loop(~U32, ~App{+s => (s, Pix{s}), _ => s => IO.pure(Maybe<U32>, Some{s})}, fuel, w, s)", "App.run": "def probe(s: U32) -> IO(Unit):\n  App.run(~U32, ~App{+s => (s, Pix{s}), _ => s => IO.pure(Maybe<U32>, Some{s})}, \"t\", 8, 8, s)", "App.play": "def probe(frames: List<List<Event>>, s: U32) -> IO(Maybe<U32>):\n  App.play(~U32, ~App{+s => (s, Pix{s}), _ => s => IO.pure(Maybe<U32>, Some{s})}, frames, s)",
};

/** Nothing can be passed for an Empty, so two of these take one inside of a Maybe. */
const specialProbes: Record<string, string> = {
  // Outside of the array, Bend reads whatever is there.
  "Array.get_unchecked": "def probe(a: Array<U32>) -> Array<U32> & U32:\n  Array.get_unchecked(U32, a, 0)",
  "Array.fork": "def probe(buf: Array<U32>) -> Array<U32> & Array<U32>:\n  Array.fork(U32, buf)",
  "Array.join": "def probe(left: Array<U32>, right: Array<U32>) -> Array<U32>:\n  Array.join(U32, left, right)",
  "Empty": "def probe(m: Maybe<&2, Empty>) -> Maybe<&2, Empty>:\n  m",
  "Empty.absurd": "def probe(m: Maybe<&2, Empty>) -> Nat:\n  match m:\n    case None{}:\n      7n\n    case Some{e}:\n      Empty.absurd(Nat, e)",
};

const ref = (k: string): LTerm => ({ $: "Ref", k });

function occurs(i: number, t: unknown): boolean {
  if (Array.isArray(t)) return t.some((x) => occurs(i, x));
  if (typeof t !== "object" || t === null) return false;
  if ("$" in t && t.$ === "Var" && "i" in t && t.i === i) return true;
  return Object.values(t).some((x) => occurs(i, x));
}

function replace<T>(i: number, by: LTerm, t: T): T {
  if (Array.isArray(t)) return t.map((x) => replace(i, by, x)) as T;
  if (typeof t !== "object" || t === null) return t;
  if ("$" in t && t.$ === "Var" && "i" in t && t.i === i) return by as T;
  const out = Object.fromEntries(Object.entries(t).map(([k, v]) => [k, replace(i, by, v)])) as LTerm;
  if (out.$ === "App" && out.f.$ === "Lam") return replace(out.f.i, out.x, out.f.f) as T;
  return out as T;
}

// Give each erased or type-level parameter one concrete value, and pass every
// other parameter through. The probe then has an ordinary, closed signature.
function probeFor(name: string, type: LTerm): string | null {
  const params: string[] = [];
  const args: string[] = [];
  let t = type;
  let final = type;
  while (final.$ === "All") final = final.B;
  while (t.$ === "All") {
    let result = t.A;
    while (result.$ === "All") result = result.B;
    const fixed: [string, LTerm] | null =
      t.A.$ === "Qnt" ? ["&2", { $: "Qua", q: { $: "Many" } }]
      : t.A.$ === "Typ" ? ["Nat", ref("Nat")]
      : result.$ === "Typ" ? ["_ => Nat", { $: "Lam", k: "_", i: -1, f: ref("Nat") }]
      : bend.term_show(t.A) === "Nat" && (t.q.$ === "None" || final.$ === "Typ" || occurs(t.i, t.B)) ? ["3n", ref("3n")]
      : null;
    if (fixed) {
      args.push(fixed[0]);
      t = replace(t.i, fixed[1], t.B);
    } else {
      const x = `x${params.length}`;
      const mark = t.q.$ === "None" ? "-" : t.q.$ === "Many" ? "+" : "";
      params.push(`${mark}${x}: ${bend.term_show(t.A)}`);
      args.push(x);
      t = replace(t.i, { $: "Var", k: x, i: 1000 + params.length }, t.B);
    }
  }
  if (t.$ === "Eql") return null;
  if (t.$ === "Typ") return `def probe(x: ${name}(${args.join(", ")})) -> ${name}(${args.join(", ")}):\n  x`;
  return `def probe(${params.join(", ")}) -> ${bend.term_show(t)}:\n  ${name}(${args.join(", ")})`;
}

function typeProbe(name: string, type: LTerm): string {
  const args: string[] = [];
  let t = type;
  while (t.$ === "All") {
    args.push(t.A.$ === "Qnt" ? "&2" : t.A.$ === "Typ" ? "Nat" : bend.term_show(t.A) === "Nat" ? "3n" : "_ => Nat");
    t = t.B;
  }
  const full = args.length ? `${name}<${args.join(", ")}>` : name;
  return `def probe(x: ${full}) -> ${full}:\n  x`;
}

export interface Probe {
  /** The definition to run, if it is not `probe`. */
  readonly entry?: string;
  /** A program that is there already, and is used in its place. */
  readonly path?: string;
  readonly group: string;
  readonly name: string;
  readonly source: string | null;
  readonly laws?: string;
  readonly files?: Readonly<Record<string, string>>;
}

/** Write a probe as a module, with the files that it needs. */
export function writeProbe(path: string, { source, files = {} }: Probe, more = ""): void {
  writeFileSync(path, `import Base\n\n${source}\n${more}`);
  for (const [name, text] of Object.entries(files)) {
    mkdirSync(dirname(join(dirname(path), name)), { recursive: true });
    writeFileSync(join(dirname(path), name), text);
  }
}

const withFiles = (probe: Probe): Probe => ({ ...probe, ...(probeFiles[probe.name] && { files: probeFiles[probe.name]! }) });

export async function allProbes(): Promise<Probe[]> {
  const book = bend.book_nil();
  await bend.book_load(book, join(compilerDir, "bend2/base.bend"), "", new Map());
  const probes: Probe[] = [];
  for (const [name, source] of Object.entries(syntaxProbes)) probes.push(withFiles({ group: "syntax", name, source }));
  for (const name of new Set(book.order)) {
    const tld = book.tlds[name];
    if (!tld || name.includes("~")) continue;
    const type = bend.term_lower(tld.T, 0);
    if (tld.$ === "Def" && tld.x > 0) {
      const source = templateProbes[name];
      if (!source) throw new Error(`no probe for template ${name}`);
      probes.push({ group: name.split(".")[0]!, name, source });
      continue;
    }
    const source = specialProbes[name] ?? (tld.$ === "ADT" ? typeProbe(name, type) : probeFor(name, type));
    probes.push({ group: tld.$ === "ADT" ? "type" : name.split(".")[0]!, name, source });
  }
  return probes;
}

// Spell the exact bits even for values with no decimal literal.
const floatPattern = (bits: number) => `F32{${Array.from({ length: 32 }, (_, i) =>
  (bits >>> i) & 1 ? "True" : "False").reduceRight((tail, b) => `WCon{${b}{}, ${tail}}`, "WNil{}")}}`;
const shared = {
  "write through the other handle": `def value(p: Array<U32> & U32) -> U32:
  (a, n) = p
  n
def change(p: Array<U32> & Array<U32>, v: U32) -> Array<U32> & U32:
  (x, y) = p
  (x[0] <- v, value(y[0]))
def probe(a: Array<U32>, v: U32) -> Array<U32> & U32:
  change(Array.fork(U32, a), v)`,
  "writes in either order": `def write(p: Array<U32> & Array<U32>, b: Bool) -> Array<U32>:
  (x, y) = p
  match b:
    case True{}:
      Array.join(U32, x[0] <- 3, y[0] <- 8)
    case False{}:
      Array.join(U32, y[0] <- 8, x[0] <- 3)
def probe(b: Bool, a: Array<U32>) -> Array<U32>:
  write(Array.fork(U32, a), b)`,
  "two atomic additions": `def add(p: Array<U32> & Array<U32>) -> (Array<U32> & U32) & (Array<U32> & U32):
  (x, y) = p
  l r = Array.atomic.add(x, 0, 2) Array.atomic.add(y, 0, 5)
  (l, r)
def probe(a: Array<U32>) -> (Array<U32> & U32) & (Array<U32> & U32):
  add(Array.fork(U32, a))`,
  "clone and split": `@unsafe
def split(p: Array<U32> & Array<U32>, y: Array<U32>) -> Array<U32> & (Array<U32> & Array<U32>):
  (z, copy) = p
  match y:
    case ALeaf{n}:
      (z, (copy[0] <- 7, ALeaf{n}))
    case ANode{+l, r}:
      (z, (copy[0] <- 7, ANode{l[0] <- 9, l}))
def separate(p: Array<U32> & Array<U32>) -> Array<U32> & (Array<U32> & Array<U32>):
  (x, y) = p
  split(Array.clone(U32, x), y)
def probe(a: Array<U32>) -> Array<U32> & (Array<U32> & Array<U32>):
  separate(Array.fork(U32, a))`,
  "shared inside a record": `type Parcel is Type:
  Wrap{items: Array<U32>}
def open(a: Array<Parcel>) -> Array<U32>:
  match a:
    case ALeaf{Wrap{v}}: v
    case ANode{l, r}: open(l)
def change(p: Array<Parcel> & Array<Parcel>) -> Array<U32>:
  (x, y) = p
  Array.join(U32, open(x), Array.set(U32, open(y), 0, 11))
def probe(a: Array<U32>) -> Array<U32>:
  change(Array.fork(Parcel, ALeaf{Wrap{a}}))`,
  "tree of forks": `def spread(+n: Nat, pair: Array<U32> & Array<U32>) -> Array<U32>:
  match n:
    case 0n:
      (x, y) = pair
      Array.join(U32, x, Array.set.fin(U32, Array.atomic.add(y, 0, 1)))
    case 1n+p:
      (x, y) = pair
      l r = spread(p, Array.fork(U32, x)) spread(p, Array.fork(U32, y))
      Array.join(U32, l, r)
def probe(v: U32) -> Array<U32>:
  spread(3n, Array.fork(U32, ALeaf{v}))`,
  "shared across requests": `def view(a: Array<U32>) -> IO(U32):
  import "./view.c"
  import "./view.js"
def send(p: Array<U32> & Array<U32>) -> IO(Array<U32>):
  (x, y) = p
  do IO<Array<U32>>:
    v : U32 <- IO.pure(U32, 12)
    IO.print("start")
    n : U32 <- view(x[0] <- v)
    IO.pure(Array<U32>, y)
def probe(a: Array<U32>) -> IO(Array<U32>):
  send(Array.fork(U32, a))`,
  "unsafe reuse": `@unsafe
def probe(+a: Array<U32>) -> Array<U32> & Array<U32>:
  (a[0] <- 6, a)`,
  "unused write": `@unsafe
def probe(+a: Array<U32>) -> Array<U32>:
  unused = a[0] <- 9
  a`,
  "write passed to join": `@unsafe
def probe(+a: Array<U32>) -> Array<U32>:
  used = a[0] <- 9
  Array.join(U32, a, used)`,
  "write used in one arm": `def choose(b: Bool, a: Array<U32>, saved: Array<U32>) -> Array<U32>:
  match b:
    case True{}: Array.join(U32, a, saved)
    case False{}: a
@unsafe
def probe(+a: Array<U32>, b: Bool) -> Array<U32>:
  saved = a[0] <- 9
  choose(b, a, saved)`,
  "chain of unused writes": `@unsafe
def probe(+a: Array<U32>) -> Array<U32>:
  first = a[0] <- 7
  unused = first[0] <- 9
  a`,
  "unused write in a call": `def inspect(a: Array<U32>) -> U32:
  unused = a[0] <- 9
  3
@unsafe
def probe(+a: Array<U32>) -> U32 & Array<U32>:
  (inspect(a), a)`,
};

export const fixedOrder = new Set(["Array.fork", "Array.join", ...Object.keys(shared)]);

/** Longer programs, tested like the rest but not part of the inventory. */
export const programProbes: readonly Probe[] = Object.entries({
  "a type chosen by a value": `def T(b: Bool) -> Data:
  match b:
    case True{}:
      Nat
    case False{}:
      List<&2, Bool>
def make(b: Bool, +n: Nat) -> T(b):
  match b:
    case True{}:
      Nat.max(n, 1n)
    case False{}:
      [Nat.is_eq(n, 0n)]
def use(b: Bool, x: T(b)) -> Nat:
  match b x:
    case True{} 0n:
      0n
    case True{} 1n+p:
      p
    case False{} Nil{}:
      100n
    case False{} h <> t:
      Bool.pick(Nat, h, 101n, 102n)
def probe(+b: Bool, n: Nat) -> Nat:
  use(b, make(b, n))`,
  "a pair whose second type depends on its first value": `def T(b: Bool) -> Data:
  match b:
    case True{}:
      Nat
    case False{}:
      String
def make(+b: Bool, n: Nat) -> &c: Bool -> T(c):
  match b:
    case True{}:
      (True{}, n)
    case False{}:
      (False{}, "none")
def probe(+b: Bool, n: Nat) -> &c: Bool -> T(c):
  make(b, n)`,
  "a type that recurses on a value": `def Row(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Nat & Row(p)
def fill(n: Nat, +x: Nat) -> Row(n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (x, fill(p, x))
def top(n: Nat, r: Row(n)) -> Nat:
  match n r:
    case 0n _:
      0n
    case 1n+p Tuple{h, t}:
      Nat.max(h, top(p, t))
def probe(x: Nat) -> Nat:
  top(3n, fill(3n, x))`,
  "a tree with a list of children": `type Rose is Data:
  Rose{v: Nat, kids: List<&2, Rose>}
def most(fuel: Nat, rs: List<&2, Rose>, acc: Nat) -> Nat:
  match fuel rs:
    case 0n _:
      acc
    case 1n+p Nil{}:
      acc
    case 1n+p Rose{v, kids} <> t:
      most(p, List.append(&2, Rose, kids, t), Nat.max(v, acc))
def grow(r: Rose, +n: Nat) -> Rose:
  match r:
    case Rose{v, kids}:
      Rose{Nat.max(v, n), Rose{n, []} <> kids}
def probe(+r: Rose, n: Nat) -> Rose & Nat:
  (grow(r, n), most(9n, [r], 0n))`,
  "a type inside of a Maybe of itself": `type Chain is Data:
  Link{v: Nat, next: Maybe<&2, Chain>}
def last(c: Chain) -> Nat:
  match c:
    case Link{v, None{}}:
      v
    case Link{v, Some{d}}:
      last(d)
def probe(c: Chain) -> Nat:
  last(c)`,
  "a type without a value that recurses": `type Endless is Data:
  Again{next: Endless}
def probe(m: Maybe<&2, Endless>) -> Nat:
  match m:
    case None{}:
      7n
    case Some{Again{e}}:
      8n`,
  "numbers read from text": `def probe() -> List<&2, Maybe<&2, F32>>:
  [F32.read(" -1.5e3"), F32.read("0.1"), F32.read(".5"), F32.read("5."), F32.read("16777217"), F32.read("3.4028236e38"),
    F32.read("1e-46"), F32.read("7e-46"), F32.read("1e999999999999"), F32.read("INF"), F32.read("-infinity"), F32.read("nan"),
    F32.read("."), F32.read("1e"), F32.read("1e+-2"), F32.read("1.2.3"), F32.read("1 "), F32.read("0x1")]`,
  "numbers written and read back": `def probe(+x: F32) -> String & Maybe<&2, F32>:
  +s = F32.show(F32.div(x, 3.0))
  (s, F32.read(s))`,
  "answers kept across requests": `def probe(name: String, +n: Nat) -> IO(Nat):
  do IO<Nat>:
    IO.print(name)
    t : Nat <- IO.now()
    u : Nat <- IO.now()
    IO.print_err(Nat.show(n))
    IO.pure(Nat, Nat.add(Nat.mul(t, 10n), Nat.add(u, n)))`,
  "requests in one branch only": `def probe(b: Bool, s: String) -> IO(Unit):
  match b:
    case True{}:
      IO.print(s)
    case False{}:
      IO.pure(Unit, Unit{})`,
  "a file that may not open": `def finish(done: File & Result<&1, &1, U32 & String, Unit>) -> IO(Unit):
  (file, result) = done
  do IO<Unit>:
    File.close(file)
    IO.pass(Unit, result)
def probe(path: String, data: String) -> IO(Unit):
  do IO<Unit>:
    file : File <- IO.try(File, File.open(path, "w"))
    done : File & Result<&1, &1, U32 & String, Unit> <- File.write(file, data)
    finish(done)`,
  "names that the target reserves": `type Option is Data:
  Absent{}
  Present{record: Nat}
def count(zero: Nat, suc: Nat) -> Nat:
  match zero:
    case 0n:
      suc
    case 1n+open:
      1n+count(open, suc)
def probe(data: Nat, +module: Nat, unsafe: Option) -> Nat:
  match unsafe:
    case Absent{}:
      count(data, module)
    case Present{mutual}:
      count(mutual, Nat.add(data, module))`,
  "a loop between requests": `def count(value: Result<&1, &1, U32 & String, String>, n: Nat) -> Nat:
  match value:
    case Done{text}:
      1n+n
    case Fail{why}:
      n
def all(names: List<String>, +found: Nat) -> IO(Nat):
  match names:
    case Nil{}:
      IO.pure(Nat, found)
    case name <> rest:
      do IO<Nat>:
        value : Result<&1, &1, U32 & String, String> <- IO.get_env(name)
        all(rest, count(value, found))
def probe(names: List<String>) -> IO(Nat):
  all(names, 0n)`,
  "a function from outside, called in order": `def probe(f: Nat -> Nat, g: Nat -> Nat -> Bool, +x: Nat) -> Nat:
  +y = f(x)
  Bool.pick(Nat, g(x, y), Nat.max(y, x), Nat.min(y, x))`,
  "a function from outside inside a program": `def probe(name: Nat -> String, ask: String -> IO(Maybe<&2, Nat>), +n: Nat) -> IO(Nat):
  do IO<Nat>:
    answer : Maybe<&2, Nat> <- ask(name(n))
    IO.print(Nat.show(n))
    IO.pure(Nat, Maybe.default(&2, Nat, answer, n))`,
  "a program handed to the host": `def twice(+c: Chan(Nat), n: Nat) -> IO(Bool):
  do IO<Bool>:
    first : Result<&1, &1, Nat, Unit> <- Chan.send(Nat, c, n)
    IO.write("sent")
    IO.pure(Bool, True{})
def share(n: Nat, c: Chan(Nat)) -> IO(Nat):
  +c2 = c
  do IO<Nat>:
    IO.spawn(Bool, twice(c2, n))
    IO.join(Nat, c2)
def probe(n: Nat) -> IO(Nat):
  do IO<Nat>:
    c : Chan(Nat) <- Chan.new(Nat, 1)
    share(n, c)`,
  "a program that calls another": `def ask(name: String) -> IO(Result<&1, &1, U32 & String, String>):
  do IO<Result<&1, &1, U32 & String, String>>:
    IO.write("> ")
    IO.get_env(name)
def probe(first: String, second: String) -> IO(String & String):
  do IO<String & String>:
    a : String <- IO.try(String, ask(first))
    b : String <- IO.try(String, ask(second))
    IO.pure(String & String, (a, b))`,
  "two functions that call each other": `@unsafe
def walk(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+x, rest}:
      walk.at(x, rest, Nat.is_eq(x, 1n) || Nat.is_eq(x, 2n))
@unsafe
def walk.at(x: Nat, rest: List<&2, Nat>, stop: Bool) -> Nat:
  match stop:
    case True{}:
      Nat.max(x, walk(rest))
    case False{}:
      walk(rest)
@unsafe
def probe(x: Nat, rest: List<&2, Nat>, stop: Bool) -> Nat:
  walk.at(x, rest, stop)`,
  "a program in several files": `import ./lib/shapes.bend as Shapes
import ./units.bend as Units

def Shapes.larger(a, b):
  Nat.max(a, b)
def probe(s: Shapes.Shape, name: String) -> IO(Nat):
  do IO<Nat>:
    n : Nat <- Units.ask(name)
    return Shapes.larger(n, Shapes.side(Shapes.Sum{s, Shapes.Square{Units.Size{1n}}}))`,
  "count after printing": `def all(xs: List<String>) -> IO(Nat):
  match xs:
    case Nil{}:
      IO.pure(Nat, 0n)
    case x <> rest:
      do IO<Nat>:
        IO.print(x)
        n : Nat <- all(rest)
        IO.pure(Nat, 1n+n)
def probe(xs: List<String>) -> IO(Nat):
  all(xs)`,
  "left then right": `type Tree is Data:
  Tip{}
  Leaf{x: String}
  Node{left: Tree, right: Tree}
def probe(t: Tree) -> IO(Nat):
  match t:
    case Tip{}:
      IO.pure(Nat, 2n)
    case Leaf{x}:
      do IO<Nat>:
        IO.print(x)
        IO.now()
    case Node{l, r}:
      do IO<Nat>:
        a : Nat <- probe(l)
        b : Nat <- probe(r)
        IO.pure(Nat, Nat.add(a, b))`,
  "request from recursive answer": `def ask(b: Bool, x: String) -> IO(Bool):
  match b:
    case True{}:
      do IO<Bool>:
        IO.print(x)
        IO.pure(Bool, False{})
    case False{}:
      do IO<Bool>:
        IO.print_err(x)
        IO.pure(Bool, True{})
def probe(xs: List<String>) -> IO(Bool):
  match xs:
    case Nil{}:
      IO.pure(Bool, True{})
    case x <> rest:
      do IO<Bool>:
        b : Bool <- probe(rest)
        ask(b, x)`,
  "after a recursive program": `def walk(xs: List<String>) -> IO(Nat):
  match xs:
    case Nil{}:
      IO.now()
    case x <> rest:
      do IO<Nat>:
        IO.print(x)
        n : Nat <- walk(rest)
        IO.pure(Nat, 1n+n)
def probe(xs: List<String>, b2r_answer: Nat) -> IO(Bool):
  do IO<Bool>:
    n : Nat <- walk(xs)
    IO.write("done")
    IO.pure(Bool, Nat.is_lt(b2r_answer, n))`,
  "tail and nested calls": `def probe(xs: List<Bool>) -> IO(Nat):
  match xs:
    case Nil{}:
      IO.pure(Nat, 0n)
    case x <> rest:
      match x:
        case True{}:
          probe(rest)
        case False{}:
          do IO<Nat>:
            n : Nat <- probe(rest)
            IO.pure(Nat, 1n+n)`,
  "case and dots": `def Probe(n: Nat) -> Nat:
  Nat.min(n, 3n)
def a.b(n: Nat) -> Nat:
  Nat.max(n, 2n)
def a_b(n: Nat) -> Nat:
  Nat.add(n, 1n)
def probe(n: Nat) -> Nat:
  a_b(a.b(Probe(n)))`,
  "reserved and local names": `def max(n: Nat) -> Nat:
  Nat.add(n, 1n)
def k_max(n: Nat) -> Nat:
  Nat.min(n, 8n)
def max_fits(n: Nat) -> Nat:
  n
def k_max_fits(n: Nat) -> Nat:
  max_fits(n)
def probe(kMax: Nat) -> Nat:
  k_max_fits(max(k_max(kMax)))`,
  "text and list names": `type Text is Data:
  Caption{s: String}
type ListNat is Data:
  Items{xs: List<&2, Nat>}
def probe(s: String, xs: List<&2, Nat>) -> Text & ListNat:
  (Caption{s}, Items{List.take(&2, Nat, xs, 2n)})`,
  "constructor and field names": `type Foo is Data:
  Foo{myField: Nat, my_field: Nat}
type MkFoo is Data:
  Blank{}
def probe(x: MkFoo, y: Foo) -> Foo:
  match y:
    case Foo{a, b}:
      Foo{b, a}`,
  "empty model name": `type VoidNever is Data:
  Blank{}
type Void is Data:
def probe(x: VoidNever, y: Maybe<&2, Void>) -> VoidNever:
  match y:
    case None{}:
      x
    case Some{v}:
      match v:`,
  "tree storage and measure": `type Box is Data:
  End{}
  More{x: Box}
def b2r_size_Box2(n: Nat) -> Nat:
  n
def probe(x: Box) -> Nat:
  match x:
    case End{}:
      b2r_size_Box2(0n)
    case More{t}:
      1n+probe(t)`,
  "step and state names": `type AfterUnitInUnit is Data:
  Note{s: String}
type StepUnit is Data:
  Write{note: AfterUnitInUnit}
def probe(x: StepUnit) -> IO(Unit):
  match x:
    case Write{Note{s}}:
      IO.print(s)`,
  "start and resume names": `def start.IOBool(b: Bool) -> Bool:
  Bool.not(b)
def resume.AfterUnitInUnit(b: Bool) -> Bool:
  start.IOBool(b)
def probe(b: Bool) -> IO(Unit):
  IO.spawn(Bool, IO.pure(Bool, resume.AfterUnitInUnit(b)))`,
  "word and float helpers": `def U32.to_word(n: U32) -> U32:
  U32.inc(n)
def F32.of_bits(n: U32) -> U32:
  U32.to_word(n)
def b2r_f32_bits(n: U32) -> U32:
  F32.of_bits(n)
def bits(b2r_f32_bits_2: F32) -> U32:
  F32.bits(b2r_f32_bits_2)
def convert(x: U32) -> U32:
  match x:
    case U32{w}:
      bits(F32{w})
def probe(x: U32) -> U32:
  convert(b2r_f32_bits(x))`,
  "imports and keywords": `def text_eq(x: U32) -> U32:
  U32.and(x, 15)
def bit_and(x: U32) -> U32:
  U32.inc(x)
def str_eq(x: U32) -> U32:
  bit_and(x)
def ghost(x: U32) -> U32:
  str_eq(x)
def probe(requires: U32) -> U32:
  ghost(text_eq(requires))`,
  "generic function name": `def List.take.Nat(n: Nat) -> Nat:
  Nat.min(n, 2n)
def probe(xs: List<&2, Nat>, n: Nat) -> List<&2, Nat>:
  List.take(&2, Nat, xs, List.take.Nat(n))`,
  "equal type spellings": `type A is Data:
  First{}
type AB is Data:
  Second{}
type BC is Data:
  Third{}
type C is Data:
  Fourth{}
def probe(x: A & BC, y: AB & C) -> AB & C:
  y`,
  "wildcard binder": `def probe(nat_p: Nat, n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case _:
      nat_p`,
  "module paths and constructors": `import ./lib/shapes.bend as Left
import ./lib_shapes.bend as Right

def probe(r: Right.Shape, l: Left.Shape) -> Nat & Nat:
  (Right.side(r), Left.side(l))`,
  "package and local path": `import bigger@1.0.0.0/other.bend as Published
import ./other.bend as Local

def probe(+n: Nat) -> Nat & Nat:
  (Local.f(n), Published.f(n))`,
  "frame and worker names": `type FramesNatInNat is Data:
  ContinueNatInNat{n: Nat}
type Tree is Data:
  Tip{x: FramesNatInNat}
  Node{l: Tree, r: Tree}
def probe.into.Nat(n: Nat) -> Nat:
  Nat.min(n, 5n)
def resume.FramesNatInNat2(n: Nat) -> Nat:
  probe.into.Nat(n)
def probe(t: Tree) -> IO(Nat):
  match t:
    case Tip{ContinueNatInNat{n}}:
      IO.pure(Nat, resume.FramesNatInNat2(n))
    case Node{l, r}:
      do IO<Nat>:
        a : Nat <- probe(l)
        b : Nat <- probe(r)
        IO.pure(Nat, Nat.max(a, b))`,
  "resume and captured names": `def resume.FramesNatInNat(n: Nat) -> Nat:
  Nat.min(n, 9n)
def b2r_next(n: Nat) -> Nat:
  resume.FramesNatInNat(n)
def probe(xs: List<Nat>, +b2r_answer: Nat) -> IO(Nat):
  match xs:
    case Nil{}:
      IO.pure(Nat, b2r_answer)
    case x <> rest:
      do IO<Nat>:
        n : Nat <- probe(rest, x)
        IO.pure(Nat, b2r_next(Nat.max(n, b2r_answer)))`,
  "foreign and internal actions": `def b2r.continue() -> IO(U32):
  import "./first.c"
  import "./first.js"
def B2rContinue() -> IO(U32):
  import "./second.c"
  import "./second.js"
def probe() -> IO(U32):
  do IO<U32>:
    a : U32 <- b2r.continue()
    b : U32 <- B2rContinue()
    IO.pure(U32, U32.add(a, b))`,
  "Ackermann": `def probe(+m: Nat, n: Nat) -> Nat:
  match m n:
    case 0n n:
      1n+n
    case 1n+p 0n:
      probe(p, 1n)
    case 1n+p 1n+q:
      probe(p, probe(1n+p, q))`,
  "merge two lists": `def choose(b: Bool, f: Unit -> List<&2, Nat>, g: Unit -> List<&2, Nat>) -> List<&2, Nat>:
  match b:
    case True{}:
      f(Unit{})
    case False{}:
      g(Unit{})
def probe(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs ys:
    case Nil{} bs:
      bs
    case a <> as Nil{}:
      a <> as
    case a <> as b <> bs:
      choose(Nat.is_le(a, b), u => a <> probe(as, b <> bs), u => b <> probe(a <> as, bs))`,
  "sum rows": `def probe(rows: List<List<Nat>>, row: List<Nat>) -> Nat:
  match rows row:
    case Nil{} Nil{}:
      0n
    case Nil{} x <> xs:
      Nat.add(x, probe([], xs))
    case h <> t Nil{}:
      probe(t, h)
    case h <> t x <> xs:
      Nat.add(x, probe(h <> t, xs))`,
  "refill steps from fuel": `def probe(fuel: Nat, steps: Nat, total: Nat) -> Nat:
  match fuel steps:
    case 0n _:
      total
    case 1n+p 0n:
      probe(p, 3n, total)
    case 1n+p 1n+q:
      probe(1n+p, q, 1n+total)`,
  "three counters": `def probe(a: Nat, b: Nat, c: Nat) -> Nat:
  match a b c:
    case 0n x y:
      Nat.add(x, y)
    case 1n+p 0n _:
      probe(p, 2n, 1n)
    case 1n+p 1n+q 0n:
      probe(1n+p, q, 2n)
    case 1n+p 1n+q 1n+r:
      1n+probe(1n+p, 1n+q, r)`,
  "refill text": `def probe(s: String, t: String) -> String:
  match s t:
    case SNil{} rest:
      rest
    case SCon{a, xs} SNil{}:
      SCon{a, probe(xs, "ab")}
    case SCon{a, xs} SCon{b, ys}:
      SCon{b, probe(SCon{a, xs}, ys)}`,
  "two trees": `type Tree is Data:
  Leaf{}
  Node{l: Tree, r: Tree}
def probe(t: Tree, u: Tree) -> Nat:
  match t u:
    case Leaf{} _:
      0n
    case Node{l, r} Leaf{}:
      probe(l, r)
    case Node{l, r} Node{x, y}:
      1n+probe(Node{l, r}, y)`,
  "bump a recursive result": `def bump(n: Nat) -> Nat:
  1n+n
def probe(m: Nat, n: Nat) -> Nat:
  match m n:
    case 0n x:
      x
    case 1n+p 0n:
      bump(probe(p, 2n))
    case 1n+p 1n+q:
      bump(probe(1n+p, q))`,
  "rebuilt predecessor": `def probe(m: Nat, n: Nat) -> Nat:
  match m n:
    case 0n x:
      x
    case 1n 0n:
      probe(0n, 2n)
    case 1n 1n+q:
      probe(1n, q)
    case 2n+p x:
      probe(1n+p, x)`,
  "let-bound prefix": `def probe(m: Nat, n: Nat) -> Nat:
  match m n:
    case 0n x:
      x
    case 1n+p 0n:
      probe(p, 1n)
    case 1n+p 1n+q:
      a = {1n+p : Nat}
      probe(a, q)`,
  "checks in a row": `def report(r: Result<&1, &1, U32 & String, File>) -> IO(Nat):
  match r:
    case Done{f}:
      do IO<Nat>:
        u : Unit <- File.close(f)
        IO.pure(Nat, 1n)
    case Fail{e}:
      (code, message) = e
      do IO<Nat>:
        u : Unit <- IO.print(message)
        IO.pure(Nat, 0n)
def probe(+name: String) -> IO(Nat):
  do IO<Nat>:
    r : Result<&1, &1, U32 & String, File> <- File.open(name, "r")
    a : Nat <- report(r)
    r : Result<&1, &1, U32 & String, File> <- File.open(name, "w")
    b : Nat <- report(r)
    r : Result<&1, &1, U32 & String, File> <- File.open(name, "a")
    c : Nat <- report(r)
    IO.pure(Nat, (a + b * 2n + c * 4n : Nat))`,
  "branches without a request": `def pick(b: Bool, s: String) -> IO(String):
  match b:
    case True{}:
      IO.pure(String, s)
    case False{}:
      do IO<String>:
        u : Unit <- IO.print(s)
        IO.pure(String, "printed")
def probe(+a: Bool, b: Bool, +s: String) -> IO(String):
  do IO<String>:
    x : String <- pick(a, s)
    y : String <- pick(b, x)
    z : String <- pick(Bool.not(a), y)
    IO.pure(String, String.append(s, z))`,
  "a choice of programs and more work": `def probe(+a: Bool, b: Bool) -> IO(Nat):
  do IO<Nat>:
    x : Nat <- Bool.pick(IO(Nat), a, IO.pure(Nat, 1n), IO.pure(Nat, 2n))
    u : Unit <- Bool.pick(IO(Unit), b, IO.print("yes"), IO.print("no"))
    y : Nat <- Bool.pick(IO(Nat), a, IO.pure(Nat, 3n), IO.pure(Nat, 4n))
    IO.pure(Nat, Nat.add(x, y))`,
  "a loop with checks": `def note(b: Bool, n: Nat) -> IO(Nat):
  match b:
    case True{}:
      do IO<Nat>:
        u : Unit <- IO.print("small")
        IO.pure(Nat, n)
    case False{}:
      IO.pure(Nat, 0n)
def probe(xs: List<&2, Nat>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.print("end")
    case +x <> rest:
      do IO<Unit>:
        +a : Nat <- note(Nat.is_lt(x, 3n), x)
        b : Nat <- note(Nat.is_lt(a, 2n), a)
        u : Unit <- IO.print(Nat.show(b))
        probe(rest)`,
  "a loop that asks before its checks": `def note(b: Bool, n: Nat) -> IO(Nat):
  match b:
    case True{}:
      do IO<Nat>:
        u : Unit <- IO.print("small")
        IO.pure(Nat, n)
    case False{}:
      IO.pure(Nat, 0n)
def probe(xs: List<&2, Nat>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.print("end")
    case +x <> rest:
      do IO<Unit>:
        u : Unit <- IO.print("next")
        +a : Nat <- note(Nat.is_lt(x, 3n), x)
        b : Nat <- note(Nat.is_lt(a, 2n), a)
        c : Nat <- note(Nat.is_lt(b, 1n), 7n)
        probe(rest)`,
  "checks between two walks": `type Tree is Data:
  Tip{n: Nat}
  Node{l: Tree, r: Tree}
def note(b: Bool, n: Nat) -> IO(Nat):
  match b:
    case True{}:
      do IO<Nat>:
        u : Unit <- IO.print("small")
        IO.pure(Nat, n)
    case False{}:
      IO.pure(Nat, 0n)
def probe(t: Tree) -> IO(Nat):
  match t:
    case Tip{n}:
      IO.pure(Nat, n)
    case Node{l, r}:
      do IO<Nat>:
        +a : Nat <- probe(l)
        +b : Nat <- note(Nat.is_lt(a, 3n), a)
        c : Nat <- note(Nat.is_lt(b, 1n), 5n)
        d : Nat <- probe(r)
        IO.pure(Nat, Nat.max(b, Nat.max(c, d)))`,
  "checks in a program for the host": `def note(b: Bool) -> IO(Unit):
  match b:
    case True{}:
      IO.print("yes")
    case False{}:
      IO.pure(Unit, Unit{})
def both(a: Bool, b: Bool) -> IO(Bool):
  do IO<Bool>:
    u : Unit <- note(a)
    u : Unit <- note(b)
    IO.pure(Bool, True{})
def probe(+a: Bool, b: Bool) -> IO(Unit):
  do IO<Unit>:
    u : Unit <- IO.spawn(Bool, both(a, b))
    u : Unit <- note(a)
    IO.print("end")`,
  "a function from outside after checks": `def note(b: Bool) -> IO(Unit):
  match b:
    case True{}:
      IO.print("yes")
    case False{}:
      IO.print("no")
def probe(f: Nat -> IO(Nat), g: Nat -> Nat, +a: Bool, +n: Nat) -> IO(Nat):
  do IO<Nat>:
    u : Unit <- note(a)
    x : Nat <- f(n)
    u : Unit <- note(Nat.is_lt(g(x), 3n))
    u : Unit <- note(a)
    IO.pure(Nat, n)`,
  "a choice of programs at the end": `def probe(b: Bool, s: String) -> IO(Unit):
  Bool.pick(IO(Unit), b, IO.print(s), IO.pure(Unit, Unit{}))`,
  "a variable named like the rest": `def note(b: Bool) -> IO(Unit):
  match b:
    case True{}:
      IO.print("yes")
    case False{}:
      IO.print("no")
def probe(probe_then: Bool, +a: Bool) -> IO(Bool):
  do IO<Bool>:
    u : Unit <- note(a)
    u : Unit <- note(a)
    u : Unit <- note(a)
    IO.pure(Bool, probe_then)`,
  "the matched variable in its cases": `type Item is Data:
  Item{open: Bool, n: Nat, tag: Maybe<&2, Nat>}
def size(x: Item) -> Nat:
  match x:
    case Item{o, n, t}:
      Nat.add(n, Maybe.default(&2, Nat, t, 7n))
def probe(+x: Item, +n: Nat, +b: Bool) -> Nat & Bool:
  match x:
    case Item{+o, m, +t}:
      match o:
        case True{}:
          match t:
            case Some{k}:
              (Nat.add(size(x), size(Item{o, k, t})), o)
            case _:
              (size(x), Bool.and(o, b))
        case False{}:
          match n b:
            case 0n True{}:
              (size(x), Bool.or(b, Nat.is_eq(n, 1n)))
            case 1n+p _:
              (Nat.add(n, p), b)
            case _ _:
              (n, o)`,
  "a named arrow in recursion": `def Fn() -> Type:
  Nat -> Nat
def bump(k: Nat) -> Fn():
  x => Nat.add(x, k)
def probe(n: Nat, x: Nat) -> Nat:
  match n:
    case 0n:
      x
    case 1n+p:
      f = Bool.pick(Fn(), Nat.is_eq(x, 0n), bump(1n), bump(2n))
      f(probe(p, 1n))`,
  "a named callback field": `def Ask() -> Type:
  Nat -> IO(Nat)
type Holder<-A: Type> is Type:
  Hold{ask: A}
def probe(h: Holder<Ask()>, n: Nat) -> IO(Nat):
  match h:
    case Hold{ask}:
      ask(n)`,
  "a named type family": `type Wrap<-F: Bool -> Type> is Type:
  Hold{b: Bool, x: F(b)}
def Pick(b: Bool) -> Type:
  match b:
    case True{}:
      Nat
    case False{}:
      Bool
def make(b: Bool) -> Wrap<Pick>:
  match b:
    case True{}:
      Hold{True{}, 3n}
    case False{}:
      Hold{False{}, False{}}
def read(w: Wrap<Pick>) -> Nat:
  match w:
    case Hold{True{}, x}:
      x
    case Hold{False{}, b}:
      Bool.pick(Nat, b, 0n, 1n)
def probe(b: Bool) -> Nat:
  read(make(b))`,
  "two kinds of list": `def Pick(b: Bool) -> Type:
  match b:
    case True{}:
      List<Nat>
    case False{}:
      List<Bool>
def make(b: Bool, n: Nat) -> Pick(b):
  match b:
    case True{}:
      [n]
    case False{}:
      []
def first(b: Bool, x: Pick(b)) -> Nat:
  match b x:
    case True{} Nil{}:
      0n
    case True{} h <> t:
      h
    case False{} Nil{}:
      2n
    case False{} h <> t:
      Bool.pick(Nat, h, 1n, 3n)
def probe(+b: Bool, n: Nat) -> Nat:
  first(b, make(b, n))`,
  "a let from an empty match": `def absurd(f: Nat -> Nat, x: Empty) -> Nat:
  match x:
def probe(m: Maybe<&2, Empty>, n: Nat) -> IO(Nat):
  match m:
    case None{}:
      IO.pure(Nat, n)
    case Some{x}:
      y = absurd(z => z, x)
      IO.pure(Nat, y)`,
  "a let from one choice": `def Pick(b: Bool) -> Type:
  match b:
    case True{}:
      Nat
    case False{}:
      Bool
def down(f: Nat -> Nat, n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      f(p)
def read(b: Bool, x: Pick(b)) -> Nat:
  match b:
    case True{}:
      y = down(z => z, x)
      y
    case False{}:
      0n
def probe(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      read(True{}, n)
    case False{}:
      read(False{}, True{})`,
  "a closed dependent arrow": `def keep(-F: Type, n: Nat) -> Nat:
  n
def probe(n: Nat) -> Nat:
  keep(@b:Bool -> {b == b : Bool}, n)`,
  "a hidden value across IO": `type Pack is Type:
  Pack{-A: Type, x: A}
def probe(p: Pack) -> IO(Pack):
  match p:
    case Pack{A, x}:
      do IO<Pack>:
        IO.print("ok")
        IO.pure(Pack, Pack{A, x})`,
  "a list of hidden values": `type Pack is Type:
  Pack{-A: Type, x: List<A>}
def probe(p: Pack) -> Pack:
  match p:
    case Pack{A, xs}:
      Pack{A, List.take(&1, A, xs, 2n)}`,
  "hiding a list element type": `type Pack is Type:
  Pack{-A: Type, x: List<A>}
def count(p: Pack) -> Nat:
  match p:
    case Pack{A, xs}:
      List.length(&1, A, xs)
def probe(xs: List<Bool>) -> Nat:
  count(Pack{Bool, xs})`,
  "a type template": `def Pick(~A: Type) -> Type:
  A
def keep(A: Data, q: Quant, x: A) -> A:
  x
def probe(n: Nat) -> Pick(~Nat):
  keep(Nat, &2, n)`,
  "a family over types": `def count(-F: Data -> Data, xs: List<&2, F(Nat)>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case x <> rest:
      1n+count(F, rest)
def probe(xs: List<&2, Maybe<&2, Nat>>) -> Nat:
  count(A => Maybe<&2, A>, xs)`,
  "a constructor in a bind": `def probe(x: U32) -> Result<&2, &2, Bool, U32>:
  do Result<&2, &2, Bool, U32>:
    n : U32 <- Done{x}
    return U32.add(n, 1)`,
  "a refuted branch": `def When(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty
def clash(e: {True{} == False{} : Bool}) -> Empty:
  %e : When(_)
  Unit{}
def read(b: Bool, e: {True{} == b : Bool}, n: Nat) -> Nat:
  match b:
    case True{}:
      n
    case False{}:
      Empty.absurd(Nat, clash(e))
def probe(n: Nat) -> Nat:
  read(True{}, {==}, n)`,
  "a recursive family at fixed depth": `def Row(n: Nat) -> Type:
  match n:
    case 0n:
      U32
    case 1n+p:
      U32 & Row(p)
def build(n: Nat, +x: U32) -> Row(n):
  match n:
    case 0n:
      x
    case 1n+p:
      (x, build(p, x))
def probe(x: U32) -> Row(2n):
  build(2n, x)`,
  "two layouts of a recursive field": `type Chain<-b: Bool> is Data:
  End{}
  More{next: Cell(b)}
def Cell(b: Bool) -> Data:
  match b:
    case False{}:
      Nat
    case True{}:
      Chain<True{}>
def size(c: Chain<True{}>) -> Nat:
  match c:
    case End{}:
      0n
    case More{next}:
      1n+size(next)
def value(c: Chain<False{}>) -> Nat:
  match c:
    case End{}:
      0n
    case More{x}:
      x
def probe(n: Nat) -> Nat:
  Nat.max(size(More{More{End{}}}), value(More{n}))`,
  "numbers that differ deep inside": `def isTwo(n: Nat) -> Type:
  match n:
    case 2n:
      Unit
    case _:
      Empty
def clash(e: {2n == 3n : Nat}) -> Empty:
  %e : isTwo(_)
  Unit{}
def read(b: Bool, e: {True{} == b : Bool}, n: Nat) -> Nat:
  match b:
    case True{}:
      n
    case False{}:
      1n+n
def probe(n: Nat) -> Nat:
  read(True{}, {==}, n)`,
  "a number at the depth of a type": `def Tree(d: Nat) -> Data:
  match d:
    case 0n:
      Nat
    case 1n+p:
      Sigma<&2, &2, Tree(p), _ => Tree(p)>
def gen(d: Nat, +i: Nat) -> Tree(d):
  match d:
    case 0n:
      i
    case 1n++p:
      (gen(p, 1n+Nat.double(i)), gen(p, Nat.double(i)))
def count(d: Nat, +i: Nat, t: Tree(d)) -> Nat:
  match d:
    case 0n:
      Bool.pick(Nat, Cmp.is_eq(Nat.cmp(t, i)), 1n, 0n)
    case 1n++p:
      (x, y) = t
      Nat.add(count(p, i, x), count(p, i, y))
def probe(+n: Nat, i: Nat) -> Nat:
  count(3n, i, gen(3n, n))`,
  "stored lambda": `type Wrap is Type:
  Hold{f: Nat -> Nat}
def probe() -> Wrap:
  Hold{x => x}`,
  "stored reference": `type Wrap is Type:
  Hold{f: Nat -> Nat}
def ident(x: Nat) -> Nat:
  x
def probe() -> Wrap:
  Hold{ident}`,
  "stored native": `type Wrap is Type:
  Hold{f: Bool -> Bool}
def probe() -> Wrap:
  Hold{Bool.not}`,
  "stored addition": `type Wrap is Type:
  Hold{f: Nat -> Nat}
def probe() -> Wrap:
  Hold{Nat.add(1n)}`,
  "stored partial call": `type Wrap is Type:
  Hold{f: Nat -> Nat}
def fst(x: Nat, y: Nat) -> Nat:
  x
def probe(x: Nat) -> Wrap:
  Hold{fst(x)}`,
  "stored match": `type Wrap is Type:
  Hold{f: Bool -> Bool}
def choose(f: Bool -> Bool, x: Bool) -> Bool:
  match x:
    case True{}:
      False{}
    case False{}:
      True{}
def probe() -> Wrap:
  Hold{choose(x => x)}`,
  "partial callback": `type Wrap is Type:
  Hold{f: Nat -> Nat}
def probe(f: Nat -> Nat -> Nat) -> Wrap:
  Hold{f(1n)}`,
  "captured callback": `type Wrap is Type:
  Hold{f: Nat -> Nat}
def probe(f: Nat -> Nat) -> Wrap:
  Hold{x => f(x)}`,
  "erased proof function": `def ident(-A: Type, x: A) -> A:
  x
def probe() -> Nat:
  p = ident(@n:Nat -> {n == n : Nat}, n => {==})(0n)
  0n`,
  "stored IO": `type Wrap is Type:
  Hold{x: IO(Unit)}
def probe() -> Wrap:
  Hold{IO.print("")}`,
  "stored indirect IO": `type Wrap is Type:
  Hold{x: IO(Nat)}
def probe(f: Nat -> IO(Nat)) -> Wrap:
  Hold{f(0n)}`,
  "stored spawn": `type Wrap is Type:
  Hold{x: IO(String) -> IO(Unit)}
def probe() -> Wrap:
  Hold{IO.spawn(String)}`,
  "recursive map with callback": `@unsafe def each(+f: Nat -> Nat, xs: List<Nat>) -> List<Nat>:
  match xs:
    case Nil{}:
      []
    case x <> rest:
      f(x) <> each(f, rest)
def probe(f: Nat -> Nat, xs: List<Nat>) -> List<Nat>:
  each(f, xs)`,
  "list of functions": `def probe(fs: List<&1, Nat -> Nat>, n: Nat) -> Nat:
  match fs:
    case Nil{}:
      n
    case f <> rest:
      probe(rest, f(n))`,
  "double a closure": `@unsafe def go(n: Nat, +f: Nat -> Nat) -> Nat -> Nat:
  match n:
    case 0n:
      f
    case 1n+p:
      go(p, x => f(f(x)))
def probe(n: Nat, x: Nat) -> Nat:
  go(n, y => 1n+y, x)`,
  "double a callback": `@unsafe def go(n: Nat, +f: Nat -> Nat) -> Nat -> Nat:
  match n:
    case 0n:
      f
    case 1n+p:
      go(p, x => f(f(x)))
def probe(n: Nat, f: Nat -> Nat, x: Nat) -> Nat:
  go(n, f, x)`,
  "sum by continuation": `def sum(xs: List<Nat>, k: Nat -> Nat) -> Nat:
  match xs:
    case Nil{}:
      k(0n)
    case x <> rest:
      sum(rest, n => k(Nat.add(n, x)))
def probe(xs: List<Nat>) -> Nat:
  sum(xs, n => n)`,
  "closure calls loop": `@unsafe def loop(n: Nat, f: Nat -> Nat) -> Nat:
  match n:
    case 0n:
      f(0n)
    case 1n+p:
      loop(p, x => loop(x, f))
def probe(n: Nat) -> Nat:
  loop(n, x => x)`,
  "nested twice": `@unsafe def twice(+f: Nat -> Nat, x: Nat) -> Nat:
  f(f(x))
def probe(x: Nat) -> Nat:
  twice(twice(twice(twice(twice(twice(twice(twice(twice(y => Succ{y})))))))), x)`,
  "stored recursive result": `type Wrap is Type:
  Hold{f: Nat -> Nat}
def go(n: Nat) -> Nat -> Nat:
  match n:
    case 0n:
      x => x
    case 1n+p:
      x => go(p, 1n+x)
def probe(n: Nat) -> Wrap:
  Hold{go(n)}`,
  "run stored IO": `type Wrap is Type:
  Hold{x: IO(Unit)}
def make(s: String) -> Wrap:
  Hold{IO.print(s)}
def run(w: Wrap) -> IO(Unit):
  match w:
    case Hold{x}:
      x
def probe(s: String) -> IO(Unit):
  run(make(s))`,
  "callback in stored IO function": `type Wrap is Type:
  Hold{f: Nat -> IO(Nat)}
def probe(f: Nat -> Nat) -> Wrap:
  Hold{x => IO.pure(Nat, f(x))}`,
  "closure inside a result": `type Inner is Type:
  I{g: Nat -> Nat}
type Outer is Type:
  O{f: Nat -> Inner}
def probe() -> Outer:
  O{x => I{y => Nat.add(x, y)}}`,
  "callback after stored IO": `type Wrap is Type:
  Hold{x: IO(Nat)}
def probe(f: Nat -> Nat) -> Wrap:
  Hold{do IO<Nat>:
    n : Nat <- IO.now()
    return f(1n+n)}`,
  "stored IO then print": `type Wrap is Type:
  Hold{x: IO(Unit)}
def make(s: String) -> Wrap:
  Hold{IO.print(s)}
def run(w: Wrap) -> IO(Unit):
  match w:
    case Hold{x}:
      do IO<Unit>:
        x
        IO.print("done")
def probe(s: String) -> IO(Unit):
  run(make(s))`,
  "nested same closure": `type Chain is Type:
  End{n: Nat}
  Link{f: Nat -> Chain}
def probe() -> Chain:
  Link{x => Link{y => End{Nat.add(x, y)}}}`,
  "stored IO changes result": `type Job is Type:
  Run{task: IO(Nat)}
def make(s: String) -> Job:
  Run{do IO<Nat>:
    IO.print(s)
    IO.now()}
def check(job: Job, n: Nat) -> IO(Bool):
  match job:
    case Run{task}:
      do IO<Bool>:
        t : Nat <- task
        return Nat.is_lt(t, n)
def probe(s: String, n: Nat) -> IO(Bool):
  check(make(s), n)`,
  "closure control names": `type Wrap is Type:
  Hold{f: Nat -> Nat}
def apply.FnNatToNat(x: Nat) -> Nat:
  1n+x
def host.FnNatToNat(x: Nat) -> Nat:
  apply.FnNatToNat(x)
def probe(b2r_arg0: Nat, b2r_fn: Nat -> Nat) -> Wrap:
  Hold{n => b2r_fn(Nat.max(host.FnNatToNat(n), b2r_arg0))}`,
  "recursive default arm": `def use(f: Nat -> Nat, x: Nat) -> Nat:
  f(x)
def probe(n: Nat) -> Nat:
  use(\\{Zero: 9n; Nat.double}, n)`,
  "chosen two argument function": `def pick(b: Bool) -> U32 -> U32 -> U32:
  match b:
    case True{}:
      U32.add
    case False{}:
      U32.mul
def use(f: U32 -> U32 -> U32, x: U32) -> U32:
  f(x, 3)
def probe(b: Bool, x: U32) -> U32:
  use(pick(b), x)`,
  "closure in an array": `def first(a: Array<(U32 -> U32)>, n: U32) -> U32:
  match a:
    case ALeaf{f}:
      f(n)
    case ANode{l, r}:
      first(l, n)
def probe(x: U32, n: U32) -> U32:
  first(ALeaf{y => U32.add(x, y)}, n)`,
  "resume after pass": `def read(r: Result<&1, &1, U32 & String, Nat>) -> IO(Nat):
  do IO<Nat>:
    n : Nat <- IO.pass(Nat, r)
    IO.print("ok")
    return n
def probe(r: Result<&1, &1, U32 & String, Nat>) -> IO(Nat):
  read(r)`,
  "unused function on types": `def constant(t: Type) -> Nat:
  1n
def count(n: Nat, f: Type -> Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      1n+count(p, constant)
def probe(n: Nat) -> Nat:
  count(n, constant)`,
  "checks around a stored program": `type Hook is Type:
  Hook{f: Nat -> IO(Nat)}
def note(b: Bool) -> IO(Unit):
  match b:
    case True{}:
      IO.print("yes")
    case False{}:
      IO.pure(Unit, Unit{})
def run(h: Hook, +n: Nat) -> IO(Nat):
  match h:
    case Hook{f}:
      do IO<Nat>:
        u : Unit <- note(Nat.is_lt(n, 3n))
        u : Unit <- note(Nat.is_lt(n, 1n))
        +x : Nat <- f(n)
        u : Unit <- note(Nat.is_lt(x, 2n))
        u : Unit <- note(Nat.is_lt(n, 2n))
        IO.pure(Nat, x)
def make(b: Bool, +k: Nat) -> Hook:
  match b:
    case True{}:
      Hook{x => IO.pure(Nat, Nat.add(x, k))}
    case False{}:
      Hook{x => IO.bind(Unit, Nat, IO.print("hook"), u => IO.pure(Nat, k))}
def probe(b: Bool, +n: Nat, k: Nat) -> IO(Nat):
  run(make(b, k), n)`,
  "a stored function between checks": `type Rule is Type:
  Rule{f: Nat -> Bool}
def note(b: Bool, n: Nat) -> IO(Nat):
  match b:
    case True{}:
      do IO<Nat>:
        IO.print("yes")
        IO.pure(Nat, 1n+n)
    case False{}:
      IO.pure(Nat, n)
def pick(b: Bool, +k: Nat) -> Rule:
  match b:
    case True{}:
      Rule{x => Nat.is_lt(x, k)}
    case False{}:
      Rule{x => Nat.is_eq(x, k)}
def use(r: Rule, n: Nat) -> Bool:
  match r:
    case Rule{f}:
      f(n)
def probe(+b: Bool, +n: Nat, +k: Nat) -> IO(Nat):
  do IO<Nat>:
    +a : Nat <- note(use(pick(b, k), n), n)
    +c : Nat <- note(use(pick(b, a), k), a)
    d : Nat <- note(use(pick(Bool.not(b), c), a), c)
    IO.pure(Nat, d)`,
  "names of built-in constructors": `def pick(yes: Bool, no: Nat, refl: Nat) -> Nat:
  match yes:
    case True{}:
      no
    case False{}:
      refl
def pos(inl: Nat, inr: List<Nat>) -> Nat:
  match inr:
    case Nil{}:
      inl
    case x <> rest:
      Nat.max(x, pos(inl, rest))
def probe(yes: Bool, +no: Nat, inr: List<Nat>) -> Nat:
  pick(yes, pos(no, inr), no)`,
  "a type and a function with one name": `def uses(b: Bool) -> Data:
  match b:
    case True{}:
      Nat
    case False{}:
      Bool
def Uses(b: Bool, x: uses(b)) -> Nat:
  match b:
    case True{}:
      x
    case False{}:
      Bool.pick(Nat, x, 1n, 0n)
def probe(n: Nat, c: Bool) -> Nat:
  Nat.max(Uses(True{}, n), Uses(False{}, c))`,
  "one word literal": `def probe(x: U32) -> U32:
  match x:
    case 4294967295:
      17
    case rest:
      rest`,
  "three word literals": `def probe(x: U32) -> U32:
  match x:
    case 1:
      10
    case 2:
      20
    case 2147483648:
      30
    case _:
      0`,
  "hundred word literals": `def probe(x: U32) -> U32:
  match x:
${Array.from({ length: 100 }, (_, i) => `    case ${i + 1}: ${(i + 1) * 10}`).join("\n")}
    case _: 0`,
  "character literals": `def probe(x: Char) -> U32:
  match x:
    case Chr{65}: 1
    case 'Z': 2
    case '\\u{6c34}': 3
    case Chr{code}: code`,
  "text with a common prefix": `def probe(s: String) -> String:
  match s:
    case "a": "ab"
    case "ab": "yes"
    case "aaa": "no"
    case "hi": "yes"
    case "ho": "no"
    case other: other`,
  "literal pair": `def probe(p: U32 & U32) -> U32:
  match p:
    case Tuple{0, 1}: 42
    case Tuple{1, 7}: 43
    case Tuple{_, n}: n`,
  "literal constructor field": `type Item is Data:
  End{}
  Code{code: U32}
def probe(it: Item) -> Nat:
  match it:
    case End{}: 0n
    case Code{2}: 7n
    case Code{k}: U32.to_nat(k)`,
  "float literal bits": `def probe(x: F32) -> U32:
  match x:
    case 0.0: 1
    case ${floatPattern(0x80000000)}: 2
    case ${floatPattern(0x7fc00000)}: 3
    case 1.5: 4
    case _: 5`,
  "large natural literals": `def probe(n: Nat) -> Nat:
  match n:
    case 300n: 4097n
    case 65n: 4294967295n
    case k: k`,
  "literal predecessor": `def probe(n: Nat) -> Nat:
  match n:
    case 300n: probe(299n)
    case k: k`,
  "keep the low bit": `def probe(x: U32) -> Bool:
  match x:
    case U32{WCon{b, t}}: b`,
  "overlapping word defaults": `def probe(x: U32, y: U32) -> U32:
  match x y:
    case 1 2: 5
    case _ 2: 6
    case 1 _: 7
    case a _: a`,
  "literal branch fits": `def probe(x: U32, n: Nat) -> Nat:
  match x:
    case 1: 1n+n
    case 2: Nat.mul(n, 3n)
    case _: n`,
  "shared text values": `def lit_yes() -> String:
  "other"
def probe(lit_yes_2: Bool) -> String & String:
  match lit_yes_2:
    case True{}: ("yes", "yes")
    case False{}: (lit_yes(), "yes!")`,
  "segmented text": `def probe() -> String:
  "prefix\\n\\"quoted\\"\\\\${"abcdefghij".repeat(6)}\\u{1f980}"`,
  "long list of numbers": `def probe() -> List<U32>:
  [${Array.from({ length: 600 }, (_, i) => i % 10).join(", ")}]`,
  "long list of characters": `def probe() -> List<Char>:
  [${Array.from({ length: 53 }, (_, i) => i % 2 ? "'A'" : "'\\u{6c34}'").join(", ")}]`,
  "bit default before wildcard": `def probe(x: U32) -> U32:
  match x:
    case 0: 10
    case 1: 11
    case U32{WCon{True{}, t}}: 12
    case _: 13`,
  "segmented natural table": `def probe(n: Nat) -> Nat:
  match n:
${Array.from({ length: 130 }, (_, i) => `    case ${i}n: ${1000 + i}n`).join("\n")}
    case rest: rest`,
  "a constructor called Value": `type Slot is Data:
  Value{n: Nat}
  Vacant{}
def fill(s: Slot, n: Nat) -> Slot:
  match s:
    case Value{m}:
      Value{Nat.max(m, n)}
    case Vacant{}:
      Value{n}
def probe(s: Slot, n: Nat) -> Slot:
  fill(s, n)`,
  "cases with the same type": `type Leaf is Data:
  Leaf{x: U32}
type Twin is Data:
  Twin{a: U32, b: U32}
def Cell(r: Nat, c: Nat) -> Data:
  match r c:
    case 0n 0n:
      Leaf
    case 1n+p 0n:
      Leaf
    case 0n 1n+q:
      Leaf
    case 1n+p 1n+q:
      Twin
def make(r: Nat, c: Nat, +x: U32) -> Cell(r, c):
  match r c:
    case 0n 0n:
      Leaf{x}
    case 1n+p 0n:
      Leaf{U32.inc(x)}
    case 0n 1n+q:
      Leaf{x}
    case 1n+p 1n+q:
      Twin{x, 7}
def total(r: Nat, c: Nat, m: Cell(r, c)) -> U32:
  match r c:
    case 0n 0n:
      Leaf{x} = m
      x
    case 1n+p 0n:
      Leaf{x} = m
      x
    case 0n 1n+q:
      Leaf{x} = m
      x
    case 1n+p 1n+q:
      Twin{a, b} = m
      U32.add(a, b)
def probe(+r: Nat, +c: Nat, x: U32) -> U32:
  total(r, c, make(r, c, x))`,
  "one type in every case": `type Step is Data:
  Go{}
  Stop{}
def Proof(s: Step) -> Data:
  match s:
    case Go{}:
      Bool
    case Stop{}:
      Bool
def proof(s: Step) -> Proof(s):
  match s:
    case Go{}:
      True{}
    case Stop{}:
      False{}
def probe(s: Step) -> Proof(s):
  proof(s)`,
  "a recursive condition on a constant": `def count(k: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n+p: 1n+count(p)
def probe(b: Bool) -> Nat:
  Bool.pick(Nat, b, count(512n), 1n)`,
  "a numeral under elim": `def pick(n: Nat) -> Nat -> Nat:
  match n:
    case 0n: x => x
    case 1n+p: x => Nat.add(x, p)
def probe(x: Nat) -> Nat:
  pick(1n)(x)`,
  "a shared numeral in a let": `def probe(x: Nat) -> Nat:
  +n = {16777217n : Nat}
  Nat.max(n, Nat.max(x, n))`,
  "a smaller child with a local name": `type Path is Type:
  Stop{}
  Next{tail: Path}
def probe(p: Path) -> Nat:
  match p:
    case Stop{}: 0n
    case Next{rest}:
      tail = rest
      1n+probe(tail)`,
  "a copied record passed to a call": `type Bag is Data:
  Bag{items: List<&2, Nat>}
def has(b: Bag) -> Bool:
  match b:
    case Bag{Nil{}}: False{}
    case Bag{h <> t}: True{}
def keep(b: Bag, present: Bool) -> Bag:
  Bool.pick(Bag, present, b, Bag{[]})
def probe(+b: Bag) -> Bag:
  keep(b, has(b))`,
  "a wide match proof": `type Digit is Data:
  D0{}
  D1{}
  D2{}
  D3{}
  D4{}
  D5{}
  D6{}
  D7{}
def probe(d: Digit) -> Nat:
  match d:
    case D0{}: 0n
    case D1{}: 1n
    case D2{}: 2n
    case D3{}: 3n
    case D4{}: 4n
    case D5{}: 5n
    case D6{}: 6n
    case D7{}: 7n`,
  "a long literal spine": `def probe() -> List<U32>:
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
   18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]`,
  "eight simultaneous updates": `def turn(n: Nat, a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32) -> U32:
  match n:
    case 0n: a
    case 1n+p:
      turn(p, U32.add(b, 1), U32.add(c, 2), U32.add(d, 3), U32.add(e, 4),
        U32.add(f, 5), U32.add(g, 6), U32.add(h, 7), U32.add(a, 8))
def probe(x: U32) -> U32:
  turn(8n, x, 0, 0, 0, 0, 0, 0, 0)`,
  "a wide floating point step": `def halve(n: Nat, a: F32, b: F32, c: F32, d: F32, e: F32, f: F32, g: F32, h: F32) -> F32:
  match n:
    case 0n: a
    case 1n+p:
      halve(p, F32.mul(b, 0.5), F32.mul(c, 0.5), F32.mul(d, 0.5), F32.mul(e, 0.5),
        F32.mul(f, 0.5), F32.mul(g, 0.5), F32.mul(h, 0.5), F32.mul(a, 0.5))
def probe(x: F32) -> F32:
  halve(8n, x, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0)`,
  ...shared,
  "indexed function cell": `def Pick(b: Bool) -> Type:
  match b:
    case False{}: Nat
    case True{}: Nat -> Nat
type Box<-b: Bool> is Type:
  Put{x: Pick(b)}
def make() -> Box<True{}>:
  Put{x => 1n+x}
def call(a: Box<False{}>, b: Box<True{}>) -> Nat:
  Put{x} = a
  Put{f} = b
  f(x)
def probe(n: Nat) -> Nat:
  call(Put{n}, make())`,
  "function in next link": `def Pick(b: Bool) -> Type:
  match b:
    case False{}: Nat
    case True{}: Nat -> Nat
type Chain<-b: Bool> is Type:
  End{}
  Next{item: Pick(b), tail: Chain<True{}>}
def run(c: Chain<False{}>) -> Nat:
  match c:
    case End{}: 0n
    case Next{x, End{}}: x
    case Next{x, Next{f, rest}}: f(x)
def probe(n: Nat) -> Nat:
  run(Next{n, Next{x => 1n+x, End{}}})`,
  "function in a type box": `type Ty is Type:
  Ty{A: Type}
def get(t: Ty) -> Type:
  Ty{A} = t
  A
type Hold<t: Ty> is Type:
  Hold{v: get(t)}
def make() -> Hold<Ty{Nat -> Nat}>:
  Hold{x => 1n+x}
def call(a: Hold<Ty{Nat}>, b: Hold<Ty{Nat -> Nat}>) -> Nat:
  Hold{x} = a
  Hold{f} = b
  f(x)
def probe(n: Nat) -> Nat:
  call(Hold{n}, make())`,
  "callback in generic array": `def capture(n: U32, x: U32) -> U32:
  (x + n : U32)
def make(n: U32) -> Array<(U32 -> U32)>:
  ALeaf{capture(n)}
def run(-A: Type, a: Array<A>, f: A -> U32) -> U32:
  match a:
    case ALeaf{v}: f(v)
    case ANode{l,r}: 0
def probe(n: U32) -> U32:
  run(U32 -> U32, make(n), g => g(2))`,
  "project both choices": `def Pick(b: Bool) -> Data:
  match b:
    case False{}: Bool
    case True{}: Nat
def dup(-b: Bool, +x: Pick(b)) -> Pick(b) & Pick(b):
  (x, x)
def total(p: Nat & Nat) -> Nat:
  (a, b) = p
  Nat.add(a, b)
def probe(n: Nat) -> Nat:
  total(dup(True{}, n))`,
  "recursive consumer pair": `def Packed() -> Type:
  @-R: Type -> (Nat -> Nat -> R) -> R
def build(n: Nat) -> Packed():
  match n:
    case 0n: R => use => use(1n, 2n)
    case 1n+p:
      build(p)(Packed(), x => y => R => use => use(y, 1n+x))
def probe(n: Nat) -> Nat:
  build(n)(Nat, Nat.add)`,
  "closure before proof binder": `type Wrapped is Type:
  Hold{f: Nat -> Nat}
def probe(x: Nat) -> Wrapped:
  Hold{y => Nat.add(x, y)}
def last(e: {0n == 0n : Nat}) -> Nat:
  0n`,
  "stored function result alias": `def F() -> Type:
  Nat -> Nat
type Wrap is Type:
  Wrap{f: F()}
def make() -> Wrap:
  Wrap{x => 1n+x}
def get(w: Wrap) -> F():
  Wrap{f} = w
  f
def probe(n: Nat) -> Nat:
  get(make())(n)`,
  "project closure after proof": `type ResultFn is Type:
  Keep{f: {0n == 0n : Nat} -> Nat}
def make(n: Nat) -> ResultFn:
  Keep{e => 1n+n}
def invoke(w: ResultFn) -> Nat:
  Keep{f} = w
  f({==})
def probe(n: Nat) -> Nat:
  invoke(make(n))`,
  "recursive family in a pair": `type Key is Data:
  Single{}
  Double{k: Key}
  Checked{k: Key}
def T(k: Key) -> Type:
  match k:
    case Single{}: Nat
    case Double{x}: T(x) & Nat
    case Checked{x}: T(x) & {0n == 0n : Nat}
def pack(n: Nat) -> T(Double{Double{Single{}}}):
  ((n, 2n), 3n)
def read(p: T(Double{Double{Single{}}})) -> Nat:
  ((a, b), c) = p
  Nat.add(a, Nat.add(b, c))
def probe(n: Nat) -> Nat:
  read(pack(n))`,
  "text with characters that nobody sees": `def probe(b: Bool) -> String:
  match b:
    case True{}:
      "a\\u{7f}\\u{200b}b"
    case False{}:
      "\\u{1}\\u{2028}!"`,
  "constructor-wrapped subterm recursion": `type Field is Data:
  Field{k: String, v: Val}
type Val is Data:
  Num{n: Nat}
  Arr{xs: List<&2, Val>}
  Obj{kvs: List<&2, Field>}
def probe(v: Val, acc: Nat) -> Nat:
  match v:
    case Num{n}:
      Nat.add(n, acc)
    case Arr{Nil{}}:
      acc
    case Arr{Con{h, t}}:
      probe(Arr{t}, probe(h, acc))
    case Obj{Nil{}}:
      acc
    case Obj{Con{Field{_, val}, t}}:
      probe(Obj{t}, probe(val, acc))`,
  "helper returning a conjunction of proofs": `def BD(b: Bool, A: Type, B: Type) -> Type:
  match b:
    case True{}: A
    case False{}: B
def both(p: Bool, q: Bool, e: {True{} == Bool.and(p, q) : Bool}) -> {True{} == p : Bool} & {True{} == q : Bool}:
  match p:
    case True{}: ({==}, e)
    case False{}: %e : BD(_, Unit, {True{} == False{} : Bool} & {True{} == q : Bool}); Unit{}
def probe(p: Bool, q: Bool) -> Bool:
  Bool.and(p, q)`,
  "opened library call inside U32 and closure": `import ./helper.bend as H
def from_bits(w: Word(32n)) -> U32:
  U32{H.bits(32n, w)}
def probe(b: H.Box<1n>, pick: Bool, x: U32) -> Nat:
  match x:
    case U32{w}:
      f = Bool.pick(H.Box<1n> -> Nat, pick, y => H.get(1n, y), y => Nat.add(H.get(1n, y), 1n))
      Nat.add(H.apply(f, b), U32.to_nat(from_bits(w)))`,
  "dependent union inside a container": `type S is Data:
  SNat{}
  SOpt{s: S}
def M(s: S) -> Data:
  match s:
    case SNat{}: Nat
    case SOpt{i}: Maybe<&2, M(i)>
def id_m(-A: Data, x: A) -> A:
  x
def probe(s: S) -> Maybe<&2, M(s)>:
  match s:
    case SNat{}: Some{1n}
    case SOpt{i}: id_m(Maybe<&2, Maybe<&2, M(i)>>, Some{probe(i)})`,
  "lexicographic constructor-wrapped recursion": `type S is Data:
  SNat{}
  SWrap{s: S}
  SList{e: S}
def M(s: S) -> Data:
  match s:
    case SNat{}: Nat
    case SWrap{i}: M(i)
    case SList{e}: List<&2, M(e)>
def enc(s: S, x: M(s)) -> Nat:
  match s x:
    case SNat{} n: n
    case SWrap{i} v: enc(i, v)
    case SList{e} Nil{}: 0n
    case SList{+e} Con{h, t}: Nat.add(enc(e, h), enc(SList{e}, t))
def probe(+n: Nat) -> Nat:
  enc(SList{SWrap{SNat{}}}, [n, 1n+n])`,
  "nested closure beside a linear array": `def loop(n: Nat, r: Array<U32> & U32, k: Array<U32> -> U32 -> Array<U32> & U32) -> Array<U32> & U32:
  match n:
    case 0n:
      (a, v) = r
      k(a, v)
    case 1n+p:
      loop(p, r, k)
def probe(+n: Nat, a: Array<U32>, +i: U32) -> Array<U32> & U32:
  match n:
    case 0n:
      (a, i)
    case 1n+p:
      match p:
        case 0n:
          (a, i)
        case 1n+q:
          loop(q, Array.get(U32, a, i), b => +x =>
            loop(q, Array.get(U32, b, x), c => y => probe(q, c, (x + y : U32))))`,
  "branches joined before a recursive IO call": `def check(b: Bool) -> IO(Bool):
  match b:
    case True{}: IO.pure(Bool, True{})
    case False{}:
      do IO<Bool>:
        IO.print("x")
        IO.pure(Bool, False{})
def probe(n: Nat, +b: Bool) -> IO(Nat):
  match n:
    case 0n: IO.pure(Nat, 0n)
    case 1n+p:
      do IO<Nat>:
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        _ : Bool <- check(b)
        probe(p, b)`,
}).map(([name, source]) => withFiles({ group: "program", name, source }));

/** Small kernel + LAWS.bend libraries exercising law shapes and generic laws. */
export const lawProbes: readonly Probe[] = Object.entries({
  "law with a local let": {
    source: `def bump(n: Nat) -> Nat:
  1n+n`,
    laws: `law bump_let:
  for +n: Nat
  m = K.bump(n)
  {K.bump(m) == 2n+n : Nat}`,
  },
  "law with conjunction and existential witness": {
    source: `def next(n: Nat) -> Nat:
  1n+n`,
    laws: `law both:
  for +n: Nat
  {n == n : Nat} & {K.next(n) == 1n+n : Nat}
law some:
  for +n: Nat
  exs m: Nat
  {K.next(n) == m : Nat} & {m == 1n+n : Nat}`,
  },
  "law with quantified hypothesis and negation": {
    source: `def next(n: Nat) -> Nat:
  1n+n`,
    laws: `law qhyp:
  for +n: Nat
  for h: @m: Nat -> {Nat.add(m, n) == m : Nat}
  {K.next(n) == 1n : Nat}
law neg:
  for +n: Nat
  for h: ({K.next(n) == 0n : Nat} -> Empty) -> Empty
  {n == 0n : Nat}`,
  },
  "parametric generic ADT, functions, and universally quantified type law": {
    source: `type Boxed<a, -A: Kind(a)> is Kind(a):
  Boxed{items: List<a, A>}
def empty(a, -A: Kind(a)) -> Boxed<a, A>:
  Boxed{Nil{}}
def push(a, -A: Kind(a), b: Boxed<a, A>, x: A) -> Boxed<a, A>:
  match b:
    case Boxed{xs}: Boxed{x <> xs}
def to_list(a, -A: Kind(a), b: Boxed<a, A>) -> List<a, A>:
  match b:
    case Boxed{xs}: List.append(a, A, xs, Nil{})`,
    laws: `law push_empty:
  for -a: Quant
  for -A: Kind(a)
  for x: A
  {K.to_list(a, A, K.push(a, A, K.empty(a, A), x)) == x <> Nil{} : List<a, A>}`,
  },
  "law with recursive Type-level predicate": {
    source: `def sum(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{h, t}: Nat.add(h, sum(t))
def all_zero(xs: List<&2, Nat>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{h, t}: {h == 0n : Nat} & all_zero(t)`,
    laws: `law sum_zero:
  for xs: List<&2, Nat>
  for ok: K.all_zero(xs)
  {K.sum(xs) == 0n : Nat}
law nil_zero:
  K.all_zero(Nil{})`,
  },
}).map(([name, { source, laws }]) => withFiles({ group: "law", name, source, laws }));
