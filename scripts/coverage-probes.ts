// Every syntax form and every Base definition, as one closed module each.
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { resolveCompilerCache, type BendModule, type LTerm } from "../src/loader.ts";

export const lock = join(import.meta.dir, "..", "bend-compiler.lock.json");
export const { compilerDir, lock: pinned } = resolveCompilerCache(lock);
const bend = (await import(pathToFileURL(join(compilerDir, "bend2/bend.ts")).href)) as BendModule;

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
  "rewrite in a program": "def probe(+a: Nat, +b: Nat, e: {a == b : Nat}) -> {b == a : Nat}:\n  %e : {_ == a : Nat}\n  {==}",
  "empty match": "def probe(e: Empty) -> Nat:\n  match e:",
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
  "recursion with an accumulator": "def probe(xs: List<Nat>, acc: Nat) -> Nat:\n  match xs:\n    case Nil{}:\n      acc\n    case Con{h, t}:\n      probe(t, Nat.add(acc, h))",
  "recursion on a later parameter": "def probe(k: Nat, n: Nat) -> Nat:\n  match n:\n    case 0n:\n      k\n    case 1n+p:\n      1n+probe(k, p)",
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
  "App.loop": "def probe(fuel: Nat, w: Window, s: U32) -> IO(Unit):\n  App.loop(~U32, ~App{+s => (s, Pix{s}), _ => s => IO.pure(Maybe<U32>, Some{s})}, fuel, w, s)", "App.run": "def probe(s: U32) -> IO(Unit):\n  App.run(~U32, ~App{+s => (s, Pix{s}), _ => s => IO.pure(Maybe<U32>, Some{s})}, \"t\", 8, 8, s)", "App.play": "def probe(frames: List<List<Event>>, s: U32) -> IO(Maybe<U32>):\n  App.play(~U32, ~App{+s => (s, Pix{s}), _ => s => IO.pure(Maybe<U32>, Some{s})}, frames, s)",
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
  readonly group: string;
  readonly name: string;
  readonly source: string | null;
}

export async function allProbes(): Promise<Probe[]> {
  const book = bend.book_nil();
  await bend.book_load(book, join(compilerDir, "bend2/base.bend"), "", new Map());
  const probes: Probe[] = [];
  for (const [name, source] of Object.entries(syntaxProbes)) probes.push({ group: "syntax", name, source });
  for (const name of new Set(book.order)) {
    const tld = book.tlds[name];
    if (!tld || name.includes("~")) continue;
    const type = bend.term_lower(tld.T, 0);
    const source = tld.$ === "ADT" ? typeProbe(name, type) : probeFor(name, type);
    probes.push({ group: tld.$ === "ADT" ? "type" : name.split(".")[0]!, name, source });
  }
  for (const name of Object.keys(book.tmps)) {
    const source = templateProbes[name];
    if (!source) throw new Error(`no probe for template ${name}`);
    probes.push({ group: name.split(".")[0]!, name, source });
  }
  return probes;
}

/** Longer programs, tested like the rest but not part of the inventory. */
export const programProbes: readonly Probe[] = Object.entries({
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
    first : Bool <- Chan.send(Nat, c, n)
    IO.write("sent")
    IO.pure(Bool, first)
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
}).map(([name, source]) => ({ group: "program", name, source }));
