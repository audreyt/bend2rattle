// not Bend: b2r's proof emitter supplies names from the checked book and the target schema.
import type { Catalog } from "../catalog.ts";
import type { links } from "../contracts.ts";
import { root } from "../types.ts";
import { quote } from "./spec_common.ts";

export interface BinaryTree {
  readonly outer: string;
  readonly inner: string;
  readonly leaf: string;
  readonly node: string;
  readonly pair: string;
  readonly family: string;
  readonly build: string;
  readonly count: string;
  readonly entry: string;
  readonly producer: string;
  readonly consumer: string;
  readonly depth: string;
}

// Search only for one Nat family, its producer, its fold, Base's comparison
// and a closed-depth composition. The hints are not evidence for any AnTT row.
export function binaryTree(c: Catalog, types: readonly string[], fields: ReturnType<typeof links>["adtFields"]): BinaryTree | undefined {
  if (types.length !== 3 || !types.includes("Cmp") || c.functions.size !== 4 ||
      c.generated.size || c.omitted.size || c.models.size) return;
  const fns = [...c.functions.values()];
  for (const f of fns) {
    const d = c.source.book.tlds[f.key];
    if (d?.$ !== "Def" || !d.v || d.i || d.u || d.x || f.fixed.size || f.prefix.length ||
        f.frame || f.caseWrap || f.params.some(p => p.erased || p.proof)) return;
  }
  const cmp = fns.find(f => f.key === "Cmp.is_eq");
  const gen = fns.find(f => f.params.length === 2 && f.result !== "Nat");
  const fold = fns.find(f => f.params.length === 3);
  const probe = fns.find(f => f.params.length === 2 && f.result === "Nat");
  if (!cmp || !gen || !fold || !probe || cmp.def.types.join() !== "Cmp,Bool" ||
      ![gen, fold, probe].every(f => f.key.startsWith("K:") &&
        f.params[0]?.type === "Nat" && f.params[1]?.type === "Nat")) return;
  const family = root(gen.result);
  const decl = c.source.book.tlds[c.byName.get(family) ?? ""];
  if (decl?.$ !== "Def" || !decl.v || decl.i || decl.u || decl.x || c.source.signature(decl.T).result !== "Data" ||
      gen.result !== `${family}(${gen.params[0]?.name})` || fold.result !== "Nat" ||
      fold.params[2]?.type !== `${family}(${fold.params[0]?.name})`) return;
  const outer = gen.def.types.at(-1);
  const inner = types.find(t => t !== "Cmp" && t !== outer);
  if (!outer || outer === "Cmp" || !types.includes(outer) || !inner || fold.def.types[2] !== outer) return;
  const tags = c.data.get(outer);
  const pairs = c.data.get(inner);
  if (tags?.size !== 2 || pairs?.size !== 1) return;
  const leaf = [...tags].find(([, fs]) => fs.length === 1 && fs[0] === "ℕ")?.[0];
  const node = [...tags].find(([, fs]) => fs.length === 1 && fs[0] === inner)?.[0];
  const [tuple] = pairs;
  if (!leaf || !node || !tuple || tuple[1].length !== 2 || !tuple[1].every(t => t === outer) ||
      fields.get(outer)?.get(leaf)?.[0] !== "u64") return;

  const literal = probe.def.clauses[0]?.body.args[0];
  if (!literal || literal.args.length || !/^\d$/.test(literal.head)) return;
  const depth = `${literal.head}n`;
  const producer = gen.callee, consumer = fold.callee;
  const hint = (params: string[], claim: string) => c.source.tryLaw(
    `law tree_hint:\n${params.map(p => `  for +${p}\n`).join("")}  {${claim}}\n` +
    `def tree_hint(${params.map(p => p.split(":")[0]).join(", ")}):\n  {==}\n`);
  if (hint(["i: Nat"], `${producer}(0n, i) == i : ${family}(0n)`) ||
      hint(["p: Nat", "i: Nat"], `${producer}(1n+p, i) == (${producer}(p, 1n+Nat.double(i)), ${producer}(p, Nat.double(i))) : ${family}(1n+p)`) ||
      hint(["i: Nat", "t: Nat"], `${consumer}(0n, i, t) == Bool.pick(Nat, Cmp.is_eq(Nat.cmp(t, i)), 1n, 0n) : Nat`) ||
      hint(["p: Nat", "i: Nat", `x: ${family}(p)`, `y: ${family}(p)`],
        `${consumer}(1n+p, i, (x, y)) == Nat.add(${consumer}(p, i, x), ${consumer}(p, i, y)) : Nat`) ||
      hint(["n: Nat", "i: Nat"], `${probe.callee}(n, i) == ${consumer}(${depth}, i, ${producer}(${depth}, n)) : Nat`)) return;
  return { outer, inner, leaf, node, pair: tuple[0], family, build: gen.def.name, count: fold.def.name,
    entry: probe.def.name, producer, consumer, depth };
}

// A total fold on target values, not a decoder: at positive depth a leaf
// contributes zero for *every* query. No source tree has that property.
export function treeTable({ outer, inner, leaf, node, pair, family, consumer }: BinaryTree): string {
  return `type M_${outer} is Data:
  M_${leaf}{value: Nat}
  M_${node}{body: M_${inner}}
type M_${inner} is Data:
  M_${pair}{left: M_${outer}, right: M_${outer}}

def enc_${outer}(d: Nat, t: ${family}(d)) -> M_${outer}:
  match d:
    case 0n: M_${leaf}{t}
    case 1n++p:
      match t:
        case Tuple{x, y}: M_${node}{M_${pair}{enc_${outer}(p, x), enc_${outer}(p, y)}}

def tree_hit(c: Cmp) -> Nat:
  Bool.pick(Nat, Cmp.is_eq(c), 1n, 0n)

def tree_fold(d: Nat, +i: Nat, m: M_${outer}) -> Nat:
  match d:
    case 0n:
      match m:
        case M_${leaf}{v}: tree_hit(Nat.cmp(v, i))
        case M_${node}{_}: tree_hit(Nat.cmp(0n, i))
    case 1n++p:
      match m:
        case M_${leaf}{_}: 0n
        case M_${node}{M_${pair}{x, y}}:
          Nat.add(tree_fold(p, i, x), tree_fold(p, i, y))

law tree_fold_enc:
  for +d: Nat
  for +i: Nat
  for +t: ${family}(d)
  {tree_fold(d, i, enc_${outer}(d, t)) == ${consumer}(d, i, t) : Nat}
def tree_fold_enc(d, i, t):
  match d:
    case 0n: {==}
    case 1n++p:
      match t:
        case Tuple{+x, +y}:
          %tree_fold_enc(p, i, x) : {tree_fold(1n+p, i, enc_${outer}(1n+p, (x, y))) == Nat.add(_, ${consumer}(p, i, y)) : Nat}
          %tree_fold_enc(p, i, y) : {tree_fold(1n+p, i, enc_${outer}(1n+p, (x, y))) == Nat.add(tree_fold(p, i, enc_${outer}(p, x)), _) : Nat}
          {==}
`;
}

export function treeField({ family, leaf }: BinaryTree): string {
  return `def typed_${leaf}(x: rg_type(rg_at(rg_fields(${quote(leaf)}), 0n), Nat)) -> ${family}(0n):\n  x\n`;
}

// The generic mean_* follows the candidate guard. Independently require the
// indexed shape and sum bound at every node, including on non-source trees.
export function treeGuard({ outer, leaf, node, pair }: BinaryTree, guard: string): string {
  const parent = `fits_${guard}(1n+p, i, M_${node}{M_${pair}{x, y}})`;
  const run = `run(d_${guard}(), ${quote(guard)}, [Ok{T_${outer}{}, m}, Ok{Num{}, i}, Ok{Num{}, d}])`;
  return `def tree_fits(d: Nat, +i: Nat, m: M_${outer}) -> Bool:
  match d:
    case 0n:
      match m:
        case M_${leaf}{_}: True{}
        case M_${node}{_}: False{}
    case 1n++p:
      match m:
        case M_${leaf}{_}: False{}
        case M_${node}{M_${pair}{+x, +y}}:
          Bool.and(tree_fits(p, i, x), Bool.and(tree_fits(p, i, y), B.fits_u64(Nat.add(tree_fold(p, i, x), tree_fold(p, i, y)))))

law tree_guard_${guard}:
  for +d: Nat
  for +i: Nat
  for +m: M_${outer}
  {fits_${guard}(d, i, m) == tree_fits(d, i, m) : Bool}
def tree_guard_${guard}(d, i, m):
  match d:
    case 0n:
      match m:
        case M_${leaf}{_}: {==}
        case M_${node}{_}: {==}
    case 1n++p:
      match m:
        case M_${leaf}{_}: {==}
        case M_${node}{M_${pair}{+x, +y}}:
          +bound = B.fits_u64(Nat.add(tree_fold(p, i, x), tree_fold(p, i, y)))
          %tree_guard_${guard}(p, i, x) : {${parent} == Bool.and(_, Bool.and(tree_fits(p, i, y), bound)) : Bool}
          %tree_guard_${guard}(p, i, y) : {${parent} == Bool.and(fits_${guard}(p, i, x), Bool.and(_, bound)) : Bool}
          {==}

law tree_run_${guard}:
  for +d: Nat
  for +i: Nat
  for +m: M_${outer}
  {${run} == Ok{Boo{}, tree_fits(d, i, m)} : Val}
def tree_run_${guard}(d, i, m):
  %tree_guard_${guard}(d, i, m) : {${run} == Ok{Boo{}, _} : Val}
  mean_${guard}(d, i, m)
`;
}

// fn_type is non-dependent. The original dependent signatures still appear
// in typed_* and mean_*; the table uses the indexed encoder and total fold.
export function treeSignature(t: BinaryTree, name: string): string {
  const body = name === t.build
    ? `a0 => a1 =>\n    +d = {a0 : Nat}\n    enc_${t.outer}(d, ${t.producer}(d, a1))`
    : `a0 => a1 => a2 => tree_fold(a0, a1, a2)`;
  return `def sig_type_${name}() -> fn_type(sig_${name}()):\n  ${body}\n`;
}

export function treeMeaning(t: BinaryTree, name: string, header: string): string {
  const { outer, node, pair, leaf, producer, consumer, depth } = t;
  if (name === t.build) {
    return `def tree_children(+p: Nat, l: Nat, r: Nat) -> Val:
  Ok{T_${outer}{}, M_${node}{M_${pair}{enc_${outer}(p, ${producer}(p, l)), enc_${outer}(p, ${producer}(p, r))}}}

${header}
def mean_${name}(a0, a1):
  match a0:
    case 0n: {==}
    case 1n++p:
      +m = Nat.mul(a1, 2n)
      +h = Nat.double(a1)
      %nat_double(a1) : {tree_children(p, Nat.add(m, 1n), m) == tree_children(p, 1n+h, _) : Val}
      %nat_double(a1) : {tree_children(p, Nat.add(m, 1n), m) == tree_children(p, 1n+_, m) : Val}
      %succ(m) : {tree_children(p, Nat.add(m, 1n), m) == tree_children(p, _, m) : Val}
      {==}
`;
  }
  if (name === t.entry) {
    const tree = `${producer}(${depth}, a0)`;
    return `${header}
def mean_${name}(a0, a1):
  Equal.cong(Nat, Val, v => Ok{Num{}, v},
    tree_fold(${depth}, a1, enc_${outer}(${depth}, ${tree})),
    ${consumer}(${depth}, a1, ${tree}), tree_fold_enc(${depth}, a1, ${tree}))
`;
  }
  const run = (m: string) => `run(d_${name}(), ${quote(name)}, [Ok{T_${outer}{}, ${m}}, Ok{Num{}, a1}, Ok{Num{}, a0}])`;
  const compare = (v: string) => `Equal.cong(Cmp, Val, c => Ok{Num{}, tree_hit(c)},
      Bool.pick(Cmp, Nat.is_lt(${v}, a1), LT{}, Bool.pick(Cmp, Nat.is_eq(${v}, a1), EQ{}, GT{})),
      Nat.cmp(${v}, a1), nat_cmp_cond(${v}, a1))`;
  return `law total_${name}:
  for +a0: Nat
  for +a1: Nat
  for +m: M_${outer}
  {${run("m")} == Ok{Num{}, tree_fold(a0, a1, m)} : Val}
def total_${name}(a0, a1, m):
  match a0 m:
    case 0n M_${leaf}{+v}: ${compare("v")}
    case 0n M_${node}{_}: ${compare("0n")}
    case 1n+p M_${leaf}{_}: {==}
    case 1n+p M_${node}{M_${pair}{x, y}}: {==}

${header}
def mean_${name}(a0, a1, a2):
  %tree_fold_enc(a0, a1, a2) : {${run(`enc_${outer}(a0, a2)`)} == Ok{Num{}, _} : Val}
  total_${name}(a0, a1, enc_${outer}(a0, a2))
`;
}
