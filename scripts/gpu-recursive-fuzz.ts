#!/usr/bin/env bun
// Randomized differential generator for recursive data on the GPU:
// generates Bend programs operating on lists, strings, binary/ternary/quad trees,
// multi-constructor ASTs, mutually recursive Rose/Forest & Even/Odd types, closures
// over lists, and shared arrays with recursive data, then compares >= 5,000 GPU runs
// against WebAssembly across empty, singleton, balanced, left/right one-sided,
// zig-zag, shared, and random asymmetric shapes.
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { withBrowser } from "./gpu-browser.ts";

const CLI = join(import.meta.dir, "../src/cli.ts");
const args = process.argv.slice(2);
const flag = (name: string, fallback: number): number => {
  const i = args.indexOf(name);
  return i >= 0 && args[i + 1] ? Number(args[i + 1]) : fallback;
};
const SEED = flag("--seed", 20261226);
const TARGET = flag("--count", 5500);

function makeRng(seed: number) {
  let s = seed >>> 0;
  return {
    u32(): number {
      s = (s + 0x6d2b79f5) >>> 0;
      let t = Math.imul(s ^ (s >>> 15), 1 | s);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return (t ^ (t >>> 14)) >>> 0;
    },
    int(lo: number, hi: number): number {
      return lo + (this.u32() % (hi - lo + 1));
    },
    pick<T>(xs: readonly T[]): T {
      return xs[this.u32() % xs.length]!;
    },
    bool(p = 0.5): boolean {
      return (this.u32() / 0x100000000) < p;
    },
  };
}

type Rng = ReturnType<typeof makeRng>;

// Synthesize random U32 combining expressions over two U32 variables for generated Bend programs.
function genCombine(rng: Rng, a: string, b: string): string {
  const c1 = rng.int(3, 65521) | 1;
  const c2 = rng.int(1, 997);
  const templates = [
    `U32.xor(U32.mul(${a}, ${c1}), U32.add(${b}, ${c2}))`,
    `U32.add(U32.mul(${a}, ${c1}), U32.xor(${b}, ${c2}))`,
    `U32.sub(U32.add(U32.mul(${a}, ${c1}), ${b}), ${c2})`,
    `U32.xor(U32.add(U32.mul(${a}, ${c1}), ${c2}), ${b})`,
  ];
  return rng.pick(templates);
}

function genLeafExpr(rng: Rng, v: string): string {
  const c1 = rng.int(3, 4093) | 1;
  const c2 = rng.int(1, 1021);
  return rng.pick([
    `U32.add(U32.mul(${v}, ${c1}), ${c2})`,
    `U32.xor(U32.mul(${v}, ${c1}), ${c2})`,
    `U32.add(${v}, ${c2})`,
  ]);
}

// Module 1: Generated list, nested list, Nat-list (>2^32), pair-list, and string kernels.
function makeListModule(rng: Rng): string {
  const f1 = genCombine(rng, "acc", "h");
  const f2 = genCombine(rng, "h", "r");
  const m1 = genLeafExpr(rng, "h");
  const m2 = genLeafExpr(rng, "x");
  const mask = rng.pick([1, 3, 7]);
  const keep = rng.int(0, mask);
  return `import Base

type NList is Data:
  NNil{}
  NCons{h: Nat, t: NList}

type PList is Data:
  PNil{}
  PCons{k: U32, flag: Bool, t: PList}

type MatList is Type:
  MLNil{}
  MLCons{row: List<&1, U32>, rest: MatList}

def l_fold(xs: List<&1, U32>, acc: U32) -> U32:
  match xs:
    case Nil{}: acc
    case h <> t: l_fold(t, ${f1})

def l_fold_nt(xs: List<&1, U32>) -> U32:
  match xs:
    case Nil{}: ${rng.int(1, 99)}
    case h <> t:
      r = l_fold_nt(t)
      ${f2}

def l_rev(xs: List<&1, U32>, acc: List<&1, U32>) -> List<&1, U32>:
  match xs:
    case Nil{}: acc
    case h <> t: l_rev(t, Con{${m1}, acc})

def l_map_nt(xs: List<&1, U32>) -> List<&1, U32>:
  match xs:
    case Nil{}: Nil{}
    case h <> t: Con{${m1}, l_map_nt(t)}

def l_filter.go(ok: Bool, h: U32, rest: List<&1, U32>) -> List<&1, U32>:
  match ok:
    case True{}: Con{h, rest}
    case False{}: rest

def l_filter(xs: List<&1, U32>) -> List<&1, U32>:
  match xs:
    case Nil{}: Nil{}
    case +h <> t: l_filter.go(U32.is_eq(U32.and(h, ${mask}), ${keep}), h, l_filter(t))

def l_zip(xs: List<&1, U32>, ys: List<&1, U32>) -> List<&1, U32>:
  match xs ys:
    case Nil{} Nil{}: Nil{}
    case Nil{} _ <> _: Nil{}
    case _ <> _ Nil{}: Nil{}
    case a <> ta b <> tb: Con{${genCombine(rng, "a", "b")}, l_zip(ta, tb)}

def l_build(n: Nat, +s: U32, acc: List<&1, U32>) -> List<&1, U32>:
  match n:
    case 0n: acc
    case 1n+p: l_build(p, U32.add(U32.mul(s, 1664525), 1013904223), Con{s, acc})

def l_deep_rt(n: Nat, s: U32) -> U32:
  l_fold(l_rev(l_build(n, s, Nil{}), Nil{}), 7)

def l_deep_nt(n: Nat, s: U32) -> U32:
  l_fold_nt(l_build(n, s, Nil{}))

def nl_sum(xs: NList, acc: Nat) -> Nat:
  match xs:
    case NNil{}: acc
    case NCons{h, t}: nl_sum(t, Nat.add(acc, h))

def nl_bump(xs: NList, +k: Nat) -> NList:
  match xs:
    case NNil{}: NNil{}
    case NCons{h, t}: NCons{Nat.add(h, k), nl_bump(t, k)}

def pl_fold.go(f: Bool, k: U32, acc: U32) -> U32:
  match f:
    case True{}: U32.add(U32.mul(acc, 31), k)
    case False{}: U32.xor(acc, k)

def pl_fold(xs: PList, acc: U32) -> U32:
  match xs:
    case PNil{}: acc
    case PCons{k, flag, t}: pl_fold(t, pl_fold.go(flag, k, acc))

def ml_sum(xs: MatList, acc: U32) -> U32:
  match xs:
    case MLNil{}: acc
    case MLCons{row, rest}: ml_sum(rest, U32.add(U32.mul(acc, 131), l_fold(row, 1)))

def s_rev(s: String, acc: String) -> String:
  match s:
    case SNil{}: acc
    case SCon{c, t}: s_rev(t, SCon{c, acc})

def s_hash(s: String, acc: U32) -> U32:
  match s:
    case SNil{}: acc
    case SCon{Chr{code}, t}: s_hash(t, U32.xor(U32.mul(acc, 16777619), code))

def g_l_fold(xs: List<&1, U32>) -> U32: l_fold!(xs, 17)
def g_l_fold_nt(xs: List<&1, U32>) -> U32: l_fold_nt!(xs)
def g_l_rev(xs: List<&1, U32>) -> List<&1, U32>: l_rev!(xs, Nil{})
def g_l_map_nt(xs: List<&1, U32>) -> List<&1, U32>: l_map_nt!(xs)
def g_l_filter(xs: List<&1, U32>) -> List<&1, U32>: l_filter!(xs)
def g_l_zip(xs: List<&1, U32>, ys: List<&1, U32>) -> List<&1, U32>: l_zip!(xs, ys)
def g_l_build(n: Nat, s: U32) -> List<&1, U32>: l_build!(n, s, Nil{})
def g_l_deep_rt(n: Nat, s: U32) -> U32: l_deep_rt!(n, s)
def g_l_deep_nt(n: Nat, s: U32) -> U32: l_deep_nt!(n, s)
def g_nl_sum(xs: NList) -> Nat: nl_sum!(xs, 0n)
def g_nl_bump(xs: NList, k: Nat) -> NList: nl_bump!(xs, k)
def g_pl_fold(xs: PList) -> U32: pl_fold!(xs, 5)
def g_ml_sum(xs: MatList) -> U32: ml_sum!(xs, 3)
def g_s_rev(s: String) -> String: s_rev!(s, "")
def g_s_hash(s: String) -> U32: s_hash!(s, 2166136261)
def g_map_const(x: U32) -> U32: ${m2}
`;
}

// Module 2: Generated binary trees, 3-ctor optional trees (immediate nullary + tagged heap),
// quad-trees, shared DAGs, tree zips, and deep one-sided spine builders.
function makeTreeModule(rng: Rng): string {
  const bf = genCombine(rng, "a", "b");
  const of1 = genCombine(rng, "a", "m");
  const of2 = genCombine(rng, "x", "b");
  const q1 = genCombine(rng, "p", "q");
  const q2 = genCombine(rng, "r", "s");
  const leafMap = genLeafExpr(rng, "v");
  return `import Base

type BTree is Data:
  BLeaf{v: U32}
  BNode{l: BTree, r: BTree}

type OTree is Data:
  OEmp{}
  OLf{v: U32}
  OBr{l: OTree, m: U32, r: OTree}

type QTree is Data:
  QEmp{}
  QLf{v: U32}
  QQd{a: QTree, b: QTree, c: QTree, d: QTree}

def bt_sum(t: BTree) -> U32:
  match t:
    case BLeaf{v}: ${leafMap}
    case BNode{l, r}:
      a b = bt_sum(l) bt_sum(r)
      ${bf}

def bt_flip(t: BTree) -> BTree:
  match t:
    case BLeaf{v}: BLeaf{${leafMap}}
    case BNode{l, r}:
      a b = bt_flip(r) bt_flip(l)
      BNode{a, b}

def bt_shared(+t: BTree) -> U32:
  a b = bt_sum(t) bt_sum(bt_flip(t))
  U32.xor(U32.mul(a, 17), b)

def bt_zip(x: BTree, y: BTree) -> BTree:
  match x y:
    case BLeaf{a} BLeaf{b}: BLeaf{${genCombine(rng, "a", "b")}}
    case BLeaf{a} BNode{l, r}: BNode{l, BLeaf{a}}
    case BNode{l, r} BLeaf{b}: BNode{BLeaf{b}, r}
    case BNode{l1, r1} BNode{l2, r2}:
      a b = bt_zip(l1, l2) bt_zip(r1, r2)
      BNode{a, b}

def bt_build_left(n: Nat, +s: U32, acc: BTree) -> BTree:
  match n:
    case 0n: acc
    case 1n+p: bt_build_left(p, U32.add(U32.mul(s, 1664525), 1013904223), BNode{acc, BLeaf{s}})

def bt_build_right(n: Nat, +s: U32, acc: BTree) -> BTree:
  match n:
    case 0n: acc
    case 1n+p: bt_build_right(p, U32.add(U32.mul(s, 1664525), 1013904223), BNode{BLeaf{s}, acc})

def bt_walk_left(t: BTree, acc: U32) -> U32:
  match t:
    case BLeaf{v}: U32.add(acc, v)
    case BNode{l, BLeaf{v}}: bt_walk_left(l, U32.xor(U32.mul(acc, 31), v))
    case BNode{l, BNode{_, _}}: bt_walk_left(l, U32.add(acc, 1))

def bt_walk_right(t: BTree, acc: U32) -> U32:
  match t:
    case BLeaf{v}: U32.add(acc, v)
    case BNode{BLeaf{v}, r}: bt_walk_right(r, U32.xor(U32.mul(acc, 37), v))
    case BNode{BNode{_, _}, r}: bt_walk_right(r, U32.add(acc, 2))

def bt_left_rt(n: Nat, s: U32) -> U32:
  bt_walk_left(bt_build_left(n, s, BLeaf{1}), 0)

def bt_right_rt(n: Nat, s: U32) -> U32:
  bt_walk_right(bt_build_right(n, s, BLeaf{2}), 0)

def bt_build_bal(+d: Nat, +i: U32) -> BTree:
  match d:
    case 0n: BLeaf{i}
    case 1n+p:
      a b = bt_build_bal(p, U32.mul(i, 2)) bt_build_bal(p, U32.add(U32.mul(i, 2), 1))
      BNode{a, b}

def ot_fold(t: OTree) -> U32:
  match t:
    case OEmp{}: ${rng.int(1, 255)}
    case OLf{v}: ${leafMap}
    case OBr{l, m, r}:
      a b = ot_fold(l) ot_fold(r)
      x = ${of1}
      ${of2}

def ot_mirror(t: OTree) -> OTree:
  match t:
    case OEmp{}: OEmp{}
    case OLf{v}: OLf{${leafMap}}
    case OBr{l, m, r}:
      a b = ot_mirror(r) ot_mirror(l)
      OBr{a, U32.xor(m, 13), b}

def qt_fold(t: QTree) -> U32:
  match t:
    case QEmp{}: 11
    case QLf{v}: ${leafMap}
    case QQd{a, b, c, d}:
      p q r s = qt_fold(a) qt_fold(b) qt_fold(c) qt_fold(d)
      U32.xor(${q1}, ${q2})

def qt_rot(t: QTree) -> QTree:
  match t:
    case QEmp{}: QEmp{}
    case QLf{v}: QLf{U32.add(v, 3)}
    case QQd{a, b, c, d}:
      na nb nc nd = qt_rot(b) qt_rot(c) qt_rot(d) qt_rot(a)
      QQd{na, nb, nc, nd}

def g_bt_sum(t: BTree) -> U32: bt_sum!(t)
def g_bt_flip(t: BTree) -> BTree: bt_flip!(t)
def g_bt_shared(t: BTree) -> U32: bt_shared!(t)
def g_bt_zip(x: BTree, y: BTree) -> BTree: bt_zip!(x, y)
def g_bt_left_rt(n: Nat, s: U32) -> U32: bt_left_rt!(n, s)
def g_bt_right_rt(n: Nat, s: U32) -> U32: bt_right_rt!(n, s)
def g_bt_build_bal(d: Nat) -> BTree: bt_build_bal!(d, 1)
def g_ot_fold(t: OTree) -> U32: ot_fold!(t)
def g_ot_mirror(t: OTree) -> OTree: ot_mirror!(t)
def g_qt_fold(t: QTree) -> U32: qt_fold!(t)
def g_qt_rot(t: QTree) -> QTree: qt_rot!(t)
`;
}

// Module 3: Multi-ctor Expr ASTs, mutual Rose/Forest & Even/Odd, closures over lists,
// dependent trees, and shared arrays + recursive types (safe & racy).
function makeRichModule(rng: Rng): string {
  const c1 = rng.int(5, 997) | 1;
  return `import Base

type Expr is Data:
  EVar{}
  ELit{v: U32}
  ENeg{a: Expr}
  EAdd{a: Expr, b: Expr}
  EMul{a: Expr, b: Expr}

type Even is Data:
  EZ{}
  ES{o: Odd}

type Odd is Data:
  OS{e: Even}

type Rose is Data:
  RNode{v: U32, kids: Forest}

type Forest is Data:
  FNil{}
  FCons{h: Rose, t: Forest}

type Chain is Data:
  CNil{}
  CCons{k: U32, t: Chain}

type ArrList is Type:
  ALNil{}
  ALCons{a: Array<U32>, rest: ArrList}

def e_eval(e: Expr, +x: U32) -> U32:
  match e:
    case EVar{}: x
    case ELit{v}: v
    case ENeg{a}: U32.sub(0, e_eval(a, x))
    case EAdd{a, b}:
      l r = e_eval(a, x) e_eval(b, x)
      U32.add(l, r)
    case EMul{a, b}:
      l r = e_eval(a, x) e_eval(b, x)
      U32.mul(l, r)

def e_simp(e: Expr) -> Expr:
  match e:
    case EVar{}: EVar{}
    case ELit{v}: ELit{U32.add(v, 1)}
    case ENeg{a}: ENeg{e_simp(a)}
    case EAdd{a, b}:
      l r = e_simp(b) e_simp(a)
      EAdd{l, r}
    case EMul{a, b}:
      l r = e_simp(a) e_simp(b)
      EMul{l, r}

def even_val(e: Even) -> U32:
  match e:
    case EZ{}: 0
    case ES{OS{r}}: U32.add(2, even_val(r))

def even_wrap(e: Even) -> Even:
  ES{OS{e}}

def forest_sum(f: Forest) -> U32:
  match f:
    case FNil{}: 0
    case FCons{RNode{v, kids}, rest}:
      a b = forest_sum(kids) forest_sum(rest)
      U32.xor(U32.add(U32.mul(v, ${c1}), a), b)

def rose_sum(r: Rose) -> U32:
  match r:
    case RNode{v, kids}: U32.add(v, forest_sum(kids))

def forest_bump(f: Forest, +k: U32) -> Forest:
  match f:
    case FNil{}: FNil{}
    case FCons{RNode{v, kids}, rest}:
      a b = forest_bump(kids, k) forest_bump(rest, k)
      FCons{RNode{U32.add(v, k), a}, b}

def rose_bump(r: Rose, +k: U32) -> Rose:
  match r:
    case RNode{v, kids}: RNode{U32.add(v, k), forest_bump(kids, k)}

def clo_a(a: U32, b: U32) -> U32: U32.add(a, b)
def clo_m(a: U32, b: U32) -> U32: U32.mul(a, b)
def clo_x(a: U32, b: U32) -> U32: U32.xor(a, b)

def clo_apply(fs: List<&1, U32 -> U32>, xs: List<&1, U32>) -> List<&1, U32>:
  match fs xs:
    case Nil{} _: Nil{}
    case _ <> _ Nil{}: Nil{}
    case f <> rf x <> rx: Con{f(x), clo_apply(rf, rx)}

def clo_pipe(fs: List<&1, U32 -> U32>, x: U32) -> U32:
  match fs:
    case Nil{}: x
    case f <> rf: clo_pipe(rf, f(x))

def clo_mk(+k: U32, xs: List<&1, U32>) -> List<&1, U32>:
  clo_apply!([clo_a(k), clo_m(${c1}), clo_x(k), y => U32.add(U32.mul(y, 5), k)], xs)

def clo_chain(+k: U32, x: U32) -> U32:
  clo_pipe!([clo_a(k), clo_m(7), clo_x(U32.add(k, 3))], x)

def DepTree(d: Nat) -> Data:
  match d:
    case 0n: U32
    case 1n+p: Sigma<&2, &2, DepTree(p), _ => DepTree(p)>

def dep_gen(d: Nat, +i: U32) -> DepTree(d):
  match d:
    case 0n: U32.add(U32.mul(i, ${c1}), 1)
    case 1n++p:
      a b = dep_gen(p, U32.mul(i, 2)) dep_gen(p, U32.add(U32.mul(i, 2), 1))
      (a, b)

def dep_sum(d: Nat, t: DepTree(d)) -> U32:
  match d:
    case 0n: t
    case 1n++p:
      (l, r) = t
      a b = dep_sum(p, l) dep_sum(p, r)
      U32.add(U32.mul(a, 19), b)

def chain_push(p: Array<Chain> & Chain, +i: U32) -> Array<Chain>:
  (a, c) = p
  Array.set(Chain, a, i, CCons{U32.add(i, 1), c})

@unsafe
def chain_safe(+d: Nat, +i: U32, +a: Array<Chain>) -> Array<Chain>:
  match d:
    case 0n: chain_push(Array.get(Chain, a, i), i)
    case 1n+p:
      l r = chain_safe(p, U32.mul(i, 2), a) chain_safe(p, U32.add(U32.mul(i, 2), 1), a)
      Array.join(Chain, l, r)

@unsafe
def chain_race(+d: Nat, +i: U32, +a: Array<Chain>) -> Array<Chain>:
  match d:
    case 0n: chain_push(Array.get(Chain, a, 0), i)
    case 1n+p:
      l r = chain_race(p, U32.mul(i, 2), a) chain_race(p, U32.add(U32.mul(i, 2), 1), a)
      Array.join(Chain, l, r)

@unsafe
def arr_fill(+d: Nat, +i: U32, +a: Array<U32>) -> Array<U32>:
  match d:
    case 0n: Array.set(U32, a, i, U32.add(U32.mul(i, 3), 1))
    case 1n+p:
      l r = arr_fill(p, U32.mul(i, 2), a) arr_fill(p, U32.add(U32.mul(i, 2), 1), a)
      Array.join(U32, l, r)

@unsafe
def al_map(xs: ArrList) -> ArrList:
  match xs:
    case ALNil{}: ALNil{}
    case ALCons{a, rest}:
      h t = arr_fill(2n, 0, a) al_map(rest)
      ALCons{h, t}

def al_alias_go(p: Array<U32> & Array<U32>) -> ArrList:
  (a1, a2) = p
  al_map!(ALCons{a1, ALCons{a2, ALNil{}}})

def g_e_eval(e: Expr, x: U32) -> U32: e_eval!(e, x)
def g_e_simp(e: Expr) -> Expr: e_simp!(e)
def g_even_val(e: Even) -> U32: even_val!(e)
def g_even_wrap(e: Even) -> Even: even_wrap!(e)
def g_rose_sum(r: Rose) -> U32: rose_sum!(r)
def g_rose_bump(r: Rose, k: U32) -> Rose: rose_bump!(r, k)
def g_dep_tree(+d: Nat) -> U32: dep_sum!(d, dep_gen(d, 0))
def g_chain_safe(+d: Nat, a: Array<Chain>) -> Array<Chain>: chain_safe!(d, 0, a)
def g_chain_race(+d: Nat, a: Array<Chain>) -> Array<Chain>: chain_race!(d, 0, a)
def g_al_safe(xs: ArrList) -> ArrList: al_map!(xs)
def g_al_alias(a: Array<U32>) -> ArrList: al_alias_go(Array.fork(U32, a))
`;
}

// Generate multiple independent program sets (different random expressions & constants in each set).
const PROGRAM_SETS = 4;
const rng = makeRng(SEED);
const dir = mkdtempSync(join(tmpdir(), "b2r-rec-fuzz-"));
const tStart = performance.now();

try {
  const mods: { readonly name: string; readonly kind: "list" | "tree" | "rich"; readonly src: string }[] = [];
  for (let i = 0; i < PROGRAM_SETS; i++) {
    mods.push({ name: `list_${i}`, kind: "list", src: makeListModule(rng) });
    mods.push({ name: `tree_${i}`, kind: "tree", src: makeTreeModule(rng) });
    mods.push({ name: `rich_${i}`, kind: "rich", src: makeRichModule(rng) });
  }

  // Compile all generated Bend modules in parallel (<= 4 workers).
  const queue = [...mods];
  await Promise.all(Array.from({ length: 4 }, async () => {
    for (let m = queue.shift(); m; m = queue.shift()) {
      const pth = join(dir, `${m.name}.bend`);
      writeFileSync(pth, m.src);
      const p = Bun.spawn([process.execPath, CLI, "--structural", "--wasm", "--kernel", pth, "--out", join(dir, m.name)], {
        env: process.env, stdin: "ignore", stdout: "ignore", stderr: "pipe",
      });
      const [err, code] = await Promise.all([new Response(p.stderr).text(), p.exited]);
      if (code !== 0) throw new Error(`build ${m.name} failed:\n${err}`);
    }
  }));
  const buildMs = +(performance.now() - tStart).toFixed(0);
  console.error(`Built ${mods.length} generated Bend modules (${PROGRAM_SETS} independent sets) in ${buildMs}ms`);

  // Run all >= TARGET comparisons inside headless Chrome on the configured adapter.
  const perSet = Math.ceil(TARGET / PROGRAM_SETS);
  const result = await withBrowser(async (page) => {
    const raw = await page.evaluate(`(async () => {
      const a = await navigator.gpu.requestAdapter();
      const adapter = a ? { vendor: a.info.vendor, architecture: a.info.architecture, isFallbackAdapter: a.info.isFallbackAdapter ?? a.isFallbackAdapter } : null;

      let s = ${SEED} >>> 0;
      const u32 = () => {
        s = (s + 0x6d2b79f5) >>> 0;
        let t = Math.imul(s ^ (s >>> 15), 1 | s);
        t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
        return (t ^ (t >>> 14)) >>> 0;
      };
      const int = (lo, hi) => lo + (u32() % (hi - lo + 1));
      const prob = (p) => (u32() / 0x100000000) < p;

      const mkList = (xs) => xs.reduceRight((tail, head) => ({ $: "Con", head, tail }), { $: "Nil" });
      const mkNList = (xs) => xs.reduceRight((t, h) => ({ $: "NCons", h, t }), { $: "NNil" });
      const mkPList = (xs) => xs.reduceRight((t, [k, flag]) => ({ $: "PCons", k, flag, t }), { $: "PNil" });
      const mkMatList = (rows) => rows.reduceRight((rest, row) => ({ $: "MLCons", row: mkList(row), rest }), { $: "MLNil" });
      const mkChain = (xs) => xs.reduceRight((t, k) => ({ $: "CCons", k, t }), { $: "CNil" });
      const mkArrList = (arrs) => arrs.reduceRight((rest, a) => ({ $: "ALCons", a, rest }), { $: "ALNil" });

      // Shapes for BTree
      const btLeft = (d) => { let t = { $: "BLeaf", v: u32() }; for (let i = 0; i < d; i++) t = { $: "BNode", l: t, r: { $: "BLeaf", v: u32() } }; return t; };
      const btRight = (d) => { let t = { $: "BLeaf", v: u32() }; for (let i = 0; i < d; i++) t = { $: "BNode", l: { $: "BLeaf", v: u32() }, r: t }; return t; };
      const btZig = (d) => { let t = { $: "BLeaf", v: u32() }; for (let i = 0; i < d; i++) t = i % 2 === 0 ? { $: "BNode", l: t, r: { $: "BLeaf", v: u32() } } : { $: "BNode", l: { $: "BLeaf", v: u32() }, r: t }; return t; };
      const btBal = (d) => d === 0 ? { $: "BLeaf", v: u32() } : { $: "BNode", l: btBal(d - 1), r: btBal(d - 1) };
      const btRand = (maxD, bias = 0.5) => {
        if (maxD <= 0 || prob(0.22)) return { $: "BLeaf", v: u32() };
        const dl = prob(bias) ? maxD - 1 : int(0, maxD - 1);
        const dr = prob(1 - bias) ? maxD - 1 : int(0, maxD - 1);
        return { $: "BNode", l: btRand(dl, bias), r: btRand(dr, bias) };
      };

      // Shapes for 3-ctor OTree (empty + leaf + branch)
      const otLeft = (d) => { let t = prob(0.5) ? { $: "OEmp" } : { $: "OLf", v: u32() }; for (let i = 0; i < d; i++) t = { $: "OBr", l: t, m: u32(), r: prob(0.5) ? { $: "OEmp" } : { $: "OLf", v: u32() } }; return t; };
      const otRight = (d) => { let t = prob(0.5) ? { $: "OEmp" } : { $: "OLf", v: u32() }; for (let i = 0; i < d; i++) t = { $: "OBr", l: prob(0.5) ? { $: "OEmp" } : { $: "OLf", v: u32() }, m: u32(), r: t }; return t; };
      const otRand = (maxD) => {
        if (maxD <= 0 || prob(0.3)) return prob(0.5) ? { $: "OEmp" } : { $: "OLf", v: u32() };
        return { $: "OBr", l: otRand(maxD - 1), m: u32(), r: otRand(maxD - 1) };
      };

      // Shapes for quad-tree QTree
      const qtLeft = (d) => { let t = { $: "QLf", v: u32() }; for (let i = 0; i < d; i++) t = { $: "QQd", a: t, b: { $: "QEmp" }, c: { $: "QEmp" }, d: { $: "QLf", v: u32() } }; return t; };
      const qtRand = (maxD) => {
        if (maxD <= 0 || prob(0.45)) return prob(0.4) ? { $: "QEmp" } : { $: "QLf", v: u32() };
        return { $: "QQd", a: qtRand(maxD - 1), b: qtRand(maxD - 1), c: qtRand(maxD - 1), d: qtRand(maxD - 1) };
      };

      // Shapes for 5-ctor Expr
      const exprRand = (maxD) => {
        if (maxD <= 0 || prob(0.28)) return prob(0.35) ? { $: "EVar" } : { $: "ELit", v: u32() & 0xffff };
        const k = int(0, 2);
        if (k === 0) return { $: "ENeg", a: exprRand(maxD - 1) };
        if (k === 1) return { $: "EAdd", a: exprRand(maxD - 1), b: exprRand(maxD - 1) };
        return { $: "EMul", a: exprRand(maxD - 1), b: exprRand(maxD - 1) };
      };

      // Mutual Even/Odd and Rose/Forest
      const mkEven = (pairs) => { let e = { $: "EZ" }; for (let i = 0; i < pairs; i++) e = { $: "ES", o: { $: "OS", e } }; return e; };
      const mkRose = (maxD, maxW) => {
        const n = maxD <= 0 ? 0 : int(0, maxW);
        let kids = { $: "FNil" };
        for (let i = 0; i < n; i++) kids = { $: "FCons", h: mkRose(maxD - 1, maxW), t: kids };
        return { $: "RNode", v: u32(), kids };
      };

      const alphabet = ["a", "z", "0", " ", "\\n", "é", "中", "😀", "🌍", "🚀"];
      const mkStr = (len) => Array.from({ length: len }, () => alphabet[u32() % alphabet.length]).join("");

      const counts = {
        total: 0, gpu: 0, wasmExpected: 0, different: 0, unexpectedWasm: 0,
        byShape: {
          emptyList: 0, list: 0, deepList: 0, natList: 0, pairList: 0, nestedList: 0, string: 0,
          emptyTree: 0, leftOneSided: 0, rightOneSided: 0, zigZag: 0, balancedTree: 0, randomTree: 0,
          quadTree: 0, exprAst: 0, mutualEven: 0, mutualRose: 0, closuresDep: 0, sharedArrayRec: 0, heapFallback: 0,
        },
      };
      const failures = [];

      const check = async (mod, fn, callArgs, shape, expect = "gpu", opts = {}) => {
        const wasm = mod.default[fn](...callArgs);
        const ran = [];
        const gpu = await mod.onGpu({ ...opts, report: (r) => ran.push(r) })[fn](...callArgs);
        counts.total += 1;
        counts.byShape[shape] = (counts.byShape[shape] || 0) + 1;
        const eq = JSON.stringify(gpu) === JSON.stringify(wasm);
        if (!eq) {
          counts.different += 1;
          if (failures.length < 10) failures.push({ fn, shape, kind: "mismatch", ran, wasm: JSON.stringify(wasm).slice(0, 120), gpu: JSON.stringify(gpu).slice(0, 120) });
        }
        if (expect === "gpu") {
          if (ran.length > 0 && ran.every((r) => r.where === "gpu")) counts.gpu += 1;
          else {
            counts.unexpectedWasm += 1;
            if (failures.length < 10) failures.push({ fn, shape, kind: "unexpected-wasm", ran });
          }
        } else {
          if (ran.some((r) => r.where === "wasm" && r.reason && r.reason.includes(expect))) counts.wasmExpected += 1;
          else {
            counts.unexpectedWasm += 1;
            if (failures.length < 10) failures.push({ fn, shape, kind: "expected-reason-missing", expect, ran });
          }
        }
      };

      const sets = ${PROGRAM_SETS};
      const perSet = ${perSet};
      for (let i = 0; i < sets; i++) {
        const L = await import(\`/list_\${i}/wasm/index.js\`);
        const T = await import(\`/tree_\${i}/wasm/index.js\`);
        const R = await import(\`/rich_\${i}/wasm/index.js\`);
        const targetEnd = (i + 1) * perSet;

        // Guaranteed edge cases in every generated program set
        for (const fn of ["g_l_fold", "g_l_fold_nt", "g_l_rev", "g_l_map_nt", "g_l_filter"]) {
          await check(L, fn, [{ $: "Nil" }], "emptyList");
        }
        await check(L, "g_l_zip", [{ $: "Nil" }, { $: "Nil" }], "emptyList");
        await check(L, "g_l_zip", [{ $: "Nil" }, mkList([1, 2, 3])], "emptyList");
        await check(L, "g_l_zip", [mkList([1, 2, 3]), { $: "Nil" }], "emptyList");
        await check(L, "g_l_build", [0, 42], "emptyList");
        await check(L, "g_nl_sum", [{ $: "NNil" }], "emptyList");
        await check(L, "g_pl_fold", [{ $: "PNil" }], "emptyList");
        await check(L, "g_ml_sum", [{ $: "MLNil" }], "emptyList");
        await check(L, "g_s_rev", [""], "string");
        await check(L, "g_s_hash", [""], "string");
        await check(T, "g_ot_fold", [{ $: "OEmp" }], "emptyTree");
        await check(T, "g_ot_mirror", [{ $: "OEmp" }], "emptyTree");
        await check(T, "g_qt_fold", [{ $: "QEmp" }], "emptyTree");
        await check(T, "g_qt_rot", [{ $: "QEmp" }], "emptyTree");
        await check(R, "g_even_val", [{ $: "EZ" }], "mutualEven");
        await check(R, "g_rose_sum", [{ $: "RNode", v: 7, kids: { $: "FNil" } }], "mutualRose");

        // Deep one-sided spines and lists via GPU-side builders (100..2500 nodes, O(1) stack!)
        for (const n of [1, 50, 300, 1500, 2500]) {
          await check(L, "g_l_deep_rt", [n, u32()], "deepList");
          await check(T, "g_bt_left_rt", [n, u32()], "leftOneSided");
          await check(T, "g_bt_right_rt", [n, u32()], "rightOneSided");
        }
        // Parallel one-sided trees of depth 140 still run on the GPU (each fork resets task stack!)
        await check(T, "g_bt_sum", [btLeft(140)], "leftOneSided");
        await check(T, "g_bt_sum", [btRight(140)], "rightOneSided");
        // Non-forking non-tail recursion of depth 500 overflows the 1024-word lane stack and falls back cleanly.
        await check(L, "g_l_deep_nt", [500, 7], "deepList", "too deep");
        // Heap-limit fallback on tight maxBuffer
        await check(L, "g_l_build", [400, 7], "heapFallback", "heap", { maxBuffer: 1024 });

        // Shared arrays + recursive data (safe & racy)
        const chains = Array.from({ length: 8 }, (_, idx) => mkChain(idx % 2 === 0 ? [] : [idx, idx + 10]));
        await check(R, "g_chain_safe", [3, chains], "sharedArrayRec");
        await check(R, "g_chain_race", [3, chains], "sharedArrayRec", "same array item");
        await check(R, "g_al_safe", [mkArrList([[1, 2, 3, 4], [5, 6, 7, 8]])], "sharedArrayRec");
        await check(R, "g_al_alias", [[9, 8, 7, 6]], "sharedArrayRec", "same array item");

        // Main randomized loop until targetEnd
        while (counts.total < targetEnd) {
          const kind = int(0, 17);
          if (kind === 0) {
            const len = prob(0.15) ? 0 : int(1, 60);
            const xs = mkList(Array.from({ length: len }, () => u32()));
            const sh = len === 0 ? "emptyList" : "list";
            await check(L, "g_l_fold", [xs], sh);
            await check(L, "g_l_rev", [xs], sh);
            if (len <= 45) {
              await check(L, "g_l_fold_nt", [xs], sh);
              await check(L, "g_l_map_nt", [xs], sh);
              await check(L, "g_l_filter", [xs], sh);
            }
          } else if (kind === 1) {
            const xs = mkList(Array.from({ length: int(0, 35) }, () => u32()));
            const ys = mkList(Array.from({ length: int(0, 35) }, () => u32()));
            await check(L, "g_l_zip", [xs, ys], xs.$ === "Nil" || ys.$ === "Nil" ? "emptyList" : "list");
          } else if (kind === 2) {
            const len = int(0, 80);
            await check(L, "g_l_build", [len, u32()], len === 0 ? "emptyList" : "list");
          } else if (kind === 3) {
            const len = int(0, 25);
            const xs = mkNList(Array.from({ length: len }, () => prob(0.5) ? (u32() % 1000) : (2 ** 32 + int(0, 1_000_000_000))));
            await check(L, "g_nl_sum", [xs], len === 0 ? "emptyList" : "natList");
            await check(L, "g_nl_bump", [xs, prob(0.5) ? 7 : 2 ** 33 + 5], len === 0 ? "emptyList" : "natList");
          } else if (kind === 4) {
            const len = int(0, 40);
            const xs = mkPList(Array.from({ length: len }, () => [u32(), prob(0.5)]));
            await check(L, "g_pl_fold", [xs], len === 0 ? "emptyList" : "pairList");
          } else if (kind === 5) {
            const rows = Array.from({ length: int(0, 12) }, () => Array.from({ length: int(0, 15) }, () => u32()));
            await check(L, "g_ml_sum", [mkMatList(rows)], rows.length === 0 ? "emptyList" : "nestedList");
          } else if (kind === 6) {
            const str = mkStr(prob(0.15) ? 0 : int(1, 50));
            await check(L, "g_s_rev", [str], "string");
            await check(L, "g_s_hash", [str], "string");
          } else if (kind === 7) {
            const d = int(1, 35);
            const t = btLeft(d);
            await check(T, "g_bt_sum", [t], "leftOneSided");
            await check(T, "g_bt_flip", [t], "leftOneSided");
            await check(T, "g_bt_shared", [t], "leftOneSided");
          } else if (kind === 8) {
            const d = int(1, 35);
            const t = btRight(d);
            await check(T, "g_bt_sum", [t], "rightOneSided");
            await check(T, "g_bt_flip", [t], "rightOneSided");
          } else if (kind === 9) {
            const d = int(1, 35);
            const t = btZig(d);
            await check(T, "g_bt_sum", [t], "zigZag");
            await check(T, "g_bt_flip", [t], "zigZag");
          } else if (kind === 10) {
            const d = int(0, 6);
            const t = btBal(d);
            await check(T, "g_bt_sum", [t], "balancedTree");
            await check(T, "g_bt_flip", [t], "balancedTree");
            await check(T, "g_bt_build_bal", [d], "balancedTree");
          } else if (kind === 11) {
            const t1 = btRand(int(1, 8), prob(0.5) ? 0.85 : 0.15);
            const t2 = btRand(int(1, 8), 0.5);
            await check(T, "g_bt_sum", [t1], "randomTree");
            await check(T, "g_bt_zip", [t1, t2], "randomTree");
          } else if (kind === 12) {
            const mode = int(0, 3);
            const t = mode === 0 ? { $: "OEmp" } : mode === 1 ? otLeft(int(1, 30)) : mode === 2 ? otRight(int(1, 30)) : otRand(int(1, 7));
            const sh = mode === 0 ? "emptyTree" : mode === 1 ? "leftOneSided" : mode === 2 ? "rightOneSided" : "randomTree";
            await check(T, "g_ot_fold", [t], sh);
            await check(T, "g_ot_mirror", [t], sh);
          } else if (kind === 13) {
            const t = prob(0.15) ? { $: "QEmp" } : prob(0.4) ? qtLeft(int(1, 20)) : qtRand(int(1, 4));
            const sh = t.$ === "QEmp" ? "emptyTree" : "quadTree";
            await check(T, "g_qt_fold", [t], sh);
            await check(T, "g_qt_rot", [t], sh);
          } else if (kind === 14) {
            const e = exprRand(int(0, 6));
            await check(R, "g_e_eval", [e, u32() & 0xff], "exprAst");
            await check(R, "g_e_simp", [e], "exprAst");
          } else if (kind === 15) {
            const e = mkEven(int(0, 30));
            await check(R, "g_even_val", [e], "mutualEven");
            await check(R, "g_even_wrap", [e], "mutualEven");
          } else if (kind === 16) {
            const r = mkRose(int(0, 4), int(0, 3));
            await check(R, "g_rose_sum", [r], "mutualRose");
            await check(R, "g_rose_bump", [r, u32() & 0xff], "mutualRose");
          } else {
            const xs = mkList(Array.from({ length: int(0, 6) }, () => u32()));
            await check(R, "clo_mk", [u32() & 0xff, xs], "closuresDep");
            await check(R, "clo_chain", [u32() & 0xff, u32()], "closuresDep");
            await check(R, "g_dep_tree", [int(0, 6)], "closuresDep");
          }
        }
      }

      return JSON.stringify({ adapter, counts, failures });
    })()`);
    const report: unknown = JSON.parse(String(raw));
    if (!report || typeof report !== "object" || !("counts" in report)) throw new Error("Missing comparison report");
    const { counts } = report;
    if (!counts || typeof counts !== "object" ||
        !("total" in counts) || typeof counts.total !== "number" ||
        !("different" in counts) || typeof counts.different !== "number" ||
        !("unexpectedWasm" in counts) || typeof counts.unexpectedWasm !== "number") {
      throw new Error("Missing comparison counts");
    }
    return { ...report, counts: { ...counts, total: counts.total, different: counts.different, unexpectedWasm: counts.unexpectedWasm } };
  }, dir);

  const elapsedMs = +(performance.now() - tStart).toFixed(0);
  console.log(JSON.stringify({ seed: SEED, modules: mods.length, buildMs, elapsedMs, ...result }, null, 2));
  if (result.counts.total < TARGET || result.counts.different > 0 || result.counts.unexpectedWasm > 0) {
    process.exitCode = 1;
  }
} finally {
  rmSync(dir, { recursive: true, force: true });
}
