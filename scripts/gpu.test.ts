// Calls after `!` from JavaScript, in Chrome, on a GPU that SwiftShader plays. Every
// answer has to be that of WebAssembly, and where the GPU cannot give it, the report
// says why. This needs rustc with wasm32-unknown-unknown, and Chrome.
import { afterAll, beforeAll, expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import type { Ran } from "./differential.ts";
import { NO_GPU, withBrowser } from "./gpu-browser.ts";

// The 30 is not 31: with 31 + 1 = 2^5, swapped halves of a tree of 2^8 leaves or more give the same U32.
const SOURCE = `import Base

def tree(+d: Nat, +i: U32) -> U32:
  match d:
    case 0n:
      U32.add(U32.mul(i, 7), 1)
    case 1n+p:
      a b = tree(p, U32.mul(i, 2)) tree(p, U32.add(U32.mul(i, 2), 1))
      U32.add(U32.mul(a, 30), b)

def hash(+d: Nat) -> U32:
  tree!(d, 0)

def twice(+d: Nat) -> U32:
  U32.add(hash(d), tree!(d, 5))

def product(+n: Nat) -> Nat:
  Nat.div(Nat.mul(n, n), n)

def large(+n: Nat) -> Nat:
  product!(n)

def seed() -> U32:
  5

def named(+d: Nat, +seed: U32) -> U32:
  match d:
    case 0n:
      U32.add(seed, 1)
    case 1n+p:
      a b = named(p, U32.mul(seed, 2)) named(p, U32.add(seed, 3))
      U32.add(U32.mul(a, 30), U32.add(b, seed))

def renamed(+d: Nat) -> U32:
  named!(d, seed())

def sum_gpu(+b2r_gpu0: U32, n: Nat) -> U32:
  match n:
    case 0n:
      b2r_gpu0
    case 1n+p:
      U32.add(sum_gpu(b2r_gpu0, p), b2r_gpu0)

def run_shadow(x: U32, n: Nat) -> U32:
  sum_gpu!(x, n)

def wants(+b2r_gpu0: U32, +b2r_gpu1: U32, +b2r_items: U32, +b2r_loop0: U32, +step: U32, +pause: U32, +ctl: U32, +ret: U32) -> U32:
  U32.add(U32.add(U32.add(b2r_gpu0, b2r_gpu1), U32.add(b2r_items, b2r_loop0)), U32.add(U32.add(step, pause), U32.add(ctl, ret)))

def ask(+x: U32) -> U32:
  U32.add(x, 1)

def bang(+x: U32) -> U32:
  U32.add(x, 2)

def unfit(+x: U32) -> U32:
  U32.add(x, 3)

def kernel(+x: U32) -> U32:
  U32.add(x, 4)

def glue_names(+x: U32) -> U32:
  U32.add(wants!(x, U32.add(x, 1), U32.add(x, 2), U32.add(x, 3), U32.add(x, 4), U32.add(x, 5), U32.add(x, 6), U32.add(x, 7)),
    U32.add(ask!(x), U32.add(bang!(x), U32.add(unfit!(x), kernel!(x)))))

type Shape is Data:
  Dot{}
  Box{w: U32, h: U32}
  Mark{c: Char, on: Bool, n: Nat}

def next(s: Shape) -> Shape:
  match s:
    case Dot{}:
      Box{3, 9}
    case Box{+w, h}:
      Mark{'z', U32.is_lt(w, h), U32.to_nat(w)}
    case Mark{c, on, n}:
      Mark{c, Bool.not(on), Nat.add(n, 1n)}

def outer(a: Shape & Shape, b: Shape & Shape) -> Shape & Shape:
  (x, u) = a
  (v, y) = b
  (x, y)

def turn(+d: Nat, +s: Shape) -> Shape & Shape:
  match d:
    case 0n:
      (next(s), s)
    case 1n+p:
      a b = turn(p, next(s)) turn(p, s)
      outer(a, b)

def turned(+d: Nat, +s: Shape) -> Shape & Shape:
  turn!(d, s)

@unsafe
def floats(+d: Nat, +i: U32, +x: F32, +a: Array<F32>) -> Array<F32>:
  match d:
    case 0n:
      Array.set(F32, a, i, x)
    case 1n+p:
      l r = floats(p, U32.mul(i, 2), x, a) floats(p, U32.add(U32.mul(i, 2), 1), x, a)
      Array.join(F32, l, r)

@unsafe
def flags(+d: Nat, +i: U32, +a: Array<Bool>) -> Array<Bool>:
  match d:
    case 0n:
      Array.set(Bool, a, i, U32.is_eq(U32.mod(i, 3), 0))
    case 1n+p:
      l r = flags(p, U32.mul(i, 2), a) flags(p, U32.add(U32.mul(i, 2), 1), a)
      Array.join(Bool, l, r)

def floated(+d: Nat, +x: F32, a: Array<F32>) -> Array<F32>:
  floats!(d, 0, x, a)

def flagged(+d: Nat, a: Array<Bool>) -> Array<Bool>:
  flags!(d, 0, a)

def total(+n: Nat) -> Nat:
  Nat.sub(Nat.add(n, n), n)

def added(+n: Nat) -> Nat:
  total!(n)

def half(n: Nat) -> Nat:
  Nat.div(n, 2n)

def wide_nat_ops(+a: Nat, +b: Nat) -> Nat:
  q = Nat.div(a, b)
  r = Nat.mod(a, b)
  Nat.add(Nat.mul(q, b), r)

def wide_nat_check(a: Nat, b: Nat) -> Nat:
  wide_nat_ops!(a, b)

def wide_nat_f32(n: Nat) -> U32:
  F32.bits(F32.from_nat(n))

def wide_nat_f32_probe(n: Nat) -> U32:
  wide_nat_f32!(n)

def wide_nat_match(n: Nat) -> Nat:
  match n:
    case 0n:
      100n
    case 1n:
      101n
    case 2n:
      102n
    case 3n:
      103n
    case 4n+r:
      r

def wide_nat_match_probe(n: Nat) -> Nat:
  wide_nat_match!(n)

def arr_size_snd(p: Array<U32> & U32) -> U32:
  (b, n) = p
  n

def arr_size_probe(a: Array<U32>) -> U32:
  arr_size_snd(Array.size(U32, a))

def arr_size_gpu(a: Array<U32>) -> U32:
  arr_size_probe!(a)

def halved(n: Nat) -> Nat:
  half!(n)

def steps(n: Nat) -> U32:
  match n:
    case 0n:
      0
    case 1n+p:
      U32.add(U32.mul(steps(p), 3), 1)

def deep(n: Nat) -> U32:
  steps!(n)

def count(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}:
      0
    case x <> rest:
      U32.add(x, count(rest))

def list(xs: List<&2, U32>) -> U32:
  count!(xs)

def rev_go(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case x <> rest:
      rev_go(rest, x <> acc)

def rev_list(xs: List<&2, U32>) -> List<&2, U32>:
  rev_go!(xs, [])

def range_go(+n: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      acc
    case 1n+p:
      range_go(p, U32.from_nat(p) <> acc)

def range_list(n: Nat) -> List<&2, U32>:
  range_go!(n, [])

def list_hash_go(xs: List<&2, U32>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case x <> rest:
      list_hash_go(rest, U32.add(U32.mul(acc, 31), x))

def deep_list_roundtrip(n: Nat) -> U32:
  list_hash_go(rev_go!(range_go(n, []), []), 0)

def str_rev_go(s: String, acc: String) -> String:
  match s:
    case SNil{}:
      acc
    case SCon{c, rest}:
      str_rev_go(rest, SCon{c, acc})

def str_rev(s: String) -> String:
  str_rev_go!(s, SNil{})

type BTree is Data:
  BLeaf{v: U32}
  BNode{l: BTree, r: BTree}

def bt_sum(t: BTree) -> U32:
  match t:
    case BLeaf{v}:
      v
    case BNode{l, r}:
      a b = bt_sum(l) bt_sum(r)
      U32.add(U32.mul(a, 30), b)

def bt_flip(t: BTree) -> BTree:
  match t:
    case BLeaf{v}:
      BLeaf{U32.add(v, 1)}
    case BNode{l, r}:
      a b = bt_flip(r) bt_flip(l)
      BNode{a, b}

def bt_shared(+t: BTree) -> U32:
  a b = bt_sum(t) bt_sum(t)
  U32.add(a, b)

def btree_sum(t: BTree) -> U32:
  bt_sum!(t)

def btree_flip(t: BTree) -> BTree:
  bt_flip!(t)

def bt_left_mk(+n: Nat, acc: BTree) -> BTree:
  match n:
    case 0n:
      acc
    case 1n+p:
      bt_left_mk(p, BNode{acc, BLeaf{U32.from_nat(p)}})

def bt_left_sum(t: BTree, acc: U32) -> U32:
  match t:
    case BLeaf{v}:
      U32.add(acc, v)
    case BNode{l, r}:
      match r:
        case BLeaf{v}:
          bt_left_sum(l, U32.add(U32.mul(acc, 31), v))
        case BNode{_, _}:
          acc

def bt_left_roundtrip(n: Nat) -> U32:
  bt_left_sum!(bt_left_mk(n, BLeaf{7}), 0)

def btree_shared(t: BTree) -> U32:
  bt_shared!(t)

type Even is Data:
  EZ{}
  ES{o: Odd}
type Odd is Data:
  OS{e: Even}

def even_bump(e: Even) -> Even:
  match e:
    case EZ{}:
      ES{OS{EZ{}}}
    case ES{OS{rest}}:
      ES{OS{even_bump(rest)}}

def even_run(e: Even) -> Even:
  even_bump!(e)

type Chain is Data:
  CNil{}
  CCons{k: U32, t: Chain}

def chain_push_go(r: Array<Chain> & Chain, i: U32, v: U32) -> Array<Chain>:
  (a, c) = r
  Array.set(Chain, a, i, CCons{v, c})

@unsafe
def chain_fill(+d: Nat, +i: U32, +a: Array<Chain>) -> Array<Chain>:
  match d:
    case 0n:
      chain_push_go(Array.get(Chain, a, i), i, U32.add(i, 10))
    case 1n+p:
      l r = chain_fill(p, U32.mul(i, 2), a) chain_fill(p, U32.add(U32.mul(i, 2), 1), a)
      Array.join(Chain, l, r)

@unsafe
def chain_clash(+d: Nat, +i: U32, +a: Array<Chain>) -> Array<Chain>:
  match d:
    case 0n:
      chain_push_go(Array.get(Chain, a, 0), 0, U32.add(i, 10))
    case 1n+p:
      l r = chain_clash(p, U32.mul(i, 2), a) chain_clash(p, U32.add(U32.mul(i, 2), 1), a)
      Array.join(Chain, l, r)

def chains_filled(+d: Nat, a: Array<Chain>) -> Array<Chain>:
  chain_fill!(d, 0, a)

def chains_clashed(+d: Nat, a: Array<Chain>) -> Array<Chain>:
  chain_clash!(d, 0, a)

type ArrList is Type:
  ALNil{}
  ALCons{a: Array<U32>, rest: ArrList}

@unsafe
def al_work(xs: ArrList, +flag: Bool) -> ArrList:
  match xs:
    case ALNil{}:
      ALNil{}
    case ALCons{a, rest}:
      match flag:
        case True{}:
          ALCons{fill(2n, 0, a), al_work(rest, flag)}
        case False{}:
          ALCons{clash(2n, 0, a), al_work(rest, flag)}

@unsafe
def al_par(xs: ArrList) -> ArrList:
  match xs:
    case ALNil{}:
      ALNil{}
    case ALCons{a, rest}:
      h t = fill(2n, 0, a) al_par(rest)
      ALCons{h, t}

def arrlist_alias_go(p: Array<U32> & Array<U32>) -> ArrList:
  (a1, a2) = p
  al_par!(ALCons{a1, ALCons{a2, ALNil{}}})

def arrlist_alias(a: Array<U32>) -> ArrList:
  arrlist_alias_go(Array.fork(U32, a))

def arrlist_run(xs: ArrList, flag: Bool) -> ArrList:
  al_work!(xs, flag)

def DepTree(d: Nat) -> Data:
  match d:
    case 0n:
      U32
    case 1n+p:
      Sigma<&2, &2, DepTree(p), _ => DepTree(p)>

def dep_gen(d: Nat, +i: U32) -> DepTree(d):
  match d:
    case 0n:
      U32.add(U32.mul(i, 7), 1)
    case 1n++p:
      a b = dep_gen(p, U32.mul(i, 2)) dep_gen(p, U32.add(U32.mul(i, 2), 1))
      (a, b)

def dep_sum(d: Nat, t: DepTree(d)) -> U32:
  match d:
    case 0n:
      t
    case 1n++p:
      (l, r) = t
      a b = dep_sum(p, l) dep_sum(p, r)
      U32.add(U32.mul(a, 30), b)

def dep_tree_probe(+d: Nat) -> U32:
  dep_sum!(d, dep_gen(d, 0))

def clo_add(a: U32, b: U32) -> U32:
  U32.add(a, b)

def clo_mul(a: U32, b: U32) -> U32:
  U32.mul(a, b)

def clo_run(fs: List<&1, U32 -> U32>, x: U32) -> U32:
  match fs:
    case Nil{}:
      x
    case f <> r:
      clo_run(r, f(x))

def clo_probe(+k: U32, x: U32) -> U32:
  clo_run!([clo_add(k), clo_mul(3), y => U32.xor(y, k)], x)

def scale(x: F32) -> F32:
  (x * 1.5 + 0.25 : F32)

def float(x: F32) -> F32:
  scale!(x)

def f32_sqrt_bits(x: F32) -> U32:
  F32.bits(F32.sqrt(x))

def f32_div_bits(a: F32, b: F32) -> U32:
  F32.bits((a / b : F32))

def g_sqrt(x: F32) -> U32:
  f32_sqrt_bits!(x)

def f32_elem(+x: F32, +y: F32) -> F32:
  s = F32.add(F32.add(F32.sin(x), F32.cos(x)), F32.tan(x))
  a = F32.add(F32.add(F32.asin(y), F32.acos(y)), F32.atan(x))
  h = F32.add(F32.add(F32.sinh(y), F32.cosh(y)), F32.tanh(y))
  l = F32.add(F32.add(F32.exp(y), F32.log(x)), F32.add(F32.log2(x), F32.log10(x)))
  p = F32.add(F32.add(F32.atan2(y, x), F32.pow(F32.neg(2.0), 3.0)), F32.mod(x, y))
  F32.add(F32.add(s, a), F32.add(h, F32.add(l, p)))

def g_elem(x: F32, y: F32) -> F32:
  f32_elem!(x, y)

def g_div(a: F32, b: F32) -> U32:
  f32_div_bits!(a, b)

@unsafe
def fill(+d: Nat, +i: U32, +a: Array<U32>) -> Array<U32>:
  match d:
    case 0n:
      Array.set(U32, a, i, U32.mul(U32.add(i, 1), 3))
    case 1n+p:
      l r = fill(p, U32.mul(i, 2), a) fill(p, U32.add(U32.mul(i, 2), 1), a)
      Array.join(U32, l, r)

@unsafe
def clash(+d: Nat, +i: U32, +a: Array<U32>) -> Array<U32>:
  match d:
    case 0n:
      Array.set(U32, a, 0, i)
    case 1n+p:
      l r = clash(p, U32.mul(i, 2), a) clash(p, U32.add(U32.mul(i, 2), 1), a)
      Array.join(U32, l, r)

@unsafe
def tally(+d: Nat, +i: U32, +a: Array<U32>) -> Array<U32>:
  match d:
    case 0n:
      Array.set.fin(U32, Array.atomic.add(a, 0, U32.add(i, 1)))
    case 1n+p:
      l r = tally(p, U32.mul(i, 2), a) tally(p, U32.add(U32.mul(i, 2), 1), a)
      Array.join(U32, l, r)

def filled(+d: Nat, a: Array<U32>) -> Array<U32>:
  fill!(d, 0, a)

def clashed(+d: Nat, a: Array<U32>) -> Array<U32>:
  clash!(d, 0, a)

def tallied(+d: Nat, a: Array<U32>) -> Array<U32>:
  tally!(d, 0, a)

def seen(+d: Nat, p: Array<U32> & Array<U32>) -> Array<U32> & (Array<U32> & U32):
  (x, y) = p
  (Array.set(U32, fill!(d, 0, x), 1, 99), Array.get(U32, y, 1))

def alias(+d: Nat, a: Array<U32>) -> Array<U32> & (Array<U32> & U32):
  seen(d, Array.fork(U32, a))

def scratch_snd(p: Array<U32> & U32) -> U32:
  (a2, v) = p
  v

def scratch_one(+k: U32) -> U32:
  a = Array.new(U32, 10n, k)
  scratch_snd(Array.get(U32, a, 0))

def scratch_many(+n: Nat, +k: U32, +acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      scratch_many(p, U32.add(k, 1), U32.add(acc, scratch_one(k)))

def scratch(+n: Nat) -> U32:
  scratch_many!(n, 1, 0)

def scratch_work(+m: Nat, +k: U32, a: Array<U32>) -> Array<U32>:
  match m:
    case 0n:
      a
    case 1n+p:
      scratch_work(p, k, Array.set(U32, a, U32.and(U32.from_nat(p), 1023), U32.add(k, U32.from_nat(p))))

def scratch_step(+m: Nat, +k: U32) -> U32:
  a = Array.new(U32, 10n, k)
  b = scratch_work(m, k, a)
  scratch_snd(Array.get(U32, b, 0))

def scratch_par(+d: Nat, +i: U32, +m: Nat) -> U32:
  match d:
    case 0n:
      scratch_step(m, i)
    case 1n+p:
      a b = scratch_par(p, U32.mul(i, 2), m) scratch_par(p, U32.add(U32.mul(i, 2), 1), m)
      U32.add(a, b)

def scratch_pause(+d: Nat, +m: Nat) -> U32:
  scratch_par!(d, 0, m)

def tail_fill(+n: Nat, +i: U32, a: Array<U32>) -> Array<U32>:
  match n:
    case 0n:
      Array.set(U32, a, i, i)
    case 1n+p:
      tail_fill(p, U32.add(i, 1), Array.set(U32, a, i, i))

def rounds_leaf(+i: U32, +work: Nat) -> U32:
  match work:
    case 0n:
      U32.add(i, 1)
    case 1n+w:
      scratch_snd(Array.get(U32, tail_fill(w, 0, Array.new(U32, 4n, 0)), 0))

def rounds_par(+d: Nat, +i: U32, +work: Nat) -> U32:
  match d:
    case 0n:
      rounds_leaf(i, work)
    case 1n+p:
      a b = rounds_par(p, U32.mul(i, 2), work) rounds_par(p, U32.add(U32.mul(i, 2), 1), work)
      U32.add(a, b)

def rounds_run(+r: Nat, +d: Nat, +work: Nat, +acc: U32) -> U32:
  match r:
    case 0n:
      acc
    case 1n+q:
      rounds_run(q, d, work, U32.add(acc, rounds_par(d, 0, work)))

def rounds_probe(+r: Nat, +d: Nat, +work: Nat) -> U32:
  rounds_run!(r, d, work, 0)

def skew_spin(+n: Nat, +acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      skew_spin(p, U32.add(U32.mul(acc, 3), 1))

def skew_pick(z: Bool, +base: Nat, +big: Nat) -> U32:
  match z:
    case True{}:
      skew_spin(big, 1)
    case False{}:
      skew_spin(base, 1)

def skew_par(+d: Nat, +i: U32, +base: Nat, +big: Nat) -> U32:
  match d:
    case 0n:
      skew_pick(U32.is_zero(i), base, big)
    case 1n+p:
      a b = skew_par(p, U32.mul(i, 2), base, big) skew_par(p, U32.add(U32.mul(i, 2), 1), base, big)
      U32.add(a, b)

def skew_probe(+d: Nat, +base: Nat, +big: Nat) -> U32:
  skew_par!(d, 0, base, big)

def staged_rec(n: Nat, +x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      U32.add(U32.mul(staged_rec(p, x), 3), 1)

def staged_fill(+k: Nat, +base: U32, +salt: U32, a: Array<U32>) -> Array<U32>:
  match k:
    case 0n:
      a
    case 1n+p:
      +idx = U32.add(base, U32.from_nat(p))
      staged_fill(p, base, salt, Array.set(U32, a, idx, U32.add(staged_rec(4n, idx), salt)))

@unsafe
def staged_par(+d: Nat, +i: U32, +salt: U32, +a: Array<U32>) -> Array<U32>:
  match d:
    case 0n:
      staged_fill(4n, U32.mul(i, 4), salt, a)
    case 1n+p:
      l r = staged_par(p, U32.mul(i, 2), salt, a) staged_par(p, U32.add(U32.mul(i, 2), 1), salt, a)
      Array.join(U32, l, r)

def staged_read(+k: Nat, +base: U32, +acc: U32, r: Array<U32> & U32) -> Array<U32> & U32:
  match k:
    case 0n:
      (a, v) = r
      (a, U32.add(acc, v))
    case 1n+p:
      (a, v) = r
      staged_read(p, base, U32.add(acc, v), Array.get(U32, a, U32.add(base, U32.from_nat(p))))

def staged_add(+base: U32, p: Array<U32> & U32, tot: Array<U32>) -> Array<U32> & Array<U32>:
  (a, v) = p
  (a, Array.set.fin(U32, Array.atomic.add(tot, 0, U32.add(v, base))))

def staged_join2(l: Array<U32> & Array<U32>, r: Array<U32> & Array<U32>) -> Array<U32> & Array<U32>:
  (la, lt) = l
  (ra, rt) = r
  (Array.join(U32, la, ra), Array.join(U32, lt, rt))

@unsafe
def staged_sum(+d: Nat, +i: U32, +a: Array<U32>, +tot: Array<U32>) -> Array<U32> & Array<U32>:
  match d:
    case 0n:
      +base = U32.mul(i, 4)
      staged_add(base, staged_read(3n, base, 0, Array.get(U32, a, U32.add(base, 3))), tot)
    case 1n+p:
      l r = staged_sum(p, U32.mul(i, 2), a, tot) staged_sum(p, U32.add(U32.mul(i, 2), 1), a, tot)
      staged_join2(l, r)

def staged_round(+r: Nat, +d: Nat, p: Array<U32> & Array<U32>) -> U32:
  match r:
    case 0n:
      (a, tot) = p
      scratch_snd(Array.get(U32, tot, 0))
    case 1n+q:
      (a, tot) = p
      a1 = staged_par(d, 0, U32.from_nat(r), a)
      staged_round(q, d, staged_sum(d, 0, a1, tot))

def staged_probe(+r: Nat, +d: Nat, a: Array<U32>, tot: Array<U32>) -> U32:
  staged_round!(r, d, (a, tot))

def deep_alloc_pick(ok: Bool, a: Array<U32>) -> Array<U32>:
  match ok:
    case True{}:
      a
    case False{}:
      Array.new(U32, 2n, 0)

def deep_rec_arr(d: Nat, +x: U32, a: Array<U32>) -> Array<U32>:
  match d:
    case 0n:
      deep_alloc_pick(U32.is_lt(x, 1000000), Array.set(U32, a, U32.and(x, 3), x))
    case 1n+p:
      Array.set(U32, deep_rec_arr(p, U32.add(x, 1), a), 0, x)

def many_var_loop(+r: Nat, +d: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32,
                  +v4: U32, +v5: U32, +v6: U32, +v7: U32, a: Array<U32>) -> U32:
  match r:
    case 0n:
      U32.add(U32.add(U32.add(v0, v1), U32.add(v2, v3)),
        U32.add(U32.add(v4, v5), U32.add(v6, U32.add(v7, scratch_snd(Array.get(U32, a, 0))))))
    case 1n+q:
      a1 = deep_rec_arr(d, v0, a)
      many_var_loop(q, d, U32.add(v0, 1), U32.xor(v1, v0), U32.add(v2, v1), U32.xor(v3, v2),
        U32.add(v4, v3), U32.xor(v5, v4), U32.add(v6, v5), U32.xor(v7, v6), a1)

def many_var_probe(+r: Nat, +d: Nat, a: Array<U32>) -> U32:
  many_var_loop!(r, d, 1, 2, 3, 4, 5, 6, 7, 8, a)

def phase_spin(+n: Nat, +acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      phase_spin(p, U32.add(U32.mul(acc, 3), 1))

def phase_pair(+a: Nat, +b: Nat, +x: U32) -> U32:
  phase_spin(b, phase_spin(a, x))

def phase_par(+d: Nat, +i: U32, +a: Nat) -> U32:
  match d:
    case 0n:
      phase_pair(a, U32.to_nat(U32.add(16, U32.mul(U32.and(i, 3), 4))), i)
    case 1n+p:
      l h = phase_par(p, U32.mul(i, 2), a) phase_par(p, U32.add(U32.mul(i, 2), 1), a)
      U32.add(l, h)

def phase_probe(+d: Nat, +a: Nat) -> U32:
  phase_par!(d, 0, a)

type W8 is Data:
  W8{a0: U32, a1: U32, a2: U32, a3: U32, a4: U32, a5: U32, a6: U32, a7: U32}
type W32 is Data:
  W32{b0: W8, b1: W8, b2: W8, b3: W8}
type W128 is Data:
  W128{c0: W32, c1: W32, c2: W32, c3: W32}
type W512 is Data:
  W512{d0: W128, d1: W128, d2: W128, d3: W128}
type W2048 is Data:
  W2048{e0: W512, e1: W512, e2: W512, e3: W512}
type W4096 is Data:
  W4096{f0: W2048, f1: W2048}

def mk8(+x: U32) -> W8:
  W8{x, x, x, x, x, x, x, x}
def mk32(+x: U32) -> W32:
  W32{mk8(x), mk8(x), mk8(x), mk8(x)}
def mk128(+x: U32) -> W128:
  W128{mk32(x), mk32(x), mk32(x), mk32(x)}
def mk512(+x: U32) -> W512:
  W512{mk128(x), mk128(x), mk128(x), mk128(x)}
def mk2048(+x: U32) -> W2048:
  W2048{mk512(x), mk512(x), mk512(x), mk512(x)}
def mk4096(+x: U32) -> W4096:
  W4096{mk2048(x), mk2048(x)}

def first256(a: W128, b: W128) -> U32:
  match a:
    case W128{W32{W8{x, _, _, _, _, _, _, _}, _, _, _}, _, _, _}:
      match b:
        case W128{W32{W8{y, _, _, _, _, _, _, _}, _, _, _}, _, _, _}:
          U32.add(x, y)

def loop256(n: Nat, a: W128, b: W128) -> U32:
  match n:
    case 0n:
      first256(a, b)
    case 1n+p:
      loop256(p, b, a)

def wide_call(+x: U32) -> U32:
  first256(mk128(x), mk128(1))

def wide_loop(n: Nat, +x: U32) -> U32:
  loop256(n, mk128(x), mk128(1))

def wide_probe(+x: U32) -> U32:
  wide_call!(x)

def wide_loop_probe(n: Nat, +x: U32) -> U32:
  wide_loop!(n, x)

def wide_direct(+x: U32) -> U32:
  first256!(mk128(x), mk128(1))

def wide_stack(a: W512, b: W512) -> U32:
  match a:
    case W512{x, _, _, _}:
      match b:
        case W512{y, _, _, _}:
          first256(x, y)

def wide_stack_probe(+x: U32) -> U32:
  wide_stack!(mk512(x), mk512(1))

def wide_huge_fn(a: W4096, b: W4096, c: U32) -> U32:
  c

def wide_huge(+x: U32) -> U32:
  wide_huge_fn(mk4096(x), mk4096(1), U32.add(x, 1))

def wide_huge_probe(+x: U32) -> U32:
  wide_huge!(x)

def eff_read0(p: Array<U32> & U32) -> U32:
  (_, v) = p
  v

def eff_after(a1: Array<U32>, a2: Array<U32>) -> U32:
  eff_read0(Array.get(U32, Array.join(U32, a1, a2), 0))

def eff_set_rec(n: Nat, a: Array<U32>, +v: U32) -> Array<U32>:
  match n:
    case 0n:
      Array.set(U32, a, 0, v)
    case 1n+p:
      eff_set_rec(p, a, v)

def eff_cond_write(a: Array<U32>, +v: U32, c: Bool) -> Bool:
  x = Array.set(U32, a, 0, v)
  _ = eff_read0(Array.get(U32, x, 0))
  c

def eff_add_pair(p: Array<U32> & U32, +d: U32) -> Array<U32>:
  (a1, v) = p
  Array.set(U32, a1, 0, U32.add(v, d))

def eff_add1(a: Array<U32>) -> Array<U32>:
  eff_add_pair(Array.get(U32, a, 0), 1)

def eff_add10(a: Array<U32>) -> Array<U32>:
  eff_add_pair(Array.get(U32, a, 0), 10)

def eff_ignore_ho(f: U32 -> U32, x: Array<U32>, a: Array<U32>) -> U32:
  U32.add(f(0), eff_read0(Array.get(U32, a, 0)))

def eff_id(n: U32) -> U32:
  n

@unsafe
def eff_pick_fork(p: Array<U32> & Array<U32>, c: Bool) -> U32:
  (+a1, a2) = p
  a1b = Bool.pick(Array<U32>, c, Array.set(U32, a1, 0, 111), Array.set(U32, a1, 0, 222))
  eff_after(a1b, a2)

@unsafe
def eff_pick_susp_fork(p: Array<U32> & Array<U32>, c: Bool, +n: Nat) -> U32:
  (+a1, a2) = p
  a1b = Bool.pick(Array<U32>, c, eff_set_rec(n, a1, 111), eff_set_rec(n, a1, 222))
  eff_after(a1b, a2)

@unsafe
def eff_pick_order_fork(p: Array<U32> & Array<U32>, c: Bool) -> U32:
  (+a1, a2) = p
  a1b = Bool.pick(Array<U32>, eff_cond_write(a1, 10, c), Array.set(U32, a1, 0, 20), Array.set(U32, a1, 0, 30))
  eff_after(a1b, a2)

@unsafe
def eff_pick_fn_fork(p: Array<U32> & Array<U32>, c: Bool) -> U32:
  (+a1, a2) = p
  a1b = Bool.pick(Array<U32> -> Array<U32>, c, eff_add1, eff_add10)(Array.set(U32, a1, 0, 5))
  eff_after(a1b, a2)

@unsafe
def eff_unused_let_fork(p: Array<U32> & Array<U32>) -> U32:
  (+a1, a2) = p
  _u = Array.set(U32, a1, 0, 777)
  eff_read0(Array.get(U32, a2, 0))

@unsafe
def eff_ignore_ho_fork(p: Array<U32> & Array<U32>) -> U32:
  (+a1, a2) = p
  eff_ignore_ho(eff_id, Array.set(U32, a1, 0, 999), a2)

@unsafe
def eff_par_race_fork(p: Array<U32> & Array<U32>, +n: Nat) -> U32:
  (a1, a2) = p
  b1 b2 = eff_set_rec(n, a1, 11) eff_set_rec(n, a2, 22)
  eff_after(b1, b2)

def eff_pick_mut(a: Array<U32>, c: Bool) -> U32:
  eff_pick_fork(Array.fork(U32, a), c)

def eff_pick_susp(a: Array<U32>, c: Bool, +n: Nat) -> U32:
  eff_pick_susp_fork(Array.fork(U32, a), c, n)

def eff_pick_order(a: Array<U32>, c: Bool) -> U32:
  eff_pick_order_fork(Array.fork(U32, a), c)

def eff_pick_fn(a: Array<U32>, c: Bool) -> U32:
  eff_pick_fn_fork(Array.fork(U32, a), c)

def eff_unused_let(a: Array<U32>) -> U32:
  eff_unused_let_fork(Array.fork(U32, a))

def eff_ignore_ho_run(a: Array<U32>) -> U32:
  eff_ignore_ho_fork(Array.fork(U32, a))

def eff_par_race(a: Array<U32>, +n: Nat) -> U32:
  eff_par_race_fork(Array.fork(U32, a), n)

def run_eff_pick(a: Array<U32>, c: Bool) -> U32:
  eff_pick_mut!(a, c)

def run_eff_pick_susp(a: Array<U32>, c: Bool, +n: Nat) -> U32:
  eff_pick_susp!(a, c, n)

def run_eff_pick_order(a: Array<U32>, c: Bool) -> U32:
  eff_pick_order!(a, c)

def run_eff_pick_fn(a: Array<U32>, c: Bool) -> U32:
  eff_pick_fn!(a, c)

def run_eff_unused_let(a: Array<U32>) -> U32:
  eff_unused_let!(a)

def run_eff_ignore_ho(a: Array<U32>) -> U32:
  eff_ignore_ho_run!(a)

def run_eff_par_race(a: Array<U32>, +n: Nat) -> U32:
  eff_par_race!(a, n)
`;

// WGSL has types named f16 and f32, so the name of the 33rd function of a kernel needs care.
const MANY = 40;
const CHAIN = Array.from({ length: MANY }, (_, i) =>
  `\ndef link${i}(+x: U32) -> U32:\n  U32.xor(${i ? `link${i - 1}(U32.add(x, ${i}))` : "x"}, U32.mul(x, ${2 * i + 3}))\n`).join("") +
  `\ndef chained(+x: U32) -> U32:\n  link${MANY - 1}!(x)\n`;

interface Answer { readonly wasm: unknown; readonly gpu: unknown; readonly ran: readonly Ran[] }
type Call = (name: string, args: readonly unknown[], options?: { readonly approximate?: boolean; readonly maxBuffer?: number }) => Promise<Answer>;

const dir = mkdtempSync(join(tmpdir(), "b2r-gpu-"));
let call: Call;
let evalPage: (code: string) => Promise<unknown>;
let close = () => {};
let closed: Promise<void> | undefined;

/** A page that has the module, until `done`. */
async function open(flags?: readonly string[]): Promise<{ readonly call: Call; readonly evalPage: (code: string) => Promise<unknown>; readonly close: () => void; readonly closed: Promise<void> }> {
  const { promise: done, resolve: finish } = Promise.withResolvers<void>();
  const { promise: ready, resolve: start, reject } = Promise.withResolvers<{ call: Call; evalPage: (code: string) => Promise<unknown> }>();
  const running = withBrowser(async (page) => {
    start({
      call: async (name, args, options = {}) => {
        const said = await page.evaluate(`(async () => {
          const { default: K, onGpu } = await import("/out/wasm/index.js");
          const ran = [];
          const [name, args, options] = ${JSON.stringify([name, args, options])};
          const wasm = K[name](...structuredClone(args));
          const gpu = await onGpu({ ...options, report: (r) => ran.push(r) })[name](...structuredClone(args));
          return JSON.stringify({ wasm, gpu, ran });
        })()`);
        return JSON.parse(String(said));
      },
      evalPage: (code) => page.evaluate(code),
    });
    await done;
  }, dir, flags);
  running.catch(reject);
  return { ...(await ready), close: finish, closed: running };
}

beforeAll(async () => {
  writeFileSync(join(dir, "kernel.bend"), SOURCE + CHAIN);
  const child = Bun.spawn([process.execPath, join(import.meta.dir, "../src/cli.ts"), "--structural", "--wasm",
    "--kernel", join(dir, "kernel.bend"), "--out", join(dir, "out")], { env: process.env, stdin: "ignore", stdout: "ignore", stderr: "pipe" });
  const [errors, code] = await Promise.all([new Response(child.stderr).text(), child.exited]);
  if (code !== 0) throw new Error(errors);
  ({ call, evalPage, close, closed } = await open());
}, 90_000);
afterAll(async () => {
  close();
  await closed;
  rmSync(dir, { recursive: true, force: true });
});

const array = (length: number) => Array.from({ length }, (_, i) => i * 10);

test.each([0, 1, 5, 12, 15])("runs a tree of 2^%i leaves, whose joins have an order, on the GPU", async (depth) => {
  const { wasm, gpu, ran } = await call("hash", [depth]);
  expect(gpu).toBe(wasm);
  expect(ran.map((r) => r.where)).toEqual(["gpu"]);
});

test("runs a function whose parameter has the name of another function", async () => {
  const { wasm, gpu, ran } = await call("renamed", [6]);
  expect(gpu).toBe(wasm);
  expect(ran.map((r) => r.where)).toEqual(["gpu"]);
});

test("never collides with writer or glue names on the GPU", async () => {
  const shadow = await call("run_shadow", [1, 3]);
  expect(shadow.wasm).toBe(4);
  expect(shadow.gpu).toBe(4);
  expect(shadow.ran.map((r) => r.where)).toEqual(["gpu"]);
  const glue = await call("glue_names", [10]);
  expect(glue.gpu).toBe(glue.wasm);
  expect(glue.ran.map((r) => r.where)).toEqual(["gpu", "gpu", "gpu", "gpu", "gpu"]);
});

test("matches Bend's shared-array effect order and count in Bool.pick and lets on GPU and Wasm", async () => {
  for (const c of [true, false]) {
    const flat = await call("run_eff_pick", [[0, 0], c]);
    expect(flat.wasm).toBe(222);
    expect(flat.gpu).toBe(222);
    expect(flat.ran.map((r) => r.where)).toEqual(["gpu"]);
    const susp = await call("run_eff_pick_susp", [[0, 0], c, 3]);
    expect(susp.wasm).toBe(222);
    expect(susp.gpu).toBe(222);
    expect(susp.ran.map((r) => r.where)).toEqual(["gpu"]);
    const ordered = await call("run_eff_pick_order", [[0, 0], c]);
    expect(ordered.wasm).toBe(30);
    expect(ordered.gpu).toBe(30);
    expect(ordered.ran.map((r) => r.where)).toEqual(["gpu"]);
    const fn = await call("run_eff_pick_fn", [[0, 0], c]);
    expect(fn.wasm).toBe(c ? 6 : 15);
    expect(fn.gpu).toBe(c ? 6 : 15);
    expect(fn.ran.map((r) => r.where)).toEqual(["gpu"]);
  }
  const unused = await call("run_eff_unused_let", [[0, 0]]);
  expect(unused.wasm).toBe(0);
  expect(unused.gpu).toBe(0);
  expect(unused.ran.map((r) => r.where)).toEqual(["gpu"]);
  const ho = await call("run_eff_ignore_ho", [[0, 0]]);
  expect(ho.wasm).toBe(999);
  expect(ho.gpu).toBe(999);
  expect(ho.ran.map((r) => r.where)).toEqual(["gpu"]);
  const race = await call("run_eff_par_race", [[0, 0], 2]);
  expect(race.wasm).toBe(22);
  expect(race.gpu).toBe(22);
});

test("runs a kernel of many functions", async () => {
  const { wasm, gpu, ran } = await call("chained", [123_456_789]);
  expect(gpu).toBe(wasm);
  expect(ran).toEqual([expect.objectContaining({ where: "gpu" })]);
});

test("answers two calls after ! of one function, each once", async () => {
  const { wasm, gpu, ran } = await call("twice", [6]);
  expect(gpu).toBe(wasm);
  expect(ran.map((r) => [r.call, r.where])).toEqual([["tree", "gpu"], ["tree", "gpu"]]);
});

test("fills an array from tasks that write to different items", async () => {
  const { wasm, gpu, ran } = await call("filled", [6, array(64)]);
  expect(gpu).toEqual(wasm);
  expect(ran.map((r) => r.where)).toEqual(["gpu"]);
});

test("adds into one item from all tasks", async () => {
  const { wasm, gpu, ran } = await call("tallied", [7, array(4)]);
  expect(gpu).toEqual(wasm);
  expect(ran.map((r) => r.where)).toEqual(["gpu"]);
});

test("keeps an array with two names one array", async () => {
  const { wasm, gpu, ran } = await call("alias", [3, array(8)]);
  expect(gpu).toEqual(wasm);
  expect(ran.map((r) => r.where)).toEqual(["gpu"]);
});

/** Each kind of value, there and back: constructors of different widths, and arrays of each kind of item. */
const VALUES: readonly (readonly [string, readonly unknown[]])[] = [
  ["turned", [4, { $: "Dot" }]],
  ["turned", [3, { $: "Box", w: 4_000_000_000, h: 2 }]],
  ["turned", [0, { $: "Mark", c: "\u{1F600}", on: true, n: 41 }]],
  ["floated", [2, 0.1, [1.5, -2.25, 1e-40, 3e38, 5, 6, 7, 8]]],
  ["flagged", [2, [true, true, true, true, true, false, true, false]]],
];
test.each(VALUES)("carries the values of %s%j", async (name, args) => {
  const { wasm, gpu, ran } = await call(name, args);
  expect(gpu).toEqual(wasm);
  expect(ran.map((r) => r.where)).toEqual(["gpu"]);
});

/** What the GPU cannot do, and what the report says about it. */
const REFUSED: readonly (readonly [string, readonly unknown[], RegExp])[] = [
  ["clashed", [3, array(4)], /same array item/],
  ["deep", [6_000], /too deep/],
  ["float", [0.1], /F32/],
  ["wide_stack_probe", [41], /stack/],
  ["wide_huge_probe", [41], /words/],
];
test.each(REFUSED)("computes %s%j in WebAssembly, and says why", async (name, args, why) => {
  const { wasm, gpu, ran } = await call(name, args);
  expect(gpu).toEqual(wasm);
  expect(ran.map((r) => r.where)).toEqual(["wasm"]);
  expect(ran[0]!.reason).toMatch(why);
  expect(ran[0]!.reason).not.toContain("does not compile");
});

test("runs lists, strings, trees, and mutual recursive types on the GPU", async () => {
  const mkList = (xs: readonly number[]) => xs.reduceRight<unknown>((tail, head) => ({ $: "Con", head, tail }), { $: "Nil" });
  const emptyList = { $: "Nil" };
  const smallList = mkList([4, 5, 6, 7]);
  const deepList = mkList(Array.from({ length: 500 }, (_, i) => i + 1));
  const leftTree = Array.from({ length: 20 }, (_, i) => i).reduce<unknown>((l, v) => ({ $: "BNode", l, r: { $: "BLeaf", v } }), { $: "BLeaf", v: 99 });
  const rightTree = Array.from({ length: 20 }, (_, i) => i).reduce<unknown>((r, v) => ({ $: "BNode", l: { $: "BLeaf", v }, r }), { $: "BLeaf", v: 99 });
  const balTree = { $: "BNode", l: { $: "BNode", l: { $: "BLeaf", v: 1 }, r: { $: "BLeaf", v: 2 } }, r: { $: "BNode", l: { $: "BLeaf", v: 3 }, r: { $: "BLeaf", v: 4 } } };
  const even2 = { $: "ES", o: { $: "OS", e: { $: "ES", o: { $: "OS", e: { $: "EZ" } } } } };
  for (const [name, args] of [
    ["list", [emptyList]],
    ["list", [smallList]],
    ["rev_list", [emptyList]],
    ["rev_list", [smallList]],
    ["rev_list", [deepList]],
    ["deep_list_roundtrip", [10000]],
    ["bt_left_roundtrip", [10000]],
    ["range_list", [250]],
    ["str_rev", [""]],
    ["str_rev", ["hello 🌍 bend"]],
    ["btree_sum", [{ $: "BLeaf", v: 42 }]],
    ["btree_sum", [balTree]],
    ["btree_sum", [leftTree]],
    ["btree_sum", [rightTree]],
    ["btree_flip", [balTree]],
    ["btree_flip", [leftTree]],
    ["btree_shared", [balTree]],
    ["even_run", [{ $: "EZ" }]],
    ["even_run", [even2]],
  ] as const) {
    const { wasm, gpu, ran } = await call(name, args);
    expect(gpu).toEqual(wasm);
    expect(ran.map((r) => r.where)).toEqual(["gpu"]);
  }
});

test("runs shared arrays with recursive data and grows the heap on the GPU", async () => {
  const cnil = { $: "CNil" };
  const chains = Array.from({ length: 8 }, (_, i) => (i % 2 === 0 ? cnil : { $: "CCons", k: i, t: cnil }));
  const arrList = { $: "ALCons", a: [1, 2, 3, 4], rest: { $: "ALCons", a: [5, 6, 7, 8], rest: { $: "ALNil" } } };
  for (const [name, args] of [["chains_filled", [3, chains]], ["arrlist_run", [arrList, true]]] as const) {
    const { wasm, gpu, ran } = await call(name, args);
    expect(gpu).toEqual(wasm);
    expect(ran.map((r) => r.where)).toEqual(["gpu"]);
  }
  // Races on Array<Chain>, on a shared Array inside ArrList, and across aliased Arrays in two nodes of ArrList are caught.
  for (const [name, args] of [["chains_clashed", [3, chains]], ["arrlist_run", [arrList, false]], ["arrlist_alias", [[1, 2, 3, 4]]]] as const) {
    const { wasm, gpu, ran } = await call(name, args);
    expect(gpu).toEqual(wasm);
    expect(ran.map((r) => r.where)).toEqual(["wasm"]);
    expect(ran[0]!.reason).toMatch(/same array item/);
  }
  // Recursive allocation grows the heap up to maxBuffer and falls back with a heap reason when too tight.
  const tight = await call("range_list", [500], { maxBuffer: 1024 });
  expect(tight.gpu).toEqual(tight.wasm);
  expect(tight.ran.map((r) => r.where)).toEqual(["wasm"]);
  expect(tight.ran[0]!.reason).toContain("heap");
});

test("runs Nat above 2^32 on the GPU, and refuses overflow past 2^64 - 1", async () => {
  for (const [name, args] of [
    ["large", [100_000]],
    ["large", [3_000_000_000]],
    ["added", [3_000_000_000]],
    ["halved", [2 ** 33]],
    ["halved", [2 ** 52]],
    ["wide_nat_check", [2 ** 50 + 123456789, 2 ** 32 + 7]],
    ["wide_nat_check", [2 ** 52 - 1, 1_000_000_007]],
    ["wide_nat_match_probe", [0]],
    ["wide_nat_match_probe", [1]],
    ["wide_nat_match_probe", [3]],
    ["wide_nat_match_probe", [4]],
    ["wide_nat_match_probe", [2 ** 32]],
    ["wide_nat_match_probe", [2 ** 32 + 3]],
    ["wide_nat_match_probe", [2 ** 32 + 4]],
    ["arr_size_gpu", [[1, 2, 3, 4, 5, 6, 7, 8]]],
  ] as const) {
    const { wasm, gpu, ran } = await call(name, args);
    expect(gpu).toBe(wasm);
    expect(ran.map((r) => r.where)).toEqual(["gpu"]);
  }
  for (const n of [16777217, 4294967296, 4294967553, 4294968064, 281474976710655]) {
    const { wasm, gpu, ran } = await call("wide_nat_f32_probe", [n], { approximate: true });
    expect(gpu).toBe(wasm);
    expect(ran.map((r) => r.where)).toEqual(["gpu"]);
  }
  // Overflow above 2^64 - 1 still reports the Nat error cleanly.
  const overflow = await evalPage(`(async () => {
    const { openGpu, GpuUnavailable } = await import("/out/wasm/gpu-host.js");
    const { default: ks } = await import("/out/wasm/kernels.js");
    const k = ks.find((x) => x.fn === "product");
    const g = await openGpu();
    try {
      await g.run(k, new Uint32Array([0, 2]));
      return "ran";
    } catch (e) {
      return e instanceof GpuUnavailable ? e.message : String(e);
    } finally {
      g.close();
    }
  })()`);
  expect(overflow).toMatch(/a Nat went above 2\^64 - 1/);
});

test("runs dependent unions and known closures on the GPU", async () => {
  for (const [name, args] of [
    ["dep_tree_probe", [0]],
    ["dep_tree_probe", [5]],
    ["clo_probe", [2, 5]],
    ["clo_probe", [17, 100]],
  ] as const) {
    const { wasm, gpu, ran } = await call(name, args);
    expect(gpu).toEqual(wasm);
    expect(ran.map((r) => r.where)).toEqual(["gpu"]);
  }
});

test("runs kernels with more than 255 words of arguments on the GPU", async () => {
  for (const [name, args] of [["wide_probe", [41]], ["wide_loop_probe", [5, 41]], ["wide_direct", [41]]] as const) {
    const { wasm, gpu, ran } = await call(name, args);
    expect(gpu).toBe(wasm);
    expect(ran.map((r) => r.where)).toEqual(["gpu"]);
  }
});

test("runs F32 on the GPU if the caller allows it", async () => {
  const { wasm, gpu, ran } = await call("float", [2], { approximate: true });
  expect(gpu).toBe(wasm);
  expect(ran.map((r) => r.where)).toEqual(["gpu"]);
});

test("runs elementary F32 functions on the GPU only when approximate is allowed", async () => {
  const exact = await call("g_elem", [1.25, 0.5]);
  expect(exact.gpu).toBe(exact.wasm);
  expect(exact.ran.map((r) => r.where)).toEqual(["wasm"]);
  expect(exact.ran[0]!.reason).toContain("F32");
  const approx = await call("g_elem", [1.25, 0.5], { approximate: true });
  expect(approx.ran.map((r) => r.where)).toEqual(["gpu"]);
  // WGSL allows ~2^-11 error on trig/inverse-trig (SwiftShader uses the looser bound).
  if (typeof approx.gpu !== "number" || typeof approx.wasm !== "number") throw new Error("expected two F32 results");
  expect(Math.abs(approx.gpu - approx.wasm)).toBeLessThan(1e-3);
});

test("rounds F32 division and square root as Bend does, and never turns 0 / subnormal into NaN", async () => {
  const f32 = (bits: number) => new Float32Array(new Uint32Array([bits]).buffer)[0]!;
  for (const x of [1.5, 2.0, 3.0, 0.137, 17.3, f32(0x00800000), 1e-37, 1e-20, 1e20, 1e37, f32(0x7f7fffff), 0.0, -0.0, -1.0]) {
    const { wasm, gpu, ran } = await call("g_sqrt", [x], { approximate: true });
    expect(ran.map((r) => r.where)).toEqual(["gpu"]);
    expect(gpu).toBe(wasm);
  }
  const pairs: readonly (readonly [number, number])[] = [
    [1.137, 3.565], [1.0, 3.0], [10.0, 7.0], [1e-37, 1e-36], [1e37, 1e36],
    [f32(0x00800000), 1.0], [f32(0x7f7fffff), f32(0x7f7ffffe)], [f32(0x00ffffff), 2.0],
    [0.0, f32(1)], [0.0, f32(0x80000001)], [0.0, 0.0], [1.0, 0.0],
  ];
  for (const [a, b] of pairs) {
    const { wasm, gpu, ran } = await call("g_div", [a, b], { approximate: true });
    expect(ran.map((r) => r.where)).toEqual(["gpu"]);
    expect(gpu).toBe(wasm);
  }
});

test("rounds middle-range F32 division and square root on the whole-number path too", async () => {
  const res = await evalPage(`(async () => {
    const { default: K, onGpu } = await import("/out/wasm/index.js");
    const { default: ks } = await import("/out/wasm/kernels.js");
    const f32 = (bits) => new Float32Array(new Uint32Array([bits]).buffer)[0];
    // Setting P.zero0 = 1 makes f_fma_exact() return 1, forcing f_div_exact and f_sqrt_exact
    // for every input even on GPUs whose hardware fma rounds once.
    const write = GPUQueue.prototype.writeBuffer;
    let forced = 0;
    let zeros = true;
    GPUQueue.prototype.writeBuffer = function (buffer, offset, data, ...rest) {
      if ((buffer.usage & GPUBufferUsage.UNIFORM) && data instanceof Uint32Array && data.length === 12) {
        zeros &&= data.slice(8).every((word) => word === 0);
        const copy = new Uint32Array(data);
        copy[8] = 1;
        forced++;
        return write.call(this, buffer, offset, copy, ...rest);
      }
      return write.call(this, buffer, offset, data, ...rest);
    };
    const ran = [];
    const diffs = [];
    try {
      const g = onGpu({ approximate: true, report: (r) => ran.push(r) });
      for (const x of [1.5, 2.0, 3.0, 0.137, 17.3, 0.275, 0.412, 1.234, f32(0x00800000), f32(0x7f7fffff), 0.0, -0.0, -1.0]) {
        const w = K.g_sqrt(x);
        const r = await g.g_sqrt(x);
        if (w !== r) diffs.push(["sqrt", x, w, r]);
      }
      for (const [a, b] of [[1.137, 3.565], [1.0, 3.0], [10.0, 7.0], [3.411, 6.417], [f32(0x3f800001), f32(0x3f800003)], [f32(0x00ffffff), 2.0], [0.0, f32(1)]]) {
        const w = K.g_div(a, b);
        const r = await g.g_div(a, b);
        if (w !== r) diffs.push(["div", a, b, w, r]);
      }
    } finally {
      GPUQueue.prototype.writeBuffer = write;
    }
    const probes = ks.filter((k) => k.fn === "f32_sqrt_bits" || k.fn === "f32_div_bits").every((k) => k.wgsl.includes("f_fma_exact()"));
    return { forced, zeros, probes, allGpu: ran.every((r) => r.where === "gpu"), count: ran.length, diffs };
  })()`) as { forced: number; zeros: boolean; probes: boolean; allGpu: boolean; count: number; diffs: unknown[] };
  expect(res.probes).toBe(true);
  expect(res.forced).toBeGreaterThan(0);
  // Another use of these words would send every F32 division down the slow path, with right answers.
  expect(res.zeros).toBe(true);
  expect(res.allGpu).toBe(true);
  expect(res.count).toBe(20);
  expect(res.diffs).toEqual([]);
});

test("reuses scratch arrays in flat functions and respects maxBuffer", async () => {
  const ok = await call("scratch", [256], { maxBuffer: 64 * 1024 });
  expect(ok.gpu).toBe(ok.wasm);
  expect(ok.ran.map((r) => r.where)).toEqual(["gpu"]);
  const tight = await call("scratch", [256], { maxBuffer: 2048 });
  expect(tight.gpu).toBe(tight.wasm);
  expect(tight.ran.map((r) => r.where)).toEqual(["wasm"]);
  expect(tight.ran[0]!.reason).toContain("heap");
});

test("reuses scratch arrays across many GPU pauses within a small heapCap", async () => {
  const res = await evalPage(`(async () => {
    const { openGpu, GpuUnavailable } = await import("/out/wasm/gpu-host.js");
    const { default: ks } = await import("/out/wasm/kernels.js");
    const { default: K } = await import("/out/wasm/index.js");
    const flatK = ks.find((x) => x.fn === "scratch_many");
    const segK = ks.find((x) => x.fn === "scratch_par");
    const g = await openGpu({ target: 1, slice: 4 });
    const tryRun = async (k, args) => {
      try {
        const r = await g.run(k, new Uint32Array(args), new Uint32Array(0), 2048);
        return { got: r.answer[0], dispatches: r.dispatches };
      } catch (e) {
        if (!(e instanceof GpuUnavailable)) throw e;
        return { refused: e.message };
      }
    };
    try {
      const flat = await tryRun(flatK, [32, 0, 1, 0]);
      const seg = await tryRun(segK, [4, 0, 0, 32, 0]);
      return { flat, flatExp: K.scratch(32), seg, segExp: K.scratch_pause(4, 32) };
    } finally {
      g.close();
    }
  })()`) as {
    flat: { got?: number; dispatches?: number; refused?: string };
    flatExp: number;
    seg: { got?: number; dispatches?: number; refused?: string };
    segExp: number;
  };
  expect(res.flat.refused).toBeUndefined();
  expect(res.flat.got).toBe(res.flatExp);
  expect(res.flat.dispatches).toBeGreaterThanOrEqual(8);
  expect(res.seg.refused).toBeUndefined();
  expect(res.seg.got).toBe(res.segExp);
  expect(res.seg.dispatches).toBeGreaterThanOrEqual(40);
});

test("reuses join nodes across sequential rounds on the GPU", async () => {
  const res = await evalPage(`(async () => {
    const { openGpu, GpuUnavailable } = await import("/out/wasm/gpu-host.js");
    const { default: ks } = await import("/out/wasm/kernels.js");
    const { default: K } = await import("/out/wasm/index.js");
    const k = ks.find((x) => x.fn === "rounds_run");
    const g = await openGpu({ target: 1024, nodeCap: 8192 });
    try {
      const r = await g.run(k, new Uint32Array([20, 0, 10, 0, 0, 0, 0]));
      return { answer: r.answer[0], expected: K.rounds_probe(20, 10, 0), dispatches: r.dispatches };
    } catch (e) {
      if (!(e instanceof GpuUnavailable)) throw e;
      return { refused: e.message };
    } finally {
      g.close();
    }
  })()`) as { answer?: number; expected?: number; refused?: string };
  expect(res.refused).toBeUndefined();
  expect(res.answer).toBe(res.expected);
});

test("turns tail self-calls into loops in WebAssembly in Chrome too", async () => {
  const { wasm, gpu, ran } = await call("rounds_probe", [1, 0, 20000]);
  expect(gpu).toBe(wasm);
  expect(ran.map((r) => r.where)).toEqual(["gpu"]);
});

test("pauses and resumes across many dispatches with forks, joins, loops, and shared arrays", async () => {
  const res = await evalPage(`(async () => {
    const { openGpu, GpuUnavailable } = await import("/out/wasm/gpu-host.js");
    const { default: ks } = await import("/out/wasm/kernels.js");
    const { default: K } = await import("/out/wasm/index.js");
    const stagedK = ks.find((x) => x.fn === "staged_round");
    const roundsK = ks.find((x) => x.fn === "rounds_run");
    const clashK = ks.find((x) => x.fn === "clash");
    const g1 = await openGpu({ target: 8, slice: 12 });
    const g2 = await openGpu({ target: 8, nodeCap: 256, slice: 8 });
    const g3 = await openGpu({ target: 16, slice: 2 });
    try {
      const a = new Uint32Array(64);
      const tot = new Uint32Array(1);
      const heap = new Uint32Array(65);
      // staged_round(3, 4, Array(0, log2=6), Array(64, log2=0))
      const r1 = await g1.run(stagedK, new Uint32Array([3, 0, 4, 0, 0, 6, 64, 0]), heap);
      const exp1 = K.staged_probe(3, 4, Array(64).fill(0), [0]);
      // Single long tail loop pausing across >= 20 dispatches.
      const r2 = await g1.run(roundsK, new Uint32Array([1, 0, 0, 0, 500, 0, 0]));
      const exp2 = K.rounds_probe(1, 0, 500);
      // Many yields with a tight fixed nodeCap (reuses yield nodes).
      const r3 = await g2.run(roundsK, new Uint32Array([6, 0, 3, 0, 24, 0, 0]));
      const exp3 = K.rounds_probe(6, 3, 24);
      // Shared-array race is still caught across yields.
      let raceReason = "";
      try {
        await g3.run(clashK, new Uint32Array([3, 0, 0, 0, 2]), new Uint32Array(4));
      } catch (e) {
        if (!(e instanceof GpuUnavailable)) throw e;
        raceReason = e.message;
      }
      return {
        staged: { got: r1.answer[0], exp: exp1, dispatches: r1.dispatches },
        loop: { got: r2.answer[0], exp: exp2, dispatches: r2.dispatches },
        reuse: { got: r3.answer[0], exp: exp3, dispatches: r3.dispatches },
        raceReason,
      };
    } finally {
      g1.close(); g2.close(); g3.close();
    }
  })()`) as {
    staged: { got: number; exp: number; dispatches: number };
    loop: { got: number; exp: number; dispatches: number };
    reuse: { got: number; exp: number; dispatches: number };
    raceReason: string;
  };
  expect(res.staged.got).toBe(res.staged.exp);
  expect(res.staged.dispatches).toBeGreaterThanOrEqual(40);
  expect(res.loop.got).toBe(res.loop.exp);
  expect(res.loop.dispatches).toBeGreaterThanOrEqual(20);
  expect(res.reuse.got).toBe(res.reuse.exp);
  expect(res.reuse.dispatches).toBeGreaterThanOrEqual(30);
  expect(res.raceReason).toContain("same array item");
});

test("adapts the step budget to dispatch time without adding dispatches to short runs", async () => {
  const res = await evalPage(`(async () => {
    const { openGpu } = await import("/out/wasm/gpu-host.js");
    const { default: ks } = await import("/out/wasm/kernels.js");
    const { default: K } = await import("/out/wasm/index.js");
    const roundsK = ks.find((x) => x.fn === "rounds_run");
    const treeK = ks.find((x) => x.fn === "tree");

    // Record P.slice updates written by the adaptive host.
    const slices = [];
    const origWrite = GPUQueue.prototype.writeBuffer;
    GPUQueue.prototype.writeBuffer = function(buf, off, data, ...rest) {
      if (data instanceof Uint32Array) {
        if (off === 0 && data.length === 12) slices.push(data[5]);
        else if (off === 20 && data.length === 3) slices.push(data[0]);
      }
      return origWrite.call(this, buf, off, data, ...rest);
    };
    const origMap = GPUBuffer.prototype.mapAsync;
    let delayMs = 0;
    let delayed = 0;
    GPUBuffer.prototype.mapAsync = async function(...a) {
      if (delayMs > 0) {
        delayed++;
        await new Promise((r) => setTimeout(r, delayMs));
      }
      return origMap.apply(this, a);
    };

    try {
      // 1. Short run: no extra dispatches (2 * 12 + 1 = 25).
      const gShort = await openGpu();
      const shortRun = await gShort.run(treeK, new Uint32Array([12, 0, 0]));
      gShort.close();

      // 2. Slow dispatch: adaptive budget shrinks when dispatches take longer than target, and still answers right.
      const freshSlow = { ...roundsK, wgsl: roundsK.wgsl + "\\n// slow" };
      slices.length = 0;
      delayMs = 90;
      const gSlow = await openGpu({ dispatchMs: 40 });
      const slowRun = await gSlow.run(freshSlow, new Uint32Array([1, 0, 0, 0, 400000, 0, 0]));
      const slowSlices = slices.slice();
      gSlow.close();

      // 3. Fast dispatch: adaptive budget grows when dispatches finish well under target.
      const freshFast = { ...roundsK, wgsl: roundsK.wgsl + "\\n// fast" };
      slices.length = 0;
      delayMs = 0;
      const gFast = await openGpu({ dispatchMs: 500 });
      const fastRun = await gFast.run(freshFast, new Uint32Array([1, 0, 0, 0, 400000, 0, 0]));
      const fastSlices = slices.slice();
      gFast.close();

      return {
        shortDispatches: shortRun.dispatches,
        slowOk: slowRun.answer[0] === K.rounds_probe(1, 0, 400000),
        slowDispatches: slowRun.dispatches,
        slowSlices,
        delayed,
        fastOk: fastRun.answer[0] === K.rounds_probe(1, 0, 400000),
        fastDispatches: fastRun.dispatches,
        fastSlices,
      };
    } finally {
      GPUQueue.prototype.writeBuffer = origWrite;
      GPUBuffer.prototype.mapAsync = origMap;
    }
  })()`) as {
    shortDispatches: number;
    slowOk: boolean;
    slowDispatches: number;
    slowSlices: number[];
    delayed: number;
    fastOk: boolean;
    fastDispatches: number;
    fastSlices: number[];
  };
  expect(res.shortDispatches).toBe(25);
  expect(res.slowOk).toBe(true);
  expect(res.slowDispatches).toBeGreaterThanOrEqual(3);
  expect(res.delayed).toBeGreaterThanOrEqual(2);
  expect(res.slowSlices.length).toBeGreaterThanOrEqual(2);
  expect(res.slowSlices[1]!).toBeLessThan(res.slowSlices[0]!);
  expect(res.fastOk).toBe(true);
  expect(res.fastDispatches).toBeGreaterThanOrEqual(2);
  expect(res.fastSlices.length).toBeGreaterThanOrEqual(2);
  expect(res.fastSlices[1]!).toBeGreaterThan(res.fastSlices[0]!);
});

test("calibrates the remembered budget at peak lane count rather than tail stragglers", async () => {
  const res = await evalPage(`(async () => {
    const { openGpu } = await import("/out/wasm/gpu-host.js");
    const { default: ks } = await import("/out/wasm/kernels.js");
    const { default: K } = await import("/out/wasm/index.js");
    const skewK = ks.find((x) => x.fn === "skew_par");
    const initWrites = [];
    const origWrite = GPUQueue.prototype.writeBuffer;
    GPUQueue.prototype.writeBuffer = function(buf, off, data, ...rest) {
      if (data instanceof Uint32Array && off === 0 && data.length === 12) {
        initWrites.push({ slice: data[5], work: data[7] });
      }
      return origWrite.call(this, buf, off, data, ...rest);
    };
    const origMap = GPUBuffer.prototype.mapAsync;
    let mapCalls = 0;
    let activeDelay = true;
    GPUBuffer.prototype.mapAsync = async function(...a) {
      mapCalls++;
      // Submit 1 runs fork dispatches 1..4; submits 2..3 hit the 256-lane leaf yields; submits 4+ run the 1-lane tail fast.
      if (activeDelay && (mapCalls === 2 || mapCalls === 3)) await new Promise((r) => setTimeout(r, 140));
      return origMap.apply(this, a);
    };
    const g = await openGpu({ dispatchMs: 100 });
    try {
      const args = new Uint32Array([8, 0, 0, 20000, 0, 200000, 0]);
      const r1 = await g.run(skewK, args);
      activeDelay = false;
      const r2 = await g.run(skewK, args);
      const exp = K.skew_probe(8, 20000, 200000);
      return {
        ok1: r1.answer[0] === exp,
        ok2: r2.answer[0] === exp,
        d1: r1.dispatches,
        run2: initWrites[1],
      };
    } finally {
      g.close();
      GPUQueue.prototype.writeBuffer = origWrite;
      GPUBuffer.prototype.mapAsync = origMap;
    }
  })()`) as { ok1: boolean; ok2: boolean; d1: number; run2: { slice: number; work: number } };
  expect(res.ok1).toBe(true);
  expect(res.ok2).toBe(true);
  expect(res.d1).toBeGreaterThan(17);
  // 256 lanes -> scale = 16; if the 1-lane tail overwrote seen, work would collapse to slice * 1.
  expect(res.run2.work).toBe(res.run2.slice * 16);
});

test("keeps peak-width yielded tasks in place and tracks live task count across drains", async () => {
  const res = await evalPage(`(async () => {
    const { openGpu } = await import("/out/wasm/gpu-host.js");
    const { default: ks } = await import("/out/wasm/kernels.js");
    const { default: K } = await import("/out/wasm/index.js");
    const skewK = ks.find((x) => x.fn === "skew_par");
    const roundsK = ks.find((x) => x.fn === "rounds_run");
    const initWrites = [];
    const modes = [];
    const lives = [];
    const origWrite = GPUQueue.prototype.writeBuffer;
    GPUQueue.prototype.writeBuffer = function(buf, off, data, ...rest) {
      if (data instanceof Uint32Array && off === 0 && data.length === 12) {
        initWrites.push({ slice: data[5], work: data[7] });
      }
      return origWrite.call(this, buf, off, data, ...rest);
    };
    const origRange = GPUBuffer.prototype.getMappedRange;
    let recording = false;
    GPUBuffer.prototype.getMappedRange = function(offset, size) {
      const buf = origRange.call(this, offset, size);
      if (recording && offset === 0 && size >= 68) {
        const w = new Uint32Array(buf);
        modes.push(w[10]);
        if (w[10] !== 0) lives.push(w[12]);
      }
      return buf;
    };
    const origMap = GPUBuffer.prototype.mapAsync;
    let mapCalls = 0;
    let activeDelay = false;
    GPUBuffer.prototype.mapAsync = async function(...a) {
      mapCalls++;
      if (activeDelay && (mapCalls === 2 || mapCalls === 3)) await new Promise((r) => setTimeout(r, 140));
      return origMap.apply(this, a);
    };
    const gFixed = await openGpu({ target: 64, slice: 40 });
    const gAdapt = await openGpu({ target: 256, dispatchMs: 100 });
    try {
      // Multi-round fork/yield/join/drain cycle: enters in-place mode, drains CONTs back to compact mode, and repeats.
      recording = true;
      const rRounds = await gFixed.run(roundsK, new Uint32Array([3, 0, 7, 0, 40, 0, 0]));
      const expRounds = K.rounds_probe(3, 7, 40);
      const inPlaceRounds = modes.filter((m, i) => m === 1 && modes[i - 1] !== 1).length;
      const returnedCompact = modes.includes(1) && modes.lastIndexOf(0) > modes.indexOf(1);

      // Fixed-slice skewed workload at peak width: lane 0 stays in place while live count drops all the way to 1.
      modes.length = 0;
      lives.length = 0;
      const rFixedSkew = await gFixed.run(skewK, new Uint32Array([6, 0, 0, 50, 0, 1200, 0]));
      const expFixedSkew = K.skew_probe(6, 50, 1200);
      const skewInPlace = modes.includes(1);
      const minLive = lives.length ? Math.min(...lives) : 0;

      // Adaptive peak-width skewed workload: calibration remembers peak 256-lane scale (16), not the sparse tail.
      initWrites.length = 0;
      mapCalls = 0;
      activeDelay = true;
      const args = new Uint32Array([8, 0, 0, 20000, 0, 200000, 0]);
      const r1 = await gAdapt.run(skewK, args);
      activeDelay = false;
      const r2 = await gAdapt.run(skewK, args);
      const expSkew = K.skew_probe(8, 20000, 200000);
      return {
        roundsOk: rRounds.answer[0] === expRounds,
        inPlaceRounds,
        returnedCompact,
        fixedSkewOk: rFixedSkew.answer[0] === expFixedSkew,
        skewOk1: r1.answer[0] === expSkew,
        skewOk2: r2.answer[0] === expSkew,
        skewInPlace,
        minLive,
        run2: initWrites[1],
      };
    } finally {
      recording = false;
      gFixed.close();
      gAdapt.close();
      GPUQueue.prototype.writeBuffer = origWrite;
      GPUBuffer.prototype.getMappedRange = origRange;
      GPUBuffer.prototype.mapAsync = origMap;
    }
  })()`) as {
    roundsOk: boolean;
    inPlaceRounds: number;
    returnedCompact: boolean;
    fixedSkewOk: boolean;
    skewOk1: boolean;
    skewOk2: boolean;
    skewInPlace: boolean;
    minLive: number;
    run2: { slice: number; work: number };
  };
  expect(res.roundsOk).toBe(true);
  expect(res.inPlaceRounds).toBeGreaterThanOrEqual(2);
  expect(res.returnedCompact).toBe(true);
  expect(res.fixedSkewOk).toBe(true);
  expect(res.skewOk1).toBe(true);
  expect(res.skewOk2).toBe(true);
  expect(res.skewInPlace).toBe(true);
  expect(res.minLive).toBe(1);
  expect(res.run2.work).toBe(res.run2.slice * 16);
});

test("does not carry an untested upward slice extrapolation from a short run to the next run", async () => {
  const res = await evalPage(`(async () => {
    const { openGpu } = await import("/out/wasm/gpu-host.js");
    const { default: ks } = await import("/out/wasm/kernels.js");
    const { default: K } = await import("/out/wasm/index.js");
    const skewK = ks.find((x) => x.fn === "skew_par");
    const fresh = { ...skewK, wgsl: skewK.wgsl + "\\n// short-extrap" };
    const initWrites = [];
    const origWrite = GPUQueue.prototype.writeBuffer;
    GPUQueue.prototype.writeBuffer = function(buf, off, data, ...rest) {
      if (data instanceof Uint32Array && off === 0 && data.length === 12) {
        initWrites.push({ slice: data[5], work: data[7] });
      }
      return origWrite.call(this, buf, off, data, ...rest);
    };
    const origMap = GPUBuffer.prototype.mapAsync;
    let mapCalls = 0;
    GPUBuffer.prototype.mapAsync = async function(...a) {
      mapCalls++;
      if (mapCalls === 2) await new Promise((r) => setTimeout(r, 80));
      return origMap.apply(this, a);
    };
    const g = await openGpu({ target: 256, dispatchMs: 400 });
    try {
      // 256 lanes -> initial usedLimit = 262144 / 16 = 16384. Run 1 yields once at ~85 ms (< aimMs * 0.5 = 150 ms)
      // and finishes on the next dispatch; seen should target at most half aimMs (~29000), not full aimMs (~58000).
      const r1 = await g.run(fresh, new Uint32Array([8, 0, 0, 200, 0, 20000, 0]));
      const r2 = await g.run(fresh, new Uint32Array([8, 0, 0, 200, 0, 20000, 0]));
      const exp = K.skew_probe(8, 200, 20000);
      return { ok: r1.answer[0] === exp && r2.answer[0] === exp, run2: initWrites[1] };
    } finally {
      g.close();
      GPUQueue.prototype.writeBuffer = origWrite;
      GPUBuffer.prototype.mapAsync = origMap;
    }
  })()`) as { ok: boolean; run2: { slice: number; work: number } };
  expect(res.ok).toBe(true);
  expect(res.run2.slice).toBeLessThanOrEqual(36000);
});

test("falls back to WebAssembly when the GPU never answers, then uses the GPU again", async () => {
  const res = await evalPage(`(async () => {
    const { default: K, onGpu } = await import("/out/wasm/index.js");
    // Warm up once so shader compilation finishes before hanging mapAsync.
    await onGpu().hash(4);
    const origMap = GPUBuffer.prototype.mapAsync;
    const origPop = GPUDevice.prototype.popErrorScope;
    const ran1 = [];
    const ran2 = [];
    let ans1, ans2;
    GPUBuffer.prototype.mapAsync = () => new Promise(() => {});
    GPUDevice.prototype.popErrorScope = () => new Promise(() => {});
    try {
      ans1 = await onGpu({ report: (r) => ran1.push(r) }).hash(6);
    } finally {
      GPUBuffer.prototype.mapAsync = origMap;
      GPUDevice.prototype.popErrorScope = origPop;
    }
    ans2 = await onGpu({ report: (r) => ran2.push(r) }).hash(6);
    const expected = K.hash(6);
    return { expected, ans1, ran1, ans2, ran2 };
  })()`) as { expected: number; ans1: number; ran1: Ran[]; ans2: number; ran2: Ran[] };
  expect(res.ans1).toBe(res.expected);
  expect(res.ran1.map((r) => r.where)).toEqual(["wasm"]);
  expect(res.ran1[0]!.reason).toMatch(/did not answer in time/);
  expect(res.ans2).toBe(res.expected);
  expect(res.ran2.map((r) => r.where)).toEqual(["gpu"]);
});

test("cancels an onGpu call via AbortSignal without falling back to WebAssembly", async () => {
  const res = await evalPage(`(async () => {
    const { default: K, onGpu } = await import("/out/wasm/index.js");
    await onGpu().hash(4);
    await onGpu().rounds_probe(1, 0, 10);
    const ranPre = [];
    const acPre = new AbortController();
    acPre.abort();
    let preName = "";
    try {
      await onGpu({ signal: acPre.signal, report: (r) => ranPre.push(r) }).hash(6);
    } catch (e) { preName = e.name; }

    const origMap = GPUBuffer.prototype.mapAsync;
    let submits = 0;
    GPUBuffer.prototype.mapAsync = async function(...a) {
      submits++;
      await new Promise((r) => setTimeout(r, 60));
      return origMap.apply(this, a);
    };
    const ranMid = [];
    const acMid = new AbortController();
    let midName = "";
    try {
      const p = onGpu({ signal: acMid.signal, report: (r) => ranMid.push(r) }).rounds_probe(1, 0, 800000);
      setTimeout(() => acMid.abort(), 20);
      await p;
    } catch (e) {
      midName = e.name;
    } finally {
      GPUBuffer.prototype.mapAsync = origMap;
    }
    const ranAfter = [];
    const ansAfter = await onGpu({ report: (r) => ranAfter.push(r) }).hash(6);
    return { preName, ranPre, midName, ranMid, submits, ansAfter, expected: K.hash(6), ranAfter };
  })()`) as {
    preName: string;
    ranPre: Ran[];
    midName: string;
    ranMid: Ran[];
    submits: number;
    ansAfter: number;
    expected: number;
    ranAfter: Ran[];
  };
  expect(res.preName).toBe("AbortError");
  expect(res.ranPre).toEqual([]);
  expect(res.midName).toBe("AbortError");
  expect(res.ranMid).toEqual([]);
  expect(res.submits).toBeLessThanOrEqual(2);
  expect(res.ansAfter).toBe(res.expected);
  expect(res.ranAfter.map((r) => r.where)).toEqual(["gpu"]);
});

test("keeps tail calls in a loop with many variables around a deep recursion", async () => {
  const { wasm, gpu, ran } = await call("many_var_probe", [60, 60, [0, 0, 0, 0]]);
  expect(gpu).toBe(wasm);
  expect(ran.map((r) => r.where)).toEqual(["gpu"]);
});

test("finishes short loop segments before pausing and aligns subgroup pauses", async () => {
  const res = await evalPage(`(async () => {
    const { openGpu } = await import("/out/wasm/gpu-host.js");
    const { default: ks } = await import("/out/wasm/kernels.js");
    const { default: K } = await import("/out/wasm/index.js");
    const phaseK = ks.find((x) => x.fn === "phase_par");
    const roundsK = ks.find((x) => x.fn === "rounds_run");
    const treeK = ks.find((x) => x.fn === "tree");
    const g400 = await openGpu({ target: 32, slice: 400 });
    const g1 = await openGpu({ target: 32, slice: 1 });
    try {
      // Single lane running phase_spin(385) then tail phase_spin(24) (~415 steps):
      // the trailing 24-iter loop finishes within the 1/8 grace (50 steps) instead of splitting mid-loop.
      const short1 = await g400.run(phaseK, new Uint32Array([0, 0, 0, 385, 0]));
      // Long single loop still pauses every ~slice steps.
      const long1 = await g400.run(roundsK, new Uint32Array([1, 0, 0, 0, 4000, 0, 0]));
      // 32 lanes with 16 sequential pairs each (d = 9 -> 512 leaves / 32 lanes) across many pauses,
      // and at slice = 1 (no livelock).
      const par400 = await g400.run(phaseK, new Uint32Array([9, 0, 0, 40, 0]));
      const par1 = await g1.run(phaseK, new Uint32Array([2, 0, 0, 4, 0]));
      return {
        shortOk: short1.answer[0] === K.phase_probe(0, 385),
        shortDispatches: short1.dispatches,
        longOk: long1.answer[0] === K.rounds_probe(1, 0, 4000),
        longDispatches: long1.dispatches,
        par400Ok: par400.answer[0] === K.phase_probe(9, 40),
        par400Dispatches: par400.dispatches,
        par1Ok: par1.answer[0] === K.phase_probe(2, 4),
        hasWgStop: phaseK.wgsl.includes("atomicOr(&ctl["),
        treeHasWgStop: treeK.wgsl.includes("atomicOr(&ctl["),
      };
    } finally {
      g400.close();
      g1.close();
    }
  })()`) as {
    shortOk: boolean;
    shortDispatches: number;
    longOk: boolean;
    longDispatches: number;
    par400Ok: boolean;
    par400Dispatches: number;
    par1Ok: boolean;
    hasWgStop: boolean;
    treeHasWgStop: boolean;
  };
  expect(res.shortOk).toBe(true);
  expect(res.shortDispatches).toBe(1);
  expect(res.longOk).toBe(true);
  expect(res.longDispatches).toBeGreaterThanOrEqual(9);
  expect(res.par400Ok).toBe(true);
  expect(res.par400Dispatches).toBeGreaterThan(11);
  expect(res.par1Ok).toBe(true);
  expect(res.hasWgStop).toBe(true);
  expect(res.treeHasWgStop).toBe(false);
});

test("computes everything in WebAssembly where there is no GPU", async () => {
  const page = await open(NO_GPU);
  try {
    const { wasm, gpu, ran } = await page.call("twice", [4]);
    expect(gpu).toBe(wasm);
    expect(ran.map((r) => r.where)).toEqual(["wasm", "wasm"]);
    expect(ran[0]!.reason).toMatch(/adapter|WebGPU/);
  } finally {
    page.close();
    await page.closed;
  }
});
