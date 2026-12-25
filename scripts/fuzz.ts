#!/usr/bin/env bun
// Seeded generator and batched differential fuzzer for bend2rattle.
// Generates random Bend 2 programs across records, options, lists, trees,
// arrays with Array.fork, closures, higher-order functions, mutual recursion,
// Word(n), F32, non-BMP text, IO with a scripted host, and `!` GPU kernels,
// then compares answers in batches across Bend, native Rust, WebAssembly
// (including its JS host interface), and WebGPU (SwiftShader).
//
//   bun scripts/fuzz.ts [--seed N] [--programs N] [--inputs N] [--batch N]
//                       [--families a,b] [--gpu] [--read-back] [--antt]
//                       [--jobs N] [--keep]
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { cpus, tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { emitRattleCrate } from "../src/emit_rattle.ts";
import { extractIrModule, qualifyPrefix, type IrAdt, type IrDef, type IrModule, type IrProgram, type IrType } from "../src/ir.ts";
import { loadVerifiedBendBundle, type LTerm } from "../src/loader.ts";
import { plainRust } from "../src/plain-rust.ts";
import { childField } from "../src/recursive.ts";
import { unapply } from "../src/structural.ts";
import { buildWasm, hostCall, isProof, runtimeTag as tag, wasmModule, type WasmModule } from "../src/wasm.ts";
import { flatArrays, type FlatArrays } from "../src/wasm_arrays.ts";
import { resolveAnTT, runAnTTBatch, setupAnTTDeps, type BatchModule } from "./antt-lock.ts";
import { compilerDir, lock } from "./coverage-probes.ts";
import { withBrowser, type Page } from "./gpu-browser.ts";

export const FAMILIES = [
  "records", "options", "lists", "trees", "arrays", "closures",
  "higher_order", "mutual", "word", "f32", "text", "io", "gpu",
] as const;
export type Family = (typeof FAMILIES)[number];

/** Deterministic 32-bit PRNG (Mulberry32). */
class Rng {
  private s: number;
  constructor(seed: number) { this.s = seed >>> 0; }
  next(): number {
    this.s = (this.s + 0x6d2b79f5) >>> 0;
    let t = Math.imul(this.s ^ (this.s >>> 15), 1 | this.s);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0);
  }
  int(n: number): number { return this.next() % n; }
  pick<T>(xs: readonly T[]): T { return xs[this.int(xs.length)]!; }
  bool(num = 1, den = 2): boolean { return this.int(den) < num; }
}

const mix = (a: number, b: number): number => {
  let x = (Math.imul(a ^ 0x9e3779b9, 0x85ebca6b) ^ Math.imul(b + 1, 0xc2b2ae35)) >>> 0;
  x = Math.imul(x ^ (x >>> 16), 0x7feb352d) >>> 0;
  return (x ^ (x >>> 15)) >>> 0;
};

interface GenProgram {
  readonly id: number;
  readonly seed: number;
  readonly family: Family;
  readonly entry: string;
  readonly decls: string;
  readonly inputsScale: number;
}

const NON_BMP = ["🦀", "𐐷", "𝄞", "😀", "𠀀", "􏿿", "é", "水", "a", "Z", "0", " ", "\\n", "\\t"];
const NON_BMP_STRINGS = [
  "", "🦀", "𐐷𝄞", "a🦀b", "水😀𠀀", " 🦀 \\t ", "𐐷a𐐷", "𝄞\\n🦀", "􏿿", "hello", "ab",
];
const F32_LITS = ["0.0", "1.0", "2.0", "0.5", "1.5", "3.25", "10.0", "0.1", "F32.neg(1.0)", "F32.neg(2.5)", "F32.neg(0.0)"];
const WORD_WIDTHS = [0, 1, 2, 4, 8, 16, 32] as const;

function randNatExpr(r: Rng, vars: readonly string[], depth: number): string {
  if (depth <= 0 || r.bool(1, 3)) {
    if (vars.length > 0 && r.bool(2, 3)) return r.pick(vars);
    return `${r.pick([0, 1, 2, 3, 5, 7, 15, 32, 65, 128])}n`;
  }
  const a = () => randNatExpr(r, vars, depth - 1);
  switch (r.int(6)) {
    case 0: return `Nat.add(${a()}, ${a()})`;
    case 1: return `Nat.sub(${a()}, ${a()})`;
    case 2: return `Nat.min(${a()}, ${a()})`;
    case 3: return `Nat.max(${a()}, ${a()})`;
    case 4: return `Nat.mod(${a()}, ${r.pick([1, 2, 3, 5, 7, 11])}n)`;
    default: return `Bool.pick(Nat, ${randBoolExpr(r, vars, [], depth - 1)}, ${a()}, ${a()})`;
  }
}

function randU32Expr(r: Rng, vars: readonly string[], depth: number): string {
  if (depth <= 0 || r.bool(1, 3)) {
    if (vars.length > 0 && r.bool(2, 3)) return r.pick(vars);
    return String(r.pick([0, 1, 2, 7, 31, 255, 65535, 0x7fffffff, 0x80000000, 0xffffffff]));
  }
  const a = () => randU32Expr(r, vars, depth - 1);
  switch (r.int(11)) {
    case 0: return `U32.add(${a()}, ${a()})`;
    case 1: return `U32.sub(${a()}, ${a()})`;
    case 2: return `U32.mul(${a()}, ${a()})`;
    case 3: return `U32.xor(${a()}, ${a()})`;
    case 4: return `U32.and(${a()}, ${a()})`;
    case 5: return `U32.or(${a()}, ${a()})`;
    case 6: return `U32.shln(${a()}, ${r.int(33)}n)`;
    case 7: return `U32.shrn(${a()}, ${r.int(33)}n)`;
    case 8: return `U32.min(${a()}, ${a()})`;
    case 9: return `U32.max(${a()}, ${a()})`;
    default: return `U32.not(${a()})`;
  }
}

function randBoolExpr(r: Rng, nats: readonly string[], u32s: readonly string[], depth: number): string {
  if (depth <= 0) return r.bool() ? "True{}" : "False{}";
  const choices: (() => string)[] = [
    () => `Bool.not(${randBoolExpr(r, nats, u32s, depth - 1)})`,
    () => `Bool.and(${randBoolExpr(r, nats, u32s, depth - 1)}, ${randBoolExpr(r, nats, u32s, depth - 1)})`,
    () => `Bool.xor(${randBoolExpr(r, nats, u32s, depth - 1)}, ${randBoolExpr(r, nats, u32s, depth - 1)})`,
  ];
  if (nats.length > 0) {
    choices.push(() => `${r.pick(["Nat.is_eq", "Nat.is_lt", "Nat.is_le"])}(${randNatExpr(r, nats, 1)}, ${randNatExpr(r, nats, 1)})`);
  }
  if (u32s.length > 0) {
    choices.push(() => `${r.pick(["U32.is_eq", "U32.is_lt", "U32.is_le"])}(${randU32Expr(r, u32s, 1)}, ${randU32Expr(r, u32s, 1)})`);
  }
  return r.pick(choices)();
}

function randF32Expr(r: Rng, vars: readonly string[], depth: number): string {
  if (depth <= 0 || r.bool(1, 4)) {
    return vars.length > 0 && r.bool(3, 4) ? r.pick(vars) : r.pick(F32_LITS);
  }
  const a = () => randF32Expr(r, vars, depth - 1);
  switch (r.int(17)) {
    case 0: return `F32.add(${a()}, ${a()})`;
    case 1: return `F32.sub(${a()}, ${a()})`;
    case 2: return `F32.mul(${a()}, ${a()})`;
    case 3: return `F32.div(${a()}, ${a()})`;
    case 4: return `F32.mod(${a()}, ${a()})`;
    case 5: return `F32.neg(${a()})`;
    case 6: return `F32.abs(${a()})`;
    case 7: return `F32.sqrt(${a()})`;
    case 8: return `F32.floor(${a()})`;
    case 9: return `F32.ceil(${a()})`;
    case 10: return `F32.trunc(${a()})`;
    case 11: return `F32.round(${a()})`;
    case 12: return `F32.min(${a()}, ${a()})`;
    case 13: return `F32.max(${a()}, ${a()})`;
    case 14: return `F32.clamp(${a()}, ${r.pick(F32_LITS)}, ${r.pick(F32_LITS)})`;
    case 15: return `F32.lerp(${a()}, ${a()}, ${r.pick(["0.0", "0.25", "0.5", "1.0"])})`;
    default: return `F32.hypot(${a()}, ${a()})`;
  }
}

function genProgram(id: number, seed: number, family: Family): GenProgram {
  const r = new Rng(seed);
  const entry = `f_${id}`;
  switch (family) {
    case "records": {
      const T = `Rec_${id}`;
      const U = `Sub_${id}`;
      const variant = r.int(3);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 1,
          decls: `type ${U} is Data:
  Mk${U}{s0: U32, s1: Bool}
type ${T} is Data:
  Mk${T}{a: Nat, b: ${U}, c: F32, d: Char}
def ${entry}(r: ${T}, +k: U32) -> ${T}:
  match r:
    case Mk${T}{+a, Mk${U}{+s0, +s1}, +c, +d}:
      +n0 : Nat = ${randNatExpr(r, ["a"], 2)}
      +u0 : U32 = ${randU32Expr(r, ["s0", "k", "Char.to_u32(d)"], 2)}
      +f0 : F32 = ${randF32Expr(r, ["c"], 1)}
      +b0 = Bool.xor(s1, U32.is_lt(u0, k))
      Mk${T}{n0, Mk${U}{u0, b0}, f0, Char.from_u32(U32.add(Char.to_u32(d), U32.and(k, 7)))}`,
        };
      }
      if (variant === 1) {
        return {
          id, seed, family, entry, inputsScale: 1,
          decls: `type ${T} is Data:
  Mk${T}{x: U32, y: U32, tag: Bool}
def ${entry}(p: ${T}, q: ${T}) -> U32:
  match p q:
    case Mk${T}{+x0, +y0, True{}} Mk${T}{+x1, +y1, _}:
      ${randU32Expr(r, ["x0", "y0", "x1", "y1"], 2)}
    case Mk${T}{+x0, +y0, False{}} Mk${T}{+x1, +y1, True{}}:
      ${randU32Expr(r, ["y0", "x1", "y1"], 2)}
    case Mk${T}{+x0, +y0, False{}} Mk${T}{+x1, +y1, False{}}:
      ${randU32Expr(r, ["x0", "x1", "y0"], 2)}`,
        };
      }
      return {
        id, seed, family, entry, inputsScale: 1,
        decls: `type ${T} is Data:
  Mk${T}{n: Nat, s: String, u: U32}
def ${entry}(r: ${T}, +flag: Bool) -> ${T}:
  match r:
    case Mk${T}{+n, +s, +u}:
      Mk${T}{Bool.pick(Nat, flag, Nat.add(n, String.length(s)), ${randNatExpr(r, ["n"], 1)}), Bool.pick(String, flag, s ++ "${r.pick(NON_BMP_STRINGS)}", String.reverse(s)), ${randU32Expr(r, ["u"], 2)}}`,
      };
    }

    case "options": {
      const variant = r.int(3);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 1,
          decls: `def ${entry}(a: Maybe<&2, U32>, b: Maybe<&2, U32>, +fallback: U32) -> Maybe<&2, U32>:
  match a b:
    case Some{+x} Some{+y}:
      Bool.pick(Maybe<&2, U32>, ${randBoolExpr(r, [], ["x", "y", "fallback"], 1)}, Some{${randU32Expr(r, ["x", "y", "fallback"], 2)}}, None{})
    case Some{+x} None{}:
      Some{${randU32Expr(r, ["x", "fallback"], 1)}}
    case None{} Some{+y}:
      Some{${randU32Expr(r, ["y", "fallback"], 1)}}
    case None{} None{}:
      Bool.pick(Maybe<&2, U32>, U32.is_even(fallback), Some{fallback}, None{})`,
        };
      }
      if (variant === 1) {
        return {
          id, seed, family, entry, inputsScale: 1,
          decls: `def ${entry}(m: Maybe<&2, Maybe<&2, Nat>>, +k: Nat) -> Nat:
  match m:
    case None{}:
      ${randNatExpr(r, ["k"], 2)}
    case Some{inner}:
      Maybe.default(&2, Nat, inner, ${randNatExpr(r, ["k"], 1)})`,
        };
      }
      return {
        id, seed, family, entry, inputsScale: 1,
        decls: `def ${entry}(m: Maybe<&1, F32>, +x: F32) -> F32:
  match m:
    case None{}:
      ${randF32Expr(r, ["x"], 2)}
    case Some{+v}:
      ${randF32Expr(r, ["v", "x"], 2)}`,
      };
    }

    case "lists": {
      const variant = r.int(4);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 1,
          decls: `def h_${id}(xs: List<&2, U32>, +acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case +h <> t:
      h_${id}(t, ${randU32Expr(r, ["h", "acc"], 2)})
def ${entry}(xs: List<&2, U32>, +init: U32) -> U32:
  h_${id}(List.reverse(&2, U32, xs), init)`,
        };
      }
      if (variant === 1) {
        return {
          id, seed, family, entry, inputsScale: 1,
          decls: `def z_${id}(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs ys:
    case Nil{} _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case +x <> xt +y <> yt:
      ${randNatExpr(r, ["x", "y"], 2)} <> z_${id}(xt, yt)
def ${entry}(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  z_${id}(xs, ys)`,
        };
      }
      if (variant === 2) {
        const thresh = r.pick([1, 2, 3, 5, 10]);
        return {
          id, seed, family, entry, inputsScale: 1,
          decls: `def lmap_${id}(xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case +h <> t:
      ${randNatExpr(r, ["h"], 1)} <> lmap_${id}(t)
def ${entry}(xs: List<&2, Nat>) -> List<&2, Nat>:
  +ys = List.filter(~Nat, ~(x => Nat.is_lt(x, ${thresh}n)), xs)
  List.append(&2, Nat, ys, List.reverse(&2, Nat, lmap_${id}(ys)))`,
        };
      }
      return {
        id, seed, family, entry, inputsScale: 1,
        decls: `def ${entry}(xs: List<U32>, +seed: U32) -> U32:
  List.foldl(~&1, ~U32, ~U32, ~(acc => x => U32.${r.pick(["add", "sub", "mul", "xor", "and", "or", "min", "max"])}(acc, x)), xs, seed)`,
      };
    }

    case "trees": {
      const T = `Tree_${id}`;
      const variant = r.int(2);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 1,
          decls: `type ${T} is Data:
  Leaf_${id}{v: U32}
  Node_${id}{tag: Bool, l: ${T}, r: ${T}}
def fold_${id}(t: ${T}, +d: U32) -> U32:
  match t:
    case Leaf_${id}{+v}:
      ${randU32Expr(r, ["v", "d"], 2)}
    case Node_${id}{True{}, l, r}:
      +a = fold_${id}(l, U32.add(d, 1))
      +b = fold_${id}(r, U32.add(d, 2))
      ${randU32Expr(r, ["a", "b", "d"], 2)}
    case Node_${id}{False{}, l, r}:
      +a = fold_${id}(r, U32.add(d, 3))
      +b = fold_${id}(l, d)
      ${randU32Expr(r, ["a", "b"], 2)}
def ${entry}(t: ${T}, +k: U32) -> U32:
  fold_${id}(t, k)`,
        };
      }
      return {
        id, seed, family, entry, inputsScale: 1,
        decls: `type ${T} is Data:
  Tip_${id}{n: Nat}
  Fork_${id}{x: U32, l: ${T}, r: ${T}}
def mirror_${id}(t: ${T}) -> ${T}:
  match t:
    case Tip_${id}{+n}:
      Tip_${id}{${randNatExpr(r, ["n"], 1)}}
    case Fork_${id}{+x, l, r}:
      Fork_${id}{U32.xor(x, ${r.pick([1, 7, 255, 0x55555555])}), mirror_${id}(r), mirror_${id}(l)}
def ${entry}(t: ${T}) -> ${T}:
  mirror_${id}(t)`,
      };
    }

    case "arrays": {
      const variant = r.int(7);
      const depth = r.pick([2, 3]);
      const mask = (1 << depth) - 1;
      const op1 = r.pick(["add", "xor", "or", "max", "min", "exch"]);
      const op2 = r.pick(["add", "xor", "and", "max", "min"]);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 0.25,
          decls: `def af_read2_${id}(r: Array<U32> & U32, s: Array<U32> & U32, +o1: U32, +o2: U32, +r1: U32) -> U32:
  (_, +r2) = r
  (_, +sz) = s
  U32.xor(U32.add(o1, o2), U32.add(r1, U32.add(r2, sz)))
def af_read_p_${id}(p: Array<U32> & Array<U32>, +j: U32, +o1: U32, +o2: U32, +r1: U32) -> U32:
  (a4a, a4b) = p
  af_read2_${id}(Array.get_unchecked(U32, a4a, j), Array.size(U32, a4b), o1, o2, r1)
def af_read_${id}(r: Array<U32> & U32, +j: U32, +o1: U32, +o2: U32) -> U32:
  (a4, +r1) = r
  af_read_p_${id}(Array.fork(U32, a4), j, o1, o2, r1)
def af_fin_${id}(r1: Array<U32> & U32, r2: Array<U32> & U32, +i: U32, +j: U32) -> U32:
  (a1b, +o1) = r1
  (a2b, +o2) = r2
  a3 = Array.join(U32, a1b, a2b)
  af_read_${id}(Array.get(U32, a3, i), j, o1, o2)
def af_go_${id}(p: Array<U32> & Array<U32>, +i: U32, +j: U32, +v: U32) -> U32:
  (a1, a2) = p
  af_fin_${id}(Array.atomic.${op1}(a1, i, v), Array.atomic.${op2}(a2, j, U32.xor(v, 17)), i, j)
def ${entry}(+i: U32, +j: U32, +v: U32) -> U32:
  af_go_${id}(Array.fork(U32, Array.new(U32, ${depth}n, U32.and(v, 255))), U32.and(i, ${mask}), U32.and(j, ${mask}), v)`,
        };
      }
      if (variant === 1) {
        return {
          id, seed, family, entry, inputsScale: 0.25,
          decls: `def aff_end_${id}(r: Array<F32> & F32, +o1: F32, +o2: F32) -> F32:
  (_, +got) = r
  F32.add(got, F32.add(o1, o2))
def aff_fin_${id}(r1: Array<F32> & F32, r2: Array<F32> & F32, +i: U32) -> F32:
  (a1b, +o1) = r1
  (a2b, +o2) = r2
  aff_end_${id}(Array.get(F32, Array.join(F32, a1b, a2b), i), o1, o2)
def aff_go_${id}(p: Array<F32> & Array<F32>, +i: U32, +x: F32, +y: F32) -> F32:
  (a1, a2) = p
  aff_fin_${id}(Array.atomic.fadd(a1, i, x), Array.atomic.fadd(a2, i, y), i)
def ${entry}(+i: U32, +x: F32, +y: F32) -> F32:
  aff_go_${id}(Array.fork(F32, Array.new(F32, ${depth}n, 1.0)), U32.and(i, ${mask}), x, y)`,
        };
      }
      if (variant === 2) {
        return {
          id, seed, family, entry, inputsScale: 0.25,
          decls: `def afc_end_${id}(r: Array<U32> & U32, +o1: U32, +o2: U32) -> U32:
  (_, +got) = r
  U32.xor(got, U32.add(o1, o2))
def afc_fin_${id}(r1: Array<U32> & U32, r2: Array<U32> & U32, +i: U32) -> U32:
  (a1b, +o1) = r1
  (a2b, +o2) = r2
  afc_end_${id}(Array.get(U32, Array.join(U32, a1b, a2b), i), o1, o2)
def afc_go_${id}(p: Array<U32> & Array<U32>, +i: U32, +j: U32, +v: U32) -> U32:
  (a1, a2) = p
  afc_fin_${id}(Array.atomic.cas(a1, i, 5, v), Array.atomic.cas(a2, j, v, U32.add(v, 3)), i)
def ${entry}(+i: U32, +j: U32, +v: U32) -> U32:
  afc_go_${id}(Array.fork(U32, Array.new(U32, ${depth}n, 5)), U32.and(i, ${mask}), U32.and(j, ${mask}), v)`,
        };
      }
      if (variant === 3) {
        return {
          id, seed, family, entry, inputsScale: 0.25,
          decls: `def afs_fin_${id}(r: Array<U32> & U32, +i: U32, +v: U32) -> List<U32>:
  (a1, +old) = r
  a2 = Array.set(U32, a1, U32.add(i, 1), U32.xor(old, v))
  Array.to_list(~U32, Array.map(~U32, ~U32, ~(x => U32.add(x, 1)), a2))
def ${entry}(a: Array<U32>, +i: U32, +v: U32) -> List<U32>:
  afs_fin_${id}(Array.swap(U32, a, i, v), i, v)`,
        };
      }
      if (variant === 4) {
        // Literal match over a shared forked array (catches Finding 10).
        const v1 = r.pick([111, 137, 251]);
        const v2 = r.pick([222, 313, 509]);
        return {
          id, seed, family, entry, inputsScale: 0.25,
          decls: `def afl_upd_${id}(a: Array<U32>, x: U32, +i: U32) -> Array<U32>:
  match x:
    case 0: Array.set(U32, a, i, ${v1})
    case 1: Array.set(U32, a, i, ${v2})
    case _: a
def afl_snd_${id}(p: Array<U32> & U32, +v: U32) -> U32:
  (_, +u) = p
  U32.xor(u, v)
def afl_after_${id}(a1: Array<U32>, p: Array<U32> & U32, +i: U32) -> U32:
  (a2, +v) = p
  afl_snd_${id}(Array.get(U32, Array.join(U32, a1, a2), i), v)
def afl_go_${id}(p: Array<U32> & Array<U32>, x: U32, +i: U32) -> U32:
  (a1, a2) = p
  afl_after_${id}(afl_upd_${id}(a1, x, i), Array.get(U32, a2, i), i)
def ${entry}(a: Array<U32>, +x: U32, +i: U32) -> U32:
  afl_go_${id}(Array.fork(U32, a), U32.mod(x, 3), U32.and(i, ${mask}))`,
        };
      }
      if (variant === 5) {
        // Zero-argument helper returning Array.new bound once and aliased (catches Finding 11).
        const init = r.pick([0, 3, 7]);
        const write = r.pick([42, 77, 99]);
        return {
          id, seed, family, entry, inputsScale: 0.25,
          decls: `def afz_fresh_${id}() -> Array<U32>:
  Array.new(U32, 1n, ${init})
def afz_snd_${id}(p: Array<U32> & U32, +v: U32) -> U32:
  (_, _) = p
  v
def afz_after_${id}(a1: Array<U32>, p: Array<U32> & U32) -> U32:
  (a2, v) = p
  afz_snd_${id}(Array.get(U32, Array.join(U32, a1, a2), 0), v)
def afz_use_${id}(p: Array<U32> & Array<U32>, +v: U32) -> U32:
  (a1, a2) = p
  afz_after_${id}(Array.set(U32, a1, 0, U32.add(v, ${write})), Array.get(U32, a2, 0))
@unsafe
def ${entry}(+v: U32) -> U32:
  +a = afz_fresh_${id}()
  afz_use_${id}((a, a), v)`,
        };
      }
      // Bool.pick over a shared forked array (catches Finding 13).
      const p1 = r.pick([111, 149]);
      const p2 = r.pick([222, 263]);
      return {
        id, seed, family, entry, inputsScale: 0.25,
        decls: `def afp_snd_${id}(p: Array<U32> & U32, +v: U32) -> U32:
  (_, +u) = p
  U32.add(u, v)
def afp_after_${id}(a1: Array<U32>, p: Array<U32> & U32) -> U32:
  (a2, v) = p
  afp_snd_${id}(Array.get(U32, Array.join(U32, a1, a2), 0), v)
@unsafe
def afp_go_${id}(p: Array<U32> & Array<U32>, c: Bool) -> U32:
  (+a1, a2) = p
  a1b = Bool.pick(Array<U32>, c, Array.set(U32, a1, 0, ${p1}), Array.set(U32, a1, 0, ${p2}))
  afp_after_${id}(a1b, Array.get(U32, a2, 0))
def ${entry}(a: Array<U32>, c: Bool) -> U32:
  afp_go_${id}(Array.fork(U32, a), c)`,
      };
    }

    case "closures": {
      const Box = `Clo_${id}`;
      const variant = r.int(2);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 0.5,
          decls: `type ${Box} is Type:
  Mk${Box}{fn_: U32 -> U32}
def make_${id}(+a: U32, +b: U32, pick: Bool) -> ${Box}:
  match pick:
    case True{}:
      Mk${Box}{+x => ${randU32Expr(r, ["x", "a", "b"], 2)}}
    case False{}:
      Mk${Box}{+x => ${randU32Expr(r, ["x", "b"], 2)}}
def unbox_${id}(box: ${Box}, +x: U32) -> U32:
  match box:
    case Mk${Box}{f}:
      f(x)
def ${entry}(+a: U32, +b: U32, pick: Bool, +x: U32) -> U32:
  unbox_${id}(make_${id}(a, b, pick), x)`,
        };
      }
      return {
        id, seed, family, entry, inputsScale: 0.5,
        decls: `def ${entry}(+k: Nat, +b: Bool) -> Nat -> Nat:
  match b:
    case True{}:
      +x => ${randNatExpr(r, ["x", "k"], 2)}
    case False{}:
      +x => Nat.add(k, Nat.sub(x, ${r.int(5)}n))`,
      };
    }

    case "higher_order": {
      const variant = r.int(2);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 0.5,
          decls: `def apply2_${id}(f: U32 -> U32, h: U32 -> U32, g: U32 -> U32 -> U32, +x: U32, +y: U32) -> U32:
  +fx = f(x)
  +hy = h(y)
  g(fx, hy)
def ${entry}(+x: U32, +y: U32, +k: U32) -> U32:
  apply2_${id}(+z => ${randU32Expr(r, ["z", "k"], 2)}, +z => ${randU32Expr(r, ["z", "k"], 2)}, +a => +b => ${randU32Expr(r, ["a", "b", "k"], 2)}, x, y)`,
        };
      }
      return {
        id, seed, family, entry, inputsScale: 0.25,
        decls: `def ${entry}(f: Nat -> Nat, g: Nat -> Nat -> Bool, +x: Nat, +y: Nat) -> Nat:
  +fx = f(x)
  Bool.pick(Nat, g(fx, y), Nat.add(fx, y), Nat.max(fx, x))`,
      };
    }

    case "mutual": {
      const T = `MTree_${id}`;
      const F = `MForest_${id}`;
      const variant = r.int(2);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 0.5,
          decls: `type ${T} is Data:
  MTNode_${id}{val: U32, kids: ${F}}
type ${F} is Data:
  MFNil_${id}{}
  MFCon_${id}{head: ${T}, tail: ${F}}
@unsafe
def mtree_${id}(t: ${T}, +acc: U32) -> U32:
  match t:
    case MTNode_${id}{+v, ks}:
      mfor_${id}(ks, ${randU32Expr(r, ["v", "acc"], 2)})
@unsafe
def mfor_${id}(f: ${F}, +acc: U32) -> U32:
  match f:
    case MFNil_${id}{}:
      acc
    case MFCon_${id}{h, ts}:
      +a1 = mtree_${id}(h, acc)
      mfor_${id}(ts, a1)
def ${entry}(t: ${T}, +init: U32) -> U32:
  mtree_${id}(t, init)`,
        };
      }
      return {
        id, seed, family, entry, inputsScale: 0.5,
        decls: `@unsafe
def ping_${id}(n: Nat, +acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      pong_${id}(p, U32.add(acc, ${r.pick([1, 2, 5, 9])}))
@unsafe
def pong_${id}(n: Nat, +acc: U32) -> U32:
  match n:
    case 0n:
      U32.xor(acc, ${r.pick([3, 7, 15, 31])})
    case 1n+p:
      ping_${id}(p, ${randU32Expr(r, ["acc"], 1)})
def ${entry}(n: Nat, +init: U32) -> U32:
  ping_${id}(n, init)`,
      };
    }

    case "word": {
      const w = r.pick(WORD_WIDTHS);
      const variant = r.int(3);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 0.5,
          decls: `def ${entry}(a: Word(${w}n), b: Word(${w}n)) -> Nat:
  c = Word.${r.pick(["add", "sub", "xor", "and", "or"])}(${w}n, Word.not(${w}n, a), Word.shl(${w}n, b))
  Word.to_nat(${w}n, Word.inc(${w}n, c))`,
        };
      }
      if (variant === 1) {
        return {
          id, seed, family, entry, inputsScale: 0.5,
          decls: `def wpop_${id}(n: Nat, w: Word(n)) -> Nat:
  match n w:
    case 0n WNil{}:
      0n
    case 1n+p WCon{b, t}:
      Nat.add(Bool.pick(Nat, b, 1n, 0n), wpop_${id}(p, t))
def ${entry}(+a: Word(${w}n), b: Word(${w}n)) -> Nat:
  Nat.add(wpop_${id}(${w}n, Word.xor(${w}n, a, b)), Word.to_nat(${w}n, Word.shr(${w}n, a)))`,
        };
      }
      return {
        id, seed, family, entry, inputsScale: 0.5,
        decls: `def ${entry}(+u: U32, +v: U32) -> U32:
  match u v:
    case U32{a} U32{b}:
      U32{Word.${r.pick(["add", "sub", "xor", "and", "or"])}(32n, Word.shl(32n, a), Word.shr(32n, b))}`,
      };
    }

    case "f32": {
      const variant = r.int(5);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 1,
          decls: `def ${entry}(+a: F32, +b: F32, +c: F32) -> F32:
  +x : F32 = ${randF32Expr(r, ["a", "b", "c"], 2)}
  +y : F32 = ${randF32Expr(r, ["x", "b", "c"], 2)}
  Bool.pick(F32, F32.${r.pick(["is_lt", "is_le", "is_eq", "is_ne", "is_gt", "is_ge"])}(x, y), x, y)`,
        };
      }
      if (variant === 1) {
        return {
          id, seed, family, entry, inputsScale: 0.5,
          decls: `def ${entry}(+a: F32, +b: F32) -> U32:
  +p = F32.pow(F32.abs(a), F32.clamp(b, F32.neg(4.0), 4.0))
  +m = F32.mod(a, b)
  U32.xor(F32.bits(p), U32.xor(F32.bits(m), F32.to_u32(F32.round(a))))`,
        };
      }
      if (variant === 2) {
        return {
          id, seed, family, entry, inputsScale: 0.5,
          decls: `def ${entry}(+a: F32, +n: Nat) -> Nat:
  +f = F32.add(F32.from_nat(n), F32.abs(F32.trunc(a)))
  F32.to_nat(F32.clamp(f, 0.0, 1000000.0))`,
        };
      }
      if (variant === 3) {
        return {
          id, seed, family, entry, inputsScale: 0.5,
          decls: `def ${entry}(+u: U32, +b: F32) -> F32:
  +a = F32.square(U32.to_f32(U32.and(u, 65535)))
  F32.${r.pick(["add", "sub", "mul", "div", "hypot", "min", "max"])}(a, b)`,
        };
      }
      return {
        id, seed, family, entry, inputsScale: 0.25,
        decls: `def ${entry}(+a: F32) -> F32:
  +s = F32.show(a)
  Maybe.default(&2, F32, F32.read(s), 0.0)`,
      };
    }

    case "text": {
      const lit1 = r.pick(NON_BMP_STRINGS);
      const lit2 = r.pick(NON_BMP_STRINGS);
      const sep = r.pick(NON_BMP);
      const variant = r.int(5);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 0.5,
          decls: `def ${entry}(+s: String, +t: String) -> String:
  +cat = s ++ "${lit1}" ++ t
  Bool.pick(String, String.${r.pick(["starts_with", "ends_with", "contains", "eq"])}(cat, "${lit2}"), String.reverse(cat), String.trim(cat))`,
        };
      }
      if (variant === 1) {
        return {
          id, seed, family, entry, inputsScale: 0.5,
          decls: `def ${entry}(+s: String, +n: Nat) -> String:
  +a = String.take(s, Nat.mod(n, 6n))
  +b = String.drop(s, Nat.mod(n, 4n))
  String.to_upper(a) ++ "${lit1}" ++ String.to_lower(b)`,
        };
      }
      if (variant === 2) {
        return {
          id, seed, family, entry, inputsScale: 0.5,
          decls: `def ${entry}(+s: String, +c: Char) -> Nat:
  +parts = String.split(s ++ "${lit1}", c)
  Nat.add(List.length(&2, String, parts), String.length(String.join(parts, "${sep}")))`,
        };
      }
      if (variant === 3) {
        return {
          id, seed, family, entry, inputsScale: 0.5,
          decls: `def ${entry}(+s: String, +t: String, +n: Nat) -> String:
  +rep = String.repeat(s, Nat.mod(n, 3n))
  Bool.pick(String, String.${r.pick(["is_lt", "is_le", "is_gt", "is_ge"])}(rep, t), String.quote(rep), String.concat(String.lines(rep ++ "\\n" ++ t)))`,
        };
      }
      return {
        id, seed, family, entry, inputsScale: 0.5,
        decls: `def ${entry}(+s: String, +n: Nat, +u: U32) -> String:
  +m = String.get(s, Nat.mod(n, 5n))
  +ch = Maybe.default(&2, Char, m, '${r.pick(["🦀", "𐐷", "𝄞", "a", "水"])}')
  Char.show(ch) ++ ":" ++ Nat.show(n) ++ ":" ++ U32.show(u)`,
      };
    }

    case "io": {
      const variant = r.int(3);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 0.125,
          decls: `def io_env_${id}(env: Result<&1, &1, U32 & String, String>, +s: String, +n: Nat) -> IO(String):
  match env:
    case Done{+v}:
      IO.pure(String, v ++ ":" ++ Nat.show(n))
    case Fail{_}:
      IO.pure(String, String.reverse(s))
def ${entry}(+s: String, +n: Nat) -> IO(String):
  do IO<String>:
    IO.print(s ++ "${r.pick(NON_BMP_STRINGS)}")
    env : Result<&1, &1, U32 & String, String> <- IO.get_env(s)
    io_env_${id}(env, s, n)`,
        };
      }
      if (variant === 1) {
        return {
          id, seed, family, entry, inputsScale: 0.125,
          decls: `@unsafe
def iostep_${id}(r: Result<&1, &1, U32 & String, U32>, p: Nat, +acc: U32) -> IO(U32):
  match r:
    case Done{+v}:
      ioloop_${id}(p, U32.xor(acc, v))
    case Fail{_}:
      ioloop_${id}(p, U32.add(acc, 1))
@unsafe
def ioloop_${id}(n: Nat, +acc: U32) -> IO(U32):
  match n:
    case 0n:
      IO.pure(U32, acc)
    case 1n+p:
      do IO<U32>:
        r : Result<&1, &1, U32 & String, U32> <- IO.random_u32()
        iostep_${id}(r, p, acc)
def ${entry}(n: Nat, +seed: U32) -> IO(U32):
  ioloop_${id}(Nat.mod(n, 5n), seed)`,
        };
      }
      return {
        id, seed, family, entry, inputsScale: 0.125,
        decls: `def ${entry}(+b: Bool, +s: String) -> IO(Nat):
  do IO<Nat>:
    IO.spawn(Nat, IO.pure(Nat, String.length(s)))
    IO.write(s)
    args : List<String> <- IO.args()
    t : Nat <- IO.now()
    tc : U32 <- IO.thread_count()
    IO.pure(Nat, Bool.pick(Nat, b, Nat.add(t, List.length(&1, String, args)), U32.to_nat(tc)))`,
      };
    }

    case "gpu": {
      const variant = r.int(7);
      const depth = r.pick([4, 5, 6]);
      if (variant === 0) {
        return {
          id, seed, family, entry, inputsScale: 0.05,
          decls: `def gwork_${id}(d: Nat, +idx: U32, +k: U32) -> U32:
  match d:
    case 0n:
      ${randU32Expr(r, ["idx", "k"], 3)}
    case 1n++p:
      +a +b = gwork_${id}!(p, U32.shl(idx), k) gwork_${id}!(p, U32.inc(U32.shl(idx)), k)
      U32.xor(U32.add(a, b), U32.shrn(a, 3n))
def ${entry}(+k: U32) -> U32:
  gwork_${id}(${depth}n, 0, k)`,
        };
      }
      if (variant === 1) {
        return {
          id, seed, family, entry, inputsScale: 0.05,
          decls: `def gflt_${id}(d: Nat, +idx: U32, +x: F32) -> F32:
  match d:
    case 0n:
      +u = F32.add(U32.to_f32(idx), 1.0)
      ${randF32Expr(r, ["u", "x"], 2)}
    case 1n++p:
      +a +b = gflt_${id}!(p, U32.shl(idx), x) gflt_${id}!(p, U32.inc(U32.shl(idx)), x)
      F32.add(a, b)
def ${entry}(+x: F32) -> F32:
  gflt_${id}(${depth}n, 0, x)`,
        };
      }
      if (variant === 2) {
        const R = `GRec_${id}`;
        return {
          id, seed, family, entry, inputsScale: 0.05,
          decls: `type ${R} is Data:
  Mk${R}{u: U32, f: F32, b: Bool}
def gcomb_${id}(a: ${R}, b: ${R}) -> ${R}:
  match a b:
    case Mk${R}{+u0, +f0, +b0} Mk${R}{+u1, +f1, +b1}:
      Mk${R}{U32.xor(U32.add(u0, u1), 7), F32.add(f0, f1), Bool.xor(b0, b1)}
def grec_${id}(d: Nat, +idx: U32, +k: U32, +x: F32) -> ${R}:
  match d:
    case 0n:
      Mk${R}{${randU32Expr(r, ["idx", "k"], 2)}, F32.mul(U32.to_f32(idx), x), U32.is_even(U32.xor(idx, k))}
    case 1n++p:
      a b = grec_${id}!(p, U32.shl(idx), k, x) grec_${id}!(p, U32.inc(U32.shl(idx)), k, x)
      gcomb_${id}(a, b)
def ${entry}(+k: U32, +x: F32) -> ${R}:
  grec_${id}(${depth}n, 0, k, x)`,
        };
      }
      if (variant === 3) {
        const mask = (1 << 3) - 1;
        const op = r.pick(["add", "xor", "or", "max"]);
        return {
          id, seed, family, entry, inputsScale: 0.05,
          decls: `def gdrop_${id}(r: Array<U32> & U32, b: Array<U32>) -> Array<U32>:
  (a2, _) = r
  Array.join(U32, a2, b)
def gread2_${id}(r: Array<U32> & U32, +v0: U32, +v1: U32) -> U32:
  (_, +v2) = r
  U32.xor(v0, U32.add(v1, v2))
def gread1_${id}(r: Array<U32> & U32, +v0: U32) -> U32:
  (a2, +v1) = r
  gread2_${id}(Array.get(U32, a2, 7), v0, v1)
def gread0_${id}(r: Array<U32> & U32) -> U32:
  (a1, +v0) = r
  gread1_${id}(Array.get(U32, a1, 3), v0)
def garr_${id}(d: Nat, +idx: U32, +k: U32, pair: Array<U32> & Array<U32>) -> Array<U32>:
  match d:
    case 0n:
      (a1, a2) = pair
      gdrop_${id}(Array.atomic.${op}(a1, U32.and(U32.xor(idx, k), ${mask}), U32.add(idx, 1)), a2)
    case 1n++p:
      (a1, a2) = pair
      b1 b2 = garr_${id}!(p, U32.shl(idx), k, Array.fork(U32, a1)) garr_${id}!(p, U32.inc(U32.shl(idx)), k, Array.fork(U32, a2))
      Array.join(U32, b1, b2)
def ${entry}(+k: U32) -> U32:
  gread0_${id}(Array.get(U32, garr_${id}(4n, 0, k, Array.fork(U32, Array.new(U32, 3n, 0))), 0))`,
        };
      }
      if (variant === 4) {
        // Parameter with one of the writer's internal names in a suspending GPU kernel (catches Finding 12).
        const pname = r.pick(["b2r_gpu0", "b2r_gpu1", "b2r_local0", "b2r_items", "b2r_loop0", "step", "ctl", "ret"]);
        return {
          id, seed, family, entry, inputsScale: 0.05,
          decls: `def gname_${id}(+${pname}: U32, n: Nat) -> U32:
  match n:
    case 0n:
      ${pname}
    case 1n+p:
      U32.add(gname_${id}(${pname}, p), ${pname})
def ${entry}(+x: U32, n: Nat) -> U32:
  gname_${id}!(x, Nat.mod(n, 6n))`,
        };
      }
      if (variant === 5) {
        // Bool.pick over a shared forked array in a GPU kernel (catches Finding 13).
        const v1 = r.pick([111, 131]);
        const v2 = r.pick([222, 241]);
        return {
          id, seed, family, entry, inputsScale: 0.05,
          decls: `def gpick_snd_${id}(p: Array<U32> & U32, +v: U32) -> U32:
  (_, _) = p
  v
def gpick_after_${id}(a1: Array<U32>, p: Array<U32> & U32) -> U32:
  (a2, v) = p
  gpick_snd_${id}(Array.get(U32, Array.join(U32, a1, a2), 0), v)
@unsafe
def gpick_fork_${id}(p: Array<U32> & Array<U32>, c: Bool) -> U32:
  (+a1, a2) = p
  a1b = Bool.pick(Array<U32>, c, Array.set(U32, a1, 0, ${v1}), Array.set(U32, a1, 0, ${v2}))
  gpick_after_${id}(a1b, Array.get(U32, a2, 0))
def gpick_mut_${id}(a: Array<U32>, c: Bool) -> U32:
  gpick_fork_${id}(Array.fork(U32, a), c)
def ${entry}(a: Array<U32>, c: Bool) -> U32:
  gpick_mut_${id}!(a, c)`,
        };
      }
      // Literal match over a shared forked array in a GPU kernel (catches Finding 10 on Wasm/native + verifies GPU).
      const m1 = r.pick([111, 173]);
      const m2 = r.pick([222, 281]);
      return {
        id, seed, family, entry, inputsScale: 0.05,
        decls: `def glit_upd_${id}(a: Array<U32>, x: U32) -> Array<U32>:
  match x:
    case 0: Array.set(U32, a, 0, ${m1})
    case 1: Array.set(U32, a, 0, ${m2})
    case _: a
def glit_snd_${id}(p: Array<U32> & U32, +v: U32) -> U32:
  (_, _) = p
  v
def glit_after_${id}(a1: Array<U32>, p: Array<U32> & U32) -> U32:
  (a2, v) = p
  glit_snd_${id}(Array.get(U32, Array.join(U32, a1, a2), 0), v)
def glit_fork_${id}(p: Array<U32> & Array<U32>, x: U32) -> U32:
  (a1, a2) = p
  glit_after_${id}(glit_upd_${id}(a1, x), Array.get(U32, a2, 0))
def glit_mut_${id}(a: Array<U32>, x: U32) -> U32:
  glit_fork_${id}(Array.fork(U32, a), x)
def ${entry}(a: Array<U32>, +x: U32) -> U32:
  glit_mut_${id}!(a, U32.mod(x, 3))`,
      };
    }
  }
}

// --- Shared deterministic PRNG + FNV-1a digest helpers (identical in JS and Rust) ---

const F32_EDGES = [
  0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007fffff, 0x00800000,
  0x3dcccccd, 0x3f800000, 0xbf800000, 0x3fc00000, 0xc0200000, 0x4b800000,
  0x4f000000, 0x4f800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000,
];
const U32_EDGES = [0, 1, 2, 7, 31, 32, 65, 255, 65535, 0x7fffffff, 0x80000000, 0xffffffff];
const NAT_EDGES = [0, 1, 2, 3, 4, 5, 7, 15, 31, 32, 40];
const CHAR_EDGES = [0x61, 0x5a, 0x30, 0x20, 0x0a, 0xe9, 0x6c34, 0x1f980, 0x10437, 0x1d11e, 0x1f600, 0x20000, 0x10ffff];
const STR_EDGES = ["", "a", "ab", "🦀", "𐐷𝄞", "水🦀😀", " a\\tb ", "𠀀􏿿", "hello"];
const STEPS = 12;

const JS_CORE = `
function next(st) {
  let x = st.s >>> 0;
  x = (x ^ ((x << 13) >>> 0)) >>> 0;
  x = (x ^ (x >>> 17)) >>> 0;
  x = (x ^ ((x << 5) >>> 0)) >>> 0;
  st.s = x || 1;
  return st.s;
}
function mixSeed(a, b) {
  let x = (Math.imul((a ^ 0x9e3779b9) >>> 0, 0x85ebca6b) ^ Math.imul((b + 1) >>> 0, 0xc2b2ae35)) >>> 0;
  x = Math.imul((x ^ (x >>> 16)) >>> 0, 0x7feb352d) >>> 0;
  return ((x ^ (x >>> 15)) >>> 0) || 1;
}
const FNV_PRIME = 0x100000001b3n;
const FNV_MASK = 0xffffffffffffffffn;
const enc = new TextEncoder();
function fnv(h, text) {
  for (const b of enc.encode(text)) h = ((h ^ BigInt(b)) * FNV_PRIME) & FNV_MASK;
  return ((h ^ 10n) * FNV_PRIME) & FNV_MASK;
}
const f32 = (bits) => new Float32Array(new Uint32Array([bits >>> 0]).buffer)[0];
const F32_E = ${JSON.stringify(F32_EDGES)};
const U32_E = ${JSON.stringify(U32_EDGES)};
const NAT_E = ${JSON.stringify(NAT_EDGES)};
const CHR_E = ${JSON.stringify(CHAR_EDGES)};
const STR_E = ${JSON.stringify(STR_EDGES)};
const gBool = (st) => (next(st) & 1) === 1;
const gNat = (st) => { const k = next(st); return (k & 3) === 0 ? NAT_E[(k >>> 2) % NAT_E.length] : (k >>> 2) % 41; };
const gU32 = (st) => { const k = next(st); return (k & 3) === 0 ? U32_E[(k >>> 2) % U32_E.length] : next(st); };
const gF32 = (st) => { const k = next(st); return f32((k & 3) !== 0 ? F32_E[(k >>> 2) % F32_E.length] : next(st)); };
const gChar = (st) => String.fromCodePoint(CHR_E[next(st) % CHR_E.length]);
const gStr = (st) => {
  const k = next(st);
  if ((k & 1) === 0) return STR_E[(k >>> 1) % STR_E.length];
  const len = (k >>> 1) % 6;
  let out = "";
  for (let i = 0; i < len; i++) out += gChar(st);
  return out;
};
function codes(text) {
  const found = [];
  for (let i = 0; i < text.length;) {
    const c = text.codePointAt(i);
    found.push(c >= 0xD800 && c <= 0xDFFF ? 0xFFFD : c);
    i += c === 0xDC00 ? 4 : c > 0xFFFF ? 2 : 1;
  }
  return found;
}
function show(table, [kind, name], v) {
  if (kind === "Char") return String(codes(v)[0]);
  if (kind === "F32") return v !== v ? "nan" : String(new Uint32Array(new Float32Array([v]).buffer)[0]);
  if (kind !== "Adt") return String(v);
  const adt = table[name];
  if (adt.proof && v === null) return "EqProof.Shown()";
  if (adt.text) return codes(v).map((c) => "SCon(" + c + ",").join("") + "SNil()" + ",)".repeat(codes(v).length);
  if (adt.apply && v.id === undefined) return GIVEN[name].apply(v);
  if (adt.step && v.id === undefined) return "{" + drive(v, adt.step) + "}";
  if (adt.handle) return Object.keys(adt.ctors)[0] + "(" + v.id + ",)";
  if (adt.array && Array.isArray(v)) {
    const half = v.length / 2;
    return v.length === 1 ? show(table, [kind, name], { $: "ALeaf", ...(adt.ctors.ALeaf[0] && { [adt.ctors.ALeaf[0][0]]: v[0] }) })
      : "ANode(" + show(table, [kind, name], v.slice(0, half)) + "," + show(table, [kind, name], v.slice(half)) + ",)";
  }
  const fields = adt.ctors[v.$];
  return v.$ + "(" + fields.map(([f, k, n]) => show(table, [k, n], v[f]) + ",").join("") + ")";
}
function drive(program, type) {
  const { requests, print } = STEPS[type];
  const go = (op, step) => {
    if (op.$ === "Emit") return ["Emit(" + print(op.value) + ",)"];
    if (op.$ === "Halt") return ["Halt(" + op.code + "," + JSON.stringify(codes(op.message)) + ",)"];
    if (op.$ === "Exit") return ["Exit(" + op.code + ",)"];
    if (step === ${STEPS}) return ["more"];
    for (const r of requests[op.$] ?? []) {
      const args = op.args.length === r.args.length ? op.args : op.args.filter((a) => a !== null);
      if (args.length !== r.args.length) continue;
      const said = op.$ + "(" + args.map((a, n) => r.args[n](a) + ",").join("") + ")";
      return [said, ...go(op.kont(r.answers[step % r.answers.length]), step + 1)];
    }
    throw new TypeError("unknown action " + op.$);
  };
  return go(typeof program === "function" ? program((value) => ({ $: "Emit", value })) : program, 0).join(" ; ");
}
const pick = (text, n) => { let s = 0; for (const c of text) s = (s * 31 + c.codePointAt(0)) % 65521; return s % n; };
const collect = (n, f) => (...xs) => xs.length < n ? collect(n - xs.length, (...ys) => f(...xs, ...ys)) : xs.length > n ? f(...xs.slice(0, n))(...xs.slice(n)) : f(...xs);
function given(name, id) {
  const { params, io, answers } = GIVEN[name];
  const call = (...passed) => {
    const xs = passed.filter((_, n) => params[n]);
    if (io) return (k) => ({ $: name, args: [self, ...xs], kont: k });
    return answers[pick(xs.map((x, n) => params.filter(Boolean)[n](x) + ",").join(""), answers.length)];
  };
  const self = params.length === 0 ? call() : collect(params.length, call);
  self.id = id;
  self.handle = name;
  return self;
}
`;

const RUST_CORE = `
fn next(st: &mut u32) -> u32 {
    let mut x = *st;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *st = if x == 0 { 1 } else { x };
    *st
}
fn mix_seed(a: u32, b: u32) -> u32 {
    let mut x = (a ^ 0x9e3779b9).wrapping_mul(0x85ebca6b) ^ b.wrapping_add(1).wrapping_mul(0xc2b2ae35);
    x = (x ^ (x >> 16)).wrapping_mul(0x7feb352d);
    let y = x ^ (x >> 15);
    if y == 0 { 1 } else { y }
}
fn fnv(mut h: u64, text: &str) -> u64 {
    for &b in text.as_bytes() { h = (h ^ (b as u64)).wrapping_mul(0x100000001b3); }
    (h ^ 10u64).wrapping_mul(0x100000001b3)
}
const F32_E: &[u32] = &[${F32_EDGES.map((x) => `${x}u32`).join(", ")}];
const U32_E: &[u32] = &[${U32_EDGES.map((x) => `${x}u32`).join(", ")}];
const NAT_E: &[u64] = &[${NAT_EDGES.map((x) => `${x}u64`).join(", ")}];
const CHR_E: &[u32] = &[${CHAR_EDGES.map((x) => `${x}u32`).join(", ")}];
const STR_E: &[&str] = &[${STR_EDGES.map((s) => JSON.stringify(s)).join(", ")}];
fn g_bool(st: &mut u32) -> bool { (next(st) & 1) == 1 }
fn g_nat(st: &mut u32) -> u64 { let k = next(st); if (k & 3) == 0 { NAT_E[((k >> 2) as usize) % NAT_E.len()] } else { ((k >> 2) % 41) as u64 } }
fn g_u32(st: &mut u32) -> u32 { let k = next(st); if (k & 3) == 0 { U32_E[((k >> 2) as usize) % U32_E.len()] } else { next(st) } }
fn g_f32(st: &mut u32) -> f32 { let k = next(st); f32::from_bits(if (k & 3) != 0 { F32_E[((k >> 2) as usize) % F32_E.len()] } else { next(st) }) }
fn g_char(st: &mut u32) -> u32 { CHR_E[(next(st) as usize) % CHR_E.len()] }
fn show_f32(x: &f32) -> String { if x.is_nan() { "nan".to_string() } else { x.to_bits().to_string() } }
fn show_char(x: u32) -> String { char::from_u32(x).map_or(0xFFFD, |c| c as u32).to_string() }
`;

function wordWidth(term: unknown): number | undefined {
  if (typeof term !== "object" || term === null) return;
  const { $, f, x } = term as { $?: string; f?: { $: string; k?: string }; x?: LTerm };
  if ($ === "App" && f?.$ === "Ref" && f.k === "Word") {
    let n = 0;
    let cur = x;
    for (; cur?.$ === "Ctr" && cur.k === "Succ"; cur = cur.x[0]) n++;
    return cur?.$ === "Ctr" && cur.k === "Zero" ? n : undefined;
  }
  for (const child of Object.values(term)) {
    const found = wordWidth(child);
    if (found !== undefined) return found;
  }
}

const stepOf = (adt: IrAdt, ir: IrModule): string => {
  const step = adt.given?.start && ir.defByName.get(adt.given.start)?.returnType;
  return step && step.kind === "Adt" ? step.name : "";
};
const stepTypes = (ir: IrModule) => ir.adts.filter((a) => a.fullName === "IO.OP");

interface Sample { readonly js: string; readonly rust: string }

function hostAnswers(type: IrType, ir: IrModule, depth = 2): Sample[] {
  switch (type.kind) {
    case "Bool": return [{ js: "false", rust: "false" }, { js: "true", rust: "true" }];
    case "Nat": return [0, 1, 2, 5].map((n) => ({ js: `${n}`, rust: `${n}u64` }));
    case "U32": return [0, 1, 7, 42, 0xffffffff].map((n) => ({ js: `${n}`, rust: `${n}u32` }));
    case "F32": return [0, 0x3f800000, 0xc0200000].map((b) => ({ js: `f32(${b})`, rust: `f32::from_bits(${b}u32)` }));
    case "Char": return ["a", "🦀", "𐐷"].map((c) => ({ js: JSON.stringify(c), rust: `${c.codePointAt(0)}u32` }));
    case "Adt": {
      const adt = ir.adtByName.get(type.name)!;
      if (adt.fullName === "String") {
        const [nil, cons] = adt.ctors.map((c) => `${adt.shortName}::${c.shortName}`);
        return ["", "🦀", "ok"].map((s) => ({
          js: JSON.stringify(s),
          rust: [...s].reduceRight((t, c) => `${cons}(${c.codePointAt(0)}u32, Box::new(${t}))`, nil!),
        }));
      }
      if (adt.handle) return [1, 2].map((id) => ({
        js: adt.given ? `given("${adt.shortName}", ${id})` : `{handle: "${adt.shortName}", id: ${id}}`,
        rust: adt.kind === "enum" ? `${adt.shortName}::${adt.ctors[0]!.shortName}(${id}u64)` : `${adt.shortName} { id: ${id}u64 }`,
      }));
      return adt.ctors.flatMap((c) => {
        if (depth <= 0 && c.fields.some((f) => childField(adt, f, ir.trees))) return [];
        const fs = c.fields.map((f) => hostAnswers(f.type, ir, depth - 1));
        if (fs.some((xs) => xs.length === 0)) return [];
        const count = Math.min(3, Math.max(1, ...fs.map((xs) => xs.length)));
        return Array.from({ length: count }, (_, i) => {
          const args = fs.map((xs, j) => xs[(i + j) % xs.length]!);
          const js = `{${[`$: ${JSON.stringify(tag(c.fullName))}`, ...args.map((a, j) => `${c.fields[j]!.name}: ${a.js}`)].join(", ")}}`;
          const boxed = args.map((a, j) => (childField(adt, c.fields[j]!, ir.trees) ? `Box::new(${a.rust})` : a.rust));
          const rust = adt.kind === "struct" ? `${adt.shortName} { ${boxed.map((a, j) => `${c.fields[j]!.rustName}: ${a}`).join(", ")} }`
            : boxed.length ? `${adt.shortName}::${c.shortName}(${boxed.join(", ")})` : `${adt.shortName}::${c.shortName}`;
          return { js, rust };
        });
      }).slice(0, 5);
    }
    default: return [];
  }
}

function shallowestCtor(adt: IrAdt, ir: IrModule): number {
  const height = (t: IrType, seen: readonly string[]): number => {
    if (t.kind !== "Adt") return 0;
    if (seen.includes(t.name)) return Infinity;
    return Math.min(...ir.adtByName.get(t.name)!.ctors.map((c) => 1 + Math.max(0, ...c.fields.map((f) => height(f.type, [...seen, t.name])))));
  };
  const hs = adt.ctors.map((c) => Math.max(0, ...c.fields.map((f) => height(f.type, [adt.shortName]))));
  return hs.indexOf(Math.min(...hs));
}

function jsGenExpr(t: IrType, ir: IrModule, width = 4): string {
  switch (t.kind) {
    case "Bool": return "gBool(st)";
    case "Nat": return "gNat(st)";
    case "U32": return "gU32(st)";
    case "F32": return "gF32(st)";
    case "Char": return "gChar(st)";
    case "Adt": {
      const adt = ir.adtByName.get(t.name)!;
      if (adt.fullName === "String") return "gStr(st)";
      if (adt.fullName === "Word") return `gWord(st, ${width})`;
      if (adt.fullName === "Array") return `gArr_${adt.shortName}(st)`;
      if (adt.handle) return adt.given ? `given("${adt.shortName}", (next(st) % 3) + 1)` : `{handle: "${adt.shortName}", id: (next(st) % 3) + 1}`;
      return `gAdt_${adt.shortName}(st, 3)`;
    }
    default: throw new Error(`unsupported gen type ${t.kind}`);
  }
}

function rustGenExpr(t: IrType, ir: IrModule, width = 4): string {
  switch (t.kind) {
    case "Bool": return "g_bool(st)";
    case "Nat": return "g_nat(st)";
    case "U32": return "g_u32(st)";
    case "F32": return "g_f32(st)";
    case "Char": return "g_char(st)";
    case "Adt": {
      const adt = ir.adtByName.get(t.name)!;
      if (adt.fullName === "String") return `g_str_${adt.shortName}(st)`;
      if (adt.fullName === "Word") return `g_word_${adt.shortName}(st, ${width})`;
      if (adt.fullName === "Array") return `g_arr_${adt.shortName}(st)`;
      if (adt.handle) return adt.kind === "enum"
        ? `${adt.shortName}::${adt.ctors[0]!.shortName}(((next(st) % 3) + 1) as u64)`
        : `${adt.shortName} { id: ((next(st) % 3) + 1) as u64 }`;
      return `g_adt_${adt.shortName}(st, 3)`;
    }
    default: throw new Error(`unsupported rust gen type ${t.kind}`);
  }
}

function emitJsGens(ir: IrModule): string {
  const out: string[] = [
    `function gWord(st, w) { let r = {$: "WNil"}; for (let i = 0; i < w; i++) r = {$: "WCon", head: gBool(st), tail: r}; return r; }`,
  ];
  for (const adt of ir.adts) {
    if (adt.fullName === "String" || adt.fullName === "Word" || adt.handle || adt.union || adt.empty || isProof(adt)) continue;
    if (adt.fullName === "Array") {
      const cell = adt.ctors[0]!.fields[0]!;
      out.push(`function gArr_${adt.shortName}(st) { const n = 1 << ((next(st) % 3) + 1); const a = []; for (let i = 0; i < n; i++) a.push(${jsGenExpr(cell.type, ir)}); return a; }`);
      continue;
    }
    const base = shallowestCtor(adt, ir);
    const makeCtor = (c: (typeof adt.ctors)[number], depthExpr: string) => {
      const fs = c.fields.map((f) => {
        const expr = f.type.kind === "Adt" && !["String", "Word", "Array"].includes(ir.adtByName.get(f.type.name)!.fullName) && !ir.adtByName.get(f.type.name)!.handle
          ? `gAdt_${f.type.name}(st, ${depthExpr})`
          : jsGenExpr(f.type, ir);
        return `${f.name}: ${expr}`;
      });
      return `{ $: ${JSON.stringify(tag(c.fullName))}${fs.length ? ", " + fs.join(", ") : ""} }`;
    };
    const cases = adt.ctors.map((c, i) => `case ${i}: return ${makeCtor(c, "Math.max(0, d - 1)")};`).join(" ");
    out.push(`function gAdt_${adt.shortName}(st, d) { const c = d === 0 ? ${base} : next(st) % ${adt.ctors.length}; switch (c) { ${cases} } }`);
  }
  return out.join("\n");
}

function emitRustGens(ir: IrModule, flat?: FlatArrays): string {
  const out: string[] = [];
  for (const adt of ir.adts) {
    if (adt.handle || adt.union || adt.empty || isProof(adt)) continue;
    if (adt.fullName === "String") {
      const [nil, cons] = adt.ctors.map((c) => `${adt.shortName}::${c.shortName}`);
      out.push(`fn g_str_${adt.shortName}(st: &mut u32) -> ${adt.shortName} {
    let k = next(st);
    let mut codes: std::vec::Vec<u32> = std::vec::Vec::new();
    if (k & 1) == 0 {
        for c in STR_E[((k >> 1) as usize) % STR_E.len()].chars() { codes.push(c as u32); }
    } else {
        let len = ((k >> 1) % 6) as usize;
        for _ in 0..len { codes.push(g_char(st)); }
    }
    let mut r = ${nil};
    for c in codes.into_iter().rev() { r = ${cons}(c, Box::new(r)); }
    r
}`);
      continue;
    }
    if (adt.fullName === "Word") {
      const [nil, cons] = adt.ctors.map((c) => `${adt.shortName}::${c.shortName}`);
      out.push(`fn g_word_${adt.shortName}(st: &mut u32, w: usize) -> ${adt.shortName} {
    let mut r = ${nil};
    for _ in 0..w { let b = g_bool(st); r = ${cons}(b, Box::new(r)); }
    r
}`);
      continue;
    }
    if (adt.fullName === "Array") {
      const [leaf, node] = adt.ctors;
      const cell = leaf!.fields[0]!;
      const item = cell.type.kind === "Adt" ? cell.type.name : cell.type.kind === "Nat" ? "u64" : cell.type.kind === "Bool" ? "bool" : cell.type.kind === "F32" ? "f32" : "u32";
      const [mkL, mkN] = flat?.has(adt.shortName)
        ? [`${adt.shortName}::leaf(x)`, `${adt.shortName}::node(a, b)`]
        : [`${adt.shortName}::${leaf!.shortName}(${childField(adt, cell, ir.trees) ? "Box::new(x)" : "x"})`,
           `${adt.shortName}::${node!.shortName}(Box::new(a), Box::new(b))`];
      out.push(`fn b2r_build_${adt.shortName}(xs: &[${item}]) -> ${adt.shortName} {
    if xs.len() == 1 { let x = xs[0].clone(); ${mkL} }
    else { let h = xs.len() / 2; let a = b2r_build_${adt.shortName}(&xs[..h]); let b = b2r_build_${adt.shortName}(&xs[h..]); ${mkN} }
}
fn g_arr_${adt.shortName}(st: &mut u32) -> ${adt.shortName} {
    let n = 1usize << ((next(st) % 3) + 1);
    let mut xs = std::vec::Vec::with_capacity(n);
    for _ in 0..n { xs.push(${rustGenExpr(cell.type, ir)}); }
    b2r_build_${adt.shortName}(&xs)
}`);
      continue;
    }
    const base = shallowestCtor(adt, ir);
    const makeCtor = (c: (typeof adt.ctors)[number], depthExpr: string) => {
      const lets = c.fields.map((f, i) => {
        const expr = f.type.kind === "Adt" && !["String", "Word", "Array"].includes(ir.adtByName.get(f.type.name)!.fullName) && !ir.adtByName.get(f.type.name)!.handle
          ? `g_adt_${f.type.name}(st, ${depthExpr})`
          : rustGenExpr(f.type, ir);
        const val = childField(adt, f, ir.trees) ? `Box::new(${expr})` : expr;
        return `let f${i} = ${val};`;
      }).join(" ");
      const body = adt.kind === "struct"
        ? `${adt.shortName} { ${c.fields.map((f, i) => `${f.rustName}: f${i}`).join(", ")} }`
        : c.fields.length ? `${adt.shortName}::${c.shortName}(${c.fields.map((_, i) => `f${i}`).join(", ")})`
        : `${adt.shortName}::${c.shortName}`;
      return `{ ${lets} ${body} }`;
    };
    const arms = adt.ctors.map((c, i) => `${i === adt.ctors.length - 1 ? "_" : `${i}`} => ${makeCtor(c, "d.saturating_sub(1)")}`).join(", ");
    out.push(`fn g_adt_${adt.shortName}(st: &mut u32, d: u32) -> ${adt.shortName} {
    let c = if d == 0 { ${base} } else { (next(st) as usize) % ${adt.ctors.length} };
    match c { ${arms} }
}`);
  }
  return out.join("\n");
}

function applications(adt: IrAdt, ir: IrModule) {
  const apply = adt.given?.apply && ir.defByName.get(adt.given.apply);
  if (!apply || !adt.given || adt.kind !== "enum") return;
  const inputs = adt.given.params.map((t) => hostAnswers(t, ir));
  const rows = Array.from({ length: Math.max(1, ...inputs.map((xs) => xs.length)) }, (_, i) =>
    inputs.map((xs, j) => xs[(i + j) % xs.length]!));
  const result = apply.returnType;
  const step = result.kind === "Adt" && ir.adtByName.get(result.name)?.fullName === "IO.OP" ? result.name : "";
  return { apply, rows, step };
}

const rustShow = (t: IrType, x: string): string =>
  t.kind === "Adt" ? `show_${t.name}(${x})` : t.kind === "F32" ? `show_f32(${x})` : t.kind === "Char" ? `show_char(*${x})` : `(${x}).to_string()`;

function rustPrinters(ir: IrModule, flat?: FlatArrays): string {
  return ir.adts.map((adt) => {
    const calls = applications(adt, ir);
    if (calls) {
      const own = adt.handle ? `${adt.shortName}::${adt.ctors[0]!.shortName}(id) => format!("${adt.shortName}({},)", id),` : "";
      const answers = calls.rows.map((row) => {
        const val = `kernel::${calls.apply.rustName}(${["other.clone()", ...row.map((v) => v.rust)].join(", ")})`;
        return calls.step ? `drive_${calls.step}(${val})` : rustShow(calls.apply.returnType, `&${val}`);
      });
      return `fn show_${adt.shortName}(x: &${adt.shortName}) -> String { match x { ${own} other => [${answers.join(", ")}].join("|") } }`;
    }
    if (adt.given?.program && adt.given.start && ir.defByName.has(adt.given.start) && adt.kind === "enum") {
      const own = adt.handle ? `${adt.shortName}::${adt.ctors[0]!.shortName}(id) => format!("${adt.shortName}({},)", id),` : "";
      const start = ir.defByName.get(adt.given.start)!.rustName;
      return `fn show_${adt.shortName}(x: &${adt.shortName}) -> String { match x { ${own} other => ["{".to_string(), drive_${stepOf(adt, ir)}(kernel::${start}(other.clone())), "}".to_string()].concat() } }`;
    }
    if (adt.empty) return `fn show_${adt.shortName}(x: &${adt.shortName}) -> String { match x.never {} }`;
    const arms = adt.ctors.map((c) => {
      const names = c.fields.map((_, i) => `f${i}`);
      const pat = adt.kind === "struct" ? `${adt.shortName} { ${c.fields.map((f, i) => `${f.rustName}: f${i}`).join(", ")} }`
        : names.length ? `${adt.shortName}::${c.shortName}(${names.join(", ")})` : `${adt.shortName}::${c.shortName}`;
      return `        ${pat} => ["${tag(c.fullName)}(".to_string()${c.fields.map((f, i) => `, ${rustShow(f.type, names[i]!)}, ",".to_string()`).join("")}, ")".to_string()].concat(),`;
    });
    if (flat?.has(adt.shortName) || flat?.isCells(adt.shortName)) arms.push(`        ${adt.shortName}::Flat(_) => show_${adt.shortName}(&x.clone().open()),`);
    return `fn show_${adt.shortName}(x: &${adt.shortName}) -> String { match x {\n${arms.join("\n")}\n} }`;
  }).join("\n");
}

function rustDrivers(ir: IrModule): string {
  const types = stepTypes(ir);
  if (!types.length) return "";
  const str = ir.adts.find((a) => a.fullName === "String")!;
  const cons = str.ctors.find((c) => c.fullName === "SCon")!;
  const helpers = `fn pick(text: &str, n: u64) -> u64 { let mut s = 0u64; for c in text.chars() { s = (s * 31 + c as u64) % 65521; } s % n }
fn text(t: &${str.shortName}) -> String {
    let (mut codes, mut rest) = (std::vec::Vec::new(), t);
    while let ${str.shortName}::${cons.shortName}(c, tail) = rest { codes.push(show_char(*c)); rest = tail; }
    ["[".to_string(), codes.join(","), "]".to_string()].concat()
}\n`;
  return helpers + types.map((step) => {
    const program: IrProgram | undefined = ir.programs?.find((p) => p.step === step.shortName);
    const arms = (program?.requests ?? []).map((r) => {
      const resume = ir.defByName.get(r.resume)!.rustName;
      if (r.action === ir.continueAction) return `            ${step.shortName}::${r.ctor}(v, next) => { step = kernel::${resume}(next, v); continue; }`;
      const fields = step.ctors.find((c) => c.shortName === r.ctor)!.fields.slice(0, -1);
      const answers = hostAnswers(r.answer, ir).map((v) => v.rust);
      const given = ir.adtByName.get(r.action)?.given;
      if (given?.io === false) {
        const txt = fields.slice(1).map((f, n) => `${rustShow(f.type, `&a${n + 1}`)}, ",".to_string()`).join(", ");
        return `            ${step.shortName}::${r.ctor}(${[...fields.map((_, n) => `a${n}`), "next"].join(", ")}) => {
                let asked = [${txt}].concat();
                let answer = match pick(&asked, ${answers.length}) { ${answers.map((a, n) => `${n === answers.length - 1 ? "_" : n} => ${a}`).join(", ")} };
                step = kernel::${resume}(next, answer); continue;
            }`;
      }
      return `            ${step.shortName}::${r.ctor}(${[...fields.map((_, n) => `a${n}`), "next"].join(", ")}) => {
                if count == ${STEPS} { seen.push("more".to_string()); return seen.join(" ; "); }
                seen.push(["${r.action}(".to_string()${fields.map((f, n) => `, ${rustShow(f.type, `&a${n}`)}, ",".to_string()`).join("")}, ")".to_string()].concat());
                let answer = match count % ${answers.length} { ${answers.map((a, n) => `${n === answers.length - 1 ? "_" : n} => ${a}`).join(", ")} };
                kernel::${resume}(next, answer)
            }`;
    });
    const [emit, halt, exit] = step.ctors;
    return `fn drive_${step.shortName}(mut step: ${step.shortName}) -> String {
    let (mut seen, mut count) = (std::vec::Vec::<String>::new(), 0);
    loop {
        step = match step {
            ${step.shortName}::${emit!.shortName}(v) => { seen.push(["Emit(".to_string(), ${rustShow(emit!.fields[0]!.type, "&v")}, ",)".to_string()].concat()); return seen.join(" ; "); }
            ${step.shortName}::${halt!.shortName}(code, msg) => { seen.push(["Halt(".to_string(), code.to_string(), ",".to_string(), text(&msg), ",)".to_string()].concat()); return seen.join(" ; "); }
            ${step.shortName}::${exit!.shortName}(code) => { seen.push(["Exit(".to_string(), code.to_string(), ",)".to_string()].concat()); return seen.join(" ; "); }
${arms.join("\n")}
        };
        count += 1;
    }
}\n`;
  }).join("");
}

function jsTable(ir: IrModule): string {
  return JSON.stringify(Object.fromEntries(ir.adts.map((adt) => [adt.shortName, {
    text: adt.fullName === "String",
    array: adt.fullName === "Array",
    handle: adt.handle === true,
    apply: !!adt.given?.apply,
    step: stepOf(adt, ir),
    proof: isProof(adt),
    ctors: Object.fromEntries(adt.ctors.map((c) => [tag(c.fullName), c.fields.map((f) => [f.name, f.type.kind, f.type.kind === "Adt" ? f.type.name : ""])])),
  }])));
}

function jsGivenAndSteps(ir: IrModule): string {
  const showOf = (t: IrType) => `(v) => show(TABLE, ${JSON.stringify([t.kind, t.kind === "Adt" ? t.name : ""])}, v)`;
  const gEntries = ir.adts.flatMap((adt) => {
    if (!adt.given) return [];
    const params = [...adt.given.params];
    const printers = adt.given.passed.flatMap((p) => p === "nothing" ? [] : [p === "proof" ? "null" : showOf(params.shift()!)]);
    const calls = applications(adt, ir);
    const obs = calls?.rows.map((row) => {
      const vals = [...row];
      const args = adt.given!.passed.flatMap((p) => p === "nothing" ? [] : [p === "proof" ? "null" : vals.shift()!.js]);
      const val = args.reduce((f, a) => `${f}(${a})`, "f");
      return adt.given!.io ? `drive(${val}, "${calls.step}")` : calls.step ? `"Emit(" + ${showOf(adt.given!.answer)}(${val}) + ",)"` : `${showOf(adt.given!.answer)}(${val})`;
    });
    return [`${adt.shortName}: { io: ${adt.given.io}, params: [${printers.join(", ")}], apply: (f) => [${obs?.join(", ") ?? ""}].join("|"), answers: [${hostAnswers(adt.given.answer, ir).map((v) => v.js).join(", ")}] }`];
  });
  const sEntries = stepTypes(ir).map((step) => {
    const reqs = ir.programs?.find((p) => p.step === step.shortName)?.requests ?? [];
    const byAction = Map.groupBy(reqs.filter((r) => r.action !== ir.continueAction), (r) => r.action);
    const body = [...byAction].map(([act, kinds]) => `"${act}": [${kinds.map((r) => {
      const args = step.ctors.find((c) => c.shortName === r.ctor)!.fields.slice(0, -1).map((f) => showOf(f.type));
      return `{ args: [${args.join(", ")}], answers: [${hostAnswers(r.answer, ir).map((v) => v.js).join(", ")}] }`;
    }).join(", ")}]`);
    return `${step.shortName}: { requests: { ${body.join(", ")} }, print: ${showOf(step.ctors[0]!.fields[0]!.type)} }`;
  });
  return `const TABLE = ${jsTable(ir)};\nconst GIVEN = { ${gEntries.join(", ")} };\nconst STEPS = { ${sEntries.join(", ")} };\n`;
}

async function runCmd(cmd: string[], cwd: string, timeout = 45_000): Promise<{ readonly ok: boolean; readonly out: string; readonly err: string }> {
  const p = Bun.spawn(cmd, { cwd, env: process.env, stdout: "pipe", stderr: "pipe", timeout });
  const [out, err] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text()]);
  return { ok: (await p.exited) === 0, out, err };
}

interface DigestRow { readonly ran: number; readonly stopped: number; readonly hash: string }
function parseDigests(text: string): Map<string, DigestRow> {
  const out = new Map<string, DigestRow>();
  for (const line of text.trim().split("\n")) {
    const parts = line.trim().split(/\s+/);
    if (parts.length === 4) out.set(parts[0]!, { ran: Number(parts[1]), stopped: Number(parts[2]), hash: parts[3]! });
  }
  return out;
}

const WASM_PRINT = `thread_local! { static OUT: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) }; }
macro_rules! println { ($($arg:tt)*) => { { let line = format!($($arg)*); OUT.with_borrow_mut(|out| { out.push_str(&line); out.push('\\n'); }) } } }
#[no_mangle] pub extern "C" fn b2r_run() -> usize { answers(); OUT.with_borrow(|out| out.len()) }
#[no_mangle] pub extern "C" fn b2r_text() -> *const u8 { OUT.with_borrow(|out| out.as_ptr()) }
`;
const WASM_RUN = `const { instance: { exports: wasm } } = await WebAssembly.instantiate(await Bun.file("index.wasm").arrayBuffer(), { b2r: { wants: () => 0, unfit: () => {}, bang: () => -1 } });
const length = wasm.b2r_run();
process.stdout.write(new Uint8Array(wasm.memory.buffer, wasm.b2r_text(), length));
`;
const GPU_RUN = `import kernels from "./wasm/kernels.js";
import { withGpu } from "./wasm/gpu.js";
const module = await WebAssembly.compile(await (await fetch(new URL("./index.wasm", import.meta.url))).arrayBuffer());
const attempt = (host) => {
  const words = (at, length) => new Uint32Array(wasm.memory.buffer, at >>> 0, length);
  const write = (values) => { const at = wasm.b2r_room(values.length); words(at, values.length).set(values); return values.length; };
  const { exports: wasm } = new WebAssembly.Instance(module, { b2r: { wants: host.wants, unfit: host.unfit,
    bang: (kernel, args, n, heap, m) => host.bang(kernel, words(args, n).slice(), words(heap, m).slice(), write) } });
  const length = wasm.b2r_run();
  return new TextDecoder().decode(new Uint8Array(wasm.memory.buffer, wasm.b2r_text(), length).slice());
};
const run = async (options) => { const ran = []; const out = await withGpu(attempt, kernels, { ...options, report: (r) => ran.push(r) }); return { out, ran }; };
export default { alone: attempt({ wants: () => 0, unfit: () => {}, bang: () => -1 }), exact: await run({}), approximate: await run({ approximate: true }) };
`;

interface Finding {
  readonly batchId: number;
  readonly seed: number;
  readonly family: Family;
  readonly entry: string;
  readonly stage: "bend" | "translate" | "rustc" | "wasm-build" | "native" | "wasm" | "wasm-host" | "gpu" | "read-back" | "antt";
  readonly detail: string;
  readonly source: string;
}

interface BatchStats {
  programs: number;
  answersNative: number;
  answersWasm: number;
  answersHost: number;
  answersGpu: number;
  gpuDispatches: number;
  readBackChecked: number;
  anttModules: number;
  findings: Finding[];
  anttItem?: BatchModule;
  gpuDir?: string;
}

async function runBatch(
  batchId: number,
  programs: readonly GenProgram[],
  inputs: number,
  root: string,
  opts: { readonly gpu: boolean; readonly readBack: boolean; readonly antt: boolean },
): Promise<BatchStats> {
  const stats: BatchStats = {
    programs: programs.length, answersNative: 0, answersWasm: 0, answersHost: 0,
    answersGpu: 0, gpuDispatches: 0, readBackChecked: 0, anttModules: 0, findings: [],
  };
  const at = join(root, `b${batchId}`);
  mkdirSync(at, { recursive: true });
  const kernelPath = join(at, "batch.bend");
  const source = `import Base\n\n${programs.map((p) => p.decls).join("\n\n")}\n`;
  writeFileSync(kernelPath, source);

  let bundle: Awaited<ReturnType<typeof loadVerifiedBendBundle>>;
  let ir: IrModule;
  let crateFiles: readonly { readonly relPath: string; readonly content: string }[];
  let mod: WasmModule;
  let flat: FlatArrays | undefined;
  try {
    bundle = await loadVerifiedBendBundle({ compilerLockPath: lock, kernelPath, structural: true });
  } catch (e) {
    stats.findings.push({ batchId, seed: programs[0]!.seed, family: programs[0]!.family, entry: "batch", stage: "bend", detail: String(e).slice(0, 400), source });
    return stats;
  }
  try {
    ir = extractIrModule(bundle, { structural: true });
    crateFiles = emitRattleCrate(bundle, ir, { crateName: `fuzz_${batchId}` }).files;
    const kernelRt = crateFiles.find((f) => f.relPath === "src/kernel.rt")!.content;
    mod = wasmModule(bundle, ir, kernelRt);
    flat = flatArrays(bundle, ir);
  } catch (e) {
    stats.findings.push({ batchId, seed: programs[0]!.seed, family: programs[0]!.family, entry: "batch", stage: "translate", detail: String(e).slice(0, 400), source });
    return stats;
  }

  if (opts.antt) {
    const specContent = crateFiles.find((f) => f.relPath === "specs/Lib.antt")!.content;
    stats.anttItem = { id: `b${batchId}`, specContent, verifyContent: `pub ok : RattleGenerated.Prelude.Bool\nok = RattleGenerated.Prelude.true\n` };
  }

  if (opts.readBack) {
    const crateDir = join(at, "crate");
    for (const f of crateFiles) {
      const p = join(crateDir, f.relPath);
      mkdirSync(join(p, ".."), { recursive: true });
      writeFileSync(p, f.content);
    }
    const rb = await runCmd(["bun", resolve(import.meta.dir, "../checker/roundtrip.ts"), "--kernel", kernelPath, "--out", crateDir], at, 90_000);
    if (!rb.ok || /unread=[1-9]/.test(rb.out)) {
      stats.findings.push({ batchId, seed: programs[0]!.seed, family: programs[0]!.family, entry: "batch", stage: "read-back", detail: `${rb.out}\n${rb.err}`.trim().slice(0, 500), source });
    } else {
      stats.readBackChecked += programs.length;
    }
  }

  // Prepare per-entry metadata and IO starter wrappers for Bend oracle.
  const entries: {
    readonly p: GenProgram; readonly def: IrDef; readonly n: number;
    readonly arity: number; readonly proofs: boolean[]; readonly widths: (number | undefined)[];
    readonly isProgram: boolean; readonly step?: IrAdt; readonly exported: boolean;
  }[] = [];
  const oracleExtra: string[] = [];
  for (const p of programs) {
    const def = ir.defByName.get(p.entry);
    if (!def) continue;
    const tld = bundle.book.tlds[`${qualifyPrefix(bundle.kernelNamespace)}${p.entry}`];
    if (tld?.$ !== "Def") continue;
    const { arity, proofs, live, result } = hostCall(bundle, tld);
    const { head, args } = unapply(result);
    const isProgram = head.$ === "Ref" && head.k === "IO";
    const isStep = result.$ === "ADT" && result.k === "IO.OP";
    const widths = live.filter((_, i) => !proofs[i]).map((b) => wordWidth(b.A));
    const retAdt = def.returnType.kind === "Adt" ? ir.adtByName.get(def.returnType.name) : undefined;
    const step = retAdt?.fullName === "IO.OP" && !isStep ? retAdt : undefined;
    const rawN = Math.max(8, Math.round(inputs * p.inputsScale));
    const n = p.family === "gpu" ? Math.min(rawN, 24) : rawN;
    if (isProgram) {
      const ansType = bundle.bend.term_show(args[0]!);
      const m = new RegExp(`^def ${p.entry}\\((.*)\\) *-> *IO\\((.+)\\):`, "m").exec(p.decls);
      const params = m?.[1] ?? "";
      const pNames = params ? params.split(",").map((s) => /^\s*[-+]?(\w+)/.exec(s)![1]!) : [];
      oracleExtra.push(`def start_${p.entry}(${["b2r_n: Nat", ...(params ? [params] : [])].join(", ")}) -> IO.OP<(${ansType})>:\n  ${p.entry}(${[...pNames, ansType, "(b2r_x => Emit{b2r_x})"].join(", ")})`);
    }
    entries.push({ p, def, n, arity, proofs, widths, isProgram, step, exported: mod.exported.includes(p.entry) && !isProgram });
  }
  const oracleBend = join(at, "oracle.bend");
  writeFileSync(oracleBend, `${source}\n${oracleExtra.join("\n\n")}\n`);

  // Build Bend JS runner & optional WASM JS-host runner.
  const makeJsRunner = (target: string, onlyExported: boolean, traceEntry?: string) => {
    const lines = entries.filter((e) => !onlyExported || e.exported).map((e) => {
      const argExprs = e.def.params.map((par, j) => jsGenExpr(par.type, ir, e.widths[j] ?? 4));
      const argVars = e.def.params.map((_, j) => `a${j}`);
      let vIdx = 0;
      const callArgs = e.proofs.map((pr) => (pr ? "null" : argVars[vIdx++]!));
      const callExpr = e.isProgram
        ? `K.start_${e.p.entry}(${["0", ...callArgs].join(", ")})`
        : `K.${e.p.entry}(${callArgs.slice(0, e.arity).join(", ")})${callArgs.slice(e.arity).map((a) => `(${a})`).join("")}`;
      const showExpr = e.step
        ? (e.isProgram ? `drive(res, "${e.step.shortName}")` : `"Emit(" + show(TABLE, ${JSON.stringify([e.step.ctors[0]!.fields[0]!.type.kind, e.step.ctors[0]!.fields[0]!.type.kind === "Adt" ? e.step.ctors[0]!.fields[0]!.type.name : ""])}, res) + ",)"`)
        : `show(TABLE, ${JSON.stringify([e.def.returnType.kind, e.def.returnType.kind === "Adt" ? e.def.returnType.name : ""])}, res)`;
      const loopN = onlyExported ? Math.min(e.n, 128) : e.n;
      const trace = traceEntry === e.p.entry;
      return `{
  let h = 0xcbf29ce484222325n, ran = 0, stopped = 0;
  for (let i = 0; i < ${loopN}; i++) {
    const st = { s: mixSeed(${e.p.seed}, i) };
    ${argExprs.map((ex, j) => `const a${j} = ${ex};`).join(" ")}
    try {
      const res = ${callExpr};
      const txt = ${showExpr};
      ${trace ? `console.log(i + " " + txt);` : `h = fnv(h, txt); ran++;`}
    } catch (err) {
      const msg = String(err?.message ?? err);
      if (msg.startsWith("bend: ")) { stopped++; ${trace ? `console.log(i + " STOPPED");` : ""} }
      else throw err;
    }
  }
  ${trace ? "" : `console.log("${e.p.entry} " + ran + " " + stopped + " " + h.toString(16).padStart(16, "0"));`}
}`;
    });
    return `import K from ${JSON.stringify(target)};\n${JS_CORE}${jsGivenAndSteps(ir)}${emitJsGens(ir)}\n${lines.join("\n")}\n`;
  };

  writeFileSync(join(at, "oracle.mjs"), makeJsRunner("./oracle.bend", false));

  // Build native Rust & WebAssembly harness sharing identical Rust generator/printer code.
  const kernelRt = crateFiles.find((f) => f.relPath === "src/kernel.rt")!.content;
  const uses = ir.adts.length ? "use kernel::*;\n" : "";
  const makeRustAnswers = (traceEntry?: string) => entries.map((e) => {
    const argExprs = e.def.params.map((par, j) => rustGenExpr(par.type, ir, e.widths[j] ?? 4));
    const call = `kernel::${e.def.rustName}(${e.def.params.map((_, j) => `a${j}`).join(", ")})`;
    const show = e.step ? `drive_${e.step.shortName}(res)`
      : e.def.returnType.kind === "Adt" ? `show_${e.def.returnType.name}(&res)`
      : e.def.returnType.kind === "F32" ? `show_f32(&res)`
      : e.def.returnType.kind === "Char" ? `show_char(res)`
      : `res.to_string()`;
    const trace = traceEntry === e.p.entry;
    return `    {
        let mut h: u64 = 0xcbf29ce484222325;
        for i in 0u32..${e.n}u32 {
            let st = &mut mix_seed(${e.p.seed}u32, i);
            ${argExprs.map((ex, j) => `let a${j} = ${ex};`).join(" ")}
            let res = ${call};
            let txt = ${show};
            ${trace ? `println!("{} {}", i, txt);` : `h = fnv(h, &txt);`}
        }
        ${trace ? "" : `println!("${e.p.entry} ${e.n} 0 {:016x}", h);`}
    }`;
  }).join("\n");

  writeFileSync(join(at, "kernel_native.rs"), plainRust(kernelRt));
  const nativeMain = (traceEntry?: string) => `#![allow(warnings)]\n#[path = "kernel_native.rs"]\npub mod kernel;\n${uses}${RUST_CORE}${emitRustGens(ir)}\n${rustPrinters(ir)}\n${rustDrivers(ir)}\nfn main() { std::thread::Builder::new().stack_size(1 << 28).spawn(answers).unwrap().join().unwrap(); }\nfn answers() {\n${makeRustAnswers(traceEntry)}\n}\n`;
  writeFileSync(join(at, "native.rs"), nativeMain());

  // Write wasm/ crate + wasm harness.
  mkdirSync(join(at, "wasm"), { recursive: true });
  for (const f of mod.files) writeFileSync(join(at, f.relPath), f.content);
  const wasmRoot = mod.files.find((f) => f.relPath === "wasm/lib.rs")!.content;
  writeFileSync(join(at, "kernel.rs"), mod.files.find((f) => f.relPath === "wasm/kernel.rs")!.content);
  writeFileSync(join(at, "main.rs"), `${wasmRoot}\nmod printed {\nuse super::kernel;\n${uses}${RUST_CORE}${emitRustGens(ir, flat)}\n${rustPrinters(ir, flat)}\n${rustDrivers(ir)}\n${WASM_PRINT}\nfn answers() {\n${makeRustAnswers()}\n}\n}\n`);
  writeFileSync(join(at, "run.mjs"), WASM_RUN);
  if (opts.gpu && mod.kernels.length > 0) writeFileSync(join(at, "gpu.mjs"), GPU_RUN);

  // Run Bend JS, native rustc, and wasm32 builds in parallel!
  const [bendRes, nativeBuild, wasmBuild] = await Promise.all([
    runCmd(["bun", "--preload", join(compilerDir, "bend2/main.ts"), "oracle.mjs"], at, 120_000),
    runCmd(["rustc", "--edition=2021", "-Copt-level=1", "native.rs", "-o", "native_bin"], at, 120_000),
    buildWasm(at, "main.rs").then(() => ({ ok: true, err: "" }), (e) => ({ ok: false, err: String(e) })),
  ]);

  if (!bendRes.ok) {
    stats.findings.push({ batchId, seed: programs[0]!.seed, family: programs[0]!.family, entry: "batch", stage: "bend", detail: bendRes.err.slice(0, 400), source });
    return stats;
  }
  const bendMap = parseDigests(bendRes.out);

  if (!nativeBuild.ok) {
    stats.findings.push({ batchId, seed: programs[0]!.seed, family: programs[0]!.family, entry: "batch", stage: "rustc", detail: nativeBuild.err.slice(0, 500), source });
  }
  if (!wasmBuild.ok) {
    stats.findings.push({ batchId, seed: programs[0]!.seed, family: programs[0]!.family, entry: "batch", stage: "wasm-build", detail: wasmBuild.err.slice(0, 500), source });
  }

  const [nativeRun, wasmRun] = await Promise.all([
    nativeBuild.ok ? runCmd(["./native_bin"], at, 120_000) : Promise.resolve({ ok: false, out: "", err: "" }),
    wasmBuild.ok ? runCmd(["bun", "run.mjs"], at, 120_000) : Promise.resolve({ ok: false, out: "", err: "" }),
  ]);

  const nativeMap = nativeRun.ok ? parseDigests(nativeRun.out) : new Map<string, DigestRow>();
  const wasmMap = wasmRun.ok ? parseDigests(wasmRun.out) : new Map<string, DigestRow>();
  if (nativeBuild.ok && !nativeRun.ok) {
    stats.findings.push({ batchId, seed: programs[0]!.seed, family: programs[0]!.family, entry: "batch", stage: "native", detail: nativeRun.err.slice(0, 400), source });
  }
  if (wasmBuild.ok && !wasmRun.ok) {
    stats.findings.push({ batchId, seed: programs[0]!.seed, family: programs[0]!.family, entry: "batch", stage: "wasm", detail: wasmRun.err.slice(0, 400), source });
  }

  // Compare digests; pinpoint exact input index on any mismatch!
  const pinpoint = async (e: (typeof entries)[number], stage: "native" | "wasm", bRow: DigestRow, rRow: DigestRow) => {
    writeFileSync(join(at, `trace_${e.p.entry}.mjs`), makeJsRunner("./oracle.bend", false, e.p.entry));
    writeFileSync(join(at, `trace_${e.p.entry}.rs`), nativeMain(e.p.entry));
    const [tb, trBuild] = await Promise.all([
      runCmd(["bun", "--preload", join(compilerDir, "bend2/main.ts"), `trace_${e.p.entry}.mjs`], at, 30_000),
      runCmd(["rustc", "--edition=2021", "-Copt-level=0", `trace_${e.p.entry}.rs`, "-o", `trace_${e.p.entry}`], at, 30_000),
    ]);
    let detail = `digest mismatch: bend=${bRow.hash} (stopped=${bRow.stopped}) ${stage}=${rRow.hash}`;
    if (tb.ok && trBuild.ok) {
      const tr = await runCmd([`./trace_${e.p.entry}`], at, 30_000);
      if (tr.ok) {
        const bLines = tb.out.trim().split("\n");
        const rLines = tr.out.trim().split("\n");
        for (let i = 0; i < Math.min(bLines.length, rLines.length); i++) {
          if (bLines[i]!.endsWith(" STOPPED")) continue;
          if (bLines[i] !== rLines[i]) {
            detail = `input #${i}: Bend=${bLines[i]} | ${stage}=${rLines[i]}`;
            break;
          }
        }
        // If all non-stopped inputs matched, Bend stopped on some inputs -> not a real disagreement!
        if (bRow.stopped > 0 && detail.startsWith("digest mismatch:")) return;
      }
    }
    stats.findings.push({ batchId, seed: e.p.seed, family: e.p.family, entry: e.p.entry, stage, detail, source: e.p.decls });
  };

  for (const e of entries) {
    const bRow = bendMap.get(e.p.entry);
    const nRow = nativeMap.get(e.p.entry);
    const wRow = wasmMap.get(e.p.entry);
    if (!bRow) continue;
    if (nRow) {
      stats.answersNative += bRow.ran;
      if (bRow.hash !== nRow.hash || bRow.stopped > 0) await pinpoint(e, "native", bRow, nRow);
    }
    if (wRow) {
      stats.answersWasm += bRow.ran;
      if (nRow && wRow.hash !== nRow.hash) {
        stats.findings.push({ batchId, seed: e.p.seed, family: e.p.family, entry: e.p.entry, stage: "wasm", detail: `wasm=${wRow.hash} != native=${nRow.hash}`, source: e.p.decls });
      } else if (!nRow && bRow.hash !== wRow.hash) {
        await pinpoint(e, "wasm", bRow, wRow);
      }
    }
  }

  // Also test the exported WebAssembly JS host interface (`wasm/index.js`)!
  const hostEntries = entries.filter((e) => e.exported);
  if (hostEntries.length > 0) {
    try {
      await buildWasm(join(at, "wasm"), "lib.rs");
      writeFileSync(join(at, "host_bend.mjs"), makeJsRunner("./oracle.bend", true));
      writeFileSync(join(at, "host_wasm.mjs"), makeJsRunner("./wasm/index.js", true));
      const [hb, hw] = await Promise.all([
        runCmd(["bun", "--preload", join(compilerDir, "bend2/main.ts"), "host_bend.mjs"], at, 30_000),
        runCmd(["bun", "host_wasm.mjs"], at, 30_000),
      ]);
      if (!hw.ok) {
        stats.findings.push({ batchId, seed: programs[0]!.seed, family: programs[0]!.family, entry: "wasm-host", stage: "wasm-host", detail: hw.err.slice(0, 400), source });
      } else if (hb.ok) {
        const hbMap = parseDigests(hb.out);
        const hwMap = parseDigests(hw.out);
        for (const e of hostEntries) {
          const br = hbMap.get(e.p.entry);
          const wr = hwMap.get(e.p.entry);
          if (!br || !wr) continue;
          stats.answersHost += br.ran;
          if (br.stopped === 0 && br.hash !== wr.hash) {
            stats.findings.push({ batchId, seed: e.p.seed, family: e.p.family, entry: e.p.entry, stage: "wasm-host", detail: `wasm/index.js digest ${wr.hash} != Bend ${br.hash}`, source: e.p.decls });
          }
        }
      }
    } catch (e) {
      stats.findings.push({ batchId, seed: programs[0]!.seed, family: programs[0]!.family, entry: "wasm-host", stage: "wasm-build", detail: String(e).slice(0, 400), source });
    }
  }

  if (opts.gpu && mod.kernels.length > 0 && wasmBuild.ok) stats.gpuDir = `b${batchId}`;
  return stats;
}

if (import.meta.main) {
  const { values } = parseArgs({
    options: {
      seed: { type: "string", default: "1" },
      programs: { type: "string", default: "130" },
      inputs: { type: "string", default: "256" },
      batch: { type: "string", default: "16" },
      families: { type: "string" },
      jobs: { type: "string" },
      gpu: { type: "boolean", default: false },
      "read-back": { type: "boolean", default: false },
      antt: { type: "boolean", default: false },
      keep: { type: "boolean", default: false },
    },
  });
  const seed = Number(values.seed);
  const totalPrograms = Number(values.programs);
  const inputs = Number(values.inputs);
  const batchSize = Math.max(1, Number(values.batch));
  const jobs = Math.min(6, Math.max(1, values.jobs ? Number(values.jobs) : Math.min(4, Math.max(1, cpus().length - 2))));
  const selected: Family[] = values.families
    ? values.families.split(",").map((s) => s.trim() as Family).filter((f) => FAMILIES.includes(f))
    : [...FAMILIES];
  const gpuOn = values.gpu === true;
  const activeFamilies = gpuOn ? selected : selected.filter((f) => f !== "gpu");

  // Generate deterministic batches: keep GPU (`!`) and shared-array (`Array.fork`)
  // programs in separate batches so `cells` rewriting does not mask other families.
  const general: GenProgram[] = [];
  const arrayProgs: GenProgram[] = [];
  const gpuProgs: GenProgram[] = [];
  for (let i = 0; i < totalPrograms; i++) {
    const fam = activeFamilies[i % activeFamilies.length]!;
    const p = genProgram(i, mix(seed, i), fam);
    (fam === "gpu" ? gpuProgs : fam === "arrays" ? arrayProgs : general).push(p);
  }
  const batches: GenProgram[][] = [];
  for (let i = 0; i < general.length; i += batchSize) batches.push(general.slice(i, i + batchSize));
  for (let i = 0; i < arrayProgs.length; i += Math.min(batchSize, 10)) batches.push(arrayProgs.slice(i, i + Math.min(batchSize, 10)));
  for (let i = 0; i < gpuProgs.length; i += Math.min(batchSize, 6)) batches.push(gpuProgs.slice(i, i + Math.min(batchSize, 6)));

  const root = mkdtempSync(join(tmpdir(), "b2r-fuzz-"));
  const t0 = performance.now();
  try {
    const queue = batches.map((ps, id) => ({ id, ps }));
    const results: BatchStats[] = [];
    await Promise.all(Array.from({ length: jobs }, async () => {
      for (let item = queue.shift(); item; item = queue.shift()) {
        results.push(await runBatch(item.id, item.ps, inputs, root, { gpu: gpuOn, readBack: values["read-back"] === true, antt: values.antt === true }));
      }
    }));

    // Run all GPU batches in one shared headless Chrome SwiftShader browser session.
    const gpuBatches = results.filter((r) => r.gpuDir);
    if (gpuOn && gpuBatches.length > 0) {
      await withBrowser(async (page: Page) => {
        for (const r of gpuBatches) {
          const said = await page.evaluate(`import("/${r.gpuDir}/gpu.mjs").then((m) => JSON.stringify(m.default), (e) => JSON.stringify({ failure: String(e.cause ?? e) }))`);
          const ans = JSON.parse(String(said)) as { failure?: string; alone: string; exact: { out: string; ran: { where: string; dispatches?: number }[] }; approximate: { out: string; ran: { where: string; dispatches?: number }[] } };
          if (ans.failure) {
            r.findings.push({ batchId: Number(r.gpuDir!.slice(1)), seed, family: "gpu", entry: r.gpuDir!, stage: "gpu", detail: ans.failure, source: "" });
            continue;
          }
          const aloneMap = parseDigests(ans.alone);
          for (const row of aloneMap.values()) r.answersGpu += row.ran;
          r.gpuDispatches += ans.exact.ran.filter((x) => x.where === "gpu").reduce((s, x) => s + (x.dispatches ?? 1), 0);
          r.gpuDispatches += ans.approximate.ran.filter((x) => x.where === "gpu").reduce((s, x) => s + (x.dispatches ?? 1), 0);
          if (ans.exact.out !== ans.alone) {
            r.findings.push({ batchId: Number(r.gpuDir!.slice(1)), seed, family: "gpu", entry: r.gpuDir!, stage: "gpu", detail: `exact GPU differs from WASM: gpu=${ans.exact.out.trim()} wasm=${ans.alone.trim()}`, source: "" });
          }
        }
      }, root);
    }

    // Run batched AnTT spec checks when requested.
    if (values.antt) {
      const items = results.flatMap((r) => (r.anttItem ? [r.anttItem] : []));
      if (items.length > 0) {
        const antt = resolveAnTT();
        if (!antt) throw new Error("AnTT not found (run `bun run setup:antt` first)");
        const depsDir = resolve(root, "antt-deps");
        setupAnTTDeps(depsDir, antt);
        const res = await runAnTTBatch(depsDir, resolve(root, "antt-batch"), "fuzz_antt", items, antt, { jobs: Math.min(jobs, 4) });
        for (const r of results) {
          if (!r.anttItem) continue;
          const m = res.results.get(r.anttItem.id);
          if (m?.ok) r.anttModules++;
          else r.findings.push({ batchId: Number(r.anttItem.id.slice(1)), seed, family: "records", entry: r.anttItem.id, stage: "antt", detail: (m?.errors.join(" | ") ?? res.rawStderr).slice(0, 400), source: "" });
        }
      }
    }

    const findings = results.flatMap((r) => r.findings);
    const sum = (f: (r: BatchStats) => number) => results.reduce((a, r) => a + f(r), 0);
    const elapsed = ((performance.now() - t0) / 1000).toFixed(1);
    for (const f of findings) {
      console.log(`FINDING [${f.stage}] batch=${f.batchId} family=${f.family} entry=${f.entry} seed=${f.seed}: ${f.detail}`);
    }
    console.log(`FUZZ seed=${seed} programs=${sum((r) => r.programs)} batches=${batches.length} native_answers=${sum((r) => r.answersNative)} wasm_answers=${sum((r) => r.answersWasm)} host_answers=${sum((r) => r.answersHost)} gpu_answers=${sum((r) => r.answersGpu)} gpu_dispatches=${sum((r) => r.gpuDispatches)} readback=${sum((r) => r.readBackChecked)} antt=${sum((r) => r.anttModules)} findings=${findings.length} elapsed=${elapsed}s`);
    if (findings.length > 0) process.exitCode = 1;
  } finally {
    if (values.keep) console.log(`Kept workspace: ${root}`);
    else rmSync(root, { recursive: true, force: true });
  }
}
