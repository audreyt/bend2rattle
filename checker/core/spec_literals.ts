import type { Catalog } from "../catalog.ts";
import { FallbackReason, type DefAst } from "./spec_common.ts";

// Bend compares two Nat literal tokens directly, but converting one to Bin
// counts down from it. Prove bounded jumps between tokens instead. All large
// values in a file share one increasing chain; no allocation scales with an
// unchecked input value. A jump checks BOTH additions in Bend.
const STEP = 2_048;
const MAX_STEPS = 576;
const MAX_LITERAL = 1_048_576;
// The evaluator returns Big starting at the fifth decimal digit. Use the
// bridge there too: even a smaller Nat can exceed Bend's stack when decoded.
const UNARY_LIMIT = 9_999;

const BRIDGE = `def literal_step(+k: Nat, +n: Nat, +m: Nat, +a: B.Bin, +b: B.Bin, +c: B.Bin,
  ka: {B.bin_to_nat(a) == k : Nat}, nb: {B.bin_to_nat(b) == n : Nat},
  plus: {Nat.add(k, n) == m : Nat}, bits: {B.bin_add(a, b) == c : B.Bin}) -> {B.bin_to_nat(c) == m : Nat}:
  %bits : {B.bin_to_nat(_) == m : Nat}
  %plus : {B.bin_to_nat(B.bin_add(a, b)) == _ : Nat}
  %nb : {B.bin_to_nat(B.bin_add(a, b)) == Nat.add(k, _) : Nat}
  %ka : {B.bin_to_nat(B.bin_add(a, b)) == Nat.add(_, B.bin_to_nat(b)) : Nat}
  BL.bin_to_nat_add(a, b)

def literal_bits(+n: Nat, +b: B.Bin, h: {B.bin_to_nat(b) == n : Nat},
  canon: {B.bin_is_canon(b) == True{} : Bool}) -> {b == B.nat_to_bin(n) : B.Bin}:
  %h : {b == B.nat_to_bin(_) : B.Bin}
  sym(B.Bin, B.nat_to_bin(B.bin_to_nat(b)), b, BL.nat_to_bin_bin_to_nat(b, canon))
`;

// This is only a scheduling hint. Check the actual equations again below;
// neither an inferred value nor a source scan is a certificate.
export function expensiveLiterals(catalog: Catalog, defs: readonly DefAst[]): string[] {
  const { source } = catalog;
  const blocked: string[] = [];
  for (const { name, eqs } of defs) {
    const fn = catalog.functions.get(name);
    if (!fn || !eqs.some(e => /\b\d{7,}\b/.test(e.rawR))) continue;
    const decl = source.book.tlds[fn.key];
    if (decl?.$ !== "Def" || !decl.v) continue;
    const body = source.show(source.bend.term_lower(decl.v));
    for (const m of body.matchAll(literals)) {
      if (Number(m[2]) > MAX_LITERAL) {
        blocked.push(name);
        break;
      }
    }
  }
  return blocked;
}

const dec = (n: number) => `B.dec_to_bin("${n}")`;
const literals = /"(?:[^"\\]|\\.)*"|\bB\.nat_to_bin\((\d{5,})n\)|\b(\d{5,})n\b/g;

export class LiteralProofs {
  private readonly values = new Set<number>();

  include(right: string, name: string): void {
    for (const m of right.matchAll(literals)) {
      const n = Number(m[1] ?? m[2]);
      if (!(n > UNARY_LIMIT)) continue;
      if (n > MAX_LITERAL || (!this.values.has(n) && this.values.size >= MAX_STEPS)) {
        throw new FallbackReason(`large unary Nat literal in Bend source (${name})`);
      }
      this.values.add(n);
    }
  }

  emit(): string {
    if (!this.values.size) return "";
    const out = [BRIDGE, `def literal_0() -> {B.bin_to_nat(${dec(0)}) == 0n : Nat}:\n  {==}\n`];
    let previous = 0;
    let steps = 0;
    for (const value of [...this.values].sort((a, b) => a - b)) {
      while (previous < value) {
        if (++steps > MAX_STEPS) throw new FallbackReason("large Nat proof budget");
        const k = Math.min(value - previous, STEP);
        const n = previous + k;
        out.push(`def literal_${n}() -> {B.bin_to_nat(${dec(n)}) == ${n}n : Nat}:
  literal_step(${k}n, ${previous}n, ${n}n, ${dec(k)}, ${dec(previous)}, ${dec(n)}, {==}, literal_${previous}(), {==}, {==})
`);
        previous = n;
      }
      out.push(`def bits_${value}() -> {${dec(value)} == B.nat_to_bin(${value}n) : B.Bin}:
  literal_bits(${value}n, ${dec(value)}, literal_${value}(), {==})
`);
    }
    return out.join("\n");
  }
}

// Rewrite after lifting arithmetic. Boundary calls and constructor fields use
// the decoded Nat, while comparison and arithmetic nodes consume Bin directly.
export function rewriteLiterals(rhs: string, rewrite: (proof: string, context: string) => void): string {
  let from = 0;
  let prefix = "";
  let count = 0;
  for (const m of rhs.matchAll(literals)) {
    const n = Number(m[1] ?? m[2]);
    if (!(n > UNARY_LIMIT)) continue;
    if (++count > 32 || n > MAX_LITERAL) throw new FallbackReason("large Nat rewrite budget");
    prefix += rhs.slice(from, m.index);
    from = m.index + m[0].length;
    rewrite(`${m[1] ? "bits" : "literal"}_${n}()`, `${prefix}_${rhs.slice(from)}`);
    prefix += m[1] ? dec(n) : `B.bin_to_nat(${dec(n)})`;
  }
  return prefix + rhs.slice(from);
}
