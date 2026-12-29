// not Bend: b2r schedules bounded proof tables; Bend checks the proposed bits.
import { FallbackReason } from "./spec_common.ts";

// A scheduling pass, not an interpretation. Both syntax trees retain the
// original digits; Bend checks the meaning of every entry in law_nats().
const STEP = 2048;
const MAX = 1_048_576; // At most 512 full pages, as in the spec bridge.
const MAX_ENTRIES = 32; // Bound both generated evidence and lookup depth.

// Only for a word-only table. Guards have their own binary interpreter.
// Never splice an out-of-range token as a native literal. Even for those
// inputs propose the low word, so the *full* bit equality has to fail.
export function lawWordProofs(tokens: Iterable<string>) {
  const words = new Set<string>();
  for (const s of tokens) {
    if (!/^\d{1,10}$/.test(s)) throw new FallbackReason("word exceeds decimal proof width");
    words.add(s);
    if (words.size > MAX_ENTRIES) throw new FallbackReason("too many word literals in law table");
  }
  const entries = [...words].map(s => `law_word_entry("${s}", B.u32_from_bin(B.dec_to_bin("${s}")), {==})`);
  return `def law_words() -> List<&2, LawWord>:\n  [${entries.join(", ")}]\n`;
}

export function lawNumerals(bend: string, target: string): readonly number[] {
  const values = new Set<number>();
  for (const text of [bend, target]) {
    // Skip quoted text and identifiers (including embedded digits). Inspect
    // at most one digit past MAX's width, even for an enormous decimal token.
    for (const [, digits] of text.matchAll(/"(?:[^"\\]|\\.)*"|[A-Za-z_][\w.]*|(\d{1,8})/g)) {
      if (!digits) continue;
      const n = Number(digits); // The match is bounded to eight characters.
      if (digits.length > 7 || n > MAX) {
        throw new FallbackReason("large Nat in law exceeds literal proof budget");
      }
      if (n > 4000) values.add(n);
      if (values.size > MAX_ENTRIES) throw new FallbackReason("too many large Nat literals in law");
    }
  }
  return [...values];
}

export function lawNumeralProofs(batches: readonly (readonly number[])[]) {
  const values = new Set<number>();
  for (const batch of batches) for (const n of batch) {
    values.add(n);
    if (values.size > MAX_ENTRIES) throw new FallbackReason("too many large Nat literals in law batch");
  }
  const dec = (n: number) => `B.dec_to_bin("${n}")`;
  const proofs: string[] = [];
  if (values.size) {
    proofs.push(`def law_bits_0() -> LawBits<0n, B.BNil{}>:\n  LawBits{{==}}\n`);
    // Share every full page. A terminal offset costs one additional jump:
    // only k (<= STEP), never the full native Nat, is decoded by reduction.
    const jump = (from: number, to: number) => proofs.push(
      `def law_bits_${to}() -> LawBits<${to}n, ${dec(to)}>:\n` +
      `  law_jump(${dec(to - from)}, ${dec(from)}, ${dec(to)}, ${from}n, ${to}n, law_bits_${from}(), {==}, {==})\n`);
    const max = Math.max(...values);
    for (let n = STEP; n <= Math.min(max, MAX); n += STEP) jump(n - STEP, n);
    for (const n of values) if (n % STEP) jump(n - n % STEP, n);
  }
  const entries = [...values].map((n) => `law_entry("${n}", ${n}n, law_bits_${n}())`);
  proofs.push(`def law_nats() -> List<&2, LawNat>:\n  [${entries.join(", ")}]\n`);
  return {
    needsDecimal: entries.length > 0,
    source: proofs.join("\n"),
  };
}
