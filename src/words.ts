import type { LTerm } from "./loader.ts";
import { runtimeName } from "./names.ts";

// Base defines a U32 as the word of its 32 bits, and so an F32. The target
// holds both as machine numbers, so a program that builds one from bits, or
// takes it apart, needs these two functions. They are written as Bend terms
// and translated like any other definition.
type Quantity = Extract<LTerm, { $: "All" }>["q"];
const many: Quantity = { $: "Many" };
const ref = (k: string): LTerm => ({ $: "Ref", k });
const variable = (k: string, i: number): LTerm => ({ $: "Var", k, i });
const ctr = (k: string, ...x: LTerm[]): LTerm => ({ $: "Ctr", k, x });
const lam = (k: string, i: number, f: LTerm): LTerm => ({ $: "Lam", k, i, f });
const call = (f: LTerm, ...args: LTerm[]): LTerm => args.reduce<LTerm>((g, x) => ({ $: "App", f: g, x }), f);
const all = (k: string, i: number, A: LTerm, B: LTerm): LTerm => ({ $: "All", q: many, k, i, A, B });
export const match = (cases: readonly (readonly [string, LTerm])[]): LTerm =>
  cases.reduceRight<LTerm>((m, [k, h]) => ({ $: "Mat", k, h, m }), { $: "Efq" });

const bit = (value: boolean): LTerm => ctr(value ? "True" : "False");
/** A U32 or an F32 with these bits. */
export const bits32 = (type: "U32" | "F32", value: number): LTerm =>
  ctr(type, Array.from({ length: 32 }, (_, i) => bit(((value >>> i) & 1) === 1)).reduceRight<LTerm>((t, b) => ctr("WCon", b, t), ctr("WNil")));
const u32 = (value: number): LTerm => bits32("U32", value);
const width = Array.from({ length: 32 }).reduce<LTerm>((n) => ctr("Succ", n), ctr("Zero"));
const TO_WORD = runtimeName("U32.to_word");
const OF_WORD = runtimeName("U32.of_word");

const [n, x, p, b, t] = [variable("n", 0), variable("x", 1), variable("p", 2), variable("b", 3), variable("t", 4)];

export const WORD_DEFINITIONS: readonly { readonly name: string; readonly type: LTerm; readonly body: LTerm }[] = [
  {
    // match n: 0n -> WNil{}; 1n+p -> WCon{x & 1 == 1, U32.to_word(p, x >> 1)}
    name: TO_WORD,
    type: all("n", 0, ref("Nat"), all("x", 1, ref("U32"), call(ref("Word"), n))),
    body: lam("n", 0, lam("x", 1, call(match([
      ["Zero", ctr("WNil")],
      ["Succ", lam("p", 2, ctr("WCon", call(ref("U32.is_eq"), call(ref("U32.and"), x, u32(1)), u32(1)),
        call(ref(TO_WORD), p, call(ref("U32.shr"), x))))],
    ]), n))),
  },
  {
    // match n: 0n -> 0; 1n+p -> match x: WCon{b, t} -> b + 2 * U32.of_word(p, t)
    name: OF_WORD,
    type: all("n", 0, ref("Nat"), all("x", 1, call(ref("Word"), n), ref("U32"))),
    body: lam("n", 0, lam("x", 1, call(match([
      ["Zero", lam("x", 1, u32(0))],
      ["Succ", lam("p", 2, match([["WCon", lam("b", 3, lam("t", 4, call(ref("U32.add"),
        call(ref("Bool.pick"), ref("U32"), b, u32(1), u32(0)), call(ref("U32.shl"), call(ref(OF_WORD), p, t)))))]]))],
    ]), n, x))),
  },
];

/** `word` as a U32 or an F32. */
export const fromWord = (type: "U32" | "F32", word: LTerm): LTerm => {
  const value = call(ref(OF_WORD), width, word);
  return type === "U32" ? value : call(ref(runtimeName("F32.of_bits")), value);
};
/** The bits of a U32 or an F32. */
export const toWord = (type: "U32" | "F32", value: LTerm): LTerm =>
  call(ref(TO_WORD), width, type === "U32" ? value : call(ref("F32.bits"), value));
