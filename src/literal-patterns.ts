import type { LTerm } from "./loader.ts";
import { bits32 } from "./words.ts";

type Row = { value: number; body: LTerm };
type Match = Extract<LTerm, { $: "Mat" }>;
type Variable = Extract<LTerm, { $: "Var" }>;

const ctor = (k: string, ...x: LTerm[]): LTerm => ({ $: "Ctr", k, x });

// The checker gives duplicated arms fresh names. Binding is by level.
function key(term: LTerm): string {
  return JSON.stringify(term, function (this: LTerm, name, value: unknown) {
    return name === "k" && (this.$ === "Lam" || this.$ === "Let" || this.$ === "Var") ? undefined : value;
  });
}

// A wildcard that uses the number gets it back as a constructor over the
// fields matched so far. Only replace the whole value, never a single bit.
function restore(body: LTerm, whole: LTerm, fields: readonly Variable[], self: Variable): LTerm | undefined {
  let usesField = false;
  const walk = (t: LTerm): LTerm => {
    if (sameConstructor(t, whole)) return self;
    if (t.$ === "Var" && fields.some((v) => v.i === t.i)) usesField = true;
    const map = (v: unknown): unknown => Array.isArray(v) ? v.map(map)
      : v && typeof v === "object" && "$" in v ? walk(v as LTerm) : v;
    return Object.fromEntries(Object.entries(t).map(([k, v]) => [k, map(v)])) as LTerm;
  };
  const result = walk(body);
  return usesField ? undefined : result;
}

// Each Zero is a hit at the current depth. A missing Zero and the final
// wildcard must give the same answer after putting back the Succ prefix.
function natCases(term: Match, self: Variable) {
  const rows: Row[] = [];
  let fallback: LTerm | undefined;
  let node: LTerm = term;
  for (let value = 0; ; value++) {
    let next: LTerm | undefined;
    let zero: LTerm | undefined;
    while (node.$ === "Mat") {
      if (node.k === "Zero") zero = node.h;
      else if (node.k === "Succ") next = node.h;
      else return;
      node = node.m;
    }
    if (zero) rows.push({ value, body: zero });
    if (!zero || !next) {
      if (node.$ !== "Lam") return;
      const rest: Variable = { $: "Var", k: node.k, i: node.i };
      let whole: LTerm = rest;
      for (let i = 0; i < value; i++) whole = ctor("Succ", whole);
      const body = restore(node.f, whole, [rest], self);
      if (!body || (fallback && key(fallback) !== key(body))) return;
      fallback = body;
    }
    if (!next) return value > 0 && fallback ? { rows, fallback } : undefined;
    // An arm binding a predecessor is structural recursion, not a table.
    if (next.$ !== "Mat") return;
    node = next;
  }
}

function sameConstructor(a: LTerm, b: LTerm): boolean {
  if (a.$ === "Var") return b.$ === "Var" && a.i === b.i;
  return a.$ === "Ctr" && b.$ === "Ctr" && a.k === b.k && a.x.length === b.x.length &&
    a.x.every((field, i) => sameConstructor(field, b.x[i]!));
}

// Bend expands a literal pattern before checking the function. Read the
// checked decision tree, low bit first. A partial word is not a literal.
function wordCases(term: Match, self: Variable) {
  const rows: Row[] = [];
  let fallback: LTerm | undefined;
  const walk = (word: LTerm, depth: number, value: number): boolean => {
    if (word.$ !== "Mat" || word.m.$ !== "Efq") return false;
    if (depth === 32) {
      if (word.k !== "WNil") return false;
      rows.push({ value, body: word.h });
      return true;
    }
    if (word.k !== "WCon") return false;
    let bit = word.h;
    let branches = 0;
    while (bit.$ === "Mat") {
      if (bit.k !== "True" && bit.k !== "False") return false;
      if (!walk(bit.h, depth + 1, value + (bit.k === "True" ? 2 ** depth : 0))) return false;
      branches++;
      bit = bit.m;
    }
    if (branches === 2) return true;
    if (branches !== 1 || bit.$ !== "Lam" || bit.f.$ !== "Lam") return false;
    const head: Variable = { $: "Var", k: bit.k, i: bit.i };
    const tail: Variable = { $: "Var", k: bit.f.k, i: bit.f.i };
    let whole = ctor("WCon", head, tail);
    for (let i = depth - 1; i >= 0; i--) whole = ctor("WCon", ctor((value >>> i) & 1 ? "True" : "False"), whole);
    const body = restore(bit.f.f, ctor(term.k, whole), [head, tail], self);
    if (!body) return false;
    fallback ??= body;
    return key(body) === key(fallback);
  };
  if (!walk(term.h, 0, 0) || !fallback) return;
  // Full paths are disjoint. Bend already settled overlapping cases.
  return { rows: rows.sort((a, b) => a.value - b.value), fallback };
}

// Recognize whole strings only. A case that binds the tail must still
// take the string apart, but its character can use a number comparison.
function textCases(term: Match, self: Variable) {
  const rows: { value: LTerm; body: LTerm }[] = [];
  let fallback: LTerm | undefined;
  const walk = (node: LTerm, prefix: number[]): boolean => {
    const build = (tail: LTerm) => prefix.reduceRight((t, h) => ctor("SCon", ctor("Chr", bits32("U32", h)), t), tail);
    const otherwise = (arm: LTerm, char?: Variable) => {
      if (arm.$ !== "Lam") return false;
      const t: Variable = { $: "Var", k: arm.k, i: arm.i };
      const rest = char ? ctor("SCon", ctor("Chr", char), t) : t;
      const body = restore(arm.f, build(rest), char ? [char, t] : [t], self);
      if (!body) return false;
      fallback ??= body;
      return key(body) === key(fallback);
    };
    let arm = node;
    let branches = 0;
    while (arm.$ === "Mat") {
      if (arm.k === "SNil") {
        if (prefix.some((c) => c > 0x10ffff || (c >= 0xd800 && c <= 0xdfff))) return false;
        rows.push({ value: { $: "Text", value: String.fromCodePoint(...prefix) }, body: arm.h });
      } else if (arm.k === "SCon" && arm.h.$ === "Mat" && arm.h.k === "Chr" &&
          arm.h.h.$ === "Mat" && arm.h.h.k === "U32") {
        const chars = wordCases(arm.h.h, self);
        if (!chars || !otherwise(chars.fallback, self)) return false;
        for (const { value, body } of chars.rows) {
          if (!walk(body, [...prefix, value])) return false;
        }
      } else return false;
      branches++;
      arm = arm.m;
    }
    return branches === 2 || (branches === 1 && otherwise(arm));
  };
  if (walk(term, []) && rows.some((r) => r.value.$ === "Text" && r.value.value) && fallback) return { rows, fallback };
}

export function literalCases(term: Match, self: Variable) {
  switch (term.k) {
    case "Zero":
    case "Succ": return natCases(term, self);
    case "U32":
    case "F32": return wordCases(term, self);
    case "SCon":
    case "SNil": return textCases(term, self);
    default: return;
  }
}
