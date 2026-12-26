import type { Expr } from "./antt.ts";
import type { Catalog } from "./catalog.ts";
import { select, type Value } from "./clauses.ts";
import { reject } from "./source.ts";
import { args, root } from "./types.ts";

export function literal(c: Catalog, term: Expr, used: Set<string>): Expr {
  let e = term;
  const seen = new Set<string>();
  while (e.head.startsWith("lit_") && !c.functions.has(e.head)) {
    if (seen.has(e.head)) reject("recursive literal");
    seen.add(e.head);
    const d = c.specs.defs.get(e.head) ?? reject(`missing literal ${e.head}`);
    if (d.clauses.length !== 1 || e.args.length + 1 !== d.types.length) reject(`malformed literal ${e.head}`);
    used.add(e.head);
    e = select(c, d, e.args);
  }
  return e;
}

export function sequence(c: Catalog, term: Expr, type: string, used: Set<string>) {
  if (type !== "String" && root(type) !== "List") return;
  const element = type === "String" ? "Char" : args(type).at(-1);
  if (!["U32", "Char", "Nat"].includes(element ?? "")) return;
  const values: number[] = [];
  let e = literal(c, term, used);
  while (c.byCtor.has(e.head)) {
    const key = c.variant(type, e.head).key;
    if (key === "Nil" || key === "SNil") {
      if (e.args.length) reject("non-empty nil");
      return values;
    }
    if ((key !== "Con" && key !== "SCon") || e.args.length !== 2) return;
    const n = e.args[0]!;
    if (n.args.length || !/^\d+$/.test(n.head)) return;
    if (Number(n.head) > 0xffffffff || values.length > 100_000) reject("literal out of range");
    values.push(Number(n.head));
    e = literal(c, e.args[1]!, used);
  }
}

export function displayLiteral(values: number[], type: string): string {
  if (type === "String") {
    if (values.some((n) => n < 0 || n > 0xffffffff || !Number.isInteger(n))) reject("literal out of range");
    if (values.some((n) => n > 0x10ffff || (n >= 0xd800 && n <= 0xdfff))) {
      return values.reduceRight((t, n) => `SCon{Chr{${n}}, ${t}}`, "SNil{}");
    }
    const chars = values.map((n) => {
      if (n < 32 || n > 126) return `\\u{${n.toString(16)}}`;
      return String.fromCodePoint(n).replace(/["\\]/g, "\\$&");
    });
    return `"${chars.join("")}"`;
  }
  const item = args(type).at(-1);
  return `[${values.map((n) => item === "Nat" ? `${n}n` : item === "Char" ? `Chr{${n}}` : `${n}`).join(", ")}]`;
}

export type Sample = { value: string; binders: Value[]; index?: number };
const binder = (text: string, type: string): Value => ({ text, type });

// At the first differing bit the entire remaining word is free. This covers
// the default, not just the finite set of positive rows in the spec.
function* words(rows: number[], name: string, prefix = 0, depth = 0): Generator<Sample> {
  if (depth === 32 && rows.length) {
    yield { value: String(prefix), binders: [], index: prefix };
  } else if (!rows.length) {
    let word = name;
    for (let i = depth - 1; i >= 0; i--) word = `WCon{${prefix >>> i & 1 ? "True" : "False"}{}, ${word}}`;
    yield { value: `U32{${word}}`, binders: [binder(name, `Word(${32 - depth}n)`)] };
  } else {
    for (const bit of [0, 1]) {
      yield* words(rows.filter((n) => (n >>> depth & 1) === bit), name, prefix + bit * 2 ** depth, depth + 1);
    }
  }
}

function* texts(rows: number[][], name: string, prefix: number[] = []): Generator<Sample> {
  const prepend = (x: string) => prefix.reduceRight((t, n) => `SCon{Chr{${n}}, ${t}}`, x);
  if (!rows.length) {
    yield { value: prepend(name), binders: [binder(name, "String")] };
    return;
  }
  yield { value: displayLiteral(prefix, "String"), binders: [], index: rows.findIndex((r) => !r.length) };
  const keys = [...new Set(rows.flatMap((r) => r.slice(0, 1)))];
  for (const w of words(keys, `${name}_bits`)) {
    const matches = w.index === undefined ? [] : rows.flatMap((r, i) => r[0] === w.index ? [i] : []);
    if (!matches.length) {
      yield { value: prepend(`SCon{Chr{${w.value}}, ${name}}`), binders: [...w.binders, binder(name, "String")] };
    } else {
      for (const s of texts(matches.map((i) => rows[i]!.slice(1)), name, [...prefix, w.index!])) {
        yield { ...s, index: s.index === undefined ? undefined : matches[s.index] };
      }
    }
  }
}

export function* partition(type: string, keys: number[][], name: string): Generator<Sample> {
  if (type === "String") { yield* texts(keys, name); return; }
  const ns = keys.map((key) => key[0]!);
  if (type === "U32") {
    for (const s of words(ns, name)) yield { ...s, index: s.index === undefined ? undefined : ns.indexOf(s.index) };
  } else if (type === "Nat") {
    const n = Math.max(...ns) + 1;
    if (n > 1024) reject("natural table too deep");
    for (let i = 0; i < n; i++) yield { value: `${i}n`, index: ns.indexOf(i), binders: [] };
    yield { value: `(${n}n+${name})`, binders: [binder(name, "Nat")] };
  } else reject(`not a literal domain: ${type}`);
}
