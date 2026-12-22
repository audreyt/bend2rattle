import { reject } from "./source.ts";

export type Expr = { readonly head: string; readonly args: Expr[] };
export const expr = (head: string, ...args: Expr[]): Expr => ({ head, args });
export type Clause = { readonly patterns: Expr[]; readonly body: Expr };
export type Definition = { readonly name: string; readonly types: string[]; readonly clauses: Clause[] };
export type Data = Map<string, Map<string, string[]>>;
export type Specs = { readonly data: Data; readonly defs: Map<string, Definition>; readonly guards: Map<string, Definition> };

type Token = string | { readonly open: string; readonly items: Token[] };
function groups(text: string): Token[] {
  const tokens = text.replace(/--[^\n]*/g, "").match(/[\w.]+(?:-[a-zA-Z_]\w*)*|&&|\|\||\S/gu) ?? [];
  let at = 0;
  function group(end = ""): Token[] {
    const items: Token[] = [];
    while (at < tokens.length) {
      const t = tokens[at++]!;
      if (t === end) return items;
      if (t === ")" || t === "]") reject(`unexpected ${t}`);
      items.push(t === "(" || t === "[" ? { open: t, items: group(t === "(" ? ")" : "]") } : t);
    }
    if (end) reject(`missing ${end}`);
    return items;
  }
  return group();
}

const word = (t: Token | undefined) => typeof t === "string" && /^[\w.ℕ-]+$/u.test(t) ? t : reject("expected a name");
function atom(t: Token): Expr {
  if (typeof t === "string") return expr(word(t));
  if (t.open === "(") return expression(t.items);
  const values = t.items.filter((x, i) => i % 2 === 0 || (x !== "," && reject("bad list")));
  return expr("[]", ...values.map(atom));
}

function expression(ts: Token[]): Expr {
  const [h, x, y] = ts;
  if (!h) reject("missing expression");
  if (h === "let") {
    const eq = ts.indexOf("=");
    if (eq !== 2 && !(eq === 4 && y === ":")) reject("malformed let");
    let level = 0;
    for (let i = eq + 1; i < ts.length; i++) {
      if (ts[i] === "let") level++;
      if (ts[i] === "in" && level-- === 0) {
        return expr("let", expr(word(x)), expression(ts.slice(eq + 1, i)), expression(ts.slice(i + 1)));
      }
    }
    reject("let without in");
  }
  if (h === "elim") {
    if (!x || !y || typeof y === "string" || y.open !== "[" || ts.length !== 3) reject("bad elim");
    const arms: Expr[] = [];
    let start = 0;
    for (let i = 0; i <= y.items.length; i++) {
      if (i !== y.items.length && y.items[i] !== "|") continue;
      const arm = y.items.slice(start, i);
      start = i + 1;
      if (!i) continue;
      const arrow = arm.indexOf("↦");
      if (arrow < 1) reject("missing arm");
      arms.push(expr("arm", expression(arm.slice(0, arrow)), expression(arm.slice(arrow + 1))));
    }
    return expr("elim", atom(x), ...arms);
  }
  for (const ops of [["||"], ["&&"], ["+", "-"], ["*", "/", "%"], ["^"]]) {
    for (let i = ts.length - 1; i >= 0; i--) {
      const op = ts[i];
      if (typeof op === "string" && ops.includes(op)) return expr(op, expression(ts.slice(0, i)), expression(ts.slice(i + 1)));
    }
  }
  if (ts.length === 1) return atom(h);
  return expr(word(h), ...ts.slice(1).map(atom));
}

export const parseExpr = (text: string): Expr => expression(groups(text));

export type Claim = { readonly op: "≡" | "≢"; readonly sides: readonly [Expr, Expr] } | { readonly op: "⊎"; readonly parts: readonly [Claim, Claim] };
export type Binder = { readonly name: string; readonly type: string };
/** A law: variables and conditions, in their order, and what follows from them. */
export type Statement = { readonly given: readonly (Binder | Claim)[]; readonly says: Claim };

function claim(ts: Token[]): Claim {
  const [only] = ts;
  if (ts.length === 1 && typeof only === "object" && only.open === "(") return claim(only.items);
  const or = ts.indexOf("⊎");
  if (or >= 0) return { op: "⊎", parts: [claim(ts.slice(0, or)), claim(ts.slice(or + 1))] };
  const at = ts.findIndex((t) => t === "≡" || t === "≢");
  if (at < 1) reject("a law without an equation");
  return { op: ts[at] as "≡" | "≢", sides: [expression(ts.slice(0, at)), expression(ts.slice(at + 1))] };
}

export function parseLaw(text: string): Statement {
  const parts: Token[][] = [[]];
  for (const t of groups(text)) {
    if (t === "→") parts.push([]);
    else parts.at(-1)!.push(t);
  }
  const says = claim(parts.pop()!);
  return { says, given: parts.flatMap((part): (Binder | Claim)[] => {
    const [only] = part;
    const items = part.length === 1 && typeof only === "object" && only.open === "(" ? only.items : [];
    const colon = items.indexOf(":");
    if (colon < 0) return [claim(part)];
    if (colon < 1 || items.length !== colon + 2) reject("bad variables in a law");
    return items.slice(0, colon).map((name) => ({ name: word(name), type: word(items[colon + 1]) }));
  }) };
}

// Parentheses and brackets are already grouped. Each equation has exactly
// one top-level '=' and exactly one pattern per argument before it.
function definition(name: string, ts: Token[]): Definition {
  const types = [word(ts[0])];
  let at = 1;
  while (ts[at] === "→") {
    types.push(word(ts[at + 1]));
    at += 2;
  }
  const clauses: Clause[] = [];
  while (at < ts.length) {
    if (ts[at] !== name || ts[at + types.length] !== "=") reject(`${name}: malformed equation`);
    const patterns = ts.slice(at + 1, at + types.length).map(atom);
    at += types.length + 1;
    const next = ts.indexOf("=", at);
    const end = next < 0 ? ts.length : next - types.length;
    if (end <= at) reject(`${name}: missing body`);
    clauses.push({ patterns, body: expression(ts.slice(at, end)) });
    at = end;
  }
  if (!clauses.length) reject(`${name}: missing equations`);
  return { name, types, clauses };
}

// The reader opens some definitions in place. So a name in an equation has to be
// bound there or known in the whole file, and never both. Otherwise it could be
// taken for a variable of the caller.
function scoped(e: Expr, bound: ReadonlySet<string>, known: ReadonlySet<string>, tags: ReadonlySet<string>): void {
  const binds = (p: Expr): string[] => p.args.length || tags.has(p.head) ? p.args.flatMap(binds) : [p.head];
  if (e.head === "let" || e.head === "arm") {
    const [pattern, ...rest] = e.args;
    const names = e.head === "let" ? [pattern!.head] : binds(pattern!);
    const taken = names.find((n) => known.has(n));
    if (taken) reject(`${taken} is bound and defined`);
    if (e.head === "let") scoped(rest.shift()!, bound, known, tags);
    for (const x of rest) scoped(x, new Set([...bound, ...names]), known, tags);
    return;
  }
  if (e.head !== "elim" && /^[a-zA-Z_]\w*$/.test(e.head) && !bound.has(e.head) && !known.has(e.head)) reject(`unbound name ${e.head}`);
  for (const x of e.args) scoped(x, bound, known, tags);
}

export function parseSpecs(text: string, runtime: ReadonlySet<string>): Specs {
  const data: Data = new Map();
  const defs = new Map<string, Definition>();
  const guards = new Map<string, Definition>();
  const names = new Set<string>();
  const ts = groups(text);
  for (let i = ts.indexOf("pub"); i >= 0;) {
    const next = ts.indexOf("pub", i + 1);
    let end = next < 0 ? ts.length : next;
    while (["mutual", "unfoldable", "abbrev"].some((x) => ts[end - 1] === x)) end--;
    const isType = ts[i + 1] === "data";
    const at = i + (isType ? 2 : 1);
    const name = word(ts[at]);
    if (names.has(name) || ts[at + 1] !== ":") reject(`duplicate or invalid declaration ${name}`);
    names.add(name);
    if (isType) {
      const cs = new Map<string, string[]>();
      if (ts[at + 2] !== "Type" || ts[at + 3] !== "0" || ts[at + 4] !== "where") reject(`bad datatype ${name}`);
      for (let j = at + 5; j < end;) {
        const c = word(ts[j++]);
        if (names.has(c) || ts[j++] !== ":") reject(`invalid constructor ${c}`);
        names.add(c);
        const fields: string[] = [];
        while (ts[j + 1] === "→") {
          fields.push(word(ts[j]));
          j += 2;
        }
        if (ts[j++] !== name) reject(`wrong result for ${c}`);
        cs.set(c, fields);
      }
      if (!cs.size) reject(`no constructors for ${name}`);
      data.set(name, cs);
    } else if (!runtime.has(name) && /^start_IO\w+_fits$/.test(name)) {
      guards.set(name, definition(name, ts.slice(at + 2, end)));
    } else if (runtime.has(name) || !/^(?:b2r_(?:size_|any_)|str_)|(?:_fits(?:_here)*|-calls|-step)$/.test(name)) {
      defs.set(name, definition(name, ts.slice(at + 2, end)));
    }
    i = next;
  }
  data.set("Bool", new Map([["true", []], ["false", []]]));
  data.set("ℕ", new Map([["zero", []], ["suc", ["ℕ"]]]));
  for (const name of runtime) if (!defs.has(name)) reject(`missing definition ${name}`);
  // Everything before the first declaration is an import.
  const tags = new Set([...data.values()].flatMap((cs) => [...cs.keys()]));
  const known = new Set([...names, ...tags, ...ts.slice(0, ts.indexOf("pub")).filter((t) => typeof t === "string")]);
  for (const { clauses } of defs.values()) for (const { patterns, body } of clauses) scoped(expr("arm", expr("_", ...patterns), body), new Set(), known, tags);
  return { data, defs, guards };
}

// Specialize the pattern matrix on one column. A wildcard covers all
// constructors. At a leaf there must be exactly one applicable equation.
export function cover(data: Data, types: string[], rows: Expr[][], name: string): void {
  if (!rows.length) reject(`${name}: missing case`);
  const i = types.findIndex((t, j) => rows.some((r) => data.get(t)?.has(r[j]!.head)));
  if (i < 0) {
    if (rows.length !== 1 || rows[0]!.some((p) => p.args.length)) reject(`${name}: overlapping or invalid patterns`);
    return;
  }
  for (const [c, fields] of data.get(types[i]!)!) {
    const sub: Expr[][] = [];
    for (const row of rows) {
      const p = row[i]!;
      if (data.get(types[i]!)!.has(p.head) && p.head !== c) continue;
      const parts = p.head === c ? p.args : fields.map(() => expr("_"));
      if (parts.length !== fields.length) reject(`${name}: wrong arity for ${c}`);
      sub.push([...row.slice(0, i), ...parts, ...row.slice(i + 1)]);
    }
    cover(data, [...types.slice(0, i), ...fields, ...types.slice(i + 1)], sub, `${name} ${c}`);
  }
}
