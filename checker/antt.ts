import { reject } from "./source.ts";

export type Expr = { readonly head: string; readonly args: Expr[] };
export const expr = (head: string, ...args: Expr[]): Expr => ({ head, args });
export type Clause = { readonly patterns: Expr[]; readonly body: Expr };
export type Definition = { readonly name: string; readonly typeParams?: readonly string[]; readonly types: string[]; readonly clauses: Clause[] };
export type PredClause = { readonly patterns: Expr[]; readonly body: Claim };
export type Predicate = { readonly name: string; readonly types: string[]; readonly clauses: PredClause[] };
export type Data = Map<string, Map<string, string[]>>;
export type Specs = { readonly data: Data; readonly dataParams?: ReadonlyMap<string, readonly string[]>; readonly defs: Map<string, Definition>; readonly guards: Map<string, Definition>; readonly predicates?: ReadonlyMap<string, Predicate> };
export const typeHead = (t: string) => t.split(" ", 1)[0]!;
export function typeArguments(type: string): string[] {
  const parts: string[] = [];
  let at = typeHead(type).length + 1, depth = 0;
  for (let i = at; i <= type.length; i++) {
    if (type[i] === "(") depth++;
    else if (type[i] === ")") depth--;
    else if (depth === 0 && (type[i] === " " || i === type.length)) {
      parts.push(type.slice(at, i).replace(/^\((.*)\)$/, "$1"));
      at = i + 1;
    }
  }
  return parts;
}

function formatTypeToken(t: Token): string {
  if (typeof t === "string") return word(t);
  if (t.open !== "(" || !t.items.length) reject("bad type expression");
  return `(${t.items.map(formatTypeToken).join(" ")})`;
}

function formatType(ts: Token[]): string {
  if (!ts.length) reject("empty type expression");
  if (ts.length === 1 && typeof ts[0] === "object" && ts[0].open === "(") return formatType(ts[0].items);
  return ts.map(formatTypeToken).join(" ");
}

type Token = string | { readonly open: string; readonly items: Token[] };
function groups(text: string): Token[] {
  // A name in AnTT goes on until a space or a bracket: x+1 is a name, and so is x--.
  if (/[{}\t]|--/.test(text)) reject("a comment or a brace in AnTT");
  const tokens = text.match(/[()[\],]|[^\s()[\],]+/gu) ?? [];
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

// A number has one spelling, and the words of AnTT are no names.
const word = (t: Token | undefined) => typeof t === "string" && !/^(?:let|in|elim)$/.test(t) &&
  /^(?:0|[1-9]\d*|[a-zA-Z_ℕ][\w.]*(?:-[a-zA-Z_]\w*)*)$/u.test(t) ? t : reject("expected a name");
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
  // It would take all that follows, so `2 * let x = n in x + 1` is not a sum.
  if (ts.includes("let")) reject("a let without parentheses");
  for (const ops of [["||"], ["&&"], ["+", "-"], ["*", "/", "%"], ["^"]]) {
    const isOne = (t: Token) => typeof t === "string" && ops.includes(t);
    // The others group to the left.
    const i = ops[0] === "^" ? ts.findIndex(isOne) : ts.findLastIndex(isOne);
    if (i >= 0) return expr(ts[i] as string, expression(ts.slice(0, i)), expression(ts.slice(i + 1)));
  }
  if (ts.length === 1) return atom(h);
  return expr(word(h), ...ts.slice(1).map(atom));
}

export const parseExpr = (text: string): Expr => expression(groups(text));

export type Claim =
  | { readonly op: "≡" | "≢"; readonly sides: readonly [Expr, Expr] }
  | { readonly op: "⊎" | "×" | "→"; readonly parts: readonly [Claim, Claim] }
  | { readonly op: "∃" | "∀"; readonly binder: Binder; readonly body: Claim }
  | { readonly op: "⊥" }
  | { readonly op: "⊤" }
  | { readonly op: "pred"; readonly expr: Expr };
export type Binder = { readonly name: string; readonly type: string };
/** A law: variables and conditions, in their order, and what follows from them. */
export type Statement = { readonly given: readonly (Binder | Claim)[]; readonly says: Claim };

function claim(ts: Token[]): Claim {
  const [only] = ts;
  if (ts.length === 1 && typeof only === "object" && only.open === "(") return claim(only.items);
  if (ts.length === 1 && only === "⊥") return { op: "⊥" };
  if (ts.length === 1 && only === "Unit") return { op: "⊤" };
  const arrow = ts.indexOf("→");
  if (arrow >= 0) {
    const left = ts.slice(0, arrow);
    const right = ts.slice(arrow + 1);
    const [head] = left;
    const items = left.length === 1 && typeof head === "object" && head.open === "(" ? head.items : [];
    const colon = items.indexOf(":");
    if (colon === 1 && items.length >= 3) {
      return { op: "∀", binder: { name: word(items[0]), type: formatType(items.slice(2)) }, body: claim(right) };
    }
    return { op: "→", parts: [claim(left), claim(right)] };
  }
  const or = ts.indexOf("⊎");
  if (or >= 0) return { op: "⊎", parts: [claim(ts.slice(0, or)), claim(ts.slice(or + 1))] };
  const times = ts.indexOf("×");
  if (times >= 0) {
    const left = ts.slice(0, times);
    const right = ts.slice(times + 1);
    const [head] = left;
    const items = left.length === 1 && typeof head === "object" && head.open === "(" ? head.items : [];
    const colon = items.indexOf(":");
    if (colon === 1 && items.length >= 3) {
      return { op: "∃", binder: { name: word(items[0]), type: formatType(items.slice(2)) }, body: claim(right) };
    }
    return { op: "×", parts: [claim(left), claim(right)] };
  }
  const at = ts.findIndex((t) => t === "≡" || t === "≢");
  const op = ts[at];
  if (at >= 1 && (op === "≡" || op === "≢")) return { op, sides: [expression(ts.slice(0, at)), expression(ts.slice(at + 1))] };
  if (ts.length >= 1 && typeof ts[0] === "string" && /^[a-zA-Z_][\w.]*$/.test(ts[0])) {
    return { op: "pred", expr: expression(ts) };
  }
  reject("a law without an equation");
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
    if (colon < 1 || items.length < colon + 2) reject("bad variables in a law");
    const type = formatType(items.slice(colon + 1));
    return items.slice(0, colon).map((name) => ({ name: word(name), type }));
  }) };
}

// Parentheses and brackets are already grouped. Each equation has exactly
// one top-level '=' and exactly one pattern per argument before it.
function definition(name: string, lines: readonly string[]): Definition {
  const sigParts: Token[][] = [[]];
  for (const t of groups(lines[0]!)) {
    if (t === "→") sigParts.push([]);
    else sigParts.at(-1)!.push(t);
  }
  const typeParams: string[] = [];
  const types: string[] = [];
  for (let i = 0; i < sigParts.length; i++) {
    const part = sigParts[i]!;
    const [only] = part;
    if (i < sigParts.length - 1 && !types.length && part.length === 1 && typeof only === "object" && only.open === "(" &&
        only.items.length === 4 && only.items[1] === ":" && only.items[2] === "Type" && only.items[3] === "0") {
      typeParams.push(word(only.items[0]));
    } else {
      types.push(formatType(part));
    }
  }
  if (!types.length) reject(`${name}: missing type`);
  const ts = groups(lines.slice(1).join("\n"));
  const arity = typeParams.length + types.length - 1;
  const clauses: Clause[] = [];
  let at = 0;
  while (at < ts.length) {
    if (ts[at] !== name || ts[at + arity + 1] !== "=") reject(`${name}: malformed equation`);
    for (let k = 0; k < typeParams.length; k++) {
      if (word(ts[at + 1 + k]) !== typeParams[k]) reject(`${name}: mismatched type parameter pattern`);
    }
    const patterns = ts.slice(at + 1 + typeParams.length, at + 1 + arity).map(atom);
    at += arity + 2;
    const next = ts.indexOf("=", at);
    const end = next < 0 ? ts.length : next - arity - 1;
    if (end <= at) reject(`${name}: missing body`);
    clauses.push({ patterns, body: expression(ts.slice(at, end)) });
    at = end;
  }
  if (!clauses.length) reject(`${name}: missing equations`);
  return { name, ...(typeParams.length && { typeParams }), types, clauses };
}

function predicate(name: string, lines: readonly string[]): Predicate {
  const sigParts: Token[][] = [[]];
  for (const t of groups(lines[0]!)) {
    if (t === "→") sigParts.push([]);
    else sigParts.at(-1)!.push(t);
  }
  const ret = formatType(sigParts.pop() ?? []);
  if (ret !== "Type 0") reject(`${name}: predicate must return Type 0`);
  const types = sigParts.map(formatType);
  const arity = types.length;
  const ts = groups(lines.slice(1).join("\n"));
  const clauses: PredClause[] = [];
  let at = 0;
  while (at < ts.length) {
    if (ts[at] !== name || ts[at + arity + 1] !== "=") reject(`${name}: malformed predicate equation`);
    const patterns = ts.slice(at + 1, at + 1 + arity).map(atom);
    at += arity + 2;
    const next = ts.indexOf("=", at);
    const end = next < 0 ? ts.length : next - arity - 1;
    if (end <= at) reject(`${name}: missing predicate body`);
    clauses.push({ patterns, body: claim(ts.slice(at, end)) });
    at = end;
  }
  if (!clauses.length) reject(`${name}: missing predicate equations`);
  return { name, types, clauses };
}

// The reader opens some definitions in place. So a name in an equation has to be
// bound there or known in the whole file, and never both, or twice. Otherwise it
// could be taken for another variable.
function scoped(e: Expr, bound: ReadonlySet<string>, known: ReadonlySet<string>, tags: ReadonlySet<string>, again = false): void {
  const binds = (p: Expr): string[] => p.args.length || tags.has(p.head) ? p.args.flatMap(binds) : [p.head];
  if (e.head === "let" || e.head === "arm") {
    const [pattern, ...rest] = e.args;
    const names = (e.head === "let" ? [pattern!.head] : binds(pattern!)).filter((n) => n !== "_");
    const taken = names.find((n, i) => known.has(n) || (!again && bound.has(n)) || names.indexOf(n) !== i);
    if (taken) reject(`${taken} has two meanings`);
    if (e.head === "let") scoped(rest.shift()!, bound, known, tags, again);
    for (const x of rest) scoped(x, new Set([...bound, ...names]), known, tags, again);
    return;
  }
  if (e.head !== "elim" && /^[a-zA-Z_]\w*$/.test(e.head) && !bound.has(e.head) && !known.has(e.head)) reject(`unbound name ${e.head}`);
  if (e.args.length && bound.has(e.head)) reject(`the variable ${e.head} has arguments`);
  for (const x of e.args) scoped(x, bound, known, tags, again);
}

// What a specification can import. A name means here what it means in its module, so none
// can get another name, and nothing else in the file can give one a meaning.
const IMPORTS: Readonly<Record<string, string>> = {
  "RattleGenerated.Prelude": "Bool List None Option Some cond eqb false leb ltb max min not true ℕ [] ◌&&◌ ◌+◌ ◌∷◌ ◌||◌ ◌*◌ ◌/◌ ◌%◌ ◌^◌ bit_and bit_or bit_xor ◌≡◌ ◌≢◌ ◌⊎◌",
  "Rattle.core.specs.Traits.Cmp": "text_eq",
  "Prim.Native.Nat": "zero suc ◌-◌",
  "std.Path": "refl ◌≡◌",
};
// Also the order of the subset the writer emits for inline laws.
export const MODEL_IMPORTS: Readonly<Record<string, string>> = {
  b2r_arith: "RattleIeee.Arithmetic", b2r_bits: "RattleIeee.Bits", b2r_compare: "RattleIeee.Compare", b2r_convert: "RattleIeee.Convert",
  b2r_float: "RattleIeee.Float", b2r_integer: "RattleIntegers.Integer", b2r_numbers: "Rattle.core.specs.Numbers.Int.Conversions", b2r_core: "Rattle.core.specs",
};
export function isImport(line: string): boolean {
  const [, from, names] = /^from (\S+) use (.+)$/.exec(line) ?? [];
  const [, module, as] = /^use (\S+) as (\w+)$/.exec(line) ?? [];
  return names ? names.split(", ").every((n) => IMPORTS[from!]?.split(" ").includes(n)) : as !== undefined && MODEL_IMPORTS[as] === module;
}

/**
 * The declarations of a file, each with the lines that belong to it. No other line can be
 * there. A line that starts with a space goes on with the one before.
 */
function declarations(text: string) {
  const found: { name: string; isType: boolean; typeParams: string[]; lines: string[] }[] = [];
  let indent = "";
  for (const line of text.split("\n")) {
    if (/^(?:(?:abbrev|unfoldable) )?mutual$/.test(line)) indent = "  ";
    else if (line) {
      if (!line.startsWith(indent)) indent = "";
      const l = line.slice(indent.length);
      const last = found.at(-1);
      const [, type, name, tps = "", rest] = /^(?:(?:abbrev|unfoldable) )?pub (data )?([\w-]+)((?: \(\w+ : Type 0\))*) : (.+)$/.exec(l) ?? [];
      if (name) {
        const typeParams = [...tps.matchAll(/\((\w+) : Type 0\)/g)].map((m) => m[1]!);
        found.push({ name, isType: type !== undefined, typeParams, lines: [rest!] });
      }
      else if (last?.isType ? /^ {2}\w+ : /.test(l) : last && [`${last.name} `, "unfolding ", "  "].some((x) => l.startsWith(x))) last!.lines.push(l);
      else if (last || !isImport(l)) reject(`cannot read "${l.slice(0, 60)}" in the specs`);
    }
  }
  return found;
}

export function parseSpecs(text: string, runtime: ReadonlySet<string>): Specs {
  const data: Data = new Map();
  const dataParams = new Map<string, readonly string[]>();
  const defs = new Map<string, Definition>();
  const guards = new Map<string, Definition>();
  const predicates = new Map<string, Predicate>();
  const imported = Object.values(IMPORTS).flatMap((x) => x.split(" "));
  const names = new Set(imported);
  for (const { name, isType, typeParams, lines } of declarations(text)) {
    if (names.has(name)) reject(`duplicate declaration ${name}`);
    names.add(name);
    if (isType) {
      const cs = new Map<string, string[]>();
      if (lines[0] !== "Type 0 where") reject(`bad datatype ${name}`);
      if (typeParams.length) dataParams.set(name, typeParams);
      const expectedResult = typeParams.length ? `${name} ${typeParams.join(" ")}` : name;
      for (const line of lines.slice(1)) {
        const cts = groups(line);
        const c = word(cts[0]);
        if (names.has(c) || cts[1] !== ":") reject(`invalid constructor ${c}`);
        names.add(c);
        const parts: Token[][] = [[]];
        for (const t of cts.slice(2)) {
          if (t === "→") parts.push([]);
          else parts.at(-1)!.push(t);
        }
        const res = formatType(parts.pop() ?? []);
        if (res !== expectedResult) reject(`wrong result for ${c}`);
        cs.set(c, parts.map(formatType));
      }
      if (!cs.size) reject(`no constructors for ${name}`);
      data.set(name, cs);
    } else if (!runtime.has(name) && /→ Type 0$/.test(lines[0]!)) {
      predicates.set(name, predicate(name, lines));
    } else if (!runtime.has(name) && /_fits(?:_here)*$/.test(name) && !(name.startsWith("lit_") && lines[0] === "Text")) {
      guards.set(name, definition(name, lines));
    } else if (runtime.has(name) || !/^(?:b2r_(?:size_|any_)|str_)|-(?:calls|step)$/.test(name)) {
      defs.set(name, definition(name, lines));
    }
  }
  data.set("Bool", new Map([["true", []], ["false", []]]));
  data.set("ℕ", new Map([["zero", []], ["suc", ["ℕ"]]]));
  for (const name of runtime) if (!defs.has(name)) reject(`missing definition ${name}`);
  // A definition that was not read has no name here, so nothing that was read can use it.
  const tags = new Set([...data.values()].flatMap((cs) => [...cs.keys()]));
  const known = new Set([...defs.keys(), ...data.keys(), ...tags, ...imported]);
  const check = (found: typeof defs, known: ReadonlySet<string>, again: boolean) => {
    for (const { typeParams, clauses } of found.values()) {
      const base = new Set(typeParams ?? []);
      for (const { patterns, body } of clauses) scoped(expr("arm", expr("_", ...patterns), body), base, known, tags, again);
    }
  };
  check(defs, known, false);
  // A guard is never opened inside another equation, so an inner name can be one from outside.
  check(guards, new Set([...known, ...guards.keys()]), true);
  return { data, ...(dataParams.size && { dataParams }), defs, guards, ...(predicates.size && { predicates }) };
}

// Specialize the pattern matrix on one column. A wildcard covers all
// constructors. At a leaf there must be exactly one applicable equation.
export function cover(data: Data, types: string[], rows: Expr[][], name: string): void {
  if (!rows.length) reject(`${name}: missing case`);
  const i = types.findIndex((t, j) => rows.some((r) => data.get(typeHead(t))?.has(r[j]!.head)));
  if (i < 0) {
    if (rows.length !== 1 || rows[0]!.some((p) => p.args.length)) reject(`${name}: overlapping or invalid patterns`);
    return;
  }
  for (const [c, fields] of data.get(typeHead(types[i]!))!) {
    const sub: Expr[][] = [];
    for (const row of rows) {
      const p = row[i]!;
      if (data.get(typeHead(types[i]!))!.has(p.head) && p.head !== c) continue;
      const parts = p.head === c ? p.args : fields.map(() => expr("_"));
      if (parts.length !== fields.length) reject(`${name}: wrong arity for ${c}`);
      sub.push([...row.slice(0, i), ...parts, ...row.slice(i + 1)]);
    }
    cover(data, [...types.slice(0, i), ...fields, ...types.slice(i + 1)], sub, `${name} ${c}`);
  }
}
