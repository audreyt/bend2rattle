// not Bend: b2r turns parsed target clauses into candidate equalities for Bend to check.
import { cover, expr, type Clause, type Definition, type Expr, type Specs } from "./antt.ts";
import { squareProof } from "./f32_square.ts";
import type { Catalog, Function } from "./catalog.ts";
import { subst } from "./book.ts";
import { reject } from "./source.ts";
import { io, live } from "./types.ts";

export type Value = { text: string; type: string; wrapped?: string; erased?: boolean; typeVar?: boolean; empty?: boolean; cycle?: string; inline?: boolean };
export type Scope = Map<string, Value>;
export const boundNames = (scope: Scope) => [...scope.values()].filter((v) => !v.inline).map((v) => v.text);
export const app = (head: string, xs: string[]) => `${head}(${xs.join(", ")})`;
export function ctor(key: string, fields: string[]) {
  if (key === "Zero") return "0n";
  if (key === "Succ") return `(1n+${fields[0]})`;
  return `${key}{${fields.join(", ")}}`;
}

function leaves(e: Expr): string[] {
  return e.args.length ? e.args.flatMap(leaves) : [e.head];
}

export function replace(e: Expr, env: ReadonlyMap<string, Expr>, tags?: ReadonlyMap<string, string>): Expr {
  if (!e.args.length) return env.get(e.head) ?? e;
  if (e.head === "arm" || e.head === "let") {
    const nested = new Map(env);
    const pattern = e.args[0]!;
    const names = leaves(pattern).filter((n) => n !== "_" && !tags?.has(n));
    for (const n of names) nested.delete(n);
    // Substituting a caller's argument under a local binder must not
    // turn a free variable into a reference to the helper's local.
    const rename = new Map<string, Expr>();
    const free = new Set([...nested.values()].flatMap(leaves));
    for (const n of names) {
      if (!free.has(n)) continue;
      let fresh = `${n}_local`;
      while (free.has(fresh) || nested.has(fresh) || tags?.has(fresh) || leaves(e).includes(fresh)) fresh += "_";
      rename.set(n, expr(fresh));
      nested.set(n, expr(fresh));
      free.add(fresh);
    }
    const args = e.args.slice(1).map((a, i) => replace(a, e.head === "let" && i === 0 ? env : nested, tags));
    return expr(e.head, replace(pattern, rename, tags), ...args);
  }
  return expr(e.head, ...e.args.map((a) => replace(a, env, tags)));
}

// Repeated variables are not wildcards. Accept only linear constructor patterns.
function match(c: Catalog, p: Expr, x: Expr, env: Map<string, Expr>): boolean {
  if (c.byCtor.has(p.head)) return p.head === x.head && p.args.length === x.args.length && p.args.every((a, i) => match(c, a, x.args[i]!, env));
  if (p.args.length || env.has(p.head)) reject(`nonlinear pattern ${p.head}`);
  if (p.head !== "_") env.set(p.head, x);
  return true;
}

/** The body of a definition for these arguments, as it is written. */
export function instance(c: Catalog, d: Pick<Definition, "name" | "clauses">, xs: Expr[], used?: Set<string>): Expr {
  for (const row of d.clauses) {
    const env = new Map<string, Expr>();
    if (row.patterns.length === xs.length && row.patterns.every((p, i) => match(c, p, xs[i]!, env))) {
      used?.add(d.name);
      if (xs[0]) used?.add(`${d.name}:${xs[0].head}`);
      return replace(row.body, env, c.byCtor);
    }
  }
  return reject(`no static case for ${d.name}`);
}

export function select(c: Catalog, d: Definition, xs: Expr[], used?: Set<string>) {
  return reduce(c, instance(c, d, xs.map((x) => x.head === "let" ? reduce(c, x) : x), used));
}

// The checked unpack model always produces WCon at width 32. Its fields
// are not necessarily Bend's fields: the target canonicalizes NaNs.
export function floatWord(c: Catalog, test: Expr) {
  const [width, bits] = test.args;
  if (c.models.get(test.head) !== "unpack" || test.args.length !== 2 ||
      width?.head !== "32" || width.args.length || !bits ||
      c.models.get(bits.head) !== "bits" || bits.args.length !== 1) return;
  const x = bits.args[0]!;
  if (!x.args.length) return { x, models: [test.head, bits.head] };
}

export function arms(spec: Specs, e: Expr) {
  const rows = e.args.slice(1).map((a) => ({ pattern: a.args[0]!, body: a.args[1]! }));
  const key = rows[0]?.pattern.head ?? reject("empty elim");
  const type = [...spec.data].find(([, cs]) => cs.has(key))?.[0] ?? reject(`unknown pattern ${key}`);
  const tags = spec.data.get(type)!;
  if (rows.some((r) => !tags.has(r.pattern.head))) reject(`foreign branch of ${type}`);
  cover(spec.data, [type], rows.map((r) => [r.pattern]), type);
  return { rows, type };
}

export function reduce(c: Catalog, e: Expr): Expr {
  let t = e;
  while (t.head === "let" || t.head === "elim") {
    if (t.head === "let") {
      const [id, v, body] = t.args;
      t = replace(body!, new Map([[id!.head, v!]]), c.byCtor);
    } else {
      let x = t.args[0]!;
      if (!x.args.length && /^\d+$/.test(x.head) && Number.isSafeInteger(Number(x.head))) {
        x = x.head === "0" ? expr("zero") : expr("suc", expr(String(Number(x.head) - 1)));
      }
      if (!c.byCtor.has(x.head)) break;
      const arm = arms(c.specs, t).rows.find((a) => a.pattern.head === x.head);
      const env = new Map<string, Expr>();
      if (!arm || !match(c, arm.pattern, x, env)) reject(`bad elimination of ${x.head}`);
      t = replace(arm.body, env, c.byCtor);
    }
  }
  return t;
}

// Case splits on arguments can go straight onto the left of the equality.
export function cases(c: Catalog, clause: Clause): Clause[] {
  const { patterns } = clause;
  const body = reduce(c, clause.body);
  if (body.head !== "elim") {
    // Applying a function selected by Bool.pick can put the case split
    // inside an operand. Check both values of that input, not just the
    // branch that reduces in the original expression.
    const branch = body.args.find((arg) => arg.head === "elim" && arg.args[0]?.args.length === 0 &&
      patterns.some((p) => p.head === arg.args[0]?.head && !p.args.length && !c.byCtor.has(p.head)));
    if (branch && arms(c.specs, branch).type === "Bool") {
      const name = branch.args[0]!.head;
      return ["true", "false"].map((tag) => {
        const env = new Map([[name, expr(tag)]]);
        return { patterns: patterns.map((p) => replace(p, env)), body: replace(body, env, c.byCtor) };
      });
    }
    return [{ patterns, body }];
  }
  const test = body.args[0]!;
  const word = c.models.get(test.head) === "unpack" && test.args.length === 2 && test.args[0]?.head === "32" && !test.args[0].args.length;
  const x = word ? test.args[1]! : test;
  if (x.args.length || !patterns.flatMap(leaves).includes(x.head)) return [{ patterns, body }];
  return arms(c.specs, body).rows.flatMap((a) => {
    const pattern = word ? expr("$word", a.pattern, expr(test.head)) : a.pattern;
    const env = new Map([[x.head, pattern]]);
    return cases(c, { patterns: patterns.map((p) => replace(p, env)), body: word ? a.body : replace(a.body, env, c.byCtor) });
  });
}

class ImpossibleIndex extends Error {
  constructor() { super("no such case at this index"); }
}

// Only the caller that chose a pattern may leave it out. Anywhere else, an
// impossible index would hide the whole equation.
export function possible<T>(attempt: () => T): T | undefined {
  try { return attempt(); }
  catch (e) { if (!(e instanceof ImpossibleIndex)) throw e; }
}

export function bind(c: Catalog, p: Expr, t: string, scope: Scope, split = true): string {
  const bound = boundNames(scope);
  if (p.head === "$word" && t === "U32" && p.args[0]) return ctor(t, [bind(c, p.args[0], "Word(32n)", scope)]);
  if (c.byCtor.has(p.head)) {
    const arm = c.choice(t, p.head, bound);
    if (arm) {
      if (p.head !== arm.choice) throw new ImpossibleIndex();
      if (arm.direct) return bind(c, p, arm.normalized, scope, split);
      if (p.args.length !== 1) reject(`bad choice ${p.head}`);
      return bind(c, p.args[0]!, arm.normalized, scope, split);
    }
  }
  if (split && t === "Char" && !c.byCtor.has(p.head)) return ctor("Chr", [bind(c, p, "U32", scope)]);
  if (split && (t === "U32" || t === "F32") && [...c.models.values()].includes("unpack") && !c.byCtor.has(p.head)) {
    const word = bind(c, p, "Word(32n)", scope);
    scope.set(p.head, { text: word, type: "Word(32n)", wrapped: t });
    return ctor(t, [word]);
  }
  if (t.startsWith("Word(")) {
    const w = t.slice(5, -1).replace(/^\((.*)\)$/, "$1");
    if ((p.head === "WNil" && /^(?:1n\+|[1-9]\d*n$)/.test(w)) || (p.head === "WCon" && w === "0n")) throw new ImpossibleIndex();
  }
  if (!c.byCtor.has(p.head)) {
    if (p.args.length || scope.has(p.head) || !/^[a-zA-Z_]\w*$/.test(p.head)) reject(`invalid binder ${p.head}`);
    const text = p.head === "_" || /^b2r_local\d+$/.test(p.head) ? `v${scope.size}` : p.head;
    const chosen = [...scope.values()].some((v) => v.text === text) ? `arg_${scope.size}_${text}` : text;
    scope.set(p.head === "_" ? chosen : p.head, { text: chosen, type: t, empty: t === "Empty" });
    return chosen;
  }
  const d = c.source.book.tlds[c.byName.get(t) ?? ""];
  if (d?.$ === "ADT" && d.c.length === 1 && !d.n && p.head.endsWith("Never") && !p.args.length) {
    const only = d.c[0]!;
    if (only.n === 1 && c.source.signature(only.T).params[0]?.type === t) {
      const text = `void${scope.size}`;
      scope.set(text, { text, type: t, cycle: c.source.name(only.k) });
      return text;
    }
  }
  if (d?.$ === "ADT" && !d.c.length && !p.args.length) {
    const text = `void${scope.size}`;
    scope.set(text, { text, type: t, empty: true });
    return text;
  }
  const v = c.variant(c.normalize(t, bound), p.head);
  if (v.fields.filter((f) => !f.erased && !f.proof).length !== p.args.length) reject(`pattern arity ${p.head}`);
  const fields = new Map<string, string>();
  let i = 0;
  return ctor(v.key, v.fields.map((field) => {
    const hidden = field.erased || field.proof;
    const a = hidden ? expr(`witness${scope.size}`) : p.args[i++]!;
    const arg = bind(c, a, subst(field.type, fields), scope);
    if (field.erased) scope.set(a.head, { text: arg, type: subst(field.type, fields), erased: true });
    fields.set(field.name, arg);
    return arg;
  }));
}

export function obligation(c: Catalog, fn: Function, row: Clause): { scope: Scope; lhs: string; type: string; law: (name: string, rhs: string, left?: string, env?: Scope) => string } {
  if (fn.caseWrap) {
    const { parent, wrap } = fn.caseWrap;
    return obligation(c, parent, { ...row, patterns: wrap(row.patterns) });
  }
  const scope: Scope = new Map();
  const bindings = new Map(fn.fixed);
  const hidden = new Map<string, string>();
  const xs = [...fn.prefix];
  let n = 0;
  const patternVars = new Set(row.patterns.flatMap(leaves).filter((v) => v !== "_" && !c.byCtor.has(v)));
  for (const p of fn.params) {
    const t = subst(p.type, bindings);
    let x = fn.fixed.get(p.name);
    const anttTp = !x ? fn.typeParamOf?.get(p.name) : undefined;
    if (!x) {
      if (anttTp) {
        x = anttTp;
        scope.set(anttTp, { text: x, type: t, erased: p.erased, typeVar: true });
      } else if (live(p)) {
        const pat = row.patterns[n++]!;
        x = bind(c, pat, t, scope);
      } else {
        const fresh = patternVars.has(p.name) ? `static_${scope.size}` : p.name;
        x = bind(c, expr(fresh), t, scope);
        hidden.set(x, p.erased ? "-" : "");
      }
    }
    bindings.set(p.name, x);
    if (anttTp) bindings.set(anttTp, x);
    xs.push(x);
  }
  const result = subst(fn.result, bindings);
  const answer = io(result) && (fn.frame?.result ?? io(result));
  const type = answer ? `IO.OP<${answer}>` : fn.frame?.result ?? result;
  const k = fn.frame ? bind(c, row.patterns[n]!, `@_:${fn.frame.answer} -> ${type}`, scope) : "v => Emit{v}";
  const call = app(fn.callee, xs);
  const lhs = answer ? `${call}(${answer}, ${k})` : fn.frame ? app(k, [call]) : call;
  // A transport changes the index, not the value. Recover only its proof
  // and motive from the source; the transported payload comes from AnTT.
  let transport = "";
  const decl = c.source.book.tlds[fn.key];
  if (decl?.$ === "Def" && type.startsWith("Word(") && fn.params.some((p) => p.type.startsWith("Word(") && p.type !== fn.result)) {
    const body = c.source.show(c.source.bend.term_lower(decl.v));
    const rewrite = /^(?:\w+ => )+(%[^;]+ : Word\(_\); )/.exec(body);
    if (rewrite?.[1]) transport = subst(rewrite[1], bindings);
  }
  const law = (name: string, rhs: string, left = lhs, env = scope) => {
    const args = [...env.values()].filter((v) => !v.inline);
    const cycle = args.find((v) => v.cycle);
    if (cycle) {
      return `law ${name}:\n  for x: ${cycle.type}\n  {True{} == False{} : Bool}\ndef ${name}(x):\n  match x:\n    case ${cycle.cycle}{y}:\n      ${name}(y)\n`;
    }
    const voidArg = args.find((v) => v.empty);
    const value = transport ? `(${transport}${rhs})` : rhs;
    const proof = voidArg ? `  match ${voidArg.text}:` : squareProof(left, value)?.split ?? "  {==}";
    const empty = type === "Empty" && rhs === "EmptyNever";
    const claim = empty ? "{True{} == False{} : Bool}" : `{${left} == ${value} : ${type}}`;
    return [`law ${name}:`, ...args.map((v) => `  for ${v.erased ? "-" : hidden.get(v.text) ?? ""}${v.text}: ${v.type}`),
      `  ${claim}`, `def ${app(name, args.map((v) => v.text))}:`, empty ? `  Empty.absurd(${claim}, ${left})` : proof, ""].join("\n");
  };
  return { scope, lhs, type, law };
}
