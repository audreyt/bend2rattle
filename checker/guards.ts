import { cover, expr, type Definition, type Expr } from "./antt.ts";
import { message, type Catalog, type Problem } from "./catalog.ts";
import { arms, instance, obligation, possible, reduce, replace } from "./clauses.ts";
import { Reader } from "./reader.ts";
import { reject } from "./source.ts";
import { NaNPayload } from "./tables.ts";

const LIMIT = "18446744073709551616";
const LIMIT_BIG = 18446744073709551616n;
const MARK = "#false";
type Row = { patterns: Expr[]; guard: Expr; body: Expr };

const same = (a: unknown, b: unknown) => JSON.stringify(a) === JSON.stringify(b);
const targetOf = (guard: string) => /^(.+?)_fits(?:_here)*$/.exec(guard)?.[1];
const conjuncts = (e: Expr): Expr[] => e.head === "&&" ? e.args.flatMap(conjuncts) : [e];

function usesVar(v: string, e: Expr): boolean {
  if (!e.args.length) return e.head === v;
  if (e.head === "let") {
    const w = e.args[0]!.head;
    return (usesVar(w, e.args[2]!) && usesVar(v, e.args[1]!)) || (w !== v && usesVar(v, e.args[2]!));
  }
  if (e.head === "arm") {
    const bound = new Set<string>();
    const walk = (p: Expr) => { if (!p.args.length) bound.add(p.head); else p.args.forEach(walk); };
    walk(e.args[0]!);
    return !bound.has(v) && usesVar(v, e.args[1]!);
  }
  return e.args.some((a) => usesVar(v, a));
}

function minNat(e: Expr): bigint {
  if (!e.args.length && /^\d+$/.test(e.head)) return BigInt(e.head);
  if (e.head === "+" && e.args.length === 2) return minNat(e.args[0]!) + minNat(e.args[1]!);
  if (e.head === "*" && e.args.length === 2) return minNat(e.args[0]!) * minNat(e.args[1]!);
  if (e.head === "suc" && e.args.length === 1) return minNat(e.args[0]!) + 1n;
  return 0n;
}

function numsBelowU64(e: Expr): boolean {
  if (!e.args.length && /^\d+$/.test(e.head)) return BigInt(e.head) < LIMIT_BIG;
  return e.args.every(numsBelowU64);
}

// Without a let, and without a split on a constructor.
function plain(c: Catalog, e: Expr): Expr {
  const { head, args } = reduce(c, e);
  return expr(head, ...args.map((x) => plain(c, x)));
}

type AlwaysItem = { expr: Expr; inDead: boolean };

// What a body computes in any case, so not what is in a branch. The value of a let comes
// before the rest, and `suc n` is a sum in Rattle.
function always(c: Catalog, e: Expr, dead: ReadonlySet<string>, inDead: boolean): AlwaysItem[] {
  const { head, args } = e;
  const all = (xs: Expr[], d = inDead) => xs.flatMap((x) => always(c, x, dead, d));
  const keep = (x: Expr): AlwaysItem[] => (!inDead || dead.has(x.head)) ? [{ expr: x, inDead }] : [];
  if (head === "let") {
    if (usesVar(args[0]!.head, args[2]!)) {
      return [...always(c, args[1]!, dead, inDead), ...always(c, replace(args[2]!, new Map([[args[0]!.head, args[1]!]]), c.byCtor), dead, inDead)];
    }
    if (dead.size > 0) {
      return [...always(c, args[1]!, dead, true), ...always(c, replace(args[2]!, new Map([[args[0]!.head, args[1]!]]), c.byCtor), dead, inDead)];
    }
    return always(c, args[2]!, dead, inDead);
  }
  if (head === "cond") return [{ expr: e, inDead }, ...all(args.slice(0, 1))];
  if (head === "elim") {
    const x = plain(c, args[0]!);
    const clauses = arms(c.specs, e).rows.map((r) => ({ patterns: [r.pattern], body: r.body }));
    return [...(c.byCtor.has(x.head) ? all([instance(c, { name: head, clauses }, [x])]) : [{ expr: e, inDead }]), ...all(args.slice(0, 1))];
  }
  return [...keep(e), ...(head === "suc" ? keep(expr("+", args[0]!, expr("1"))) : []), ...all(args)];
}

function asks(c: Catalog, guard: Expr, bodies: AlwaysItem[], dead: ReadonlySet<string>): void {
  const found = bodies.flatMap((b) => always(c, b.expr, dead, b.inDead));
  const texts = new Set(found.map((item) => JSON.stringify(plain(c, item.expr))));
  const computes = (e: Expr) => texts.has(JSON.stringify(e));
  for (const { head, args } of conjuncts(guard)) {
    if (head === "true" || head === "false") continue;
    const [first, second] = args;
    const target = c.specs.guards.has(head) && targetOf(head);
    if (target && computes(expr(target, ...args))) continue;
    if (head === "ltb" && second!.head === LIMIT && ["+", "*"].includes(first!.head) &&
        numsBelowU64(first!) && minNat(first!) < LIMIT_BIG && computes(first!)) continue;
    const patterns = (xs: Expr[]) => head === "elim" ? xs.slice(1).map((arm) => arm.args[0]) : xs.length;
    const splits = ["cond", "elim"].includes(head)
      ? found.filter((item) => item.expr.head === head && same(plain(c, item.expr.args[0]!), first) && same(patterns(item.expr.args), patterns(args)))
      : [];
    if (!splits.length) reject(`it asks for more than the function needs: ${head}`);
    const arm = (xs: Expr[], i: number) => head === "elim" ? xs[i]!.args[1]! : xs[i]!;
    for (let i = 1; i < args.length; i++) {
      asks(c, arm(args, i), splits.map((item) => ({ expr: arm(item.expr.args, i), inDead: item.inDead })), dead);
    }
  }
}

function pairs(c: Catalog, guard: Definition, def: Definition): Row[] {
  const variable = (e: Expr) => !e.args.length && !c.byCtor.has(e.head);
  const variables = (e: Expr): string[] => variable(e) ? [e.head] : e.args.flatMap(variables);
  const at = (patterns: Expr[]) => plain(c, instance(c, guard, patterns));
  // The same name can stand for different inputs in the guard, in one of its cases and in the function.
  let serial = 0;
  const fresh = (p: Expr): Expr => variable(p) ? expr(`b2r_case_${serial++}`) : expr(p.head, ...p.args.map(fresh));
  const split = (patterns: Expr[]): Expr[][] => {
    const names = patterns.flatMap(variables);
    const e = conjuncts(at(patterns)).find((g) => g.head === "elim" && variable(g.args[0]!) && names.includes(g.args[0]!.head));
    if (!e) return [patterns];
    return arms(c.specs, e).rows.flatMap(({ pattern }) => {
      const env = new Map([[e.args[0]!.head, fresh(pattern)]]);
      return split(patterns.map((p) => replace(p, env)));
    });
  };
  const both = (p: Expr, q: Expr): Expr | undefined => {
    if (variable(q)) return p;
    if (variable(p)) return q;
    const xs = p.head === q.head ? p.args.map((x, i) => both(x, q.args[i]!)) : [undefined];
    return xs.every((x) => x !== undefined) ? expr(p.head, ...xs) : undefined;
  };
  const rows = def.clauses.map((r) => r.patterns.map(fresh));
  return guard.clauses.flatMap((r) => split(r.patterns.map(fresh))).flatMap((own) => rows.flatMap((row) => {
    const patterns = own.map((p, i) => both(p, row[i]!));
    return patterns.every((p) => p !== undefined) ? [{ patterns, guard: at(patterns), body: instance(c, def, patterns) }] : [];
  }));
}

function marked(g: Expr): Expr {
  const [first, ...rest] = g.args;
  switch (g.head) {
    case "false": return expr(MARK);
    case "&&": return expr("cond", marked(first!), marked(rest[0]!), expr("true"));
    case "cond": return expr("cond", first!, ...rest.map(marked));
    case "elim": return expr("elim", first!, ...rest.map((arm) => expr(arm.head, arm.args[0]!, marked(arm.args[1]!))));
    default: return expr("true");
  }
}

// The reader leaves out an arm that the types make impossible. So if it finds the mark that
// stands for `false`, there is an input that the guard rules out.
function checkFalse(c: Catalog, def: Definition, { patterns, guard, body }: Row): void {
  const term = marked(guard);
  if (!JSON.stringify(term).includes(MARK)) return;
  const fn = c.functions.get(def.name);
  if (!fn) {
    const host = def.name.startsWith("start_") && patterns[0]?.head === `${def.types[0]}Handle`;
    // Bend has U32.of_word(n, w) only for a word of n bits.
    const short = c.models.get(def.name) === "pack" && patterns[0]?.head === "suc" && patterns[1]?.head === "WNil";
    if (!host && !short) reject("it rules out a case that can happen");
    return;
  }
  // Nothing is a value of Empty, so no input gives one or has one.
  const goal = fn.result === "Empty" ? undefined : possible(() => obligation(c, fn, { patterns, body }));
  if (!goal || [...goal.scope.values()].some((v) => v.empty)) return;
  try { new Reader(c, 0).read(term, "Bool", goal.scope); }
  catch (e) {
    if (e instanceof NaNPayload) throw e;
    reject(`it rules out a case that can happen (${message(e)})`);
  }
}

/**
 * A contract says nothing about an input that its guard rules out. So a guard may ask only that
 * a sum or a product that the function computes fits in a u64, and that a call meets the guard
 * of its own function. It may rule out a case that the types make impossible, and a handle of
 * the host where a program starts.
 */
export function checkGuards(c: Catalog, required: Iterable<string>, outside?: Problem[]): Problem[] {
  const seenOwners = new Set<string>();
  return [...new Set([...c.specs.guards.keys(), ...required])].flatMap((name) => {
    try {
      const guard = c.specs.guards.get(name) ?? reject("it is a function, and no guard");
      const owner = targetOf(name);
      if (!owner) reject("it belongs to no function");
      if (seenOwners.has(owner)) reject(`duplicate guard for ${owner}`);
      seenOwners.add(owner);
      const def = c.specs.defs.get(owner) ?? reject("it belongs to no function");
      const types = def.types.slice(0, -1);
      if (!same(guard.types, [...types, "Bool"])) reject("it has other inputs than the function");
      cover(c.specs.data, types, guard.clauses.map((r) => r.patterns), name);
      const dead = c.deadOps.get(owner) ?? new Set<string>();
      for (const row of pairs(c, guard, def)) {
        asks(c, row.guard, [{ expr: row.body, inDead: false }], dead);
        checkFalse(c, def, row);
      }
      return [];
    } catch (e) {
      if (e instanceof NaNPayload && outside) {
        outside.push({ name, reason: e.message });
        return [];
      }
      return [{ name, reason: message(e) }];
    }
  });
}
