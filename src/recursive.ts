import { adtsInType, type IrAdt, type IrAdtField, type IrDef, type IrExpr, type IrModule, type IrParam, type IrPattern, type IrType } from "./ir.ts";
import { components } from "./graph.ts";
import type { Names } from "./names.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

export interface TreeLayout {
  /** One AnTT node-count function per recursive type. */
  readonly sizes: ReadonlyMap<string, string>;
  /** Includes records and enums transitively containing a tree. */
  readonly owned: ReadonlySet<string>;
  /** For each type that contains itself through others, the types of that cycle. */
  readonly cycles: ReadonlyMap<string, readonly string[]>;
}

/** Whether a field can hold its own type again, perhaps inside of another type. Such a field needs a box. */
export function childField(adt: IrAdt, field: IrAdtField, trees?: TreeLayout): boolean {
  if (field.type.kind !== "Adt") return false;
  return field.type.name === adt.shortName || trees?.cycles.get(adt.shortName)?.includes(field.type.name) === true;
}

function sizeTypeAtom(t: IrType): string {
  switch (t.kind) {
    case "Bool": return "Bool";
    case "Nat":
    case "U32":
    case "Char": return "ℕ";
    case "F32": return "b2r_float.Float";
    case "String": return "(List ℕ)";
    case "Maybe": return `(Option ${sizeTypeAtom(t.inner)})`;
    case "List": return `(List ${sizeTypeAtom(t.inner)})`;
    case "TypeVar": return t.name;
    case "Adt": return t.typeArgs?.length ? `(${t.name} ${t.typeArgs.map(sizeTypeAtom).join(" ")})` : t.name;
  }
}

// Boxes are a storage choice, not nodes of the inductive model.
export function sizeEquations(adt: IrAdt, trees: TreeLayout): string[] {
  const size = trees.sizes.get(adt.shortName)!;
  const tps = adt.typeParams ?? [];
  const tpSig = tps.length ? `${tps.map((p) => `(${p} : Type 0)`).join(" → ")} → ` : "";
  const selfApp = tps.length ? `${adt.shortName} ${tps.join(" ")}` : adt.shortName;
  const tpArgs = tps.length ? `${tps.join(" ")} ` : "";
  const lines = [`pub ${size} : ${tpSig}${selfApp} → ℕ`];
  for (const ctor of adt.ctors) {
    const terms = ["1"];
    const fields = ctor.fields.map((field, i) => {
      if (field.type.kind !== "Adt" || !childField(adt, field, trees)) return "_";
      const name = `child${i}`;
      const childTps = field.type.typeArgs?.length ? `${field.type.typeArgs.map(sizeTypeAtom).join(" ")} ` : "";
      terms.push(`(${trees.sizes.get(field.type.name)} ${childTps}${name})`);
      return name;
    });
    const pattern = fields.length ? `(${ctor.shortName} ${fields.join(" ")})` : ctor.shortName;
    lines.push(`${size} ${tpArgs}${pattern} = ${terms.join(" + ")}`);
  }
  return lines;
}

export function layoutAdts(types: ReadonlyMap<string, IrAdt>, recursion: "none" | "direct" | "mutual", specs?: Names): {
  readonly adts: IrAdt[];
  readonly trees?: TreeLayout;
} {
  const adts: IrAdt[] = [];
  const sizes = new Map<string, string>();
  const owned = new Set<string>();
  const cycles = new Map<string, readonly string[]>();
  const uses = (name: string): string[] => {
    const adt = types.get(name);
    if (!adt) throw new Bend2RattleUnsupportedError(name, "unknown ADT");
    return adt.ctors.flatMap((c) => c.fields.flatMap((f) => adtsInType(f.type)));
  };
  for (const group of components(types.keys(), uses)) {
    const recursive = group.some((name) => uses(name).some((used) => group.includes(used)));
    if (recursive && recursion === "none") throw new Bend2RattleUnsupportedError(group[0]!, "recursive user ADT is unsupported");
    if (group.length > 1 && recursion !== "mutual") {
      throw new Bend2RattleUnsupportedError(group[0]!, "mutually recursive user ADTs are unsupported");
    }
    for (const name of group) {
      const adt = types.get(name)!;
      adts.push(adt);
      if (recursive) {
        const size = `b2r_size_${name}`;
        sizes.set(name, specs?.claim(size) ?? size);
      }
      if (recursive || adt.typeParams?.length || uses(name).some((used) => owned.has(used))) owned.add(name);
      if (group.length > 1) cycles.set(name, group);
      // Only the fields of an enum are put in boxes.
      if (recursive) adt.kind = "enum";
      if (recursive && recursion === "direct" && adt.ctors.every((c) => c.fields.some((f) => childField(adt, f)))) {
        throw new Bend2RattleUnsupportedError(name, "recursive ADT needs a base constructor");
      }
    }
  }
  if (!sizes.size) return { adts: recursion === "none" ? [...types.values()] : adts };
  if (recursion === "direct" && types.has("Box")) throw new Bend2RattleUnsupportedError("Box", "reserved for tree storage");
  return { adts, trees: { sizes, owned, cycles } };
}

export function childBindings(adt: IrAdt, pat: Extract<IrPattern, { kind: "Ctor" }>, trees?: TreeLayout): string[] {
  const ctor = adt.ctors.find(c => c.shortName === pat.ctor);
  if (!ctor || ctor.fields.length !== pat.binds.length) {
    throw new Bend2RattleUnsupportedError(pat.ctor, "inconsistent constructor pattern");
  }
  return pat.binds.filter((_, i) => {
    const field = ctor.fields[i];
    return field && childField(adt, field, trees);
  });
}

const rebuilt = (ctor: string, fields: readonly string[]) => `${ctor}(${fields.join(",")})`;

/** Whether the first thing that a function does is to take this parameter apart. */
export function takesApart(def: IrDef, position: number): boolean {
  let { body } = def;
  while (body.kind === "Let") body = body.body;
  return body.kind === "Match" && body.scrutinee.kind === "Var" && body.scrutinee.name === def.params[position]!.rustName;
}

type Patterns = ReadonlyMap<string, IrPattern | { kind: "Alias"; value: IrExpr }>;

// A match can give the caller the fields instead of the whole argument.
function unchanged(arg: IrExpr, name: string, patterns: Patterns): boolean {
  if (arg.kind === "Var") {
    if (arg.name === name) return true;
    const binding = patterns.get(arg.name);
    if (binding?.kind === "Alias") return unchanged(binding.value, name, patterns);
  }
  const pat = patterns.get(name);
  switch (pat?.kind) {
    case "NatZero": return arg.kind === "NatLit" && arg.value === 0n;
    case "NatSucc": {
      if (arg.kind === "NatLit" && arg.value > 0n) return unchanged({ ...arg, value: arg.value - 1n }, pat.bind, patterns);
      if (arg.kind !== "Prim" || arg.op !== "Nat.add") return false;
      const [part, one] = arg.args;
      return one?.kind === "NatLit" && one.value === 1n && part !== undefined && unchanged(part, pat.bind, patterns);
    }
    case "Bool": return arg.kind === "BoolLit" && arg.value === pat.value;
    case "Ctor": return arg.kind === "Ctor" && arg.adt === pat.adt && arg.ctor === pat.ctor &&
      arg.args.length === pat.binds.length && pat.binds.every((bind, i) => arg.args[i] !== undefined && unchanged(arg.args[i], bind, patterns));
    case "Wildcard": return arg.kind === "Var" && arg.name === pat.bind;
    default: return false;
  }
}

// Record the pattern names up to and including the first strict part.
// AnTT wants the pattern itself, not e.g. p + 1 in place of suc p.
function descent(def: IrDef, args: readonly IrExpr[], smaller: ReadonlyMap<string, number>, patterns: Patterns): string[] | undefined {
  const prefix: string[] = [];
  for (const [i, param] of def.params.entries()) {
    const arg = args[i];
    if (!arg) return;
    if (!unchanged(arg, param.rustName, patterns)) {
      for (const [name, root] of smaller) {
        if (root === i && unchanged(arg, name, patterns)) return [...prefix, name];
      }
      return;
    }
    prefix.push(param.rustName);
  }
}

// Prefer a single parameter that gets smaller in every call.
export function decreasingParameter(def: IrDef): IrDef["decreasing"] {
  const roots = new Map(def.params.map((p, n) => [p.rustName, n]));
  let candidates = new Set(def.params.keys());
  const prefixes = new Map<Extract<IrExpr, { kind: "Call" }>, string[] | undefined>();
  // A part that was taken apart and is put together again is still that part.
  const partOf = (arg: IrExpr | undefined, smaller: ReadonlyMap<string, number>) =>
    arg?.kind === "Var" ? smaller.get(arg.name)
      : arg?.kind === "Ctor" && arg.args.every((x) => x.kind === "Var") ? smaller.get(rebuilt(arg.ctor, arg.args.map((x) => (x as { name: string }).name)))
      : undefined;
  const visit = (expr: IrExpr, smaller: ReadonlyMap<string, number>, patterns: Patterns): void => {
    const here = (child: IrExpr) => visit(child, smaller, patterns);
    switch (expr.kind) {
      case "Call":
        if (expr.fn === def.shortName) {
          candidates = new Set([...candidates].filter((n) => {
            return partOf(expr.args[n], smaller) === n;
          }));
          prefixes.set(expr, descent(def, expr.args, smaller, patterns));
        }
        return expr.args.forEach(here);
      case "Match": {
        here(expr.scrutinee);
        const target = expr.scrutinee.kind === "Var" ? expr.scrutinee.name : undefined;
        const root = target === undefined ? undefined : roots.get(target) ?? smaller.get(target);
        for (const { pattern, body } of expr.arms) {
          const inner = new Map(smaller);
          const binds = pattern.kind === "Ctor" ? pattern.binds : pattern.kind === "NatSucc" ? [pattern.bind] : [];
          for (const bind of binds) root === undefined ? inner.delete(bind) : inner.set(bind, root);
          const whole = target === undefined ? undefined : smaller.get(target);
          if (pattern.kind === "Ctor" && whole !== undefined) inner.set(rebuilt(pattern.ctor, binds), whole);
          visit(body, inner, target === undefined ? patterns : new Map(patterns).set(target, pattern));
        }
        return;
      }
      case "If": return [expr.cond, expr.thenBranch, expr.elseBranch].forEach(here);
      case "Let": {
        const inner = new Map(smaller);
        const bindings = new Map(patterns);
        for (const b of expr.bindings) {
          visit(b.value, smaller, bindings);
          const part = b.value.kind === "Var" ? smaller.get(b.value.name) : undefined;
          part === undefined ? inner.delete(b.name) : inner.set(b.name, part);
          bindings.set(b.name, { kind: "Alias", value: b.value });
        }
        return visit(expr.body, inner, bindings);
      }
      case "SomeLit": return here(expr.value);
      case "ListCons": return [expr.head, expr.tail].forEach(here);
      case "ListLit": return expr.items.forEach(here);
      case "Ctor":
      case "Prim": return expr.args.forEach(here);
      default: return;
    }
  };
  visit(def.body, new Map(), new Map());
  if (candidates.size) return Math.min(...candidates);
  if ([...prefixes.values()].includes(undefined)) return;
  for (const [call, names] of prefixes) call.patternArgs = names;
  return "lexicographic";
}

function collectExprCalls(expr: IrExpr, out = new Set<string>()): Set<string> {
  switch (expr.kind) {
    case "Call":
      out.add(expr.fn);
      expr.args.forEach((a) => collectExprCalls(a, out));
      return out;
    case "Match":
      collectExprCalls(expr.scrutinee, out);
      expr.arms.forEach((a) => collectExprCalls(a.body, out));
      return out;
    case "If":
      collectExprCalls(expr.cond, out);
      collectExprCalls(expr.thenBranch, out);
      collectExprCalls(expr.elseBranch, out);
      return out;
    case "Let":
      expr.bindings.forEach((b) => collectExprCalls(b.value, out));
      collectExprCalls(expr.body, out);
      return out;
    case "SomeLit": return collectExprCalls(expr.value, out);
    case "ListCons":
      collectExprCalls(expr.head, out);
      collectExprCalls(expr.tail, out);
      return out;
    case "ListLit":
      expr.items.forEach((x) => collectExprCalls(x, out));
      return out;
    case "Prim":
    case "Ctor":
      expr.args.forEach((a) => collectExprCalls(a, out));
      return out;
    default: return out;
  }
}

function mapExpr(expr: IrExpr, fn: (e: IrExpr) => IrExpr): IrExpr {
  const rec = (e: IrExpr): IrExpr => mapExpr(e, fn);
  let mapped: IrExpr;
  switch (expr.kind) {
    case "Call": mapped = { ...expr, args: expr.args.map(rec) }; break;
    case "Match": mapped = { ...expr, scrutinee: rec(expr.scrutinee), arms: expr.arms.map((a) => ({ ...a, body: rec(a.body) })) }; break;
    case "If": mapped = { ...expr, cond: rec(expr.cond), thenBranch: rec(expr.thenBranch), elseBranch: rec(expr.elseBranch) }; break;
    case "Let": mapped = { ...expr, bindings: expr.bindings.map((b) => ({ ...b, value: rec(b.value) })), body: rec(expr.body) }; break;
    case "SomeLit": mapped = { ...expr, value: rec(expr.value) }; break;
    case "ListCons": mapped = { ...expr, head: rec(expr.head), tail: rec(expr.tail) }; break;
    case "ListLit": mapped = { ...expr, items: expr.items.map(rec) }; break;
    case "Prim": mapped = { ...expr, args: expr.args.map(rec) }; break;
    case "Ctor": mapped = { ...expr, args: expr.args.map(rec) }; break;
    default: mapped = expr; break;
  }
  return fn(mapped);
}

function substVar(expr: IrExpr, name: string, by: IrExpr): IrExpr {
  const rec = (e: IrExpr): IrExpr => substVar(e, name, by);
  switch (expr.kind) {
    case "Var": return expr.name === name ? by : expr;
    case "Call": return { ...expr, args: expr.args.map(rec) };
    case "Match":
      return {
        ...expr,
        scrutinee: rec(expr.scrutinee),
        arms: expr.arms.map((a) => {
          const bound = a.pattern.kind === "Ctor" ? a.pattern.binds
            : a.pattern.kind === "NatSucc" ? [a.pattern.bind]
            : a.pattern.kind === "Wildcard" && a.pattern.bind ? [a.pattern.bind] : [];
          return bound.includes(name) ? a : { ...a, body: rec(a.body) };
        }),
      };
    case "If": return { ...expr, cond: rec(expr.cond), thenBranch: rec(expr.thenBranch), elseBranch: rec(expr.elseBranch) };
    case "Let": {
      const bindings: typeof expr.bindings = [];
      let shadowed = false;
      for (const b of expr.bindings) {
        bindings.push({ ...b, value: shadowed ? b.value : rec(b.value) });
        if (b.name === name) shadowed = true;
      }
      return { ...expr, bindings, body: shadowed ? expr.body : rec(expr.body) };
    }
    case "SomeLit": return { ...expr, value: rec(expr.value) };
    case "ListCons": return { ...expr, head: rec(expr.head), tail: rec(expr.tail) };
    case "ListLit": return { ...expr, items: expr.items.map(rec) };
    case "Prim": return { ...expr, args: expr.args.map(rec) };
    case "Ctor": return { ...expr, args: expr.args.map(rec) };
    default: return expr;
  }
}

/**
 * Check whether every call within a mutually recursive group passes a strict
 * subterm of the caller's decreasing parameter at the callee's decreasing
 * parameter, with all decreasing parameter types in one ADT cycle so `b2r_size`
 * strictly decreases on every call edge.
 */
function mutualDecreasing(group: readonly IrDef[], trees: TreeLayout | undefined): Map<string, IrDef["decreasing"]> | undefined {
  if (!trees) return;
  const byName = new Map(group.map((d) => [d.shortName, d]));
  const sameCycle = (a: string, b: string) => a === b || trees.cycles.get(a)?.includes(b) === true;

  // For each def, find candidate ADT parameters that belong to a tree cycle.
  const candidates = group.map((def) =>
    def.params.flatMap((p, i) => (p.type.kind === "Adt" && trees.sizes.has(p.type.name) ? [{ i, adt: p.type.name }] : [])));
  if (candidates.some((c) => c.length === 0)) return;

  // Choose one parameter per def from a shared ADT cycle, checking strict descent on every group call.
  const assign = new Map<string, number>();
  const check = (): boolean => {
    const partOf = (arg: IrExpr | undefined, smaller: ReadonlyMap<string, number>) =>
      arg?.kind === "Var" ? smaller.get(arg.name)
        : arg?.kind === "Ctor" && arg.args.every((x) => x.kind === "Var")
          ? smaller.get(rebuilt(arg.ctor, arg.args.map((x) => x.name)))
        : undefined;
    for (const def of group) {
      const myPos = assign.get(def.shortName)!;
      const myRoot = def.params[myPos]!.rustName;
      let ok = true;
      const visit = (expr: IrExpr, smaller: ReadonlyMap<string, number>): void => {
        if (!ok) return;
        switch (expr.kind) {
          case "Call":
            if (byName.has(expr.fn)) {
              const targetPos = assign.get(expr.fn)!;
              if (partOf(expr.args[targetPos], smaller) !== myPos) { ok = false; return; }
            }
            expr.args.forEach((a) => visit(a, smaller));
            return;
          case "Match": {
            visit(expr.scrutinee, smaller);
            const target = expr.scrutinee.kind === "Var" ? expr.scrutinee.name : undefined;
            const root = target === undefined ? undefined : target === myRoot ? myPos : smaller.get(target);
            for (const { pattern, body } of expr.arms) {
              const inner = new Map(smaller);
              const binds = pattern.kind === "Ctor" ? pattern.binds : pattern.kind === "NatSucc" ? [pattern.bind] : [];
              for (const bind of binds) root === undefined ? inner.delete(bind) : inner.set(bind, root);
              const whole = target === undefined ? undefined : smaller.get(target);
              if (pattern.kind === "Ctor" && whole !== undefined) inner.set(rebuilt(pattern.ctor, binds), whole);
              visit(body, inner);
            }
            return;
          }
          case "If": [expr.cond, expr.thenBranch, expr.elseBranch].forEach((x) => visit(x, smaller)); return;
          case "Let": {
            const inner = new Map(smaller);
            for (const b of expr.bindings) {
              visit(b.value, smaller);
              const part = b.value.kind === "Var" ? smaller.get(b.value.name) : undefined;
              part === undefined ? inner.delete(b.name) : inner.set(b.name, part);
            }
            visit(expr.body, inner);
            return;
          }
          case "SomeLit": visit(expr.value, smaller); return;
          case "ListCons": visit(expr.head, smaller); visit(expr.tail, smaller); return;
          case "ListLit": expr.items.forEach((x) => visit(x, smaller)); return;
          case "Ctor":
          case "Prim": expr.args.forEach((x) => visit(x, smaller)); return;
          default: return;
        }
      };
      visit(def.body, new Map());
      if (!ok) return false;
    }
    return true;
  };

  const search = (idx: number, cycleAdt?: string): boolean => {
    if (idx === group.length) return check();
    const def = group[idx]!;
    for (const { i, adt } of candidates[idx]!) {
      if (cycleAdt !== undefined && !sameCycle(cycleAdt, adt)) continue;
      assign.set(def.shortName, i);
      if (search(idx + 1, cycleAdt ?? adt)) return true;
    }
    return false;
  };
  if (search(0)) return assign;

  // Fallback: two-parameter lexicographic mutual descent, where every edge
  // either strictly decreases component 0 or keeps component 0 unchanged while
  // strictly decreasing component 1.
  const lexPair = new Map<string, readonly [number, number]>();
  const checkLex = (): boolean => {
    const partOf = (arg: IrExpr | undefined, smaller: ReadonlyMap<string, number>) =>
      arg?.kind === "Var" ? smaller.get(arg.name)
        : arg?.kind === "Ctor" && arg.args.every((x) => x.kind === "Var")
          ? smaller.get(rebuilt(arg.ctor, arg.args.map((x) => x.name)))
        : undefined;
    for (const def of group) {
      const [p0, p1] = lexPair.get(def.shortName)!;
      const r0 = def.params[p0]!.rustName;
      const r1 = def.params[p1]!.rustName;
      const roots = new Map([[r0, p0], [r1, p1]]);
      let ok = true;
      const visit = (expr: IrExpr, smaller: ReadonlyMap<string, number>, patterns: Patterns): void => {
        if (!ok) return;
        switch (expr.kind) {
          case "Call":
            if (byName.has(expr.fn)) {
              const [t0, t1] = lexPair.get(expr.fn)!;
              const a0 = expr.args[t0];
              const a1 = expr.args[t1];
              const dec0 = partOf(a0, smaller) === p0;
              const eq0 = a0 !== undefined && unchanged(a0, r0, patterns);
              const dec1 = partOf(a1, smaller) === p1;
              if (!dec0 && !(eq0 && dec1)) { ok = false; return; }
            }
            expr.args.forEach((a) => visit(a, smaller, patterns));
            return;
          case "Match": {
            visit(expr.scrutinee, smaller, patterns);
            const target = expr.scrutinee.kind === "Var" ? expr.scrutinee.name : undefined;
            const root = target === undefined ? undefined : roots.get(target) ?? smaller.get(target);
            for (const { pattern, body } of expr.arms) {
              const inner = new Map(smaller);
              const binds = pattern.kind === "Ctor" ? pattern.binds : pattern.kind === "NatSucc" ? [pattern.bind] : [];
              for (const bind of binds) root === undefined ? inner.delete(bind) : inner.set(bind, root);
              const whole = target === undefined ? undefined : smaller.get(target);
              if (pattern.kind === "Ctor" && whole !== undefined) inner.set(rebuilt(pattern.ctor, binds), whole);
              const nextPatterns = new Map(patterns);
              for (const bind of binds) nextPatterns.delete(bind);
              if (pattern.kind === "Wildcard" && pattern.bind) nextPatterns.delete(pattern.bind);
              if (target !== undefined) nextPatterns.set(target, pattern);
              visit(body, inner, nextPatterns);
            }
            return;
          }
          case "If": [expr.cond, expr.thenBranch, expr.elseBranch].forEach((x) => visit(x, smaller, patterns)); return;
          case "Let": {
            const inner = new Map(smaller);
            const nextPatterns = new Map(patterns);
            for (const b of expr.bindings) {
              visit(b.value, smaller, nextPatterns);
              const part = b.value.kind === "Var" ? smaller.get(b.value.name) : undefined;
              part === undefined ? inner.delete(b.name) : inner.set(b.name, part);
              nextPatterns.set(b.name, { kind: "Alias", value: b.value });
            }
            visit(expr.body, inner, nextPatterns);
            return;
          }
          case "SomeLit": visit(expr.value, smaller, patterns); return;
          case "ListCons": visit(expr.head, smaller, patterns); visit(expr.tail, smaller, patterns); return;
          case "ListLit": expr.items.forEach((x) => visit(x, smaller, patterns)); return;
          case "Ctor":
          case "Prim": expr.args.forEach((x) => visit(x, smaller, patterns)); return;
          default: return;
        }
      };
      visit(def.body, new Map(), new Map());
      if (!ok) return false;
    }
    return true;
  };
  const searchLex = (idx: number, c0?: string, c1?: string): boolean => {
    if (idx === group.length) return checkLex();
    const def = group[idx]!;
    for (const a of candidates[idx]!) {
      if (c0 !== undefined && !sameCycle(c0, a.adt)) continue;
      for (const b of candidates[idx]!) {
        if (b.i === a.i) continue;
        if (c1 !== undefined && !sameCycle(c1, b.adt)) continue;
        lexPair.set(def.shortName, [a.i, b.i]);
        if (searchLex(idx + 1, c0 ?? a.adt, c1 ?? b.adt)) return true;
      }
    }
    return false;
  };
  if (searchLex(0)) return new Map(group.map((d) => [d.shortName, "lexicographic" as const]));
}

/**
 * Bend accepts a self-call that wraps a strict subterm back into the same
 * constructor, such as `Arr{Con{h, t}}` calling `f(Arr{t})`. AnTT requires
 * strict structural descent on pattern arguments, so split each such
 * constructor arm into a worker taking that constructor's fields directly.
 */
export function splitWrappedRecursion(
  def: IrDef,
  adtByName: ReadonlyMap<string, IrAdt>,
  trees: TreeLayout | undefined,
  makeWorker: (ctorName: string, params: IrParam[], body: IrExpr) => IrDef,
): { readonly workers: IrDef[] } | undefined {
  if (def.body.kind !== "Match" || def.body.scrutinee.kind !== "Var") return;
  const scrutinee = def.body.scrutinee.name;
  const pos = def.params.findIndex((p) => p.rustName === scrutinee);
  if (pos < 0) return;
  const param = def.params[pos]!;
  if (param.type.kind !== "Adt") return;
  const adt = adtByName.get(param.type.name);
  if (!adt) return;

  // Find constructor arms that make a self-call wrapping a strict subterm of a
  // field back into the same constructor.
  const wrappedCtors = new Set<string>();
  for (const arm of def.body.arms) {
    if (arm.pattern.kind !== "Ctor" || arm.pattern.adt !== adt.shortName || arm.pattern.binds.length === 0) continue;
    const { ctor, binds } = arm.pattern;
    const fieldRoots = new Map(binds.map((b, i) => [b, i]));
    const visit = (expr: IrExpr, smaller: ReadonlyMap<string, number>): void => {
      switch (expr.kind) {
        case "Call": {
          if (expr.fn === def.shortName) {
            const arg = expr.args[pos];
            if (arg?.kind === "Ctor" && arg.adt === adt.shortName && arg.ctor === ctor && arg.args.length === binds.length) {
              let strictlySmaller = false;
              let valid = true;
              for (let j = 0; j < binds.length; j++) {
                const a = arg.args[j]!;
                if (a.kind === "Var" && smaller.get(a.name) === j) {
                  strictlySmaller = true;
                } else if (a.kind === "Var" && a.name === binds[j]) {
                  // unchanged field
                } else {
                  valid = false;
                  break;
                }
              }
              if (valid && strictlySmaller) wrappedCtors.add(ctor);
            }
          }
          expr.args.forEach((a) => visit(a, smaller));
          return;
        }
        case "Match": {
          visit(expr.scrutinee, smaller);
          const target = expr.scrutinee.kind === "Var" ? expr.scrutinee.name : undefined;
          const root = target === undefined ? undefined : fieldRoots.get(target) ?? smaller.get(target);
          for (const innerArm of expr.arms) {
            const inner = new Map(smaller);
            const innerBinds = innerArm.pattern.kind === "Ctor" ? innerArm.pattern.binds
              : innerArm.pattern.kind === "NatSucc" ? [innerArm.pattern.bind] : [];
            for (const b of innerBinds) root === undefined ? inner.delete(b) : inner.set(b, root);
            visit(innerArm.body, inner);
          }
          return;
        }
        case "If": [expr.cond, expr.thenBranch, expr.elseBranch].forEach((x) => visit(x, smaller)); return;
        case "Let": {
          const inner = new Map(smaller);
          for (const b of expr.bindings) {
            visit(b.value, smaller);
            const part = b.value.kind === "Var" ? smaller.get(b.value.name) : undefined;
            part === undefined ? inner.delete(b.name) : inner.set(b.name, part);
          }
          visit(expr.body, inner);
          return;
        }
        case "SomeLit": visit(expr.value, smaller); return;
        case "ListCons": visit(expr.head, smaller); visit(expr.tail, smaller); return;
        case "ListLit": expr.items.forEach((x) => visit(x, smaller)); return;
        case "Ctor":
        case "Prim": expr.args.forEach((x) => visit(x, smaller)); return;
        default: return;
      }
    };
    visit(arm.body, new Map());
  }
  if (wrappedCtors.size === 0) {
    return splitLexWrappedRecursion(def, adtByName, trees, makeWorker);
  }

  // Allocate a worker for each wrapped constructor arm.
  const otherParamNames = new Set(def.params.filter((_, i) => i !== pos).map((p) => p.rustName));
  const workersByCtor = new Map<string, { worker: IrDef; binds: readonly string[]; rawBody: IrExpr }>();
  const workers: IrDef[] = [];
  for (const arm of def.body.arms) {
    const pat = arm.pattern;
    if (pat.kind !== "Ctor" || !wrappedCtors.has(pat.ctor)) continue;
    const ctorDef = adt.ctors.find((c) => c.shortName === pat.ctor);
    if (!ctorDef || ctorDef.fields.length !== pat.binds.length) return;
    // Avoid parameter name clashes with the outer parameters.
    let rawBody = arm.body;
    const binds = pat.binds.map((b, j) => {
      if (!otherParamNames.has(b)) return b;
      const fresh = `${b}_f${j}`;
      rawBody = substVar(rawBody, b, { kind: "Var", name: fresh });
      return fresh;
    });
    // Replace any free reference to the whole scrutinee with the reconstructed constructor.
    rawBody = substVar(rawBody, scrutinee, {
      kind: "Ctor",
      adt: adt.shortName,
      ctor: pat.ctor,
      args: binds.map((b) => ({ kind: "Var", name: b })),
    });
    const fieldParams: IrParam[] = ctorDef.fields.map((f, j) => ({
      name: binds[j]!,
      rustName: binds[j]!,
      quant: param.quant,
      type: f.type,
    }));
    const workerParams = [...def.params.slice(0, pos), ...fieldParams, ...def.params.slice(pos + 1)];
    const worker = makeWorker(pat.ctor, workerParams, rawBody);
    workersByCtor.set(pat.ctor, { worker, binds, rawBody });
    workers.push(worker);
  }

  // Rewrite `def(..., Ctor(args...), ...)` to `worker(..., args..., ...)` everywhere in the group.
  const rewrite = (expr: IrExpr): IrExpr =>
    mapExpr(expr, (e) => {
      if (e.kind !== "Call" || e.fn !== def.shortName) return e;
      const arg = e.args[pos];
      if (arg?.kind !== "Ctor" || arg.adt !== adt.shortName) return e;
      const target = workersByCtor.get(arg.ctor);
      if (!target) return e;
      return {
        kind: "Call",
        fn: target.worker.shortName,
        args: [...e.args.slice(0, pos), ...arg.args, ...e.args.slice(pos + 1)],
      };
    });

  // Save original body/calls so we can roll back if termination still cannot be established.
  const origBody = def.body;
  const origCalls = def.calls;
  const origRecursive = def.recursive;
  const origDecreasing = def.decreasing;

  for (const { worker, rawBody } of workersByCtor.values()) {
    worker.body = rewrite(rawBody);
    worker.calls = collectExprCalls(worker.body);
  }
  def.body = {
    ...origBody,
    arms: origBody.arms.map((arm) => {
      if (arm.pattern.kind === "Ctor" && workersByCtor.has(arm.pattern.ctor)) {
        const { worker } = workersByCtor.get(arm.pattern.ctor)!;
        const callArgs: IrExpr[] = [
          ...def.params.slice(0, pos).map((p): IrExpr => ({ kind: "Var", name: p.rustName })),
          ...arm.pattern.binds.map((b): IrExpr => ({ kind: "Var", name: b })),
          ...def.params.slice(pos + 1).map((p): IrExpr => ({ kind: "Var", name: p.rustName })),
        ];
        return { ...arm, body: { kind: "Call", fn: worker.shortName, args: callArgs } };
      }
      return { ...arm, body: rewrite(arm.body) };
    }),
  };
  def.calls = collectExprCalls(def.body);

  // Verify every resulting SCC terminates cleanly.
  const all = [def, ...workers];
  const allByName = new Map(all.map((d) => [d.shortName, d]));
  const sccs = components(all.map((d) => d.shortName), (n) => [...allByName.get(n)!.calls].filter((c) => allByName.has(c)));
  const recMembers = new Set<string>();
  const decMap = new Map<string, IrDef["decreasing"]>();
  for (const scc of sccs) {
    if (scc.length === 1) {
      const d = allByName.get(scc[0]!)!;
      if (!d.calls.has(d.shortName)) continue;
      const order = decreasingParameter(d);
      if (order === undefined) {
        def.body = origBody; def.calls = origCalls; def.recursive = origRecursive; def.decreasing = origDecreasing;
        return;
      }
      recMembers.add(d.shortName);
      decMap.set(d.shortName, order);
    } else {
      const assigned = mutualDecreasing(scc.map((n) => allByName.get(n)!), trees);
      if (!assigned) {
        def.body = origBody; def.calls = origCalls; def.recursive = origRecursive; def.decreasing = origDecreasing;
        return;
      }
      for (const [n, p] of assigned) {
        recMembers.add(n);
        decMap.set(n, p);
      }
    }
  }
  for (const d of all) {
    d.recursive = recMembers.has(d.shortName);
    d.decreasing = decMap.get(d.shortName);
  }
  return { workers };
}

/**
 * Lexicographic variant of `splitWrappedRecursion`: when `def` matches
 * `param[p0]` on `C0(e...)` and then `param[p1]` on `C1(xs...)`, calling
 * `def(..., C0(e...), ..., C1(t...), ...)` with `C0(e...)` unchanged and a
 * field of `C1` strictly smaller, split `(C0, C1)` into a mutual worker taking
 * the unwrapped fields of both constructors.
 */
function splitLexWrappedRecursion(
  def: IrDef,
  adtByName: ReadonlyMap<string, IrAdt>,
  trees: TreeLayout | undefined,
  makeWorker: (ctorName: string, params: IrParam[], body: IrExpr) => IrDef,
): { readonly workers: IrDef[] } | undefined {
  if (def.body.kind !== "Match" || def.body.scrutinee.kind !== "Var") return;
  const s0 = def.body.scrutinee.name;
  const p0 = def.params.findIndex((p) => p.rustName === s0);
  if (p0 < 0) return;
  const param0 = def.params[p0]!;
  if (param0.type.kind !== "Adt") return;
  const adt0 = adtByName.get(param0.type.name);
  if (!adt0) return;

  type Spec = {
    readonly p1: number;
    readonly s1: string;
    readonly adt1: IrAdt;
    readonly c0: string;
    readonly b0: readonly string[];
    readonly c1: string;
    readonly b1: readonly string[];
    readonly rawBody: IrExpr;
  };
  const specs: Spec[] = [];
  for (const arm0 of def.body.arms) {
    const pat0 = arm0.pattern;
    if (pat0.kind !== "Ctor" || pat0.adt !== adt0.shortName || pat0.binds.length === 0) continue;
    if (arm0.body.kind !== "Match" || arm0.body.scrutinee.kind !== "Var") continue;
    const s1 = arm0.body.scrutinee.name;
    const p1 = def.params.findIndex((p, i) => i !== p0 && p.rustName === s1);
    if (p1 < 0) continue;
    const param1 = def.params[p1]!;
    if (param1.type.kind !== "Adt") continue;
    const adt1 = adtByName.get(param1.type.name);
    if (!adt1) continue;
    for (const arm1 of arm0.body.arms) {
      const pat1 = arm1.pattern;
      if (pat1.kind !== "Ctor" || pat1.adt !== adt1.shortName || pat1.binds.length === 0) continue;
      const fieldRoots = new Map(pat1.binds.map((b, i) => [b, i]));
      let wrapped = false;
      const visit = (expr: IrExpr, smaller: ReadonlyMap<string, number>): void => {
        if (wrapped) return;
        switch (expr.kind) {
          case "Call": {
            if (expr.fn === def.shortName) {
              const a0 = expr.args[p0];
              const a1 = expr.args[p1];
              const same0 = a0?.kind === "Ctor" && a0.adt === adt0.shortName && a0.ctor === pat0.ctor &&
                a0.args.length === pat0.binds.length &&
                a0.args.every((x, j) => x.kind === "Var" && x.name === pat0.binds[j]);
              if (same0 && a1?.kind === "Ctor" && a1.adt === adt1.shortName && a1.ctor === pat1.ctor &&
                  a1.args.length === pat1.binds.length) {
                let strict = false;
                let valid = true;
                for (let j = 0; j < pat1.binds.length; j++) {
                  const x = a1.args[j]!;
                  if (x.kind === "Var" && smaller.get(x.name) === j) strict = true;
                  else if (x.kind === "Var" && x.name === pat1.binds[j]) { /* unchanged */ }
                  else { valid = false; break; }
                }
                if (valid && strict) wrapped = true;
              }
            }
            expr.args.forEach((a) => visit(a, smaller));
            return;
          }
          case "Match": {
            visit(expr.scrutinee, smaller);
            const target = expr.scrutinee.kind === "Var" ? expr.scrutinee.name : undefined;
            const root = target === undefined ? undefined : fieldRoots.get(target) ?? smaller.get(target);
            for (const innerArm of expr.arms) {
              const inner = new Map(smaller);
              const innerBinds = innerArm.pattern.kind === "Ctor" ? innerArm.pattern.binds
                : innerArm.pattern.kind === "NatSucc" ? [innerArm.pattern.bind] : [];
              for (const b of innerBinds) root === undefined ? inner.delete(b) : inner.set(b, root);
              visit(innerArm.body, inner);
            }
            return;
          }
          case "If": [expr.cond, expr.thenBranch, expr.elseBranch].forEach((x) => visit(x, smaller)); return;
          case "Let": {
            const inner = new Map(smaller);
            for (const b of expr.bindings) {
              visit(b.value, smaller);
              const part = b.value.kind === "Var" ? smaller.get(b.value.name) : undefined;
              part === undefined ? inner.delete(b.name) : inner.set(b.name, part);
            }
            visit(expr.body, inner);
            return;
          }
          case "SomeLit": visit(expr.value, smaller); return;
          case "ListCons": visit(expr.head, smaller); visit(expr.tail, smaller); return;
          case "ListLit": expr.items.forEach((x) => visit(x, smaller)); return;
          case "Ctor":
          case "Prim": expr.args.forEach((x) => visit(x, smaller)); return;
          default: return;
        }
      };
      visit(arm1.body, new Map());
      if (wrapped) specs.push({ p1, s1, adt1, c0: pat0.ctor, b0: pat0.binds, c1: pat1.ctor, b1: pat1.binds, rawBody: arm1.body });
    }
  }
  if (specs.length === 0) return;

  type Entry = Spec & { readonly worker: IrDef; readonly body: IrExpr };
  const byKey = new Map<string, Entry>();
  const workers: IrDef[] = [];
  for (const spec of specs) {
    const ctor0 = adt0.ctors.find((c) => c.shortName === spec.c0);
    const ctor1 = spec.adt1.ctors.find((c) => c.shortName === spec.c1);
    if (!ctor0 || !ctor1 || ctor0.fields.length !== spec.b0.length || ctor1.fields.length !== spec.b1.length) return;
    const otherNames = new Set(def.params.filter((_, i) => i !== p0 && i !== spec.p1).map((p) => p.rustName));
    let body = spec.rawBody;
    const claim = (name: string, tag: string) => {
      if (!otherNames.has(name)) { otherNames.add(name); return name; }
      const fresh = `${name}_${tag}`;
      otherNames.add(fresh);
      body = substVar(body, name, { kind: "Var", name: fresh });
      return fresh;
    };
    const b0 = spec.b0.map((b, j) => claim(b, `a${j}`));
    const b1 = spec.b1.map((b, j) => claim(b, `b${j}`));
    body = substVar(body, s0, { kind: "Ctor", adt: adt0.shortName, ctor: spec.c0, args: b0.map((n) => ({ kind: "Var", name: n })) });
    body = substVar(body, spec.s1, { kind: "Ctor", adt: spec.adt1.shortName, ctor: spec.c1, args: b1.map((n) => ({ kind: "Var", name: n })) });
    const f0: IrParam[] = ctor0.fields.map((f, j) => ({ name: b0[j]!, rustName: b0[j]!, quant: param0.quant, type: f.type }));
    const f1: IrParam[] = ctor1.fields.map((f, j) => ({ name: b1[j]!, rustName: b1[j]!, quant: def.params[spec.p1]!.quant, type: f.type }));
    const workerParams = def.params.flatMap((p, i) => i === p0 ? f0 : i === spec.p1 ? f1 : [p]);
    const worker = makeWorker(`${spec.c0}_${spec.c1}`, workerParams, body);
    byKey.set(`${spec.c0}\0${spec.p1}\0${spec.c1}`, { ...spec, worker, body });
    workers.push(worker);
  }

  const rewrite = (expr: IrExpr): IrExpr =>
    mapExpr(expr, (e) => {
      if (e.kind !== "Call" || e.fn !== def.shortName) return e;
      const a0 = e.args[p0];
      if (a0?.kind !== "Ctor" || a0.adt !== adt0.shortName) return e;
      for (const entry of byKey.values()) {
        if (entry.c0 !== a0.ctor) continue;
        const a1 = e.args[entry.p1];
        if (a1?.kind !== "Ctor" || a1.adt !== entry.adt1.shortName || a1.ctor !== entry.c1) continue;
        return {
          kind: "Call",
          fn: entry.worker.shortName,
          args: e.args.flatMap((arg, i) => i === p0 ? a0.args : i === entry.p1 ? a1.args : [arg]),
        };
      }
      return e;
    });

  const origBody = def.body;
  const origCalls = def.calls;
  const origRecursive = def.recursive;
  const origDecreasing = def.decreasing;

  for (const entry of byKey.values()) {
    entry.worker.body = rewrite(entry.body);
    entry.worker.calls = collectExprCalls(entry.worker.body);
  }
  def.body = {
    ...origBody,
    arms: origBody.arms.map((arm0) => {
      const pat0 = arm0.pattern;
      if (pat0.kind === "Ctor" && arm0.body.kind === "Match" && arm0.body.scrutinee.kind === "Var") {
        const s1 = arm0.body.scrutinee.name;
        const p1 = def.params.findIndex((p, i) => i !== p0 && p.rustName === s1);
        if (p1 >= 0) {
          return {
            ...arm0,
            body: {
              ...arm0.body,
              arms: arm0.body.arms.map((arm1) => {
                const pat1 = arm1.pattern;
                if (pat1.kind !== "Ctor") return { ...arm1, body: rewrite(arm1.body) };
                const entry = byKey.get(`${pat0.ctor}\0${p1}\0${pat1.ctor}`);
                if (!entry) return { ...arm1, body: rewrite(arm1.body) };
                const callArgs: IrExpr[] = def.params.flatMap((p, i) =>
                  i === p0 ? pat0.binds.map((b): IrExpr => ({ kind: "Var", name: b }))
                  : i === p1 ? pat1.binds.map((b): IrExpr => ({ kind: "Var", name: b }))
                  : [{ kind: "Var", name: p.rustName }]);
                return { ...arm1, body: { kind: "Call", fn: entry.worker.shortName, args: callArgs } };
              }),
            },
          };
        }
      }
      return { ...arm0, body: rewrite(arm0.body) };
    }),
  };
  def.calls = collectExprCalls(def.body);

  const all = [def, ...workers];
  const allByName = new Map(all.map((d) => [d.shortName, d]));
  const sccs = components(all.map((d) => d.shortName), (n) => [...allByName.get(n)!.calls].filter((c) => allByName.has(c)));
  const recMembers = new Set<string>();
  const decMap = new Map<string, IrDef["decreasing"]>();
  for (const scc of sccs) {
    if (scc.length === 1) {
      const d = allByName.get(scc[0]!)!;
      if (!d.calls.has(d.shortName)) continue;
      const order = decreasingParameter(d);
      if (order === undefined) {
        def.body = origBody; def.calls = origCalls; def.recursive = origRecursive; def.decreasing = origDecreasing;
        return;
      }
      recMembers.add(d.shortName);
      decMap.set(d.shortName, order);
    } else {
      const assigned = mutualDecreasing(scc.map((n) => allByName.get(n)!), trees);
      if (!assigned) {
        def.body = origBody; def.calls = origCalls; def.recursive = origRecursive; def.decreasing = origDecreasing;
        return;
      }
      for (const [n, p] of assigned) {
        recMembers.add(n);
        decMap.set(n, p);
      }
    }
  }
  for (const d of all) {
    d.recursive = recMembers.has(d.shortName);
    d.decreasing = decMap.get(d.shortName);
  }
  return { workers };
}

// The checked source can use a different termination argument. Only emit
// recursion equations for which the generated first-argument measure applies.
export function checkTreeRecursion(ir: IrModule, trees: TreeLayout): void {
  const names = new Set(ir.defs.map(d => d.anttName));
  for (const adt of ir.adts) {
    names.add(adt.shortName);
    for (const ctor of adt.ctors) names.add(ctor.shortName);
  }
  for (const size of trees.sizes.values()) {
    if (names.has(size)) throw new Bend2RattleUnsupportedError(size, "tree measure name collision");
  }
  for (const group of ir.recursiveGroups) {
    if (group.length > 1) {
      throw new Bend2RattleUnsupportedError(group.join(", "), "mutual recursion in tree modules");
    }
    const def = ir.defByName.get(group[0] ?? "");
    const first = def?.params[0];
    if (!def || !first || first.type.kind !== "Adt") continue;
    const adt = ir.adtByName.get(first.type.name);
    if (!adt || !trees.sizes.has(first.type.name) || def.body.kind !== "Match" ||
        def.body.scrutinee.kind !== "Var" || def.body.scrutinee.name !== first.rustName) {
      throw new Bend2RattleUnsupportedError(def.shortName, "expected a match on the first tree parameter");
    }
    checkCalls(def.body, { adt, root: first.rustName, fn: def.shortName }, new Set());
  }
}

interface Traversal {
  readonly adt: IrAdt;
  readonly root: string;
  readonly fn: string;
}

function checkCalls(expr: IrExpr, traversal: Traversal, smaller: ReadonlySet<string>): void {
  const visit = (child: IrExpr) => checkCalls(child, traversal, smaller);
  switch (expr.kind) {
    case "Call": {
      const arg = expr.args[0];
      if (expr.fn === traversal.fn && (arg?.kind !== "Var" || !smaller.has(arg.name))) {
        throw new Bend2RattleUnsupportedError(expr.fn, "recursive call must descend to a child field");
      }
      expr.args.forEach(visit);
      return;
    }
    case "Match": {
      const target = expr.scrutinee;
      visit(target);
      const related = target.kind === "Var" && (target.name === traversal.root || smaller.has(target.name));
      for (const { pattern, body } of expr.arms) {
        if (related && pattern.kind === "Ctor" && pattern.adt === traversal.adt.shortName) {
          const children = childBindings(traversal.adt, pattern);
          checkCalls(body, traversal, new Set([...smaller, ...children]));
        } else {
          visit(body);
        }
      }
      return;
    }
    case "If":
      visit(expr.cond);
      visit(expr.thenBranch);
      visit(expr.elseBranch);
      return;
    case "Let":
      expr.bindings.forEach(b => visit(b.value));
      visit(expr.body);
      return;
    case "ListLit": return expr.items.forEach(visit);
    case "ListCons":
      visit(expr.head);
      visit(expr.tail);
      return;
    case "SomeLit": return visit(expr.value);
    case "Prim":
    case "Ctor": return expr.args.forEach(visit);
    case "ListNil":
    case "NoneLit":
    case "Var":
    case "BoolLit":
    case "NatLit":
    case "U32Lit":
    case "F32Lit":
    case "Impossible":
    case "StrLit": return;
    default: return expr satisfies never;
  }
}
