// Walks over the IR that the kernels share: what runs, which names it needs,
// and which calls are the array operations of Base.
import type { IrDef, IrExpr, IrPattern, IrType } from "./ir.ts";

export type Let = Extract<IrExpr, { kind: "Let" }>;
export type Call = Extract<IrExpr, { kind: "Call" }>;

/** The parts that run, in their order. The stand-in of an impossible branch is not one. */
export function parts(e: IrExpr): readonly IrExpr[] {
  switch (e.kind) {
    case "Ctor": case "Prim": case "Call": return e.args;
    case "If": return [e.cond, e.thenBranch, e.elseBranch];
    case "Let": return [...e.bindings.map((b) => b.value), e.body];
    case "Match": return [e.scrutinee, ...e.arms.map((a) => a.body)];
    case "SomeLit": return [e.value];
    case "ListLit": return e.items;
    case "ListCons": return [e.head, e.tail];
    default: return [];
  }
}

export function walk(e: IrExpr, visit: (e: IrExpr) => void): void {
  visit(e);
  for (const part of parts(e)) walk(part, visit);
}

export const some = (e: IrExpr, test: (e: IrExpr) => boolean): boolean => test(e) || parts(e).some((p) => some(p, test));

export function binds(p: IrPattern): string[] {
  switch (p.kind) {
    case "Wildcard": return p.bind ? [p.bind] : [];
    case "Some": case "NatSucc": return [p.bind];
    case "ListCons": return [p.head, p.tail];
    case "Ctor": return p.binds;
    default: return [];
  }
}

/** The names that `e` takes from around it, in the order of their first use. */
export function free(e: IrExpr, bound: ReadonlySet<string> = new Set(), found = new Set<string>()): Set<string> {
  if (e.kind === "Var") {
    if (!bound.has(e.name)) found.add(e.name);
  } else if (e.kind === "Let") {
    let scope = bound;
    for (const b of e.bindings) {
      // The values of a parallel let do not see each other.
      free(b.value, e.parallel ? bound : scope, found);
      scope = new Set([...scope, b.name]);
    }
    free(e.body, scope, found);
  } else if (e.kind === "Match") {
    free(e.scrutinee, bound, found);
    for (const a of e.arms) free(a.body, new Set([...bound, ...binds(a.pattern)]), found);
  } else {
    for (const part of parts(e)) free(part, bound, found);
  }
  return found;
}

/** Without the lets that nothing uses: Bend does not run them, and what they would do to an array is not done. */
export function prune(e: IrExpr): IrExpr {
  switch (e.kind) {
    case "Ctor": case "Prim": case "Call": return { ...e, args: e.args.map(prune) };
    case "If": return { ...e, cond: prune(e.cond), thenBranch: prune(e.thenBranch), elseBranch: prune(e.elseBranch) };
    case "Match": return { ...e, scrutinee: prune(e.scrutinee), arms: e.arms.map((a) => ({ ...a, body: prune(a.body) })) };
    case "Let": {
      const body = prune(e.body);
      if (e.strict) return { ...e, bindings: e.bindings.map((b) => ({ ...b, value: prune(b.value) })), body };
      const live = free(body);
      if (e.parallel) {
        const kept = e.bindings.filter((b) => live.has(b.name)).map((b) => ({ ...b, value: prune(b.value) }));
        return kept.length > 0 ? { ...e, bindings: kept, body } : body;
      }
      const kept: Let["bindings"] = [];
      for (const b of e.bindings.toReversed()) {
        if (!live.has(b.name)) continue;
        const value = prune(b.value);
        live.delete(b.name);
        for (const name of free(value)) live.add(name);
        kept.unshift({ ...b, value });
      }
      return kept.length > 0 ? { ...e, bindings: kept, body } : body;
    }
    default: return e;
  }
}

/** Whether every call of `name` in `e` is the last thing that `e` does. */
export function onlyLast(e: IrExpr, name: string): boolean {
  const calls = (x: IrExpr) => some(x, (y) => y.kind === "Call" && y.fn === name);
  switch (e.kind) {
    case "Let": return !e.bindings.some((b) => calls(b.value)) && onlyLast(e.body, name);
    case "If": return e.strict ? !calls(e) : !calls(e.cond) && onlyLast(e.thenBranch, name) && onlyLast(e.elseBranch, name);
    case "Match": return !calls(e.scrutinee) && e.arms.every((a) => onlyLast(a.body, name));
    case "Call": return !e.args.some(calls);
    default: return !calls(e);
  }
}

const GENERIC = /^Array\.(new|size|get|set|swap|clone)\.[^.]+$/;
const ATOMIC = /^Array\.(atomic\.(?:add|min|max|and|or|xor|fadd|exch|cas))$/;
const WORD = /^U32\.(max|min)$/;

/**
 * The operation of Base that this definition is, if a kernel does it by itself: on an array
 * in place on the heap, or on two words. Base writes the first as walks down a tree and the
 * second bit by bit; the name and the types of the parameters tell them.
 */
export function baseOp(def: IrDef, isArray: (t: IrType) => boolean): string | undefined {
  const op = (GENERIC.exec(def.shortName) ?? ATOMIC.exec(def.shortName) ?? WORD.exec(def.shortName))?.[1];
  if (!op) return undefined;
  const kinds = def.params.map((p) => (isArray(p.type) ? "Array" : p.type.kind));
  const [first, second] = kinds;
  if (op === "max" || op === "min") return kinds.join() === "U32,U32" && def.returnType.kind === "U32" ? op : undefined;
  const takes = op === "new" ? first === "Nat" && kinds.length === 2 && isArray(def.returnType)
    : op === "size" || op === "clone" ? first === "Array" && kinds.length === 1
    : first === "Array" && second === "U32" && kinds.length === (op === "get" ? 2 : op === "atomic.cas" ? 4 : 3);
  return takes ? op : undefined;
}
