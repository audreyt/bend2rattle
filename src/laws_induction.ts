// General induction analysis for structural law proofs:
//   - recursive parameter tracing through non-recursive wrappers and lexicographic defs
//   - blocking-variable and conclusion-priority binder selection
//   - single-constructor record unpacking to induct on a recursive field
//   - pure accumulator-wrapper generalization for equalities `f(e1) == f(e2)`
import type { IrAdt, IrDef, IrExpr, IrLaw, IrLawBinder, IrModule, IrProp, IrType } from "./ir.ts";
import { exprEquals } from "./laws.ts";
import { calledDefs, someExpression, type CallGraphIndex, type LawTerm } from "./laws_unfold.ts";

type IrCtor = IrAdt["ctors"][number];

function isRecursiveAdt(adtName: string, ir: IrModule): boolean {
  const seen = new Set<string>();
  const stack: string[] = [];
  const pushType = (t: IrType): void => {
    if (t.kind === "Adt") stack.push(t.name);
    else if (t.kind === "List" || t.kind === "Maybe") pushType(t.inner);
  };
  const root = ir.adtByName.get(adtName);
  if (!root || root.empty) return false;
  for (const ctor of root.ctors) {
    for (const f of ctor.fields) pushType(f.type);
  }
  while (stack.length > 0) {
    const cur = stack.pop()!;
    if (cur === adtName) return true;
    if (seen.has(cur)) continue;
    seen.add(cur);
    const adt = ir.adtByName.get(cur);
    if (!adt) continue;
    for (const ctor of adt.ctors) {
      for (const f of ctor.fields) pushType(f.type);
    }
  }
  return false;
}

export function isInductiveType(type: IrType, ir: IrModule): boolean {
  return type.kind === "Nat" || (type.kind === "Adt" && isRecursiveAdt(type.name, ir));
}

function exprHasVar(e: IrExpr, target: ReadonlySet<string>): boolean {
  switch (e.kind) {
    case "Var":
      return target.has(e.name);
    case "SomeLit":
      return exprHasVar(e.value, target);
    case "ListCons":
      return exprHasVar(e.head, target) || exprHasVar(e.tail, target);
    case "ListLit":
      return e.items.some((x) => exprHasVar(x, target));
    case "Ctor":
    case "Prim":
    case "Call":
      return e.args.some((x) => exprHasVar(x, target));
    case "If":
      return exprHasVar(e.cond, target) || exprHasVar(e.thenBranch, target) || exprHasVar(e.elseBranch, target);
    case "Let":
      return e.bindings.some((b) => exprHasVar(b.value, target)) || exprHasVar(e.body, target);
    case "Match":
      return exprHasVar(e.scrutinee, target) || e.arms.some((a) => exprHasVar(a.body, target));
    default:
      return false;
  }
}

function exprHasAnyVar(e: IrExpr): boolean {
  switch (e.kind) {
    case "Var":
      return true;
    case "SomeLit":
      return exprHasAnyVar(e.value);
    case "ListCons":
      return exprHasAnyVar(e.head) || exprHasAnyVar(e.tail);
    case "ListLit":
      return e.items.some(exprHasAnyVar);
    case "Ctor":
    case "Prim":
    case "Call":
      return e.args.some(exprHasAnyVar);
    case "If":
      return exprHasAnyVar(e.cond) || exprHasAnyVar(e.thenBranch) || exprHasAnyVar(e.elseBranch);
    case "Let":
      return e.bindings.some((b) => exprHasAnyVar(b.value)) || exprHasAnyVar(e.body);
    case "Match":
      return exprHasAnyVar(e.scrutinee) || e.arms.some((a) => exprHasAnyVar(a.body));
    default:
      return false;
  }
}

function collectMatchedVars(e: IrExpr, out: Set<string>): void {
  switch (e.kind) {
    case "Match":
      if (e.scrutinee.kind === "Var") out.add(e.scrutinee.name);
      collectMatchedVars(e.scrutinee, out);
      e.arms.forEach((a) => collectMatchedVars(a.body, out));
      return;
    case "If":
      collectMatchedVars(e.cond, out);
      collectMatchedVars(e.thenBranch, out);
      collectMatchedVars(e.elseBranch, out);
      return;
    case "Let":
      e.bindings.forEach((b) => collectMatchedVars(b.value, out));
      collectMatchedVars(e.body, out);
      return;
    case "Call":
    case "Ctor":
    case "Prim":
      e.args.forEach((a) => collectMatchedVars(a, out));
      return;
    case "SomeLit":
      collectMatchedVars(e.value, out);
      return;
    case "ListCons":
      collectMatchedVars(e.head, out);
      collectMatchedVars(e.tail, out);
      return;
    case "ListLit":
      e.items.forEach((a) => collectMatchedVars(a, out));
      return;
  }
}

function exprFlowsToRecursing(
  e: IrExpr,
  tracked: ReadonlySet<string>,
  recParams: ReadonlyMap<string, readonly number[]>,
): boolean {
  switch (e.kind) {
    case "Call": {
      const idxs = recParams.get(e.fn);
      if (idxs) {
        for (const i of idxs) {
          const arg = e.args[i];
          if (arg && exprHasVar(arg, tracked)) return true;
        }
      }
      return e.args.some((a) => exprFlowsToRecursing(a, tracked, recParams));
    }
    case "Let": {
      const next = new Set(tracked);
      for (const b of e.bindings) {
        if (exprFlowsToRecursing(b.value, next, recParams)) return true;
        if (exprHasVar(b.value, next)) next.add(b.name);
      }
      return exprFlowsToRecursing(e.body, next, recParams);
    }
    case "Match": {
      if (exprFlowsToRecursing(e.scrutinee, tracked, recParams)) return true;
      const matchedTracked = exprHasVar(e.scrutinee, tracked);
      return e.arms.some((arm) => {
        const next = new Set(tracked);
        if (matchedTracked) {
          if (arm.pattern.kind === "Ctor") arm.pattern.binds.forEach((b) => next.add(b));
          else if (arm.pattern.kind === "NatSucc") next.add(arm.pattern.bind);
          else if (arm.pattern.kind === "Some") next.add(arm.pattern.bind);
          else if (arm.pattern.kind === "ListCons") {
            next.add(arm.pattern.head);
            next.add(arm.pattern.tail);
          } else if (arm.pattern.kind === "Wildcard" && arm.pattern.bind) next.add(arm.pattern.bind);
        }
        return exprFlowsToRecursing(arm.body, next, recParams);
      });
    }
    case "If":
      return (
        exprFlowsToRecursing(e.cond, tracked, recParams) ||
        exprFlowsToRecursing(e.thenBranch, tracked, recParams) ||
        exprFlowsToRecursing(e.elseBranch, tracked, recParams)
      );
    case "Ctor":
    case "Prim":
      return e.args.some((a) => exprFlowsToRecursing(a, tracked, recParams));
    case "SomeLit":
      return exprFlowsToRecursing(e.value, tracked, recParams);
    case "ListCons":
      return exprFlowsToRecursing(e.head, tracked, recParams) || exprFlowsToRecursing(e.tail, tracked, recParams);
    case "ListLit":
      return e.items.some((a) => exprFlowsToRecursing(a, tracked, recParams));
    default:
      return false;
  }
}

/**
 * For every function in `ir`, the parameter indices (of inductive type) on which it
 * recurses directly or through non-recursive wrapper definitions.
 */
export function recursingParams(ir: IrModule): Map<string, number[]> {
  const map = new Map<string, number[]>();

  for (const def of ir.defs) {
    if (!def.recursive) continue;
    if (typeof def.decreasing === "number") {
      const p = def.params[def.decreasing];
      if (p && isInductiveType(p.type, ir)) map.set(def.shortName, [def.decreasing]);
      continue;
    }
    // Lexicographic (or unspecified) recursion: prefer inductive params matched in the body.
    const matched = new Set<string>();
    collectMatchedVars(def.body, matched);
    const idxs: number[] = [];
    def.params.forEach((p, i) => {
      if (isInductiveType(p.type, ir) && matched.has(p.rustName)) idxs.push(i);
    });
    if (idxs.length === 0) {
      def.params.forEach((p, i) => {
        if (isInductiveType(p.type, ir)) idxs.push(i);
      });
    }
    if (idxs.length > 0) map.set(def.shortName, idxs);
  }

  // Propagate backwards through non-recursive wrappers until fixed point.
  for (let changed = true; changed;) {
    changed = false;
    for (const def of ir.defs) {
      if (def.recursive) continue;
      const cur = map.get(def.shortName) ?? [];
      const next = [...cur];
      def.params.forEach((p, i) => {
        if (next.includes(i) || !isInductiveType(p.type, ir)) return;
        if (exprFlowsToRecursing(def.body, new Set([p.rustName]), map)) {
          next.push(i);
          changed = true;
        }
      });
      if (next.length > cur.length) map.set(def.shortName, next);
    }
  }

  return map;
}

function blockingBinders(
  expr: IrExpr,
  binderByName: ReadonlyMap<string, IrLawBinder>,
  recParams: ReadonlyMap<string, readonly number[]>,
  ir: IrModule,
): IrLawBinder[] {
  const out: IrLawBinder[] = [];
  const seen = new Set<IrLawBinder>();
  const add = (b: IrLawBinder) => {
    if (!seen.has(b)) {
      seen.add(b);
      out.push(b);
    }
  };
  const visit = (e: IrExpr): void => {
    if (e.kind === "Var") {
      const b = binderByName.get(e.name);
      if (b && isInductiveType(b.type, ir)) add(b);
      return;
    }
    if (e.kind === "Call") {
      const idxs = recParams.get(e.fn);
      if (idxs) {
        for (const i of idxs) {
          const arg = e.args[i];
          if (arg) visit(arg);
        }
      }
      return;
    }
    if (e.kind === "If") {
      visit(e.cond);
      return;
    }
    if (e.kind === "Match") {
      visit(e.scrutinee);
      return;
    }
    if (e.kind === "Let") {
      visit(e.body);
    }
  };
  visit(expr);
  return out;
}

/** The conclusion counts twice and wins ties over hypotheses. */
function visitWeighted(law: IrLaw, visit: (e: IrExpr, weight: number) => void): void {
  for (const [term, weight] of [[law.conclusion, 2], [law.hypotheses, 1]] as const) {
    someExpression(term, (e) => {
      visit(e, weight);
      return false;
    });
  }
}

/**
 * Choose the inductive binder on which most recursive calls in `law` block,
 * tracing non-recursive wrappers, nested calls `outer(inner(x))` and prioritizing the conclusion.
 */
export function selectInductionBinder(law: IrLaw, ir: IrModule): IrLawBinder | undefined {
  const recParams = recursingParams(ir);
  const binderByName = new Map(law.binders.map((b) => [b.name, b]));
  const votes = new Map<IrLawBinder, number>();

  visitWeighted(law, (e, weight) => {
    if (e.kind === "Call") {
      const idxs = recParams.get(e.fn);
      if (idxs) {
        for (const idx of idxs) {
          const arg = e.args[idx];
          if (!arg) continue;
          for (const b of blockingBinders(arg, binderByName, recParams, ir)) {
            votes.set(b, (votes.get(b) ?? 0) + weight);
          }
        }
      }
    }
  });

  return [...votes].sort(([, a], [, b]) => b - a)[0]?.[0];
}

export interface StructFieldInduction {
  readonly binder: IrLawBinder;
  readonly adt: IrAdt;
  readonly ctor: IrCtor;
  readonly fieldIndex: number;
  readonly fieldType: IrType;
}

function recordFieldFlowsToRecursing(
  def: IrDef,
  paramName: string,
  ctorName: string,
  fieldIndex: number,
  recParams: ReadonlyMap<string, readonly number[]>,
): boolean {
  let found = false;
  const visit = (e: IrExpr): void => {
    if (found) return;
    if (e.kind === "Match" && e.scrutinee.kind === "Var" && e.scrutinee.name === paramName) {
      for (const arm of e.arms) {
        if (arm.pattern.kind === "Ctor" && arm.pattern.ctor === ctorName) {
          const bind = arm.pattern.binds[fieldIndex];
          if (bind && exprFlowsToRecursing(arm.body, new Set([bind]), recParams)) {
            found = true;
            return;
          }
        }
      }
    }
    switch (e.kind) {
      case "Call":
      case "Ctor":
      case "Prim":
        e.args.forEach(visit);
        return;
      case "If":
        visit(e.cond);
        visit(e.thenBranch);
        visit(e.elseBranch);
        return;
      case "Let":
        e.bindings.forEach((b) => visit(b.value));
        visit(e.body);
        return;
      case "Match":
        visit(e.scrutinee);
        e.arms.forEach((a) => visit(a.body));
        return;
      case "SomeLit":
        visit(e.value);
        return;
      case "ListCons":
        visit(e.head);
        visit(e.tail);
        return;
      case "ListLit":
        e.items.forEach(visit);
        return;
    }
  };
  visit(def.body);
  return found;
}

/**
 * When no binder is directly inductive, look for a single-constructor record binder
 * whose functions unpack it and recurse on an inductive field (e.g. `Doc{title, lines}`).
 */
export function selectStructFieldInduction(law: IrLaw, ir: IrModule): StructFieldInduction | undefined {
  const recParams = recursingParams(ir);
  const candidates: { readonly info: StructFieldInduction; score: number }[] = [];

  for (const b of law.binders) {
    if (b.type.kind !== "Adt") continue;
    const adt = ir.adtByName.get(b.type.name);
    if (!adt || adt.empty || adt.ctors.length !== 1 || isRecursiveAdt(adt.shortName, ir)) continue;
    const ctor = adt.ctors[0]!;
    ctor.fields.forEach((field, fieldIndex) => {
      if (!isInductiveType(field.type, ir)) return;
      let score = 0;
      visitWeighted(law, (e, weight) => {
        if (e.kind === "Call") {
          const def = ir.defByName.get(e.fn);
          if (def) {
            e.args.forEach((arg, argIdx) => {
              const param = def.params[argIdx];
              if (!param) return;
              if (exprHasVar(arg, new Set([b.name])) && recordFieldFlowsToRecursing(def, param.rustName, ctor.shortName, fieldIndex, recParams)) {
                score += weight;
              }
            });
          }
        }
      });
      if (score > 0) {
        candidates.push({ info: { binder: b, adt, ctor, fieldIndex, fieldType: field.type }, score });
      }
    });
  }

  candidates.sort((a, b) => b.score - a.score);
  return candidates[0]?.info;
}

function substExpr(expr: IrExpr, subst: ReadonlyMap<string, IrExpr>): IrExpr {
  switch (expr.kind) {
    case "Var":
      return subst.get(expr.name) ?? expr;
    case "SomeLit":
      return { ...expr, value: substExpr(expr.value, subst) };
    case "ListCons":
      return { ...expr, head: substExpr(expr.head, subst), tail: substExpr(expr.tail, subst) };
    case "ListLit":
      return { ...expr, items: expr.items.map((x) => substExpr(x, subst)) };
    case "Ctor":
      return { ...expr, args: expr.args.map((x) => substExpr(x, subst)) };
    case "Prim":
      return { ...expr, args: expr.args.map((x) => substExpr(x, subst)) };
    case "Call":
      return { ...expr, args: expr.args.map((x) => substExpr(x, subst)) };
    case "If":
      return {
        ...expr,
        cond: substExpr(expr.cond, subst),
        thenBranch: substExpr(expr.thenBranch, subst),
        elseBranch: substExpr(expr.elseBranch, subst),
      };
    case "Let": {
      const inner = new Map(subst);
      const bindings = expr.bindings.map((b) => {
        const value = substExpr(b.value, inner);
        inner.delete(b.name);
        return { ...b, value };
      });
      return { ...expr, bindings, body: substExpr(expr.body, inner) };
    }
    case "Match":
      return {
        ...expr,
        scrutinee: substExpr(expr.scrutinee, subst),
        arms: expr.arms.map((a) => {
          const inner = new Map(subst);
          if (a.pattern.kind === "Ctor") a.pattern.binds.forEach((b) => inner.delete(b));
          else if (a.pattern.kind === "NatSucc") inner.delete(a.pattern.bind);
          else if (a.pattern.kind === "Some") inner.delete(a.pattern.bind);
          else if (a.pattern.kind === "ListCons") {
            inner.delete(a.pattern.head);
            inner.delete(a.pattern.tail);
          } else if (a.pattern.kind === "Wildcard" && a.pattern.bind) inner.delete(a.pattern.bind);
          return { ...a, body: substExpr(a.body, inner) };
        }),
      };
    default:
      return expr;
  }
}

function isPureModifiedAccumulator(go: IrDef, paramIndex: number): boolean {
  const name = go.params[paramIndex]?.rustName;
  if (!name) return false;
  const target = new Set([name]);
  let modified = false;
  let scrutinized = false;

  const visit = (e: IrExpr): void => {
    if (scrutinized) return;
    switch (e.kind) {
      case "Match":
        if (exprHasVar(e.scrutinee, target)) {
          scrutinized = true;
          return;
        }
        e.arms.forEach((a) => visit(a.body));
        return;
      case "If":
        if (exprHasVar(e.cond, target)) {
          scrutinized = true;
          return;
        }
        visit(e.thenBranch);
        visit(e.elseBranch);
        return;
      case "Prim":
        if (exprHasVar(e, target)) {
          scrutinized = true;
          return;
        }
        return;
      case "Call":
        if (e.fn === go.shortName) {
          const arg = e.args[paramIndex];
          if (arg && !(arg.kind === "Var" && arg.name === name)) modified = true;
        }
        e.args.forEach(visit);
        return;
      case "Ctor":
        e.args.forEach(visit);
        return;
      case "Let":
        e.bindings.forEach((b) => visit(b.value));
        visit(e.body);
        return;
      case "SomeLit":
        visit(e.value);
        return;
      case "ListCons":
        visit(e.head);
        visit(e.tail);
        return;
      case "ListLit":
        e.items.forEach(visit);
        return;
    }
  };
  visit(go.body);
  return modified && !scrutinized;
}

interface UnwrappedAccCall {
  readonly wrapperKey: string;
  readonly go: IrDef;
  readonly goArgs: readonly IrExpr[];
  readonly rebuild: (newGoArgs: readonly IrExpr[]) => IrExpr;
}

function unwrapAccCall(expr: IrExpr, ir: IrModule): UnwrappedAccCall | undefined {
  if (expr.kind !== "Call") return undefined;
  const def = ir.defByName.get(expr.fn);
  if (!def) return undefined;

  if (def.recursive) {
    return {
      wrapperKey: `direct:${def.shortName}`,
      go: def,
      goArgs: expr.args,
      rebuild: (newGoArgs) => ({ kind: "Call", fn: def.shortName, args: [...newGoArgs] }),
    };
  }

  // Non-recursive wrapper whose body is `go(...)` or a chain of 1-arg calls `post(go(...))`.
  const subst = new Map<string, IrExpr>();
  def.params.forEach((p, i) => {
    const arg = expr.args[i];
    if (arg) subst.set(p.rustName, arg);
  });
  let cur: IrExpr = def.body;
  const outerCalls: string[] = [];
  while (cur.kind === "Call") {
    const callee = ir.defByName.get(cur.fn);
    if (!callee) return undefined;
    if (callee.recursive) {
      const goArgs = cur.args.map((a) => substExpr(a, subst));
      return {
        wrapperKey: `wrap:${def.shortName}:${outerCalls.join(".")}:${callee.shortName}`,
        go: callee,
        goArgs,
        rebuild: (newGoArgs) => {
          let inner: IrExpr = { kind: "Call", fn: callee.shortName, args: [...newGoArgs] };
          for (let i = outerCalls.length - 1; i >= 0; i--) {
            inner = { kind: "Call", fn: outerCalls[i]!, args: [inner] };
          }
          return inner;
        },
      };
    }
    if (cur.args.length !== 1) return undefined;
    outerCalls.push(cur.fn);
    cur = cur.args[0]!;
  }
  return undefined;
}

export interface AccumulatorGeneralization {
  readonly accTypes: readonly IrType[];
  readonly inits: readonly IrExpr[];
  readonly buildEq: (accVarNames: readonly string[]) => { readonly lhs: IrExpr; readonly rhs: IrExpr };
}

/**
 * When a law states `f(e1) == f(e2)` where `f` wraps a recursive accumulator function `go`
 * with identical closed initial accumulator arguments (modified on recursive calls and never
 * scrutinized), generalize those initial accumulators so structural induction on `on` succeeds.
 */
export function selectAccumulatorGeneralization(
  law: IrLaw,
  on: IrLawBinder,
  ir: IrModule,
): AccumulatorGeneralization | undefined {
  if (law.conclusion.kind !== "Eq" || law.conclusion.differs) return undefined;
  const lhs = unwrapAccCall(law.conclusion.lhs, ir);
  const rhs = unwrapAccCall(law.conclusion.rhs, ir);
  if (!lhs || !rhs || lhs.wrapperKey !== rhs.wrapperKey || lhs.go !== rhs.go) return undefined;

  const recParams = recursingParams(ir);
  const recIdxs = recParams.get(lhs.go.shortName) ?? [];
  if (recIdxs.length === 0) return undefined;

  const binderByName = new Map(law.binders.map((b) => [b.name, b]));
  const onBlocks = recIdxs.some((idx) => {
    const la = lhs.goArgs[idx];
    const ra = rhs.goArgs[idx];
    return (
      (la !== undefined && blockingBinders(la, binderByName, recParams, ir).includes(on)) ||
      (ra !== undefined && blockingBinders(ra, binderByName, recParams, ir).includes(on))
    );
  });
  if (!onBlocks) return undefined;

  const accIndices: number[] = [];
  for (let j = 0; j < lhs.go.params.length; j++) {
    if (recIdxs.includes(j)) continue;
    const la = lhs.goArgs[j];
    const ra = rhs.goArgs[j];
    if (!la || !ra) continue;
    if (exprHasAnyVar(la) || !exprEquals(la, ra)) continue;
    if (!isPureModifiedAccumulator(lhs.go, j)) continue;
    accIndices.push(j);
  }
  if (accIndices.length === 0) return undefined;

  return {
    accTypes: accIndices.map((j) => lhs.go.params[j]!.type),
    inits: accIndices.map((j) => lhs.goArgs[j]!),
    buildEq: (accVarNames) => {
      const replace = (args: readonly IrExpr[]) => {
        const next = [...args];
        accIndices.forEach((j, k) => {
          next[j] = { kind: "Var", name: accVarNames[k]! };
        });
        return next;
      };
      return {
        lhs: lhs.rebuild(replace(lhs.goArgs)),
        rhs: rhs.rebuild(replace(rhs.goArgs)),
      };
    },
  };
}

const LOCKSTEP_SKIP_BASE = new Set([
  "String.eq",
  "String.eq.go",
  "String.order",
  "String.order.go",
  "String.is_le",
  "String.is_lt",
  "Nat.cmp",
  "Nat.is_eq",
  "Nat.is_le",
  "Nat.is_lt",
  "Word.cmp",
]);

function isSmallInductiveType(type: IrType, ir: IrModule): boolean {
  if (type.kind === "Nat") return true;
  if (type.kind !== "Adt" || !isRecursiveAdt(type.name, ir)) return false;
  const adt = ir.adtByName.get(type.name);
  return Boolean(adt && adt.ctors.length > 0 && adt.ctors.length <= 2);
}

function lockstepPairsMap(ir: IrModule, baseNames: ReadonlySet<string>): Map<string, [number, number][]> {
  const pairs = new Map<string, [number, number][]>();
  const addPair = (fn: string, i: number, j: number): boolean => {
    const list = pairs.get(fn) ?? [];
    if (list.some(([a, b]) => a === i && b === j)) return false;
    list.push([i, j]);
    pairs.set(fn, list);
    return true;
  };

  for (const def of ir.defs) {
    if (!def.recursive) continue;
    if (baseNames.has(def.fullName) && LOCKSTEP_SKIP_BASE.has(def.fullName)) continue;
    const paramIndexByName = new Map<string, number>();
    def.params.forEach((p, idx) => {
      if (isSmallInductiveType(p.type, ir)) paramIndexByName.set(p.rustName, idx);
    });
    if (paramIndexByName.size < 2) continue;

    const visit = (e: IrExpr, subterms: ReadonlyMap<string, number>): void => {
      switch (e.kind) {
        case "Call": {
          if (e.fn === def.shortName) {
            const shrunk: number[] = [];
            e.args.forEach((arg, idx) => {
              if (arg.kind === "Var" && subterms.get(arg.name) === idx) shrunk.push(idx);
            });
            for (let a = 0; a < shrunk.length; a++) {
              for (let b = a + 1; b < shrunk.length; b++) {
                addPair(def.shortName, shrunk[a]!, shrunk[b]!);
              }
            }
          }
          e.args.forEach((a) => visit(a, subterms));
          return;
        }
        case "Match": {
          visit(e.scrutinee, subterms);
          const origin = e.scrutinee.kind === "Var"
            ? (paramIndexByName.get(e.scrutinee.name) ?? subterms.get(e.scrutinee.name))
            : undefined;
          for (const arm of e.arms) {
            const next = new Map(subterms);
            if (origin !== undefined) {
              if (arm.pattern.kind === "NatSucc") {
                next.set(arm.pattern.bind, origin);
              } else if (arm.pattern.kind === "ListCons") {
                next.set(arm.pattern.tail, origin);
              } else if (arm.pattern.kind === "Ctor") {
                const pat = arm.pattern;
                const adt = ir.adtByName.get(pat.adt);
                const ctor = adt?.ctors.find((c) => c.shortName === pat.ctor || c.fullName === pat.ctor);
                if (adt && ctor) {
                  ctor.fields.forEach((f, fi) => {
                    const bind = pat.binds[fi];
                    if (bind && f.type.kind === "Adt" && f.type.name === adt.shortName) {
                      next.set(bind, origin);
                    }
                  });
                }
              }
            }
            visit(arm.body, next);
          }
          return;
        }
        case "If":
          visit(e.cond, subterms);
          visit(e.thenBranch, subterms);
          visit(e.elseBranch, subterms);
          return;
        case "Let":
          e.bindings.forEach((b) => visit(b.value, subterms));
          visit(e.body, subterms);
          return;
        case "Ctor":
        case "Prim":
          e.args.forEach((a) => visit(a, subterms));
          return;
        case "SomeLit":
          visit(e.value, subterms);
          return;
        case "ListCons":
          visit(e.head, subterms);
          visit(e.tail, subterms);
          return;
        case "ListLit":
          e.items.forEach((a) => visit(a, subterms));
          return;
      }
    };
    visit(def.body, new Map());
  }

  // Propagate lockstep pairs backwards through non-recursive wrappers (e.g. `at` -> `List.get`).
  for (let changed = true; changed;) {
    changed = false;
    for (const def of ir.defs) {
      if (def.recursive) continue;
      if (baseNames.has(def.fullName) && LOCKSTEP_SKIP_BASE.has(def.fullName)) continue;
      const paramIdx = new Map<string, number>();
      def.params.forEach((p, idx) => {
        if (isSmallInductiveType(p.type, ir)) paramIdx.set(p.rustName, idx);
      });
      if (paramIdx.size < 2) continue;
      const scan = (e: IrExpr): void => {
        if (e.kind === "Call") {
          const calleePairs = pairs.get(e.fn);
          if (calleePairs) {
            for (const [ci, cj] of calleePairs) {
              const ai = e.args[ci];
              const aj = e.args[cj];
              if (ai?.kind === "Var" && aj?.kind === "Var") {
                const pi = paramIdx.get(ai.name);
                const pj = paramIdx.get(aj.name);
                if (pi !== undefined && pj !== undefined && pi !== pj) {
                  if (addPair(def.shortName, pi, pj)) changed = true;
                }
              }
            }
          }
          e.args.forEach(scan);
          return;
        }
        if (e.kind === "If") {
          scan(e.cond);
          scan(e.thenBranch);
          scan(e.elseBranch);
        } else if (e.kind === "Match") {
          scan(e.scrutinee);
          e.arms.forEach((a) => scan(a.body));
        } else if (e.kind === "Let") {
          e.bindings.forEach((b) => scan(b.value));
          scan(e.body);
        } else if (e.kind === "Ctor" || e.kind === "Prim") {
          e.args.forEach(scan);
        } else if (e.kind === "SomeLit") {
          scan(e.value);
        } else if (e.kind === "ListCons") {
          scan(e.head);
          scan(e.tail);
        } else if (e.kind === "ListLit") {
          e.items.forEach(scan);
        }
      };
      scan(def.body);
    }
  }

  return pairs;
}

/**
 * When a law calls a function that recurses in lockstep on two small inductive binders
 * (e.g. `differ_only(here, there, ...)` or `at(page, n)`), return that binder pair so the
 * proof splits both in lockstep instead of inducting on only one.
 */
export function selectLockstepInduction(
  law: IrLaw,
  ir: IrModule,
  baseNames: ReadonlySet<string>,
): readonly [IrLawBinder, IrLawBinder] | undefined {
  const lockstep = lockstepPairsMap(ir, baseNames);
  if (lockstep.size === 0) return undefined;
  const recParams = recursingParams(ir);
  const binderByName = new Map(law.binders.map((b) => [b.name, b]));
  const scores = new Map<string, { pair: [IrLawBinder, IrLawBinder]; score: number }>();

  visitWeighted(law, (e, weight) => {
    if (e.kind === "Call") {
      const ps = lockstep.get(e.fn);
      if (ps) {
        for (const [i, j] of ps) {
          const ai = e.args[i];
          const aj = e.args[j];
          if (!ai || !aj) continue;
          const b1 = blockingBinders(ai, binderByName, recParams, ir)[0];
          const b2 = blockingBinders(aj, binderByName, recParams, ir)[0];
          if (b1 && b2 && b1 !== b2 && isSmallInductiveType(b1.type, ir) && isSmallInductiveType(b2.type, ir)) {
            const key = `${b1.name}\0${b2.name}`;
            const cur = scores.get(key);
            if (cur) cur.score += weight;
            else scores.set(key, { pair: [b1, b2], score: weight });
          }
        }
      }
    }
  });

  return [...scores.values()].sort((a, b) => b.score - a.score)[0]?.pair;
}

function isBoolConst(e: IrExpr, value: boolean): boolean {
  if (e.kind === "BoolLit") return e.value === value;
  if (e.kind === "Ctor" && e.args.length === 0) {
    return value ? e.ctor === "True" : e.ctor === "False";
  }
  return false;
}

function exprMentionsVarName(node: LawTerm, name: string): boolean {
  return someExpression(node, (e) => e.kind === "Var" && e.name === name);
}

export interface GuardedWrapperPlan {
  readonly wrapper: IrDef;
  readonly ugLaw: IrLaw;
  readonly keptHypIndices: readonly number[];
}

/**
 * Detect a non-recursive guarded-update wrapper `w(params) = if cond then update else param`
 * where `cond` has a deep checker (`> 15` defs) and `update` has a small recursive core (`<= 15`
 * defs). Replacing `w` with `update` yields a small inductive helper `ugLaw` proved without
 * unfolding `cond`, from which the original law follows by unfolding only `w`.
 */
export function selectGuardedWrapper(
  law: IrLaw,
  ir: IrModule,
  graph: CallGraphIndex,
  baseNames: ReadonlySet<string>,
): GuardedWrapperPlan | undefined {
  if (law.binders.length === 0 || law.conclusion.kind !== "Eq" || law.conclusion.differs) return undefined;

  const conclCalls = calledDefs(law.conclusion, ir);
  const hypCalls = calledDefs(law.hypotheses, ir);

  const reachOfExpr = (e: IrExpr): Set<IrDef> => {
    const out = new Set<IrDef>();
    for (const d of calledDefs(e, ir)) {
      for (const r of graph.reach.get(d) ?? [d]) out.add(r);
    }
    return out;
  };

  for (const w of conclCalls) {
    if (w.recursive || hypCalls.has(w)) continue;
    if (w.body.kind !== "If") continue;
    const paramNames = new Set(w.params.map((p) => p.rustName));
    const thenFallback = w.body.thenBranch.kind === "Var" && paramNames.has(w.body.thenBranch.name);
    const elseFallback = w.body.elseBranch.kind === "Var" && paramNames.has(w.body.elseBranch.name);
    if (thenFallback === elseFallback) continue;
    const fallbackParam = elseFallback ? w.body.elseBranch : w.body.thenBranch;
    if (fallbackParam.kind !== "Var") continue;
    const fallbackParamIdx = w.params.findIndex((p) => p.rustName === fallbackParam.name);
    // Skip laws of the form `w(args) == fallbackArg` (e.g. `write(page, e) == page`), which
    // state that the guard refused the update rather than a property of the updated result.
    // Keep idempotence laws like `w(w(page, e), e) == w(page, e)` where `otherSide` also calls `w`.
    const isFallbackEq = (callSide: IrExpr, otherSide: IrExpr): boolean =>
      callSide.kind === "Call" &&
      callSide.fn === w.shortName &&
      fallbackParamIdx >= 0 &&
      callSide.args[fallbackParamIdx] !== undefined &&
      !calledDefs(otherSide, ir).has(w) &&
      exprEquals(callSide.args[fallbackParamIdx]!, otherSide);
    if (isFallbackEq(law.conclusion.lhs, law.conclusion.rhs) || isFallbackEq(law.conclusion.rhs, law.conclusion.lhs)) {
      continue;
    }

    const updateBranch = elseFallback ? w.body.thenBranch : w.body.elseBranch;
    const condition = w.body.cond;
    const condReach = reachOfExpr(condition);
    const updateReach = reachOfExpr(updateBranch);
    if (condReach.size <= 15 || updateReach.size > 15 || updateReach.has(w)) continue;
    if (![...updateReach].some((d) => d.recursive)) continue;

    // Rewrite every Call(w, args) in conclusion bottom-up to its unguarded updateBranch.
    const instantiatedConds: IrExpr[] = [];
    let replaced = 0;
    const rewrite = (e: IrExpr): IrExpr => {
      switch (e.kind) {
        case "Call": {
          const args = e.args.map(rewrite);
          if (e.fn === w.shortName && args.length === w.params.length) {
            const subst = new Map<string, IrExpr>();
            w.params.forEach((p, i) => subst.set(p.rustName, args[i]!));
            instantiatedConds.push(substExpr(condition, subst));
            replaced++;
            return substExpr(updateBranch, subst);
          }
          return { ...e, args };
        }
        case "Ctor":
        case "Prim":
          return { ...e, args: e.args.map(rewrite) };
        case "SomeLit":
          return { ...e, value: rewrite(e.value) };
        case "ListCons":
          return { ...e, head: rewrite(e.head), tail: rewrite(e.tail) };
        case "ListLit":
          return { ...e, items: e.items.map(rewrite) };
        case "If":
          return { ...e, cond: rewrite(e.cond), thenBranch: rewrite(e.thenBranch), elseBranch: rewrite(e.elseBranch) };
        case "Let":
          return {
            ...e,
            bindings: e.bindings.map((b) => ({ ...b, value: rewrite(b.value) })),
            body: rewrite(e.body),
          };
        case "Match":
          return { ...e, scrutinee: rewrite(e.scrutinee), arms: e.arms.map((a) => ({ ...a, body: rewrite(a.body) })) };
        default:
          return e;
      }
    };

    const newLhs = rewrite(law.conclusion.lhs);
    const newRhs = rewrite(law.conclusion.rhs);
    if (replaced === 0 || exprEquals(newLhs, newRhs)) continue;
    const newConcl: IrProp = { ...law.conclusion, lhs: newLhs, rhs: newRhs };

    const condOnlyDeep = new Set([...condReach].filter((d) => !updateReach.has(d) && (graph.reach.get(d)?.size ?? 0) > 15));
    const keptHypIndices: number[] = [];
    let guardHypCount = 0;
    let contradictsGuard = false;
    law.hypotheses.forEach((h, idx) => {
      if (h.kind === "Eq" && !h.differs) {
        const matchesCondTrue = instantiatedConds.some(
          (c) => (exprEquals(h.lhs, c) && isBoolConst(h.rhs, true)) || (exprEquals(h.rhs, c) && isBoolConst(h.lhs, true)),
        );
        const matchesCondFalse = instantiatedConds.some(
          (c) => (exprEquals(h.lhs, c) && isBoolConst(h.rhs, false)) || (exprEquals(h.rhs, c) && isBoolConst(h.lhs, false)),
        );
        if (matchesCondFalse) {
          contradictsGuard = true;
          return;
        }
        if (matchesCondTrue) {
          guardHypCount++;
          return;
        }
      }
      const hCalls = calledDefs(h, ir);
      if ([...hCalls].some((d) => condOnlyDeep.has(d))) {
        guardHypCount++;
        return;
      }
      keptHypIndices.push(idx);
    });
    if (contradictsGuard) continue;
    // If the law relies on a guard hypothesis (cond == true) and has no other hypotheses
    // to sustain the unguarded branch (e.g. `has_table(cut(...))` hidden inside `judge_row`),
    // stripping the guard would drop an essential precondition.
    if (guardHypCount > 0 && keptHypIndices.length === 0) continue;

    const keptHyps = keptHypIndices.map((i) => law.hypotheses[i]!);
    const keptBinders = law.binders.filter(
      (b) => exprMentionsVarName(newConcl, b.name) || exprMentionsVarName(keptHyps, b.name),
    );
    const ugLaw: IrLaw = {
      ...law,
      binders: keptBinders,
      hypotheses: keptHyps,
      conclusion: newConcl,
    };

    // Restrict IR to the unguarded law's transitive calls and verify it actually has an induction target.
    const ugDefs = calledDefs([keptHyps, newConcl], ir);
    for (const d of ugDefs) {
      for (const r of graph.reach.get(d) ?? [d]) ugDefs.add(r);
    }
    const ugDefList = ir.defs.filter((d) => ugDefs.has(d));
    const ugIr: IrModule = {
      ...ir,
      defs: ugDefList,
      defByName: new Map(ugDefList.map((d) => [d.shortName, d])),
    };
    if (!selectLockstepInduction(ugLaw, ugIr, baseNames) && !selectInductionBinder(ugLaw, ugIr)) continue;

    return { wrapper: w, ugLaw, keptHypIndices };
  }

  return undefined;
}

function extractFixedListItems(expr: IrExpr, ir: IrModule): IrExpr[] | undefined {
  if (expr.kind === "ListLit") return [...expr.items];
  if (expr.kind === "ListCons") {
    const rest = extractFixedListItems(expr.tail, ir);
    return rest ? [expr.head, ...rest] : undefined;
  }
  if (expr.kind === "Ctor") {
    const adt = ir.adtByName.get(expr.adt);
    if (!adt || adt.ctors.length !== 2) return undefined;
    const nilCtor = adt.ctors.find((c) => c.fields.length === 0);
    const consCtor = adt.ctors.find(
      (c) => c.fields.length === 2 && c.fields[1]!.type.kind === "Adt" && c.fields[1]!.type.name === adt.shortName,
    );
    if (!nilCtor || !consCtor) return undefined;
    if (expr.ctor === nilCtor.shortName || expr.ctor === nilCtor.fullName) return [];
    if ((expr.ctor === consCtor.shortName || expr.ctor === consCtor.fullName) && expr.args.length === 2) {
      const rest = extractFixedListItems(expr.args[1]!, ir);
      return rest ? [expr.args[0]!, ...rest] : undefined;
    }
  }
  return undefined;
}

function listElementType(eqType: IrType, ir: IrModule): IrType | undefined {
  if (eqType.kind === "List") return eqType.inner;
  if (eqType.kind === "Adt") {
    const adt = ir.adtByName.get(eqType.name);
    const consCtor = adt?.ctors.find(
      (c) => c.fields.length === 2 && c.fields[1]!.type.kind === "Adt" && c.fields[1]!.type.name === adt.shortName,
    );
    return consCtor?.fields[0]?.type;
  }
  return undefined;
}

/**
 * Split a quantified list-equality `[e1, ..., ek] == [v1, ..., vk]` (`k >= 2`) into `k`
 * logically equivalent element-wise laws so each conjunct gets its own focused unfolding
 * and induction strategy.
 */
export function splitListEqualityLaw(law: IrLaw, ir: IrModule): IrLaw[] | undefined {
  if (law.binders.length === 0 || law.conclusion.kind !== "Eq" || law.conclusion.differs) return undefined;
  const lhsItems = extractFixedListItems(law.conclusion.lhs, ir);
  const rhsItems = extractFixedListItems(law.conclusion.rhs, ir);
  if (!lhsItems || !rhsItems || lhsItems.length < 2 || lhsItems.length !== rhsItems.length) return undefined;
  const elemType = listElementType(law.conclusion.eqType, ir);
  if (!elemType) return undefined;
  return lhsItems.map((lhs, i) => {
    const partConcl: IrProp = { kind: "Eq", lhs, rhs: rhsItems[i]!, eqType: elemType };
    const keptBinders = law.binders.filter(
      (b) => exprMentionsVarName(partConcl, b.name) || exprMentionsVarName(law.hypotheses, b.name),
    );
    return { ...law, binders: keptBinders, conclusion: partConcl };
  });
}

function replaceSubexpr(expr: IrExpr, target: IrExpr, replacement: IrExpr): IrExpr {
  if (exprEquals(expr, target)) return replacement;
  switch (expr.kind) {
    case "Call":
    case "Ctor":
    case "Prim":
      return { ...expr, args: expr.args.map((a) => replaceSubexpr(a, target, replacement)) };
    case "SomeLit":
      return { ...expr, value: replaceSubexpr(expr.value, target, replacement) };
    case "ListCons":
      return { ...expr, head: replaceSubexpr(expr.head, target, replacement), tail: replaceSubexpr(expr.tail, target, replacement) };
    case "ListLit":
      return { ...expr, items: expr.items.map((a) => replaceSubexpr(a, target, replacement)) };
    case "If":
      return {
        ...expr,
        cond: replaceSubexpr(expr.cond, target, replacement),
        thenBranch: replaceSubexpr(expr.thenBranch, target, replacement),
        elseBranch: replaceSubexpr(expr.elseBranch, target, replacement),
      };
    case "Let":
      return {
        ...expr,
        bindings: expr.bindings.map((b) => ({ ...b, value: replaceSubexpr(b.value, target, replacement) })),
        body: replaceSubexpr(expr.body, target, replacement),
      };
    case "Match":
      return {
        ...expr,
        scrutinee: replaceSubexpr(expr.scrutinee, target, replacement),
        arms: expr.arms.map((a) => ({ ...a, body: replaceSubexpr(a.body, target, replacement) })),
      };
    default:
      return expr;
  }
}

function replaceSubexprInProp(prop: IrProp, target: IrExpr, replacement: IrExpr): IrProp {
  if (prop.kind === "Eq") {
    return {
      ...prop,
      lhs: replaceSubexpr(prop.lhs, target, replacement),
      rhs: replaceSubexpr(prop.rhs, target, replacement),
    };
  }
  return prop;
}

function paramRecursionBehavior(go: IrDef, paramIndex: number, ir: IrModule): "modified" | "invariant" | "decreasing" | "none" {
  const param = go.params[paramIndex];
  if (!param) return "none";
  const name = param.rustName;
  let sawSelfCall = false;
  let sawModified = false;
  let sawDecreasing = false;

  const isSameAsParam = (
    arg: IrExpr | undefined,
    reconstructed: ReadonlyMap<string, { ctor: string; binds: readonly string[] }>,
  ): boolean => {
    if (!arg) return false;
    if (arg.kind === "Var" && arg.name === name) return true;
    const rec = reconstructed.get(name);
    if (
      rec &&
      arg.kind === "Ctor" &&
      arg.ctor === rec.ctor &&
      arg.args.length === rec.binds.length &&
      arg.args.every((a, i) => a.kind === "Var" && a.name === rec.binds[i])
    ) {
      return true;
    }
    return false;
  };

  const visit = (
    e: IrExpr,
    subterms: ReadonlySet<string>,
    reconstructed: ReadonlyMap<string, { ctor: string; binds: readonly string[] }>,
  ): void => {
    switch (e.kind) {
      case "Call":
        if (e.fn === go.shortName) {
          sawSelfCall = true;
          const arg = e.args[paramIndex];
          if (arg?.kind === "Var" && subterms.has(arg.name)) {
            sawDecreasing = true;
          } else if (!isSameAsParam(arg, reconstructed)) {
            sawModified = true;
          }
        }
        e.args.forEach((a) => visit(a, subterms, reconstructed));
        return;
      case "Ctor":
      case "Prim":
        e.args.forEach((a) => visit(a, subterms, reconstructed));
        return;
      case "If":
        visit(e.cond, subterms, reconstructed);
        visit(e.thenBranch, subterms, reconstructed);
        visit(e.elseBranch, subterms, reconstructed);
        return;
      case "Match": {
        visit(e.scrutinee, subterms, reconstructed);
        const matchesParam =
          e.scrutinee.kind === "Var" && (e.scrutinee.name === name || subterms.has(e.scrutinee.name));
        for (const arm of e.arms) {
          const nextSub = new Set(subterms);
          const nextRec = new Map(reconstructed);
          if (matchesParam) {
            if (arm.pattern.kind === "NatSucc") {
              nextSub.add(arm.pattern.bind);
            } else if (arm.pattern.kind === "ListCons") {
              nextSub.add(arm.pattern.tail);
            } else if (arm.pattern.kind === "Ctor") {
              const pat = arm.pattern;
              const adt = ir.adtByName.get(pat.adt);
              const ctor = adt?.ctors.find((c) => c.shortName === pat.ctor || c.fullName === pat.ctor);
              if (adt && ctor) {
                ctor.fields.forEach((f, fi) => {
                  const bind = pat.binds[fi];
                  if (bind && f.type.kind === "Adt" && f.type.name === adt.shortName) {
                    nextSub.add(bind);
                  }
                });
                if (e.scrutinee.kind === "Var" && e.scrutinee.name === name && adt.ctors.length === 1) {
                  nextRec.set(name, { ctor: pat.ctor, binds: pat.binds });
                }
              }
            }
          }
          visit(arm.body, nextSub, nextRec);
        }
        return;
      }
      case "Let":
        e.bindings.forEach((b) => visit(b.value, subterms, reconstructed));
        visit(e.body, subterms, reconstructed);
        return;
      case "SomeLit":
        visit(e.value, subterms, reconstructed);
        return;
      case "ListCons":
        visit(e.head, subterms, reconstructed);
        visit(e.tail, subterms, reconstructed);
        return;
      case "ListLit":
        e.items.forEach((a) => visit(a, subterms, reconstructed));
        return;
    }
  };
  visit(go.body, new Set(), new Map());
  if (!sawSelfCall) return "none";
  if (sawDecreasing) return "decreasing";
  return sawModified ? "modified" : "invariant";
}

function simplifyWrapperBody(expr: IrExpr, subst: ReadonlyMap<string, IrExpr>): IrExpr | undefined {
  const inlined = substExpr(expr, subst);
  if (inlined.kind === "Match") {
    if (inlined.arms.length === 1 && inlined.scrutinee.kind === "Ctor") {
      const scrutArgs = inlined.scrutinee.args;
      const arm = inlined.arms[0]!;
      if (arm.pattern.kind === "Ctor" && arm.pattern.binds.length === scrutArgs.length) {
        const inner = new Map<string, IrExpr>();
        arm.pattern.binds.forEach((b, i) => inner.set(b, scrutArgs[i]!));
        return simplifyWrapperBody(arm.body, inner);
      }
    }
    return undefined;
  }
  if (inlined.kind === "Let") {
    const inner = new Map<string, IrExpr>();
    for (const b of inlined.bindings) inner.set(b.name, substExpr(b.value, inner));
    return simplifyWrapperBody(inlined.body, inner);
  }
  return inlined;
}

interface StateGenParam {
  readonly index: number;
  readonly kind: "modified" | "invariant";
  readonly type: IrType;
  readonly init: IrExpr;
}

interface FoundStateGo {
  readonly go: IrDef;
  readonly recIdx: number;
  readonly goArgs: readonly IrExpr[];
  readonly genParams: readonly StateGenParam[];
  readonly unwrapped: readonly IrDef[];
  readonly rebuild: (newGoArgs: readonly IrExpr[]) => IrExpr;
}

function propContainsSubexpr(prop: IrProp, target: IrExpr): boolean {
  const has = (e: IrExpr): boolean => {
    if (exprEquals(e, target)) return true;
    switch (e.kind) {
      case "Call":
      case "Ctor":
      case "Prim":
        return e.args.some(has);
      case "SomeLit":
        return has(e.value);
      case "ListCons":
        return has(e.head) || has(e.tail);
      case "ListLit":
        return e.items.some(has);
      case "If":
        return has(e.cond) || has(e.thenBranch) || has(e.elseBranch);
      case "Let":
        return e.bindings.some((b) => has(b.value)) || has(e.body);
      case "Match":
        return has(e.scrutinee) || e.arms.some((a) => has(a.body));
      default:
        return false;
    }
  };
  return prop.kind === "Eq" ? has(prop.lhs) || has(prop.rhs) : false;
}

function findGeneralizableGo(
  expr: IrExpr,
  on: IrLawBinder,
  law: IrLaw,
  binderByName: ReadonlyMap<string, IrLawBinder>,
  recParams: ReadonlyMap<string, readonly number[]>,
  ir: IrModule,
  baseNames: ReadonlySet<string>,
  depth: number,
): FoundStateGo | undefined {
  const onSet = new Set([on.name]);
  if (expr.kind === "Prim") {
    const blockingArgIdxs = expr.args
      .map((a, i) => (exprHasVar(a, onSet) ? i : -1))
      .filter((i) => i >= 0);
    if (blockingArgIdxs.length !== 1) return undefined;
    const idx = blockingArgIdxs[0]!;
    const sub = findGeneralizableGo(expr.args[idx]!, on, law, binderByName, recParams, ir, baseNames, depth);
    if (!sub) return undefined;
    return {
      ...sub,
      rebuild: (newGoArgs) => {
        const args = [...expr.args];
        args[idx] = sub.rebuild(newGoArgs);
        return { ...expr, args };
      },
    };
  }
  if (expr.kind !== "Call") return undefined;
  const def = ir.defByName.get(expr.fn);
  if (!def) return undefined;

  if (def.recursive) {
    const rIdxs = recParams.get(def.shortName) ?? [];
    const recIdx = rIdxs.find((i) => {
      const a = expr.args[i];
      return a !== undefined && blockingBinders(a, binderByName, recParams, ir).includes(on);
    });
    if (recIdx === undefined) return undefined;

    const genParams: StateGenParam[] = [];
    const isControlStateType = (t: IrType): boolean =>
      t.kind === "Bool" || t.kind === "Nat" || (t.kind === "Adt" && !isRecursiveAdt(t.name, ir));
    if (!baseNames.has(def.fullName)) {
      for (let j = 0; j < def.params.length; j++) {
        if (rIdxs.includes(j)) continue;
        const arg = expr.args[j];
        if (!arg) continue;
        const behavior = paramRecursionBehavior(def, j, ir);
        if (behavior === "modified" && !exprHasAnyVar(arg) && isControlStateType(def.params[j]!.type)) {
          genParams.push({ index: j, kind: "modified", type: def.params[j]!.type, init: arg });
        } else if (
          behavior === "invariant" &&
          arg.kind !== "Var" &&
          exprHasVar(arg, onSet)
        ) {
          genParams.push({ index: j, kind: "invariant", type: def.params[j]!.type, init: arg });
        }
      }
    }
    const invParams = genParams.filter((g) => g.kind === "invariant");
    const invSharedWithHyp =
      invParams.length === 0 || invParams.some((g) => law.hypotheses.some((h) => propContainsSubexpr(h, g.init)));
    if (genParams.length > 0 && invSharedWithHyp) {
      // Ensure no OTHER non-generalized argument (outside recIdx) still mentions `on`.
      const genSet = new Set(genParams.map((g) => g.index));
      const leakedOn = expr.args.some((a, j) => j !== recIdx && !genSet.has(j) && exprHasVar(a, onSet));
      if (!leakedOn) {
        return {
          go: def,
          recIdx,
          goArgs: expr.args,
          genParams,
          unwrapped: [],
          rebuild: (newGoArgs) => ({ kind: "Call", fn: def.shortName, args: [...newGoArgs] }),
        };
      }
    }

    // Outer recursive call (e.g. `tells(judge_rows(...), at)` or `find(places(...), seen)`)
    // has nothing to generalize itself: descend into its recursive argument if `on` doesn't appear elsewhere.
    const otherMentionsOn = expr.args.some((a, j) => j !== recIdx && exprHasVar(a, onSet));
    if (otherMentionsOn) return undefined;
    const sub = findGeneralizableGo(expr.args[recIdx]!, on, law, binderByName, recParams, ir, baseNames, depth);
    if (!sub) return undefined;
    return {
      ...sub,
      rebuild: (newGoArgs) => {
        const args = [...expr.args];
        args[recIdx] = sub.rebuild(newGoArgs);
        return { kind: "Call", fn: def.shortName, args };
      },
    };
  }

  // Non-recursive call: first try descending into a single argument mentioning `on`
  // (e.g. `whole(cut(page, Prose, place, younger))` or `need(not(claims(...)), ...)`).
  const onArgIdxs = expr.args
    .map((a, i) => (exprHasVar(a, onSet) ? i : -1))
    .filter((i) => i >= 0);
  if (onArgIdxs.length === 1) {
    const idx = onArgIdxs[0]!;
    const sub = findGeneralizableGo(expr.args[idx]!, on, law, binderByName, recParams, ir, baseNames, depth);
    if (sub) {
      return {
        ...sub,
        rebuild: (newGoArgs) => {
          const args = [...expr.args];
          args[idx] = sub.rebuild(newGoArgs);
          return { kind: "Call", fn: def.shortName, args };
        },
      };
    }
  }

  // Otherwise inline this non-recursive wrapper (e.g. `claims`, `late`, `judge_rows`) up to depth 3.
  if (depth >= 3 || expr.args.length !== def.params.length) return undefined;
  const subst = new Map<string, IrExpr>();
  def.params.forEach((p, i) => subst.set(p.rustName, expr.args[i]!));
  const expanded = simplifyWrapperBody(def.body, subst);
  if (!expanded) return undefined;
  const sub = findGeneralizableGo(expanded, on, law, binderByName, recParams, ir, baseNames, depth + 1);
  if (!sub) return undefined;
  return { ...sub, unwrapped: [def, ...sub.unwrapped] };
}

export interface StateGeneralization {
  readonly paramTypes: readonly IrType[];
  readonly inits: readonly IrExpr[];
  readonly allInvariant: boolean;
  readonly unwrapped: readonly IrDef[];
  readonly buildProps: (varNames: readonly string[]) => {
    readonly hypotheses: readonly IrProp[];
    readonly conclusion: IrProp;
  };
}

/**
 * Generalize closed modified state parameters (e.g. `Prose` in `cut`/`places`, `(False, 0, False)`
 * in `read`) and/or invariant compound arguments mentioning `on` (e.g. `rows_of(all)` in `each_row`)
 * so structural induction on `on` succeeds inside a private helper declaration.
 */
export function selectStateGeneralization(
  law: IrLaw,
  on: IrLawBinder,
  ir: IrModule,
  baseNames: ReadonlySet<string>,
): StateGeneralization | undefined {
  if (law.conclusion.kind !== "Eq" || law.conclusion.differs) return undefined;
  const eqConcl = law.conclusion;
  const recParams = recursingParams(ir);
  const binderByName = new Map(law.binders.map((b) => [b.name, b]));
  const onSet = new Set([on.name]);

  const trySide = (targetSide: IrExpr, otherSide: IrExpr, targetIsLhs: boolean): StateGeneralization | undefined => {
    if (!exprHasVar(targetSide, onSet)) return undefined;
    // Allow otherSide to either not mention `on`, or be `Var(on.name)` itself (e.g. `whole(cut(page, ...)) == page`).
    if (exprHasVar(otherSide, onSet) && !(otherSide.kind === "Var" && otherSide.name === on.name)) return undefined;
    const found = findGeneralizableGo(targetSide, on, law, binderByName, recParams, ir, baseNames, 0);
    if (!found) return undefined;

    const allInvariant = found.genParams.every((g) => g.kind === "invariant");
    return {
      paramTypes: found.genParams.map((g) => g.type),
      inits: found.genParams.map((g) => g.init),
      allInvariant,
      unwrapped: found.unwrapped,
      buildProps: (varNames) => {
        const newGoArgs = [...found.goArgs];
        found.genParams.forEach((g, k) => {
          newGoArgs[g.index] = { kind: "Var", name: varNames[k]! };
        });
        let newTarget = found.rebuild(newGoArgs);
        let newOther = otherSide;
        let newHyps = [...law.hypotheses];
        found.genParams.forEach((g, k) => {
          if (g.kind === "invariant") {
            const v: IrExpr = { kind: "Var", name: varNames[k]! };
            newTarget = replaceSubexpr(newTarget, g.init, v);
            newOther = replaceSubexpr(newOther, g.init, v);
            newHyps = newHyps.map((h) => replaceSubexprInProp(h, g.init, v));
          }
        });
        const conclusion: IrProp = targetIsLhs
          ? { ...eqConcl, lhs: newTarget, rhs: newOther }
          : { ...eqConcl, lhs: newOther, rhs: newTarget };
        return { hypotheses: newHyps, conclusion };
      },
    };
  };

  return (
    trySide(law.conclusion.lhs, law.conclusion.rhs, true) ??
    trySide(law.conclusion.rhs, law.conclusion.lhs, false)
  );
}

export interface SingleArmMatchHelper {
  readonly wrappers: readonly IrDef[];
  readonly subLaw: IrLaw;
}

/**
 * When a law states `w(args) == Ctor{}` where `w` expands to `dispatch(scrut, extra...)` and
 * `dispatch` matches `scrut` with a unique 0-arg constructor arm returning `Ctor{}` (e.g.
 * `judge(page, Edit{...}) == Stale{}` via `judge.at(find(places(page, Prose), seen), twin(page, ...), ...)`),
 * extract the sub-goal `scrut == ArmCtor{}` whenever `extra` leaks the inducted binder `on`
 * and `scrut` admits state generalization.
 */
export function selectSingleArmMatchHelper(
  law: IrLaw,
  ir: IrModule,
  baseNames: ReadonlySet<string>,
): SingleArmMatchHelper | undefined {
  if (law.binders.length === 0 || law.conclusion.kind !== "Eq" || law.conclusion.differs) return undefined;
  const isZeroArgCtor = (e: IrExpr): boolean => e.kind === "Ctor" && e.args.length === 0;
  let callSide: IrExpr;
  let valSide: IrExpr;
  if (law.conclusion.lhs.kind === "Call" && isZeroArgCtor(law.conclusion.rhs)) {
    callSide = law.conclusion.lhs;
    valSide = law.conclusion.rhs;
  } else if (law.conclusion.rhs.kind === "Call" && isZeroArgCtor(law.conclusion.lhs)) {
    callSide = law.conclusion.rhs;
    valSide = law.conclusion.lhs;
  } else {
    return undefined;
  }

  const w = ir.defByName.get(callSide.fn);
  if (!w || w.recursive || callSide.args.length !== w.params.length) return undefined;
  const subst = new Map<string, IrExpr>();
  w.params.forEach((p, i) => subst.set(p.rustName, callSide.args[i]!));
  const expanded = simplifyWrapperBody(w.body, subst);
  if (!expanded || expanded.kind !== "Call") return undefined;

  const dispatch = ir.defByName.get(expanded.fn);
  if (!dispatch || dispatch.recursive || dispatch.body.kind !== "Match" || dispatch.body.scrutinee.kind !== "Var") {
    return undefined;
  }
  const scrutName = dispatch.body.scrutinee.name;
  const scrutParamIdx = dispatch.params.findIndex((p) => p.rustName === scrutName);
  if (scrutParamIdx < 0) return undefined;
  const scrutExpr = expanded.args[scrutParamIdx];
  const scrutType = dispatch.params[scrutParamIdx]!.type;
  if (!scrutExpr) return undefined;

  const matchingArms = dispatch.body.arms.filter(
    (a) => a.pattern.kind === "Ctor" && a.pattern.binds.length === 0 && exprEquals(a.body, valSide),
  );
  const armPat = matchingArms[0]?.pattern;
  if (matchingArms.length !== 1 || armPat?.kind !== "Ctor") return undefined;

  const subConcl: IrProp = {
    kind: "Eq",
    lhs: scrutExpr,
    rhs: { kind: "Ctor", adt: armPat.adt, ctor: armPat.ctor, args: [] },
    eqType: scrutType,
  };
  const keptBinders = law.binders.filter(
    (b) => exprMentionsVarName(subConcl, b.name) || exprMentionsVarName(law.hypotheses, b.name),
  );
  const subLaw: IrLaw = { ...law, binders: keptBinders, conclusion: subConcl };
  const on = selectInductionBinder(subLaw, ir);
  if (!on) return undefined;
  // Trigger only when another argument of `dispatch` leaks `on` AND `subLaw` benefits from state generalization.
  const otherLeaksOn = expanded.args.some(
    (a, i) => i !== scrutParamIdx && exprHasVar(a, new Set([on.name])),
  );
  if (!otherLeaksOn) return undefined;
  if (!selectStateGeneralization(subLaw, on, ir, baseNames)) return undefined;

  return { wrappers: [w, dispatch], subLaw };
}
