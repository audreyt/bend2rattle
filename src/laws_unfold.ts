// Focused unfolding for large-specification laws (> 25 transitive definitions):
// Keep everything in the transitive call graph EXCEPT three clean, general sources of
// case-split blowup in `grind`:
//   1. Substantial non-recursive shared subterms (`reach > 8`) that appear directly on
//      one side (hypothesis or conclusion) and strictly inside the other side's call graph
//      (e.g. `when`, `until`, `given`, `verdict`, `judge`, `fact`).
//   2. Deep (`reach > 8`) callees inside a `need(ok, fail, rest)` boolean check (and its
//      `Bool.and` / `Bool.or` / `Bool.not` sub-checks) that cannot reach any non-tiny
//      symbol mentioned in the hypotheses or conclusion.
//   3. `String.order` / `String.order.go` when proved Base ordering lemmas are present
//      and the law contains no concrete string literals.
import type { IrDef, IrExpr, IrLaw, IrModule, IrProp } from "./ir.ts";
import { parts } from "./gpu_terms.ts";

export type LawTerm = IrExpr | IrProp | readonly LawTerm[];

/** Walk the expressions in a spec, including stand-ins for impossible branches. */
export function someExpression(node: LawTerm, test: (e: IrExpr) => boolean): boolean {
  if (!("kind" in node)) return node.some((item) => someExpression(item, test));
  switch (node.kind) {
    case "Eq": return someExpression(node.lhs, test) || someExpression(node.rhs, test);
    case "And":
    case "Or": return someExpression(node.left, test) || someExpression(node.right, test);
    case "Exists":
    case "ForAll": return someExpression(node.body, test);
    case "Implies": return someExpression(node.premise, test) || someExpression(node.body, test);
    case "PredCall": return someExpression(node.args, test);
    case "PredMatch": return someExpression(node.scrutinee, test) || node.arms.some((a) => someExpression(a.body, test));
    case "True":
    case "False": return false;
    case "Impossible": return test(node) || someExpression(node.value, test);
    default: return test(node) || parts(node).some((child) => someExpression(child, test));
  }
}

export function calledDefs(node: LawTerm, ir: IrModule, out = new Set<IrDef>()): Set<IrDef> {
  someExpression(node, (e) => {
    const def = e.kind === "Call" ? ir.defByName.get(e.fn) : undefined;
    if (def) out.add(def);
    return false;
  });
  return out;
}

/** Predicates live in the specs but are not runtime definitions. Open only
 * those reached by this proposition, including recursive predicate calls. */
export function predicateNames(law: IrLaw, ir: IrModule): string[] {
  if (!ir.predicates?.length) return [];
  const byName = new Map(ir.predicates.map((p) => [p.shortName, p]));
  const opened = new Set<string>();
  const visit = (p: IrProp): void => {
    switch (p.kind) {
      case "PredCall": {
        const pred = byName.get(p.name);
        if (!pred) throw new Error(`Unknown law predicate ${p.name}`);
        if (opened.has(pred.anttName)) return;
        opened.add(pred.anttName);
        visit(pred.body);
        return;
      }
      case "PredMatch": return p.arms.forEach((a) => visit(a.body));
      case "Exists":
      case "ForAll": return visit(p.body);
      case "Implies": visit(p.premise); return visit(p.body);
      case "And":
      case "Or": visit(p.left); return visit(p.right);
      case "Eq":
      case "True":
      case "False": return;
    }
  };
  law.hypotheses.forEach(visit);
  visit(law.conclusion);
  return [...opened];
}

export interface CallGraphIndex {
  readonly bodyCalls: ReadonlyMap<IrDef, ReadonlySet<IrDef>>;
  readonly valueCalls: ReadonlyMap<IrDef, ReadonlySet<IrDef>>;
  readonly needCheckCalls: ReadonlyMap<IrDef, ReadonlySet<IrDef>>;
  readonly reach: ReadonlyMap<IrDef, ReadonlySet<IrDef>>;
  readonly isNeedLike: ReadonlySet<IrDef>;
  readonly baseNames: ReadonlySet<string>;
}

/** Detect `def need(ok: Bool, flaw: T, rest: T) -> T: match ok: True => rest | False => flaw`. */
function detectNeedLike(def: IrDef): boolean {
  if (def.recursive || def.params.length !== 3 || def.params[0]?.type.kind !== "Bool") return false;
  const b = def.body;
  if (b.kind === "Match" && b.scrutinee.kind === "Var" && b.scrutinee.name === def.params[0].rustName) {
    return b.arms.every((a) => a.body.kind === "Var");
  }
  if (b.kind === "If" && b.cond.kind === "Var" && b.cond.name === def.params[0].rustName) {
    return b.thenBranch.kind === "Var" && b.elseBranch.kind === "Var";
  }
  return false;
}

function splitNeedCheckCalls(
  expr: IrExpr,
  ir: IrModule,
  isNeedLike: ReadonlySet<IrDef>,
  inNeedCheck: boolean,
  needOut: Set<IrDef>,
  valueOut: Set<IrDef>,
): void {
  const dest = inNeedCheck ? needOut : valueOut;
  switch (expr.kind) {
    case "Call": {
      const def = ir.defByName.get(expr.fn);
      if (def) dest.add(def);
      if (def && isNeedLike.has(def)) {
        splitNeedCheckCalls(expr.args[0]!, ir, isNeedLike, true, needOut, valueOut);
        splitNeedCheckCalls(expr.args[1]!, ir, isNeedLike, inNeedCheck, needOut, valueOut);
        splitNeedCheckCalls(expr.args[2]!, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      } else {
        for (const a of expr.args) splitNeedCheckCalls(a, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      }
      return;
    }
    case "If":
      splitNeedCheckCalls(expr.cond, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      splitNeedCheckCalls(expr.thenBranch, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      splitNeedCheckCalls(expr.elseBranch, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      return;
    case "Match":
      splitNeedCheckCalls(expr.scrutinee, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      for (const arm of expr.arms) splitNeedCheckCalls(arm.body, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      return;
    case "Let":
      for (const b of expr.bindings) splitNeedCheckCalls(b.value, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      splitNeedCheckCalls(expr.body, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      return;
    case "Prim":
    case "Ctor":
      for (const a of expr.args) splitNeedCheckCalls(a, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      return;
    case "SomeLit":
      splitNeedCheckCalls(expr.value, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      return;
    case "ListCons":
      splitNeedCheckCalls(expr.head, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      splitNeedCheckCalls(expr.tail, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      return;
    case "ListLit":
      for (const x of expr.items) splitNeedCheckCalls(x, ir, isNeedLike, inNeedCheck, needOut, valueOut);
      return;
  }
}

/** Detect pure boolean conjunction wrappers like `one_date(l) = c1 && c2 && ...`. */
function isBoolConjWrapper(def: IrDef): boolean {
  if (def.recursive || def.returnType.kind !== "Bool") return false;
  let cur = def.body;
  while (cur.kind === "Match" && cur.arms.length === 1) cur = cur.arms[0]!.body;
  return cur.kind === "Prim" && (cur.op === "Bool.and" || cur.op === "Bool.or");
}

export function buildCallGraphIndex(ir: IrModule, baseNames: ReadonlySet<string>): CallGraphIndex {
  const isNeedLike = new Set(ir.defs.filter(detectNeedLike));
  const bodyCalls = new Map<IrDef, Set<IrDef>>();
  const valueCalls = new Map<IrDef, Set<IrDef>>();
  const needCheckCalls = new Map<IrDef, Set<IrDef>>();

  for (const d of ir.defs) {
    const n = new Set<IrDef>();
    const v = new Set<IrDef>();
    if (isBoolConjWrapper(d)) {
      splitNeedCheckCalls(d.body, ir, isNeedLike, true, n, v);
    } else {
      splitNeedCheckCalls(d.body, ir, isNeedLike, false, n, v);
    }
    needCheckCalls.set(d, n);
    valueCalls.set(d, v);
    bodyCalls.set(d, new Set([...n, ...v]));
  }

  const reach = new Map<IrDef, Set<IrDef>>();
  for (const d of ir.defs) {
    const r = new Set<IrDef>([d]);
    for (const x of r) {
      for (const c of bodyCalls.get(x) ?? []) r.add(c);
    }
    reach.set(d, r);
  }

  return { bodyCalls, valueCalls, needCheckCalls, reach, isNeedLike, baseNames };
}

const BASE_ORDER_OPAQUE = new Set(["String.order", "String.order.go"]);
const BASE_EQ_OPAQUE = new Set(["String.eq", "String.eq.go", "Char.is_eq"]);

function isStringLiteral(e: IrExpr, ir: IrModule): boolean {
  return e.kind === "StrLit" || (e.kind === "Ctor" && (e.ctor === "SCon" || e.ctor === "SNil")) ||
    (e.kind === "Call" && ir.defByName.get(e.fn)?.literal !== undefined);
}

function hideBaseStrEqIfAbstract(
  defs: readonly IrDef[],
  hDefs: ReadonlySet<IrDef>,
  cDefs: ReadonlySet<IrDef>,
  ir: IrModule,
  graph: CallGraphIndex,
  concrete: boolean,
  baseLemmaCount: number,
): IrDef[] {
  if (baseLemmaCount === 0 || concrete || hDefs.size === 0) return [...defs];
  const mentionsDirectStrEq = [...hDefs, ...cDefs].some(
    (d) => graph.baseNames.has(d.fullName) && BASE_EQ_OPAQUE.has(d.fullName),
  );
  if (mentionsDirectStrEq) return [...defs];
  const anyLit = defs.some(
    (d) => !(graph.baseNames.has(d.fullName) && BASE_EQ_OPAQUE.has(d.fullName)) && someExpression(d.body, (e) => isStringLiteral(e, ir)),
  );
  if (anyLit) return [...defs];
  return defs.filter((d) => !(graph.baseNames.has(d.fullName) && BASE_EQ_OPAQUE.has(d.fullName)));
}

/**
 * Prune substantial abstract meeting points and irrelevant deep `need`-guard subtrees
 * when a quantified law's full transitive call graph is large (> 25 defs).
 * Also keep Base `String.eq` closed when proved Base string-equality lemmas are present
 * and no opened definition mentions a concrete string literal.
 */
export function selectOpenedDefs(
  law: IrLaw,
  ir: IrModule,
  fullOpened: readonly IrDef[],
  closed: ReadonlySet<IrDef>,
  graph: CallGraphIndex,
  baseLemmaCount: number,
): IrDef[] {
  if (law.binders.length === 0) return [...fullOpened];
  const hDefs = calledDefs(law.hypotheses, ir);
  const cDefs = calledDefs(law.conclusion, ir);
  const concrete = someExpression([law.hypotheses, law.conclusion], (e) =>
    isStringLiteral(e, ir) || e.kind === "NatLit" || e.kind === "U32Lit" || e.kind === "ListLit");
  if (fullOpened.length <= 25 || hDefs.size === 0) {
    return hideBaseStrEqIfAbstract(fullOpened, hDefs, cDefs, ir, graph, concrete, baseLemmaCount);
  }

  const isDeep = (d: IrDef) => (graph.reach.get(d)?.size ?? 0) > 8;
  const isTiny = (d: IrDef) => !d.recursive && (graph.bodyCalls.get(d)?.size ?? 0) === 0;
  const isSmallNonRec = (d: IrDef) => !d.recursive && (graph.reach.get(d)?.size ?? 0) <= 3;

  const hReach = new Set<IrDef>();
  for (const d of hDefs) for (const r of graph.reach.get(d) ?? []) hReach.add(r);
  const cReach = new Set<IrDef>();
  for (const d of cDefs) for (const r of graph.reach.get(d) ?? []) cReach.add(r);

  // Rule 1: Substantial non-recursive shared subterms appearing directly on one side
  // and strictly inside another call (either on the opposite side or another hypothesis,
  // e.g. `when`, `until`, `given`, `verdict`, `judge`, `fact`) stay abstract.
  const stopAt = new Set<IrDef>();
  if (!concrete) {
    for (const d of cDefs) {
      if (!hDefs.has(d) && hReach.has(d) && !d.recursive && isDeep(d)) stopAt.add(d);
    }
    for (const d of hDefs) {
      if (!cDefs.has(d) && !d.recursive && isDeep(d)) {
        const insideOther =
          cReach.has(d) ||
          [...hDefs].some((other) => other !== d && (graph.reach.get(other)?.has(d) ?? false));
        if (insideOther) stopAt.add(d);
      }
    }
  }

  const keepOrderClosed = baseLemmaCount > 0 && !concrete;

  // Targets that a deep `need`-check subtree is allowed to reach:
  // non-small symbols directly in C (or 1-hop value callees of C, e.g. `date_unread` -> `misdated`)
  // and non-small symbols directly in H (e.g. `among`, `verdict`, `String_is_lt`, `String_contains`).
  const targets = new Set<IrDef>();
  for (const d of cDefs) {
    if (!isTiny(d)) targets.add(d);
    // Include 1-hop non-tiny callees of C wrappers like `date_unread -> misdated`.
    if (!d.recursive && !stopAt.has(d) && (graph.bodyCalls.get(d)?.size ?? 0) <= 4) {
      for (const c of graph.bodyCalls.get(d) ?? []) {
        if (!isTiny(c)) targets.add(c);
      }
    }
  }
  for (const d of hDefs) {
    if (!isSmallNonRec(d)) targets.add(d);
  }

  const open = new Set<IrDef>();
  const queue: IrDef[] = [...hDefs, ...cDefs];
  const visited = new Set<IrDef>();
  while (queue.length > 0) {
    const d = queue.shift()!;
    if (visited.has(d)) continue;
    visited.add(d);
    if (stopAt.has(d)) continue;
    if (keepOrderClosed && graph.baseNames.has(d.fullName) && BASE_ORDER_OPAQUE.has(d.fullName)) continue;
    open.add(d);
    for (const c of graph.valueCalls.get(d) ?? []) {
      if (!visited.has(c)) queue.push(c);
    }
    for (const c of graph.needCheckCalls.get(d) ?? []) {
      if (visited.has(c)) continue;
      if (concrete || !isDeep(c)) {
        queue.push(c);
        continue;
      }
      const cr = graph.reach.get(c)!;
      const relevant = [...targets].some((t) => t !== d && cr.has(t));
      if (relevant) queue.push(c);
    }
  }

  const focused = hideBaseStrEqIfAbstract(
    [...open].filter((d) => closed.has(d)),
    hDefs,
    cDefs,
    ir,
    graph,
    concrete,
    baseLemmaCount,
  );
  return focused.length > 0 && focused.length < fullOpened.length
    ? focused
    : hideBaseStrEqIfAbstract(fullOpened, hDefs, cDefs, ir, graph, concrete, baseLemmaCount);
}
