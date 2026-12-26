import type { IrDef, IrExpr, IrLaw, IrLawBinder, IrModule, IrProp, IrType } from "./ir.ts";
import { Bend2RattleUnsupportedError, toSnakeIdent } from "./ir.ts";
import { selectInductionBinder } from "./laws_induction.ts";
import { Names } from "./names.ts";

export interface DirectLawAttachment {
  kind: "direct";
  law: IrLaw;
  targetDef: IrDef;
  paramBindings: Map<string, string>;
  extraQuantifiers: IrLawBinder[];
  argEqualityPremises: { paramExpr: string; expectedExpr: IrExpr }[];
  targetCallExpr: Extract<IrExpr, { kind: "Call" }>;
}

export interface WitnessLawPlan {
  kind: "witness";
  law: IrLaw;
  rustName: string;
  mode: "executable" | "pure_lemma";
  params: { name: string; rustName: string; type: IrType }[];
  returnType: IrType | null;
  bodyExpr: IrExpr | null;
}

export type LawPlan = DirectLawAttachment | WitnessLawPlan;

export interface LawPlanningResult {
  directByDef: Map<string, DirectLawAttachment[]>;
  witnesses: WitnessLawPlan[];
  allPlans: LawPlan[];
}

function exprEquals(a: IrExpr, b: IrExpr): boolean {
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case "Var":
      return a.name === (b as typeof a).name;
    case "BoolLit":
      return a.value === (b as typeof a).value;
    case "NatLit":
      return a.value === (b as typeof a).value;
    case "StrLit":
      return a.value === (b as typeof a).value;
    case "NoneLit":
      return true;
    case "SomeLit":
      return exprEquals(a.value, (b as typeof a).value);
    case "ListLit": {
      const ob = b as typeof a;
      return a.items.length === ob.items.length && a.items.every((x, i) => exprEquals(x, ob.items[i]!));
    }
    case "ListNil":
      return true;
    case "ListCons": {
      const ob = b as typeof a;
      return exprEquals(a.head, ob.head) && exprEquals(a.tail, ob.tail);
    }
    case "Ctor": {
      const ob = b as typeof a;
      return (
        a.adt === ob.adt &&
        a.ctor === ob.ctor &&
        a.args.length === ob.args.length &&
        a.args.every((x, i) => exprEquals(x, ob.args[i]!))
      );
    }
    case "Prim": {
      const ob = b as typeof a;
      return (
        a.op === ob.op &&
        a.args.length === ob.args.length &&
        a.args.every((x, i) => exprEquals(x, ob.args[i]!))
      );
    }
    case "Call": {
      const ob = b as typeof a;
      return (
        a.fn === ob.fn &&
        a.args.length === ob.args.length &&
        a.args.every((x, i) => exprEquals(x, ob.args[i]!))
      );
    }
    case "If": {
      const ob = b as typeof a;
      return (
        exprEquals(a.cond, ob.cond) &&
        exprEquals(a.thenBranch, ob.thenBranch) &&
        exprEquals(a.elseBranch, ob.elseBranch)
      );
    }
    default:
      return false;
  }
}

function exprContainsCall(e: IrExpr): boolean {
  switch (e.kind) {
    case "Call":
      return true;
    case "SomeLit":
      return exprContainsCall(e.value);
    case "ListNil":
      return false;
    case "ListCons":
      return exprContainsCall(e.head) || exprContainsCall(e.tail);
    case "ListLit":
      return e.items.some(exprContainsCall);
    case "Ctor":
    case "Prim":
      return e.args.some(exprContainsCall);
    case "If":
      return (
        exprContainsCall(e.cond) ||
        exprContainsCall(e.thenBranch) ||
        exprContainsCall(e.elseBranch)
      );
    case "Let":
      return e.bindings.some((b) => exprContainsCall(b.value)) || exprContainsCall(e.body);
    case "Match":
      return exprContainsCall(e.scrutinee) || e.arms.some((arm) => exprContainsCall(arm.body));
    default:
      return false;
  }
}

function exprContainsLawOnlyOp(e: IrExpr): boolean {
  switch (e.kind) {
    case "ListLit":
      return true;
    case "ListNil":
      return false;
    case "ListCons":
      return exprContainsLawOnlyOp(e.head) || exprContainsLawOnlyOp(e.tail);
    case "Prim":
      return e.op === "Nat.add" || e.args.some(exprContainsLawOnlyOp);
    case "SomeLit":
      return exprContainsLawOnlyOp(e.value);
    case "Ctor":
    case "Call":
      return e.args.some(exprContainsLawOnlyOp);
    case "If":
      return (
        exprContainsLawOnlyOp(e.cond) ||
        exprContainsLawOnlyOp(e.thenBranch) ||
        exprContainsLawOnlyOp(e.elseBranch)
      );
    case "Let":
      return e.bindings.some((b) => exprContainsLawOnlyOp(b.value)) || exprContainsLawOnlyOp(e.body);
    case "Match":
      return (
        exprContainsLawOnlyOp(e.scrutinee) || e.arms.some((arm) => exprContainsLawOnlyOp(arm.body))
      );
    default:
      return false;
  }
}

function collectFreeVars(e: IrExpr, out: Set<string>): void {
  switch (e.kind) {
    case "Var":
      out.add(e.name);
      return;
    case "SomeLit":
      collectFreeVars(e.value, out);
      return;
    case "ListNil":
      return;
    case "ListCons":
      collectFreeVars(e.head, out);
      collectFreeVars(e.tail, out);
      return;
    case "ListLit":
      e.items.forEach((x) => collectFreeVars(x, out));
      return;
    case "Ctor":
    case "Prim":
    case "Call":
      e.args.forEach((x) => collectFreeVars(x, out));
      return;
    case "If":
      collectFreeVars(e.cond, out);
      collectFreeVars(e.thenBranch, out);
      collectFreeVars(e.elseBranch, out);
      return;
    case "Let":
      e.bindings.forEach((b) => collectFreeVars(b.value, out));
      collectFreeVars(e.body, out);
      return;
    case "Match":
      collectFreeVars(e.scrutinee, out);
      e.arms.forEach((a) => collectFreeVars(a.body, out));
      return;
  }
}

interface CallOccurrence {
  call: Extract<IrExpr, { kind: "Call" }>;
  enclosingCalls: string[];
  shadowed: boolean;
}

function patternBinders(p: IrExpr extends never ? never : Extract<IrExpr, { kind: "Match" }>["arms"][number]["pattern"]): string[] {
  switch (p.kind) {
    case "Wildcard":
      return p.bind ? [p.bind] : [];
    case "Some":
    case "NatSucc":
      return [p.bind];
    case "ListCons":
      return [p.head, p.tail];
    case "Ctor":
      return [...p.binds];
    default:
      return [];
  }
}

function collectCallsInExpr(
  e: IrExpr,
  enclosing: string[],
  out: CallOccurrence[],
  shadowed: ReadonlySet<string> = new Set(),
): void {
  switch (e.kind) {
    case "Call": {
      const fvs = new Set<string>();
      for (const a of e.args) collectFreeVars(a, fvs);
      out.push({ call: e, enclosingCalls: [...enclosing], shadowed: [...fvs].some((v) => shadowed.has(v)) });
      const next = [...enclosing, e.fn];
      for (const a of e.args) collectCallsInExpr(a, next, out, shadowed);
      return;
    }
    case "SomeLit":
      collectCallsInExpr(e.value, enclosing, out, shadowed);
      return;
    case "ListNil":
      return;
    case "ListCons":
      collectCallsInExpr(e.head, enclosing, out, shadowed);
      collectCallsInExpr(e.tail, enclosing, out, shadowed);
      return;
    case "ListLit":
      for (const x of e.items) collectCallsInExpr(x, enclosing, out, shadowed);
      return;
    case "Ctor":
    case "Prim":
      for (const a of e.args) collectCallsInExpr(a, enclosing, out, shadowed);
      return;
    case "If":
      collectCallsInExpr(e.cond, enclosing, out, shadowed);
      collectCallsInExpr(e.thenBranch, enclosing, out, shadowed);
      collectCallsInExpr(e.elseBranch, enclosing, out, shadowed);
      return;
    case "Let": {
      const inner = new Set(shadowed);
      for (const b of e.bindings) {
        collectCallsInExpr(b.value, enclosing, out, inner);
        inner.add(b.name);
      }
      collectCallsInExpr(e.body, enclosing, out, inner);
      return;
    }
    case "Match":
      collectCallsInExpr(e.scrutinee, enclosing, out, shadowed);
      for (const a of e.arms) {
        const inner = new Set(shadowed);
        for (const b of patternBinders(a.pattern)) inner.add(b);
        collectCallsInExpr(a.body, enclosing, out, inner);
      }
      return;
  }
}

function collectCallsInProp(p: IrProp, out: CallOccurrence[]): void {
  if (p.kind === "Eq") {
    collectCallsInExpr(p.lhs, [], out);
    collectCallsInExpr(p.rhs, [], out);
  } else if (p.kind === "Exists" || p.kind === "ForAll") {
    collectCallsInProp(p.body, out);
  } else if (p.kind === "Implies") {
    collectCallsInProp(p.premise, out);
    collectCallsInProp(p.body, out);
  } else if (p.kind === "Or" || p.kind === "And") {
    collectCallsInProp(p.left, out);
    collectCallsInProp(p.right, out);
  } else if (p.kind === "PredCall") {
    for (const a of p.args) collectCallsInExpr(a, [], out);
  } else if (p.kind === "PredMatch") {
    collectCallsInExpr(p.scrutinee, [], out);
    for (const arm of p.arms) collectCallsInProp(arm.body, out);
  }
}

function isPureBoolCombinator(def: IrDef): boolean {
  return (
    def.returnType.kind === "Bool" &&
    def.params.length >= 2 &&
    def.params.every((p) => p.type.kind === "Bool")
  );
}

function isSimpleBoolPredicate(def: IrDef): boolean {
  return def.returnType.kind === "Bool" && def.params.length === 1;
}

export function planLaws(ir: IrModule): LawPlanningResult {
  const defRank = new Map<string, number>();
  ir.defs.forEach((d, idx) => defRank.set(d.shortName, idx));

  const directByDef = new Map<string, DirectLawAttachment[]>();
  for (const d of ir.defs) directByDef.set(d.shortName, []);
  const witnesses: WitnessLawPlan[] = [];
  const allPlans: LawPlan[] = [];
  const usedWitnessNames = new Names(ir.defs.map((d) => d.rustName));

  for (const law of ir.laws) {
    // Here a law speaks about specs/ alone, and `def_eq` ties the code to them.
    // In a contract of the code it could need a precondition, and there would be
    // no argument for induction to take apart.
    if (ir.structural) {
      const rustName = usedWitnessNames.claim(toSnakeIdent(`law_${law.shortName}`));
      const plan: WitnessLawPlan = { kind: "witness", law, rustName, mode: "pure_lemma", params: [], returnType: null, bodyExpr: null };
      witnesses.push(plan);
      allPlans.push(plan);
      continue;
    }

    const occs: CallOccurrence[] = [];
    for (const h of law.hypotheses) collectCallsInProp(h, occs);
    collectCallsInProp(law.conclusion, occs);

    const byFn = new Map<string, CallOccurrence[]>();
    for (const o of occs) {
      const list = byFn.get(o.call.fn) ?? [];
      list.push(o);
      byFn.set(o.call.fn, list);
    }

    const candidates: { def: IrDef; call: Extract<IrExpr, { kind: "Call" }>; rank: number }[] = [];
    for (const [fnName, list] of byFn.entries()) {
      const def = ir.defByName.get(fnName);
      if (!def) continue;
      if (isPureBoolCombinator(def) && law.binders.some((b) => b.type.kind !== "Bool")) {
        continue;
      }
      const first = list[0]!.call;
      if (list.some((o) => o.shadowed)) continue;
      const allSameArgs = list.every((o) => exprEquals(o.call, first));
      if (!allSameArgs) continue;
      if (first.args.some(exprContainsCall)) continue;
      const wrappedByNonPred = list.some((o) =>
        o.enclosingCalls.some((outer) => {
          const outerDef = ir.defByName.get(outer);
          if (!outerDef) return false;
          return !isPureBoolCombinator(outerDef) && !isSimpleBoolPredicate(outerDef);
        }),
      );
      if (wrappedByNonPred) continue;
      candidates.push({ def, call: first, rank: defRank.get(fnName) ?? -1 });
    }

    if (candidates.length > 0) {
      candidates.sort((a, b) => {
        const aPred = isSimpleBoolPredicate(a.def) ? 0 : 1;
        const bPred = isSimpleBoolPredicate(b.def) ? 0 : 1;
        if (aPred !== bPred) return bPred - aPred;
        return b.rank - a.rank;
      });
      const chosen = candidates[0]!;
      const targetDef = chosen.def;
      const call = chosen.call;
      const binderByName = new Map(law.binders.map((b) => [b.name, b]));
      const paramBindings = new Map<string, string>();
      const argEqualityPremises: { paramExpr: string; expectedExpr: IrExpr }[] = [];

      for (let i = 0; i < targetDef.params.length; i++) {
        const param = targetDef.params[i]!;
        const arg = call.args[i]!;
        const paramAnttVal = paramModelRef(param.rustName, param.type, ir.ownedMode);
        if (arg.kind === "Var" && binderByName.has(arg.name) && !paramBindings.has(arg.name)) {
          paramBindings.set(arg.name, paramAnttVal);
        } else {
          argEqualityPremises.push({ paramExpr: paramAnttVal, expectedExpr: arg });
        }
      }

      const extraQuantifiers = law.binders.filter((b) => !paramBindings.has(b.name));
      const plan: DirectLawAttachment = {
        kind: "direct",
        law,
        targetDef,
        paramBindings,
        extraQuantifiers,
        argEqualityPremises,
        targetCallExpr: call,
      };
      directByDef.get(targetDef.shortName)!.push(plan);
      allPlans.push(plan);
      continue;
    }

    const witnessName = usedWitnessNames.claim(toSnakeIdent(`law_${law.shortName}`));

    let executable = false;
    let bodyExpr: IrExpr | null = null;
    let returnType: IrType | null = null;
    let params: { name: string; rustName: string; type: IrType }[] = [];

    if (
      law.hypotheses.length === 0 &&
      law.conclusion.kind === "Eq" &&
      exprContainsCall(law.conclusion.lhs) &&
      !exprContainsLawOnlyOp(law.conclusion.lhs) &&
      law.conclusion.eqType.kind !== "List" &&
      law.conclusion.eqType.kind !== "Maybe"
    ) {
      const fvs = new Set<string>();
      collectFreeVars(law.conclusion.lhs, fvs);
      const allBound = [...fvs].every((v) => law.binders.some((b) => b.name === v));
      if (allBound) {
        executable = true;
        bodyExpr = law.conclusion.lhs;
        returnType = law.conclusion.eqType;
        const witnessParams = new Names(["result", "specs"]);
        params = law.binders.map((b) => ({
          name: b.name,
          rustName: witnessParams.claim(toSnakeIdent(b.name)),
          type: b.type,
        }));
      }
    }

    if (!executable && law.binders.some((b) => b.type.kind === "Maybe")) {
      throw new Bend2RattleUnsupportedError(
        `law ${law.shortName}`,
        "cannot synthesize pure lemma with Maybe binder",
      );
    }

    const plan: WitnessLawPlan = {
      kind: "witness",
      law,
      rustName: witnessName,
      mode: executable ? "executable" : "pure_lemma",
      params,
      returnType,
      bodyExpr,
    };
    witnesses.push(plan);
    allPlans.push(plan);
  }

  return { directByDef, witnesses, allPlans };
}

export function paramModelRef(rustName: string, type: IrType, owned = false): string {
  switch (type.kind) {
    case "String":
      return `${rustName}.now`;
    case "Maybe":
      if (type.inner.kind === "String") {
        return owned ? rustName : `specs.opt_str_now ${rustName}`;
      }
      return rustName;
    case "List":
      if (type.inner.kind === "String" && !owned) {
        return `specs.deref_strs ${rustName}.now`;
      }
      return `${rustName}.now`;
    default:
      return rustName;
  }
}

export function returnModelRef(type: IrType, owned = false): string {
  switch (type.kind) {
    case "String":
      return owned ? "result" : "result.now";
    case "Maybe":
      if (type.inner.kind === "String") {
        return owned ? "result" : "specs.opt_str_now result";
      }
      return "result";
    case "List":
      if (type.inner.kind === "String" && !owned) {
        return "specs.deref_strs result.now";
      }
      return "result";
    default:
      return "result";
  }
}

export { exprEquals };

/** The binder on which most functions in a law recurse, if it can be taken apart. */
export function inductionBinder(law: IrLaw, ir: IrModule): IrLawBinder | undefined {
  const winner = selectInductionBinder(law, ir);
  if (winner || !law.limits?.length) return winner;

  // A recursive call on a length expression can instead split the value
  // whose length the domain equates to that expression.
  const calls: CallOccurrence[] = [];
  for (const prop of [...law.hypotheses, law.conclusion]) collectCallsInProp(prop, calls);
  const decreasing: IrExpr[] = [];
  for (const { call } of calls) {
    const def = ir.defByName.get(call.fn);
    if (!def?.recursive) continue;
    const arg = call.args[typeof def.decreasing === "number" ? def.decreasing : 0];
    if (!arg) continue;
    decreasing.push(arg);
  }
  for (const lim of law.limits) {
    if (lim.kind === "Eq" && lim.lhs.kind === "Call" && lim.lhs.args.length === 1 && lim.lhs.args[0]?.kind === "Var") {
      const target = lim.lhs.args[0].name;
      const binder = law.binders.find((b) => b.name === target);
      if (binder && decreasing.some((arg) => exprEquals(arg, lim.rhs))) return binder;
    }
  }
  return undefined;
}
