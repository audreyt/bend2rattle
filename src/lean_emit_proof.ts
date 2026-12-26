import type { IrDef, IrExpr, IrLaw, IrLawBinder, IrModule, IrProp, IrType } from "./ir.ts";
import type { LeanLocalScope, LeanNameTable } from "./lean_emit_names.ts";
import type { ValidatedLeanIr } from "./lean_emit_validate.ts";
import { collectTransitiveDefs, listProof } from "./lean_emit_induction.ts";
import { emitType } from "./lean_emit_types.ts";
import { mentions } from "./mentions.ts";

export interface LawProofContext {
  readonly law: IrLaw;
  readonly ir: IrModule;
  readonly validated: ValidatedLeanIr;
  readonly names: LeanNameTable;
  readonly localScope: LeanLocalScope;
  readonly binderLean: ReadonlyMap<string, string>;
  readonly hypLean: readonly string[];
}

interface ExprAnalysis {
  readonly directCalls: Set<string>;
  readonly hasIfOrMatch: boolean;
  readonly hasNegativeBool: boolean;
  readonly hasBoolCmp: boolean;
  readonly scrutinizedVars: Set<string>;
  readonly natMatchedVars: Set<string>;
}

function emptyAnalysis(): ExprAnalysis {
  return {
    directCalls: new Set(),
    hasIfOrMatch: false,
    hasNegativeBool: false,
    hasBoolCmp: false,
    scrutinizedVars: new Set(),
    natMatchedVars: new Set(),
  };
}

function analyzeExpr(expr: IrExpr, out: {
  directCalls: Set<string>;
  hasIfOrMatch: boolean;
  hasNegativeBool: boolean;
  hasBoolCmp: boolean;
  scrutinizedVars: Set<string>;
  natMatchedVars: Set<string>;
}, bound: ReadonlySet<string>): void {
  switch (expr.kind) {
    case "Var":
      return;
    case "BoolLit":
      if (!expr.value) out.hasNegativeBool = true;
      return;
    case "NatLit":
      return;
    case "Ctor":
      for (const a of expr.args) analyzeExpr(a, out, bound);
      return;
    case "Call":
      out.directCalls.add(expr.fn);
      for (const a of expr.args) analyzeExpr(a, out, bound);
      return;
    case "Prim":
      if (expr.op === "Bool.not") out.hasNegativeBool = true;
      if (expr.op === "Bool.pick") {
        out.hasIfOrMatch = true;
        if (expr.args[0]?.kind === "Var" && !bound.has(expr.args[0].name)) {
          out.scrutinizedVars.add(expr.args[0].name);
        }
      }
      if (expr.op === "Bool.and" || expr.op === "Bool.or" || expr.op === "Bool.not") {
        for (const a of expr.args) {
          if (a.kind === "Var" && !bound.has(a.name)) out.scrutinizedVars.add(a.name);
        }
      }
      if (
        expr.op === "Nat.is_le" ||
        expr.op === "Nat.is_lt" ||
        expr.op === "Nat.is_gt" ||
        expr.op === "Nat.is_ge" ||
        expr.op === "Nat.is_eq"
      ) {
        out.hasBoolCmp = true;
      }
      for (const a of expr.args) analyzeExpr(a, out, bound);
      return;
    case "If":
      out.hasIfOrMatch = true;
      if (expr.cond.kind === "Var" && !bound.has(expr.cond.name)) {
        out.scrutinizedVars.add(expr.cond.name);
      }
      analyzeExpr(expr.cond, out, bound);
      analyzeExpr(expr.thenBranch, out, bound);
      analyzeExpr(expr.elseBranch, out, bound);
      return;
    case "Let": {
      if (expr.parallel) {
        const inner = new Set(bound);
        for (const b of expr.bindings) {
          analyzeExpr(b.value, out, bound);
          if (b.name !== "_") inner.add(b.name);
        }
        analyzeExpr(expr.body, out, inner);
      } else {
        const inner = new Set(bound);
        for (const b of expr.bindings) {
          analyzeExpr(b.value, out, inner);
          if (b.name !== "_") inner.add(b.name);
        }
        analyzeExpr(expr.body, out, inner);
      }
      return;
    }
    case "Match": {
      out.hasIfOrMatch = true;
      if (expr.scrutinee.kind === "Var" && !bound.has(expr.scrutinee.name)) {
        out.scrutinizedVars.add(expr.scrutinee.name);
        if (expr.arms.some((a) => a.pattern.kind === "NatZero" || a.pattern.kind === "NatSucc")) {
          out.natMatchedVars.add(expr.scrutinee.name);
        }
      }
      analyzeExpr(expr.scrutinee, out, bound);
      for (const arm of expr.arms) {
        const inner = new Set(bound);
        switch (arm.pattern.kind) {
          case "Wildcard":
            if (arm.pattern.bind && arm.pattern.bind !== "_") inner.add(arm.pattern.bind);
            break;
          case "NatSucc":
            if (arm.pattern.bind !== "_") inner.add(arm.pattern.bind);
            break;
          case "Ctor":
            for (const b of arm.pattern.binds) {
              if (b !== "_") inner.add(b);
            }
            break;
          default:
            break;
        }
        analyzeExpr(arm.body, out, inner);
      }
      return;
    }
    default:
      return;
  }
}

function analyzeProp(prop: IrProp, out: {
  directCalls: Set<string>;
  hasIfOrMatch: boolean;
  hasNegativeBool: boolean;
  hasBoolCmp: boolean;
  scrutinizedVars: Set<string>;
  natMatchedVars: Set<string>;
}, bound: ReadonlySet<string>): void {
  switch (prop.kind) {
    case "Eq":
      if (prop.differs && prop.eqType.kind === "Bool") out.hasNegativeBool = true;
      if (prop.eqType.kind === "Bool") {
        if (prop.lhs.kind === "Var" && !bound.has(prop.lhs.name)) out.scrutinizedVars.add(prop.lhs.name);
        if (prop.rhs.kind === "Var" && !bound.has(prop.rhs.name)) out.scrutinizedVars.add(prop.rhs.name);
      }
      analyzeExpr(prop.lhs, out, bound);
      analyzeExpr(prop.rhs, out, bound);
      return;
    case "And":
    case "Or":
      analyzeProp(prop.left, out, bound);
      analyzeProp(prop.right, out, bound);
      return;
    case "Implies":
      analyzeProp(prop.premise, out, bound);
      analyzeProp(prop.body, out, bound);
      return;
    case "True":
    case "False":
      return;
    case "ForAll":
    case "Exists": {
      const inner = new Set(bound);
      if (prop.name !== "_") inner.add(prop.name);
      analyzeProp(prop.body, out, inner);
      return;
    }
    default:
      return;
  }
}

function computeScrutinizedParams(ir: IrModule): {
  readonly scrutinized: Map<string, Set<number>>;
  readonly natMatched: Map<string, Set<number>>;
  readonly bodyInfo: Map<string, ExprAnalysis>;
} {
  const scrutinized = new Map<string, Set<number>>();
  const natMatched = new Map<string, Set<number>>();
  const bodyInfo = new Map<string, ExprAnalysis>();

  for (const def of ir.defs) {
    const info = emptyAnalysis();
    analyzeExpr(def.body, info, new Set());
    bodyInfo.set(def.shortName, info);

    const sSet = new Set<number>();
    const nSet = new Set<number>();
    def.params.forEach((p, idx) => {
      if (info.scrutinizedVars.has(p.rustName)) sSet.add(idx);
      if (info.natMatchedVars.has(p.rustName)) nSet.add(idx);
    });
    scrutinized.set(def.shortName, sSet);
    natMatched.set(def.shortName, nSet);
  }

  // Propagate scrutinized parameter positions backwards across calls until fixed point.
  const collectCallArgVars = (
    expr: IrExpr,
    paramIndexByRustName: ReadonlyMap<string, number>,
    bound: ReadonlySet<string>,
    out: { fn: string; argIdx: number; callerParamIdx: number }[],
  ): void => {
    switch (expr.kind) {
      case "Call":
        expr.args.forEach((arg, argIdx) => {
          if (arg.kind === "Var" && !bound.has(arg.name)) {
            const pIdx = paramIndexByRustName.get(arg.name);
            if (pIdx !== undefined) out.push({ fn: expr.fn, argIdx, callerParamIdx: pIdx });
          }
          collectCallArgVars(arg, paramIndexByRustName, bound, out);
        });
        return;
      case "Ctor":
      case "Prim":
        for (const a of expr.args) collectCallArgVars(a, paramIndexByRustName, bound, out);
        return;
      case "If":
        collectCallArgVars(expr.cond, paramIndexByRustName, bound, out);
        collectCallArgVars(expr.thenBranch, paramIndexByRustName, bound, out);
        collectCallArgVars(expr.elseBranch, paramIndexByRustName, bound, out);
        return;
      case "Let": {
        const inner = new Set(bound);
        for (const b of expr.bindings) {
          collectCallArgVars(b.value, paramIndexByRustName, expr.parallel ? bound : inner, out);
          if (b.name !== "_") inner.add(b.name);
        }
        collectCallArgVars(expr.body, paramIndexByRustName, inner, out);
        return;
      }
      case "Match":
        collectCallArgVars(expr.scrutinee, paramIndexByRustName, bound, out);
        for (const arm of expr.arms) {
          const inner = new Set(bound);
          if (arm.pattern.kind === "Wildcard" && arm.pattern.bind && arm.pattern.bind !== "_") {
            inner.add(arm.pattern.bind);
          } else if (arm.pattern.kind === "NatSucc" && arm.pattern.bind !== "_") {
            inner.add(arm.pattern.bind);
          } else if (arm.pattern.kind === "Ctor") {
            for (const b of arm.pattern.binds) {
              if (b !== "_") inner.add(b);
            }
          }
          collectCallArgVars(arm.body, paramIndexByRustName, inner, out);
        }
        return;
      default:
        return;
    }
  };

  const edges = new Map<string, { fn: string; argIdx: number; callerParamIdx: number }[]>();
  for (const def of ir.defs) {
    const map = new Map<string, number>();
    def.params.forEach((p, idx) => map.set(p.rustName, idx));
    const list: { fn: string; argIdx: number; callerParamIdx: number }[] = [];
    collectCallArgVars(def.body, map, new Set(), list);
    edges.set(def.shortName, list);
  }

  let changed = true;
  while (changed) {
    changed = false;
    for (const def of ir.defs) {
      const sSet = scrutinized.get(def.shortName)!;
      const nSet = natMatched.get(def.shortName)!;
      for (const edge of edges.get(def.shortName)!) {
        if (scrutinized.get(edge.fn)?.has(edge.argIdx) && !sSet.has(edge.callerParamIdx)) {
          sSet.add(edge.callerParamIdx);
          changed = true;
        }
        if (natMatched.get(edge.fn)?.has(edge.argIdx) && !nSet.has(edge.callerParamIdx)) {
          nSet.add(edge.callerParamIdx);
          changed = true;
        }
      }
    }
  }

  return { scrutinized, natMatched, bodyInfo };
}

function collectCallsInExpr(expr: IrExpr, bound: ReadonlySet<string>, out: Extract<IrExpr, { kind: "Call" }>[]): void {
  switch (expr.kind) {
    case "Call":
      out.push(expr);
      for (const a of expr.args) collectCallsInExpr(a, bound, out);
      return;
    case "Ctor":
    case "Prim":
      for (const a of expr.args) collectCallsInExpr(a, bound, out);
      return;
    case "If":
      collectCallsInExpr(expr.cond, bound, out);
      collectCallsInExpr(expr.thenBranch, bound, out);
      collectCallsInExpr(expr.elseBranch, bound, out);
      return;
    case "Let": {
      const inner = new Set(bound);
      for (const b of expr.bindings) {
        collectCallsInExpr(b.value, expr.parallel ? bound : inner, out);
        if (b.name !== "_") inner.add(b.name);
      }
      collectCallsInExpr(expr.body, inner, out);
      return;
    }
    case "Match":
      collectCallsInExpr(expr.scrutinee, bound, out);
      for (const arm of expr.arms) {
        const inner = new Set(bound);
        if (arm.pattern.kind === "Wildcard" && arm.pattern.bind && arm.pattern.bind !== "_") {
          inner.add(arm.pattern.bind);
        } else if (arm.pattern.kind === "NatSucc" && arm.pattern.bind !== "_") {
          inner.add(arm.pattern.bind);
        } else if (arm.pattern.kind === "Ctor") {
          for (const b of arm.pattern.binds) {
            if (b !== "_") inner.add(b);
          }
        }
        collectCallsInExpr(arm.body, inner, out);
      }
      return;
    default:
      return;
  }
}

function collectCallsInProp(prop: IrProp, bound: ReadonlySet<string>, out: Extract<IrExpr, { kind: "Call" }>[]): void {
  switch (prop.kind) {
    case "Eq":
      collectCallsInExpr(prop.lhs, bound, out);
      collectCallsInExpr(prop.rhs, bound, out);
      return;
    case "And":
    case "Or":
      collectCallsInProp(prop.left, bound, out);
      collectCallsInProp(prop.right, bound, out);
      return;
    case "Implies":
      collectCallsInProp(prop.premise, bound, out);
      collectCallsInProp(prop.body, bound, out);
      return;
    case "ForAll":
    case "Exists": {
      const inner = new Set(bound);
      if (prop.name !== "_") inner.add(prop.name);
      collectCallsInProp(prop.body, inner, out);
      return;
    }
    default:
      return;
  }
}

function propMentionsVar(prop: IrProp, varName: string, bound: ReadonlySet<string> = new Set()): boolean {
  const inExpr = (e: IrExpr, b: ReadonlySet<string>): boolean => {
    switch (e.kind) {
      case "Var":
        return e.name === varName && !b.has(varName);
      case "Ctor":
      case "Prim":
      case "Call":
        return e.args.some((a) => inExpr(a, b));
      case "If":
        return inExpr(e.cond, b) || inExpr(e.thenBranch, b) || inExpr(e.elseBranch, b);
      case "Let": {
        const inner = new Set(b);
        for (const bind of e.bindings) {
          if (inExpr(bind.value, e.parallel ? b : inner)) return true;
          if (bind.name !== "_") inner.add(bind.name);
        }
        return inExpr(e.body, inner);
      }
      case "Match":
        if (inExpr(e.scrutinee, b)) return true;
        return e.arms.some((arm) => {
          const inner = new Set(b);
          if (arm.pattern.kind === "Wildcard" && arm.pattern.bind && arm.pattern.bind !== "_") {
            inner.add(arm.pattern.bind);
          } else if (arm.pattern.kind === "NatSucc" && arm.pattern.bind !== "_") {
            inner.add(arm.pattern.bind);
          } else if (arm.pattern.kind === "Ctor") {
            for (const x of arm.pattern.binds) {
              if (x !== "_") inner.add(x);
            }
          }
          return inExpr(arm.body, inner);
        });
      default:
        return false;
    }
  };
  switch (prop.kind) {
    case "Eq":
      return inExpr(prop.lhs, bound) || inExpr(prop.rhs, bound);
    case "And":
    case "Or":
      return propMentionsVar(prop.left, varName, bound) || propMentionsVar(prop.right, varName, bound);
    case "Implies":
      return propMentionsVar(prop.premise, varName, bound) || propMentionsVar(prop.body, varName, bound);
    case "ForAll":
    case "Exists": {
      const inner = new Set(bound);
      if (prop.name !== "_") inner.add(prop.name);
      return propMentionsVar(prop.body, varName, inner);
    }
    default:
      return false;
  }
}

function decreasingParamIndex(
  def: IrDef,
  scrutinized: ReadonlyMap<string, ReadonlySet<number>>,
  recursiveAdts: ReadonlySet<string>,
): number | undefined {
  if (typeof def.decreasing === "number") return def.decreasing;
  const sSet = scrutinized.get(def.shortName);
  for (let i = 0; i < def.params.length; i++) {
    const t = def.params[i]!.type;
    const isInductive = t.kind === "Nat" || (t.kind === "Adt" && recursiveAdts.has(t.name));
    if (isInductive && sSet?.has(i)) return i;
  }
  return undefined;
}

function isNonMutualRecursiveAdt(type: IrType, validated: ValidatedLeanIr): boolean {
  if (type.kind !== "Adt" || !validated.recursiveAdts.has(type.name)) return false;
  const group = validated.adtGroups.find((g) => g.some((a) => a.shortName === type.name));
  return group !== undefined && group.length === 1;
}

function chooseInductionBinder(
  law: IrLaw,
  ir: IrModule,
  validated: ValidatedLeanIr,
  scrutinized: ReadonlyMap<string, ReadonlySet<number>>,
  conclCalls: readonly Extract<IrExpr, { kind: "Call" }>[],
): IrLawBinder | undefined {
  // Prefer a binder passed to a recursive def's decreasing parameter on the LHS
  // of an equation, or in any recursive call where no simpler finite split drives it.
  const scores = new Map<string, number>();
  const binderByName = new Map(law.binders.map((b) => [b.name, b]));

  const scoreCalls = (calls: readonly Extract<IrExpr, { kind: "Call" }>[], weight: number): void => {
    for (const call of calls) {
      if (!validated.recursiveDefs.has(call.fn)) continue;
      const def = ir.defByName.get(call.fn);
      if (!def) continue;
      const idx = decreasingParamIndex(def, scrutinized, validated.recursiveAdts);
      if (idx === undefined) continue;
      const arg = call.args[idx];
      if (!arg || arg.kind !== "Var") continue;
      const binder = binderByName.get(arg.name);
      if (!binder) continue;
      const eligible =
        binder.type.kind === "Nat" || isNonMutualRecursiveAdt(binder.type, validated);
      if (!eligible) continue;
      scores.set(binder.name, (scores.get(binder.name) ?? 0) + weight);
    }
  };

  if (law.conclusion.kind === "Eq") {
    const lhsCalls: Extract<IrExpr, { kind: "Call" }>[] = [];
    const rhsCalls: Extract<IrExpr, { kind: "Call" }>[] = [];
    collectCallsInExpr(law.conclusion.lhs, new Set(), lhsCalls);
    collectCallsInExpr(law.conclusion.rhs, new Set(), rhsCalls);
    // In laws like `execute (lower g x y) = source g (execute x) (execute y)`,
    // `x` and `y` only appear at top-level `execute` on the RHS while LHS is driven
    // by the finite ADT `g`. Only score LHS recursive calls on a bare binder when
    // LHS actually calls a recursive def directly on that binder.
    const lhsHasDirectRecOnBinder = lhsCalls.some((c) => {
      if (!validated.recursiveDefs.has(c.fn)) return false;
      const d = ir.defByName.get(c.fn);
      const idx = d ? decreasingParamIndex(d, scrutinized, validated.recursiveAdts) : undefined;
      return idx !== undefined && c.args[idx]?.kind === "Var" && binderByName.has(c.args[idx].name);
    });
    if (!lhsHasDirectRecOnBinder) return undefined;
    scoreCalls(lhsCalls, 2);
    scoreCalls(rhsCalls, 1);
  } else {
    scoreCalls(conclCalls, 1);
  }

  let best: IrLawBinder | undefined;
  let bestScore = 0;
  for (const binder of law.binders) {
    const s = scores.get(binder.name) ?? 0;
    if (s > bestScore) {
      bestScore = s;
      best = binder;
    }
  }
  return best;
}

function closingTactic(isBoolEq: boolean, symbolic = false): string {
  if (isBoolEq) {
    return (
      "all_goals first" +
      " | rfl" +
      " | assumption" +
      " | decide" +
      " | omega" +
      " | ac_rfl" +
      " | (simp_all; done)" +
      " | (apply Bool.eq_iff_iff.mpr; try simp at *; omega)" +
      " | (apply Bool.eq_iff_iff.mpr; try simp [Bool.eq_false_iff] at *; omega)"
    );
  }
  return (
    (symbolic ? "all_goals try first | (with_reducible rfl)" : "all_goals first | rfl") +
    " | assumption" +
    " | decide" +
    " | omega" +
    " | ac_rfl" +
    " | (simp_all; done)" +
    " | (simp_all; omega)"
  );
}

// Reassemble limbs before comparing products. In particular there is no
// monotonicity rule for remainder. Each rewrite reduces a division pair,
// associates additions to the left or factors out a shared multiplier.
const reassemble = "repeat (first" +
  " | simp only [Nat.div_add_mod'] | simp only [Nat.mod_add_div']" +
  " | simp only [Nat.div_add_mod] | simp only [Nat.mod_add_div]" +
  " | simp only [← Nat.add_assoc] | simp only [← Nat.add_mul] | simp only [← Nat.mul_add])";

function monotoneSteps(lemma?: string): string[] {
  return [
    "all_goals with_reducible",
    "  repeat' first | assumption | exact Nat.le_refl _" +
      (lemma ? ` | apply ${lemma}` : "") +
      " | apply Nat.div_le_div_right | apply Nat.mul_le_mul | apply Nat.add_le_add",
    "done",
  ];
}

// Sharing a proof matters when an aggregate calls the same decoder many
// times. Keep its other arguments fixed; Lean checks the local theorem for
// *every* input. A non-monotone function cannot supply this lemma.
function sharedOrderProof(ctx: LawProofContext, roots: ReadonlySet<string>): string[] {
  const { names, localScope, ir, validated } = ctx;
  for (const root of roots) {
    const calls: Extract<IrExpr, { kind: "Call" }>[] = [];
    collectCallsInExpr(ir.defByName.get(root)!.body, new Set(), calls);
    const seen = new Set<string>();
    for (const { fn } of calls) {
      if (!seen.has(fn)) {
        seen.add(fn);
        continue;
      }
      const def = ir.defByName.get(fn)!;
      if (def.returnType.kind !== "Nat" || def.params.filter(p => p.type.kind === "Nat").length !== 1) continue;
      const inside = collectTransitiveDefs(new Set([fn]), validated.actualCalls);
      const outside = collectTransitiveDefs(roots, validated.actualCalls, new Set([fn]));
      const unfold = (set: ReadonlySet<string>) =>
        ir.defs.filter(d => set.has(d.shortName)).map(d => names.defNames.get(d.shortName)!).join(", ");
      const lemma = localScope.claimHelper("step_le");
      const x = localScope.claimHelper("lo");
      const y = localScope.claimHelper("hi");
      const h = localScope.claimHelper("ordered");
      const params: string[] = [];
      const fixed = def.params.map(p => {
        if (p.type.kind === "Nat") return;
        const v = localScope.claimHelper("fixed");
        params.push(`(${v} : ${emitType(p.type, names)})`);
        return v;
      });
      params.push(`(${x} ${y} : Nat)`, `(${h} : ${x} ≤ ${y})`);
      const term = (n: string) => `${names.defNames.get(fn)} ${fixed.map(v => v ?? n).join(" ")}`;
      return [
        "|",
        `  have ${lemma} ${params.join(" ")} : ${term(x)} ≤ ${term(y)} := by`,
        `    simp [${unfold(inside)}]`,
        `    ${reassemble}`,
        ...monotoneSteps().map(line => `    ${line}`),
        `  simp only [Nat.ble_eq, ${unfold(outside)}] at *`,
        ...monotoneSteps(lemma).map(line => `  ${line}`),
      ];
    }
  }
  return [];
}

function peelConclusion(
  prop: IrProp,
  localScope: LeanLocalScope,
): {
  readonly intros: readonly { readonly name: string; readonly kind: "binder" | "hyp"; readonly type?: IrType; readonly prop?: IrProp }[];
  readonly inner: IrProp;
} {
  const intros: { readonly name: string; readonly kind: "binder" | "hyp"; readonly type?: IrType; readonly prop?: IrProp }[] = [];
  let cur = prop;
  while (cur.kind === "ForAll" || cur.kind === "Implies") {
    if (cur.kind === "ForAll") {
      const leanName = localScope.claimVar(cur.name);
      intros.push({ name: leanName, kind: "binder", type: cur.type });
      cur = cur.body;
    } else {
      const leanName = localScope.claimHelper("h_imp");
      intros.push({ name: leanName, kind: "hyp", prop: cur.premise });
      cur = cur.body;
    }
  }
  return { intros, inner: cur };
}

function unpackHypTactics(
  hypName: string,
  prop: IrProp,
  localScope: LeanLocalScope,
  lines: string[],
  orHyps: string[],
  depth = 0,
): void {
  if (depth >= 4) return;
  if (prop.kind === "And") {
    const l = localScope.claimHelper(`${hypName}_l`);
    const r = localScope.claimHelper(`${hypName}_r`);
    lines.push(`rcases ${hypName} with ⟨${l}, ${r}⟩`);
    unpackHypTactics(l, prop.left, localScope, lines, orHyps, depth + 1);
    unpackHypTactics(r, prop.right, localScope, lines, orHyps, depth + 1);
    return;
  }
  if (prop.kind === "Exists") {
    const w = localScope.claimVar(prop.name);
    const body = localScope.claimHelper(`${hypName}_body`);
    lines.push(`rcases ${hypName} with ⟨${w}, ${body}⟩`);
    unpackHypTactics(body, prop.body, localScope, lines, orHyps, depth + 1);
    return;
  }
  if (prop.kind === "Or" && orHyps.length < 4) {
    orHyps.push(hypName);
  }
}

export function emitLawProof(ctx: LawProofContext): string[] {
  const { law, ir, validated, names, localScope, binderLean, hypLean } = ctx;

  // Immediate contradiction if any hypothesis is False.
  for (let i = 0; i < law.hypotheses.length; i++) {
    if (law.hypotheses[i]!.kind === "False") {
      return [`exact False.elim ${hypLean[i]!}`];
    }
  }
  if (law.conclusion.kind === "True") {
    return ["trivial"];
  }

  const { scrutinized, natMatched, bodyInfo } = computeScrutinizedParams(ir);

  const lawInfo = emptyAnalysis();
  for (const hyp of law.hypotheses) analyzeProp(hyp, lawInfo, new Set());
  analyzeProp(law.conclusion, lawInfo, new Set());

  const reachable = collectTransitiveDefs(lawInfo.directCalls, validated.actualCalls);
  const reachableInOrder = ir.defs.filter((d) => reachable.has(d.shortName));
  const recReachable = reachableInOrder.filter((d) => validated.recursiveDefs.has(d.shortName));

  let hasIfOrMatch = lawInfo.hasIfOrMatch;
  let hasNegativeBool = lawInfo.hasNegativeBool;
  let hasBoolCmp = lawInfo.hasBoolCmp;
  for (const def of reachableInOrder) {
    const info = bodyInfo.get(def.shortName);
    if (!info) continue;
    if (info.hasIfOrMatch) hasIfOrMatch = true;
    if (info.hasNegativeBool) hasNegativeBool = true;
    if (info.hasBoolCmp) hasBoolCmp = true;
  }

  const allCalls: Extract<IrExpr, { kind: "Call" }>[] = [];
  for (const hyp of law.hypotheses) collectCallsInProp(hyp, new Set(), allCalls);
  const conclCalls: Extract<IrExpr, { kind: "Call" }>[] = [];
  collectCallsInProp(law.conclusion, new Set(), conclCalls);
  allCalls.push(...conclCalls);

  // Determine which law binders are scrutinized either directly or via a call.
  const scrutinizedBinders = new Set<string>(lawInfo.scrutinizedVars);
  const natMatchedBinders = new Set<string>(lawInfo.natMatchedVars);
  for (const call of allCalls) {
    const sSet = scrutinized.get(call.fn);
    const nSet = natMatched.get(call.fn);
    call.args.forEach((arg, idx) => {
      if (arg.kind !== "Var") return;
      if (sSet?.has(idx)) scrutinizedBinders.add(arg.name);
      if (nSet?.has(idx)) natMatchedBinders.add(arg.name);
    });
  }

  const { intros, inner: innerConcl } = peelConclusion(law.conclusion, localScope);
  const isBoolEq =
    innerConcl.kind === "Eq" &&
    !innerConcl.differs &&
    innerConcl.eqType.kind === "Bool" &&
    innerConcl.lhs.kind !== "BoolLit" &&
    innerConcl.rhs.kind !== "BoolLit";
  const isAndConcl = innerConcl.kind === "And";
  const isOrConcl = innerConcl.kind === "Or";

  const unfoldLeanNames = reachableInOrder.map((d) => names.defNames.get(d.shortName)!);
  const simpArgs = [
    ...unfoldLeanNames,
    ...(hasNegativeBool && hasBoolCmp ? ["Bool.eq_false_iff"] : []),
  ];

  const hasAnyHyps =
    law.hypotheses.length > 0 || intros.some((entry) => entry.kind === "hyp");

  const lines: string[] = [];

  // Structural induction path when a recursive def decreases on a law binder.
  const indBinder =
    recReachable.length > 0
      ? chooseInductionBinder(law, ir, validated, scrutinized, conclCalls)
      : undefined;

  const listSteps = listProof(ctx, { roots: lawInfo.directCalls, reachable, induction: indBinder });
  if (listSteps) return listSteps;

  if (indBinder && intros.length === 0) {
    const indLean = binderLean.get(indBinder.name)!;
    const otherFiniteBinders = selectCasesBinders(
      law.binders.filter((b) => b.name !== indBinder.name),
      law,
      ir,
      validated,
      scrutinizedBinders,
      natMatchedBinders,
      isBoolEq || isOrConcl,
      false,
    );

    const buildBranchBody = (
      extraFieldSplits: readonly string[],
      ihNames: readonly string[],
    ): string[] => {
      const branch: string[] = [];
      let multiGoal = false;
      for (const fName of extraFieldSplits) {
        branch.push(multiGoal ? `all_goals cases ${fName}` : `cases ${fName}`);
        multiGoal = true;
      }
      for (const b of otherFiniteBinders) {
        const bLean = binderLean.get(b.name)!;
        branch.push(multiGoal ? `all_goals cases ${bLean}` : `cases ${bLean}`);
        multiGoal = true;
      }
      const branchSimpArgs = [...simpArgs, ...ihNames];
      const simpCmd =
        branchSimpArgs.length > 0
          ? `simp [${branchSimpArgs.join(", ")}]${hasAnyHyps ? " at *" : ""}`
          : `simp${hasAnyHyps ? " at *" : ""}`;
      branch.push(multiGoal ? `all_goals try ${simpCmd}` : `try ${simpCmd}`);
      if (hasIfOrMatch) {
        branch.push(
          hasAnyHyps
            ? "repeat (any_goals (first | split | split at *))"
            : "repeat (any_goals split)",
        );
        branch.push(`all_goals try simp${hasAnyHyps ? " at *" : ""}`);
      }
      if (isAndConcl) {
        branch.push("all_goals try constructor");
      }
      branch.push(closingTactic(isBoolEq));
      return branch;
    };

    lines.push(`induction ${indLean} with`);
    if (indBinder.type.kind === "Nat") {
      lines.push("| zero =>");
      for (const l of buildBranchBody([], [])) lines.push(`  ${l}`);
      const pName = localScope.claimHelper("n_pred");
      const ihName = localScope.claimHelper("ih");
      lines.push(`| succ ${pName} ${ihName} =>`);
      for (const l of buildBranchBody([], [ihName])) lines.push(`  ${l}`);
    } else if (indBinder.type.kind === "Adt") {
      const adt = ir.adtByName.get(indBinder.type.name)!;
      const ctorMap = names.ctorNames.get(adt.shortName)!;
      for (const ctor of adt.ctors) {
        const ctorLean = ctorMap.get(ctor.shortName)!;
        const fieldNames: string[] = [];
        const finiteFieldSplits: string[] = [];
        const ihNames: string[] = [];
        let branchFactor = 1;
        for (const field of ctor.fields) {
          const fLean = localScope.claimHelper(field.name);
          fieldNames.push(fLean);
          if (field.type.kind === "Adt" && field.type.name === adt.shortName) {
            ihNames.push(localScope.claimHelper("ih"));
          } else if (field.type.kind === "Adt" && !validated.recursiveAdts.has(field.type.name)) {
            const fAdt = ir.adtByName.get(field.type.name)!;
            if (branchFactor * fAdt.ctors.length <= 16) {
              finiteFieldSplits.push(fLean);
              branchFactor *= fAdt.ctors.length;
            }
          }
        }
        const bindersStr = [...fieldNames, ...ihNames].join(" ");
        lines.push(bindersStr ? `| ${ctorLean} ${bindersStr} =>` : `| ${ctorLean} =>`);
        for (const l of buildBranchBody(finiteFieldSplits, ihNames)) {
          lines.push(`  ${l}`);
        }
      }
    }
    return lines;
  }

  // Non-inductive path: intro outer ∀/→, unpack ∧/∃ hypotheses, split finite binders, simp, split, close.
  if (intros.length > 0) {
    lines.push(`intro ${intros.map((i) => i.name).join(" ")}`);
  }

  const orHyps: string[] = [];
  for (let i = 0; i < law.hypotheses.length; i++) {
    const hyp = law.hypotheses[i]!;
    const hName = hypLean[i]!;
    unpackHypTactics(hName, hyp, localScope, lines, orHyps);
  }
  for (const entry of intros) {
    if (entry.kind === "hyp" && entry.prop) {
      if (entry.prop.kind === "False") {
        lines.push(`exact False.elim ${entry.name}`);
        return lines;
      }
      unpackHypTactics(entry.name, entry.prop, localScope, lines, orHyps);
    }
  }

  const casesBinders = selectCasesBinders(
    law.binders,
    law,
    ir,
    validated,
    scrutinizedBinders,
    natMatchedBinders,
    isBoolEq || isOrConcl,
    recReachable.length === 0,
  );

  let multiGoal = false;
  for (const binder of casesBinders) {
    const bLean = binderLean.get(binder.name)!;
    lines.push(multiGoal ? `all_goals cases ${bLean}` : `cases ${bLean}`);
    const factor = binderBranchFactor(binder.type, ir);
    if (factor > 1) multiGoal = true;
  }
  let introProduct = 1;
  for (const entry of intros) {
    if (entry.kind === "binder" && entry.type) {
      if (entry.type.kind === "Adt" && !validated.recursiveAdts.has(entry.type.name)) {
        const adt = ir.adtByName.get(entry.type.name)!;
        if (adt.ctors.length === 1 || introProduct * adt.ctors.length <= 16) {
          lines.push(multiGoal ? `all_goals cases ${entry.name}` : `cases ${entry.name}`);
          if (adt.ctors.length > 1) {
            multiGoal = true;
            introProduct *= adt.ctors.length;
          }
        }
      } else if (entry.type.kind === "Bool" && introProduct * 2 <= 16) {
        lines.push(multiGoal ? `all_goals cases ${entry.name}` : `cases ${entry.name}`);
        multiGoal = true;
        introProduct *= 2;
      }
    }
  }

  for (const hName of orHyps) {
    lines.push(
      multiGoal
        ? `all_goals rcases ${hName} with ${hName} | ${hName}`
        : `rcases ${hName} with ${hName} | ${hName}`,
    );
    multiGoal = true;
  }

  const simpCmd =
    simpArgs.length > 0
      ? `simp [${simpArgs.join(", ")}]${hasAnyHyps ? " at *" : ""}`
      : `simp${hasAnyHyps ? " at *" : ""}`;
  lines.push(multiGoal ? `all_goals try ${simpCmd}` : `try ${simpCmd}`);

  if (hasIfOrMatch) {
    lines.push(
      hasAnyHyps
        ? "repeat (any_goals (first | split | split at *))"
        : "repeat (any_goals split)",
    );
    const postSimpArgs = recReachable.map((d) => names.defNames.get(d.shortName)!);
    const postSimp =
      postSimpArgs.length > 0
        ? `simp [${postSimpArgs.join(", ")}]${hasAnyHyps ? " at *" : ""}`
        : `simp${hasAnyHyps ? " at *" : ""}`;
    lines.push(`all_goals try ${postSimp}`);
  }

  if (isAndConcl) {
    lines.push("all_goals try constructor");
  }

  const symbolic = !recReachable.length && !intros.length && innerConcl.kind === "Eq" &&
    !innerConcl.differs && innerConcl.lhs.kind === "Prim" &&
    (innerConcl.lhs.op === "Nat.is_le" || innerConcl.lhs.op === "Nat.is_ge") &&
    innerConcl.rhs.kind === "BoolLit" && innerConcl.rhs.value &&
    reachableInOrder.some(d => mentions(d.body, e => e.kind === "Prim" && (e.op === "Nat.div" || e.op === "Nat.mod")));
  // On large literals definitional equality alone can exhaust the budget.
  // Keep the general case split as a fallback, but don't force numeral reduction.
  lines.push(closingTactic(isBoolEq, symbolic));
  if (symbolic) {
    return [
      "first",
      ...sharedOrderProof(ctx, lawInfo.directCalls),
      "|",
      `  ${simpCmd}`,
      `  ${reassemble}`,
      ...monotoneSteps().map(line => `  ${line}`),
      "|",
      ...lines.map(line => `  ${line}`),
    ];
  }
  return lines;
}

function binderBranchFactor(type: IrType, ir: IrModule): number {
  if (type.kind === "Bool" || type.kind === "Nat") return 2;
  if (type.kind === "Adt") return ir.adtByName.get(type.name)?.ctors.length ?? 2;
  return 2;
}

function selectCasesBinders(
  binders: readonly IrLawBinder[],
  law: IrLaw,
  ir: IrModule,
  validated: ValidatedLeanIr,
  scrutinizedBinders: ReadonlySet<string>,
  natMatchedBinders: ReadonlySet<string>,
  splitAllBoolAndSmallAdts: boolean,
  allowNatMatchSplit: boolean,
): IrLawBinder[] {
  const mentioned = new Set<string>();
  for (const b of binders) {
    if (
      law.hypotheses.some((h) => propMentionsVar(h, b.name)) ||
      propMentionsVar(law.conclusion, b.name)
    ) {
      mentioned.add(b.name);
    }
  }

  const chosen: IrLawBinder[] = [];
  let product = 1;
  const MAX_BRANCHES = 64;

  // Pass 1: 1-constructor non-recursive ADTs (pairs, records) always expand without branching.
  for (const b of binders) {
    if (!mentioned.has(b.name)) continue;
    if (b.type.kind === "Adt" && !validated.recursiveAdts.has(b.type.name)) {
      const adt = ir.adtByName.get(b.type.name)!;
      if (adt.ctors.length === 1) chosen.push(b);
    }
  }

  // Pass 2: scrutinized multi-constructor non-recursive ADTs, Bools, and Nat-matched binders.
  for (const b of binders) {
    if (!mentioned.has(b.name) || chosen.includes(b)) continue;
    if (b.type.kind === "Adt" && !validated.recursiveAdts.has(b.type.name)) {
      const adt = ir.adtByName.get(b.type.name)!;
      const shouldSplit =
        scrutinizedBinders.has(b.name) || (splitAllBoolAndSmallAdts && adt.ctors.length <= 4);
      if (shouldSplit && product * adt.ctors.length <= MAX_BRANCHES) {
        chosen.push(b);
        product *= adt.ctors.length;
      }
    } else if (b.type.kind === "Bool") {
      const shouldSplit = scrutinizedBinders.has(b.name) || splitAllBoolAndSmallAdts;
      if (shouldSplit && product * 2 <= MAX_BRANCHES) {
        chosen.push(b);
        product *= 2;
      }
    } else if (b.type.kind === "Nat" && allowNatMatchSplit && natMatchedBinders.has(b.name)) {
      if (product * 2 <= MAX_BRANCHES) {
        chosen.push(b);
        product *= 2;
      }
    }
  }

  return chosen;
}
