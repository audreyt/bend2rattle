import type { IrDef, IrLawBinder, IrProp } from "./ir.ts";
import type { LawProofContext } from "./lean_emit_proof.ts";

export function collectTransitiveDefs(
  roots: ReadonlySet<string>,
  actualCalls: ReadonlyMap<string, ReadonlySet<string>>,
  folded: ReadonlySet<string> = new Set(),
): Set<string> {
  const seen = new Set<string>();
  const queue = [...roots];
  for (const cur of queue) {
    if (seen.has(cur) || folded.has(cur)) continue;
    seen.add(cur);
    for (const next of actualCalls.get(cur) ?? []) {
      if (!seen.has(next)) queue.push(next);
    }
  }
  return seen;
}

interface ListGoal {
  readonly roots: ReadonlySet<string>;
  readonly reachable: ReadonlySet<string>;
  readonly induction: IrLawBinder | undefined;
}

// Look through non-recursive wrappers for the observer in f (g xs).
// Rewriting with a proved step law can avoid unfolding g entirely, e.g.
// when a fold preserves a predicate. Lean must prove the step law's premises.
function composition(ctx: LawProofContext, goal: ListGoal, eq: Extract<IrProp, { kind: "Eq" }>) {
  const { ir, law, names, validated } = ctx;
  const folded = new Set<string>();
  const rules: string[] = [];
  const identities = new Set<string>();
  let outer = eq.lhs;
  while (outer.kind === "Call" && !validated.recursiveDefs.has(outer.fn)) {
    const body = ir.defByName.get(outer.fn)?.body;
    if (body?.kind !== "Call") break;
    outer = body;
  }
  if (outer.kind !== "Call") return { rules, folded };
  for (let i = ir.laws.indexOf(law) - 1; i >= 0; i--) {
    const prior = ir.laws[i]?.conclusion;
    const lemma = names.lawNames[i];
    if (!lemma || prior?.kind !== "Eq" || prior.differs || prior.lhs.kind !== "Call") continue;
    const { lhs, rhs } = prior;
    if (identities.has(lhs.fn) && rhs.kind === "Var") {
      rules.push(lemma);
      continue;
    }
    if (lhs.fn !== outer.fn) continue;
    const nested = lhs.args.filter((a) => a.kind === "Call");
    if (!nested.length || nested.some((a) => !goal.reachable.has(a.fn))) continue;
    // Avoid reassociations that leave the very same composition in place.
    if (rhs.kind === "Call") {
      const inner = rhs.args.filter((a) => a.kind === "Call");
      if (rhs.fn === lhs.fn && inner.some((b) => nested.some((a) => a.fn === b.fn))) continue;
      for (const arg of inner) identities.add(arg.fn);
    }
    rules.push(lemma);
    for (const arg of nested) {
      if (rhs.kind !== "Call" || rhs.fn !== arg.fn) folded.add(arg.fn);
    }
    if (rhs.kind === "BoolLit") folded.add(lhs.fn);
  }
  return { rules, folded };
}

export function listProof(ctx: LawProofContext, goal: ListGoal): string[] | undefined {
  const { ir, law, names, binderLean, localScope, validated } = ctx;
  const { induction } = goal;
  if (law.conclusion.kind !== "Eq") return;
  const lists = law.binders.filter((b) => b.type.kind === "Adt" && names.lists.has(b.type.name));
  if (!lists.length || (induction && !lists.includes(induction))) return;
  const { rules, folded } = composition(ctx, goal, law.conclusion);
  const unfold = collectTransitiveDefs(goal.roots, validated.actualCalls, folded);
  const defs = ir.defs.filter((def) => unfold.has(def.shortName));
  const producers = defs.filter((d) => d.returnType.kind === "Adt" && names.lists.has(d.returnType.name));
  const branch = producers.some((d) => d.body.kind === "Match" &&
    d.body.arms.some((a) => a.pattern.kind === "Bool"));
  const leanName = (d: IrDef) => names.defNames.get(d.shortName);
  const lines: string[] = [];
  if (induction) {
    // An accumulator may change at each step. Quantify the other lists in
    // the induction hypothesis instead of specializing them to the initial values.
    const others = lists.filter((b) => b !== induction).map((b) => binderLean.get(b.name));
    const generalize = others.length ? ` generalizing ${others.join(" ")}` : "";
    lines.push(`induction ${binderLean.get(induction.name)}${generalize}`);
    if (branch && law.hypotheses.length) {
      // Expose adjacent elements to predicates that inspect a tail's head.
      const tail = localScope.claimHelper("tail");
      lines.push(`case' cons _ ${tail} _ => cases ${tail}`);
    }
  }
  lines.push("all_goals try rfl");
  // Split choices *before* unfolding a consumer that inspects the new
  // list. Otherwise split can keep chasing matches on an unknown tail.
  if (branch) {
    lines.push(`all_goals try simp only [${producers.map(leanName).join(", ")}]`);
    lines.push("repeat (any_goals split)");
  }
  const simplify = branch && !law.hypotheses.length ? defs.filter((d) => !producers.includes(d)) : defs;
  const args = [...rules, ...simplify.map(leanName)];
  lines.push(`all_goals try simp_all [${args.join(", ")}]`);
  if (branch && law.hypotheses.length) lines.push("all_goals try simp_all [Bool.eq_false_iff]");
  lines.push("repeat (any_goals split)");
  lines.push("all_goals try simp_all");
  lines.push("all_goals try first | rfl | assumption | omega | ac_rfl");
  return lines;
}
