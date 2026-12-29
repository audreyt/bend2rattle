// not Bend: b2r proof generation only. Bend checks the exhaustive matches against the original IO terms.
import { expr, type Clause, type Definition } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { select } from "../clauses.ts";
import type { CrateModel } from "./effects_core.ts";
import { boolRestPlan, flatBoolBranch } from "./effects_bool_rest.ts";
import { splitTextFlags, textJoinPlan } from "./effects_text_joins.ts";
import { walkPlan } from "./effects_walk.ts";
import { FallbackReason } from "./spec_common.ts";

type Inputs = Pick<CrateModel, "thenHelpers" | "afters" | "closures" | "frames" | "fns" | "steps" | "typeByAnTT" | "defsByName" | "usesBig">;

// The original text planner also owns the fallback for unsupported branches
// and String_append. A walk discharges its joins in the frame/reply proofs.
export function joinPlan(c: Catalog, model: Inputs, called: ReadonlySet<string>) {
  if (canSplitActionInputs(c, model)) {
    return { kind: "action", roots: new Set(model.fns.map(f => f.antt)), audit: model.thenHelpers } as const;
  }
  const walk = walkPlan(c, model);
  if (walk) return { kind: "walk", roots: new Set<string>(), audit: [], walk } as const;
  const flags = boolRestPlan(c, model, called);
  if (flags) return flags;
  const { textJoins: roots, replyCheck } = textJoinPlan(c, model, called);
  return { kind: "text", roots, replyCheck, audit: roots.size || replyCheck ? model.thenHelpers : [] } as const;
}

// A split before the first request also specializes the flags stored in After
// and in the spawned action. It cannot specialize a reply from the host.
function canSplitActionInputs(c: Catalog, model: Inputs): boolean {
  const helper = model.thenHelpers[0];
  if (model.thenHelpers.length !== 1 || !helper || model.frames.size ||
      !/\.then(?: |$)/.test(c.generated.get(helper.antt) ?? "") ||
      helper.argAnTTs.length !== 1 || helper.argAnTTs[0] !== "Bool" ||
      model.steps.get(helper.retAnTT)?.resAnTT !== "Bool") return false;
  const equation = helper.def.eqs[0];
  if (!equation || equation.rawR.includes("String_append") || !flatBoolBranch(helper)) return false;

  const flags = (types: readonly string[]) => types.length <= 2 && types.every(t => t === "Bool");
  if (Object.entries(c.source.book.tlds).some(([key, d]) =>
    key.includes(":") && d.$ === "Def" && (d.u || d.i !== undefined || d.v === null))) return false;
  if (!model.fns.every(f => !f.frame && !f.catFn.caseWrap && f.params.length === f.argCodes.length &&
      flags(f.liveParamTypes) && flags(f.catFn.def.types.slice(0, -1)) && model.steps.get(f.resultAnTT)?.isIO)) return false;
  for (const af of model.afters.values()) {
    if (af.ansAnTT !== "Unit" || af.destructuresAns || !af.constructors.every(k => flags(k.fieldAnTTs))) return false;
  }
  if (model.closures.size !== 1) return false;
  for (const cl of model.closures.values()) {
    if (!cl.isIO || !cl.dispatchDefName || !cl.fitsDefName || cl.retAnTT !== "Bool" ||
        !cl.localCtors.length || !cl.localCtors.every(k => flags(k.fieldAnTTs))) return false;
  }
  let spawn = false;
  for (const step of model.steps.values()) {
    if (!step.isIO || !["Bool", "Unit"].includes(step.resAnTT)) return false;
    for (const action of step.actions) {
      if (action.kind === "call_handle" || action.kind === "continue") return false;
      if (action.kind !== "io_effect") continue;
      if (action.bendCallee === "IO.spawn") spawn = true;
      else if (action.bendCallee !== "IO.print") return false;
    }
  }
  return spawn;
}

// These are proof patterns, not executions or assumed results.
function rows(arity: number): string[][] {
  const tags = ["true", "false"];
  switch (arity) {
    case 0: return [[]];
    case 1: return tags.map(x => [x]);
    case 2: return tags.flatMap(x => tags.map(y => [x, y]));
    default: throw new FallbackReason("more than two input flags");
  }
}

export function joinCases(c: Catalog, def: Definition, plan: ReturnType<typeof joinPlan>): Clause[] {
  if (!plan.roots.has(def.name)) return def.clauses;
  if (plan.kind === "text") return splitTextFlags(c, def);
  return rows(def.types.length - 1).map(row => {
    const patterns = row.map(tag => expr(tag));
    return { patterns, body: select(c, def, patterns) };
  });
}

export function captureProof(names: readonly string[]): string {
  if (!names.length) return "  {==}";
  const arms = rows(names.length).map(row =>
    `    case ${row.map(tag => tag === "true" ? "True{}" : "False{}").join(" ")}: {==}`);
  return `  match ${names.join(" ")}:\n${arms.join("\n")}`;
}
