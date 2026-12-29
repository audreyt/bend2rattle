// not Bend: b2r's own effects proof generator. Bend checks the join
// equation and the enclosing IO meaning against the parsed specification.
import type { Catalog } from "../catalog.ts";
import type { CrateModel } from "./effects_core.ts";
import { FallbackReason, hasEl, peelPa, unwindLhs, type DefAst, type Tree } from "./spec_common.ts";

// A Bool-first join carries the predecessor in its After and the branch
// flag in Continue. Require transport for *both* flags, even if only one
// takes this edge in the program. Neither argument nor the expected
// destination is taken from the candidate resume body.
function transport(step: string, action: string, tag: string, target: string): string {
  return `law join_resume_${action}:
  for +fuel: Nat
  for +flag: Bool
  for +p: Nat
  {dec_${step}(1n+fuel, Ok{T_${step}{}, M_${action}{flag, M_${tag}{p}}}) == dec_${step}(fuel, Ok{TC_${target}{}, MkCall_${target}{flag, p}}) : IO.OP<Maybe<&1, Nat>>}
def join_resume_${action}(fuel, flag, p):
  {==}
`;
}

function branchesOnFlag(def: DefAst): boolean {
  if (def.eqs.length !== 1) return false;
  const { l, r } = def.eqs[0]!;
  const body = peelPa(r);
  if (body.k !== "El" || body.arms.length !== 2) return false;
  const flag = unwindLhs(l).map(peelPa)[0];
  const test = peelPa(body.x);
  return flag?.k === "Nm" && test.k === "Nm" && test.s === flag.s &&
    body.arms.some(a => a.c === "true") && body.arms.some(a => a.c === "false") &&
    body.arms.every(a => !a.vs.length && !hasEl(a.body));
}

// An occurrence in a scrutinee, let binding or argument is not a tail edge.
function tails(t: Tree): string[] {
  const body = peelPa(t);
  if (body.k === "El") return body.arms.flatMap(a => tails(a.body));
  if (body.k === "Le") return tails(body.t);
  if (body.k !== "Ap" && body.k !== "ApNl") return [];
  let head = peelPa(body.f);
  while (head.k === "Ap" || head.k === "ApNl") head = peelPa(head.f);
  return head.k === "Nm" ? [head.s] : [];
}

// Cutting the recursive edge leaves a chain of direct calls:
// .then ... -> source function -> ... -> Continue. Printing arms return
// requests; their resumes are NOT direct edges. Only the first helper
// has no direct caller. This determines where Continue must resume even
// when two helpers have identical signatures and identical silent paths.
export function recursiveJoin(
  catalog: Catalog,
  model: Pick<CrateModel, "steps" | "afters" | "defsByName" | "fnByAnTT" | "thenHelpers">,
) {
  const joins = [...model.steps.values()].flatMap(s => s.actions.filter(a => a.kind === "join"));
  const action = joins[0];
  if (!action) return;
  const step = model.steps.get(action.stepAnTT)!;
  const after = model.afters.get(action.afterAnTT!);
  const tag = after?.constructors[0];
  if (joins.length !== 1 || !step.isIO || step.resAnTT !== "ℕ" || step.resBend !== "Nat" ||
      !after || after.stepAnTT !== step.stepAnTT || after.ansAnTT !== "Bool" || after.ansBend !== "Bool" ||
      after.destructuresAns || after.constructors.length !== 1 ||
      !tag || tag.fieldAnTTs.length !== 1 || tag.fieldAnTTs[0] !== "ℕ") {
    throw new FallbackReason(`unsupported IO join ${action.ctorAnTT}`);
  }

  const helpers = new Set(model.thenHelpers.filter(h =>
    h.retAnTT === step.stepAnTT && h.argAnTTs.length === 2 &&
    h.argAnTTs[0] === "Bool" && h.argAnTTs[1] === "ℕ" &&
    /\.then(?: |$)/.test(catalog.generated.get(h.antt) ?? "") && branchesOnFlag(h.def),
  ).map(h => h.antt));
  const entries = new Set(helpers);
  const edges = new Map<string, string>();
  for (const name of [...helpers, ...model.fnByAnTT.keys()]) {
    const def = model.defsByName.get(name);
    if (!def || def.sig.at(-1) !== step.stepAnTT) continue;
    const heads = def.eqs.flatMap(eq => tails(eq.r));
    if (helpers.has(name) && !step.actions.some(a => a.kind === "io_effect" && heads.includes(a.ctorAnTT))) {
      throw new FallbackReason("branching .then IO continuation");
    }
    const calls = heads.filter(n => n === action.ctorAnTT || helpers.has(n) || model.fnByAnTT.has(n));
    for (const callee of calls) entries.delete(callee);
    if (calls.length === 1) edges.set(name, calls[0]!);
  }
  const target = entries.size === 1 ? [...entries][0] : undefined;
  let caller = false;
  const members = new Set<string>();
  let current = target;
  while (current && !members.has(current)) {
    if (current === action.ctorAnTT) {
      if (target && caller && members.size === helpers.size) {
        return { members, law: transport(step.stepAnTT, current, tag.tag, target) };
      }
      break;
    }
    if (helpers.has(current)) members.add(current);
    else {
      const fn = model.fnByAnTT.get(current);
      if (caller || !fn || fn.resultAnTT !== step.stepAnTT ||
          fn.liveParamTypes.length !== 2 || fn.liveParamTypes[0] !== "Nat" || fn.liveParamTypes[1] !== "Bool") break;
      caller = true;
    }
    current = edges.get(current);
  }
  throw new FallbackReason("branching .then IO continuation");
}
