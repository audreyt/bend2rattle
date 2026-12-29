// not Bend: b2r's proof generator selects exhaustive patterns; Bend checks the actual calls in mean_*.
import type { Catalog } from "../catalog.ts";
import { io } from "../types.ts";
import type { CrateModel } from "./effects_core.ts";
import { hasEl, peelPa, unwindLhs } from "./spec_common.ts";

type Inputs = Pick<CrateModel, "thenHelpers" | "steps" | "afters" | "fns" | "frames" | "closures">;

export function flatBoolBranch(h: Inputs["thenHelpers"][number]) {
  const [eq] = h.def.eqs;
  if (!eq || h.def.eqs.length !== 1) return;
  const body = peelPa(eq.r);
  if (body.k !== "El" || body.arms.length !== 2 ||
      !body.arms.some(a => a.c === "true") || !body.arms.some(a => a.c === "false") ||
      body.arms.some(a => a.vs.length || hasEl(a.body))) return;
  const test = peelPa(body.x);
  const args = unwindLhs(eq.l).map(peelPa);
  if (test.k === "Nm" && args.length === h.argAnTTs.length) return { test: test.s, args };
}

function capturedChoice(c: Catalog, h: Inputs["thenHelpers"][number], pair: boolean): boolean {
  const branch = flatBoolBranch(h);
  if (!branch || !/\.then(?: |$)/.test(c.generated.get(h.antt) ?? "")) return false;
  if (pair && (h.argAnTTs.length !== 2 || h.argAnTTs.some(t => t !== "Bool") ||
      branch.args.some(p => p.k !== "Nm" || p.s === "_" || c.byCtor.has(p.s)))) return false;
  return branch.args.some((p, i) => p.k === "Nm" && p.s === branch.test && h.argAnTTs[i] === "Bool");
}

// Split the original binders, not the saved fields: repeated tests must see
// the same value. Neither a Unit reply nor the join introduces a new input.
export function boolRestPlan(c: Catalog, model: Inputs, called: ReadonlySet<string>) {
  const { thenHelpers, steps, afters, fns, frames, closures } = model;
  if (frames.size || closures.size || !thenHelpers.length) return;
  const branches = thenHelpers.filter(h => h.def.eqs.some(eq => hasEl(eq.r)));
  const [head] = branches;
  if (!head || thenHelpers.some(h => h.def.eqs.some(eq => eq.rawR.includes("String_append")))) return;
  const step = steps.get(head.retAnTT);
  const [fn] = fns;
  if (step?.isIO && step.resBend === "Nat" && step.resAnTT === "ℕ") {
    const [after] = afters.values();
    if (!fn || fns.length !== 1 || fn.resultAnTT !== step.stepAnTT || io(fn.catFn.result) !== "Nat" ||
        called.has(fn.antt) || fn.frame || fn.prefix.length || fn.fixed.size || fn.catFn.caseWrap ||
        fn.params.length < 1 || fn.params.length > 2 || fn.params.some(p => p.erased || p.proof || p.type !== "Bool") ||
        steps.size !== 1 || !after || afters.size !== 1 || after.ansBend !== "Unit" || after.destructuresAns ||
        thenHelpers.some(h => !/\.then(?: |$)/.test(c.generated.get(h.antt) ?? "") ||
          h.retAnTT !== step.stepAnTT || h.def.eqs.length !== 1) ||
        branches.some(h => !capturedChoice(c, h, false))) return;
    return { kind: "choice", roots: new Set([fn.antt]), audit: thenHelpers } as const;
  }

  // Split only callers of the common Bool step, not the Unit program that
  // supplied the requests.
  if (!step?.isIO || step.resAnTT !== "Bool" || step.resBend !== "Bool" ||
      branches.some(h => h.retAnTT !== step.stepAnTT || !capturedChoice(c, h, true))) return;

  const replies = [...afters.values()].filter(a => a.stepAnTT === step.stepAnTT);
  if (!replies.length || replies.some(a => a.ansBend !== "Unit" || a.destructuresAns ||
      a.constructors.some(k => k.fieldAnTTs.some(t => t !== "Bool")))) return;

  const roots = new Set<string>();
  for (const f of fns) {
    if (f.resultAnTT !== step.stepAnTT) continue;
    const { clauses } = f.catFn.def;
    if (f.frame || f.fixed.size || f.prefix.length || f.params.length !== 2 || io(f.catFn.result) !== "Bool" ||
        f.liveParamTypes.length !== 2 || f.liveParamTypes.some(t => t !== "Bool") ||
        clauses.length !== 1 || clauses[0]?.patterns.some(p => p.args.length || c.byCtor.has(p.head))) return;
    roots.add(f.antt);
  }
  if (roots.size) return { kind: "pair", roots, audit: branches } as const;
}
