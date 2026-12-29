// not Bend: b2r's proof generator selects callback arms and emits Bend replay obligations.
import { expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { select } from "../clauses.ts";
import { match } from "../primitives.ts";
import type { CrateModel, StepActionMeta } from "./effects_core.ts";
import { FallbackReason, quote } from "./spec_common.ts";

// The clock and callback share a Nat resume table. Only suggest a pointwise
// successor rewrite for the arm that passes the clock answer to the callback.
// Bend still checks start, both resume arms, and the enclosing source function.
export function storedSuccessorArm(model: CrateModel, catalog: Catalog, result: string) {
  const variants = model.typeByAnTT.get(result)?.variants;
  const fields = variants?.[0]?.liveFieldAnTTs;
  const stored = fields?.[0] && model.closures.get(fields[0]);
  if (variants?.length !== 1 || fields?.length !== 1 || !stored || !stored.isIO ||
      !stored.stepAnTT || !stored.dispatchDefName || stored.localCtors.length !== 1) return;
  const [local] = stored.localCtors;
  const callback = local?.fieldAnTTs[0];
  const step = model.steps.get(stored.stepAnTT);
  if (!local || local.fieldAnTTs.length !== 1 || !callback ||
      !model.closures.get(callback)?.hasHandle || step?.resBend !== "Nat") return;
  const now = step.actions.find(a => a.kind === "io_effect" && a.bendCallee === "IO.now");
  if (!now?.afterAnTT) return;
  const after = model.afters.get(now.afterAnTT);
  if (!after || after.destructuresAns || after.ansBend !== "Nat" || after.constructors.length !== 2) return;
  const captured = after.constructors.find(c => c.fieldAnTTs.length === 1 && c.fieldAnTTs[0] === callback);
  const done = after.constructors.find(c => !c.fieldAnTTs.length);
  const call = step.actions.find(a => a.kind === "call_handle" && a.callIsPure && a.handleAnTT === callback &&
    a.afterAnTT === after.afterAnTT && a.callArgBends?.length === 1 && a.callArgBends[0] === "Nat" && a.callResultBend === "Nat");
  const emit = step.actions.find(a => a.kind === "emit");
  const start = catalog.specs.defs.get(stored.dispatchDefName);
  const resume = catalog.specs.defs.get(after.resumeDefName);
  if (!captured || !done || !call || !emit || !start || !resume) return;

  const f = expr("#callback"), n = expr("#answer");
  const waiting = expr(captured.tag, f), returning = expr(done.tag);
  if (!match(expr(now.ctorAnTT, waiting), select(catalog, start, [expr(local.tag, f)]), new Map())) return;
  if (!match(expr(call.ctorAnTT, f, expr("+", n, expr("1")), returning), select(catalog, resume, [waiting, n]), new Map())) return;
  if (!match(expr(emit.ctorAnTT, n), select(catalog, resume, [returning, n]), new Map())) return;
  return captured.tag;
}

// A closed unary Nat dispatcher can suspend a mirror closure and one argument.
// The actual resume and apply equations must work for every argument, even
// when the only reachable Continue in the source saves a constant.
export function localReentry(model: CrateModel, act: StepActionMeta, fuel: string) {
  const step = model.steps.get(act.stepAnTT);
  const af = act.afterAnTT ? model.afters.get(act.afterAnTT) : undefined;
  const saved = af?.constructors[0];
  const [closure] = act.fieldAnTTs;
  const cl = closure ? model.closures.get(closure) : undefined;
  if (!step || step.isIO || step.resBend !== "Nat" || step.resAnTT !== "ℕ" ||
      !af || !saved || af.stepAnTT !== step.stepAnTT || af.destructuresAns || af.constructors.length !== 1 ||
      saved.fieldAnTTs.length !== 1 || saved.fieldAnTTs[0] !== "ℕ" ||
      !cl?.dispatchDefName || af.ansAnTT !== cl.antt || cl.isIO || cl.hasHandle ||
      cl.stepAnTT !== step.stepAnTT || cl.retBend !== "Nat" ||
      cl.argBends.length !== 1 || cl.argBends[0] !== "Nat" || cl.argAnTTs.length !== 1 || cl.argAnTTs[0] !== "ℕ" ||
      cl.localCtors.length !== 2 || !cl.localCtors.some(c => !c.fieldAnTTs.length) ||
      !cl.localCtors.some(c => c.fieldAnTTs.length === 1 && c.fieldAnTTs[0] === cl.antt)) {
    throw new FallbackReason(`unsupported closure continuation ${act.ctorAnTT}`);
  }
  const { antt, dispatchDefName: dispatch, localCtors, stepAnTT } = cl;
  const resume = af.resumeDefName;
  const action = act.ctorAnTT;
  const state = `M_${saved.tag}{x}`;
  const split = (variable: string, indent: string) => {
    const arms = localCtors.map(c => `${indent}  case M_${c.tag}{${c.fieldAnTTs.map(() => "_").join(", ")}}: {==}`);
    return `match ${variable}:\n${arms.join("\n")}`;
  };
  // run consumes the reversed argument stack; the deferred apply consumes
  // another unit of fuel and selects the actual closure constructor.
  const decoder = `    case 1n+f Ok{T_${stepAnTT}{}, M_${action}{fn, ${state}}}:\n` +
    `      dec_${stepAnTT}(f, run(d_${resume}(), ${quote(resume)}, [Ok{T_${antt}{}, fn}, Ok{T_${af.afterAnTT}{}, ${state}}]))`;
  const law = (name: string, value: string) =>
    `law mean_${name}:\n  for +f: M_${antt}\n  for +x: Nat\n` +
    `  {dec_${stepAnTT}(${fuel}, ${value}) == Some{dec_${antt}(f)(x)} : Maybe<&1, Nat>}\n` +
    `def mean_${name}(f, x):\n  ${split("f", "  ")}\n`;
  const laws = [
    law(dispatch, `run(d_${dispatch}(), ${quote(dispatch)}, [Ok{Num{}, x}, Ok{T_${antt}{}, f}])`),
    law(resume, `Ok{T_${stepAnTT}{}, M_${action}{f, ${state}}}`),
  ];
  const arms = [...localCtors.map(c => `${dispatch}:${c.tag}`), `${resume}:${saved.tag}`];
  return { antt, action, dispatch, decoder, split, laws, arms };
}
