// not Bend: b2r's own proof generator. These splits suggest patterns to Bend;
// they do not change spec(), run, the decoder, or the statement of mean_*.
import { expr, type Clause, type Definition, type Expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { arms, replace } from "../clauses.ts";
import type { CrateModel } from "./effects_core.ts";
import { replyCheck, type ReplyCheck } from "./reply_check.ts";
import { collectTreeNames, FallbackReason, hasEl, peelPa, unwindLhs } from "./spec_common.ts";

type JoinInputs = Pick<CrateModel, "thenHelpers" | "steps" | "afters" | "fns" | "frames" | "closures" | "typeByAnTT" | "defsByName" | "usesBig">;

/** Split known text flags at the caller, but an unknown callback reply at
 * its own resume. Keep the ordinary fallback for other branching joins. */
export function textJoinPlan(c: Catalog, model: JoinInputs, called: ReadonlySet<string>): { textJoins: ReadonlySet<string>; replyCheck?: ReplyCheck } {
  const { thenHelpers, steps, afters, fns } = model;
  const io = new Set<string>();
  if (!thenHelpers.some(h => h.def.eqs.some(eq => hasEl(eq.r) || eq.rawR.includes("String_append")))) return { textJoins: io };
  const reply = replyCheck(c, model);
  if (reply) return { textJoins: io, replyCheck: reply };

  // A print can suspend between two choices, but cannot supply a choice or
  // an operand of append. All flags are known after splitting the caller.
  const reason = "branching .then IO continuation";
  const [step] = steps.values();
  if (steps.size !== 1 || !step?.isIO || step.resBend !== "String" || step.resAnTT !== "Text" ||
      model.frames.size || model.closures.size || !model.typeByAnTT.get("Text")?.decEncName ||
      !step.actions.some(a => a.kind === "io_effect") ||
      step.actions.some(a => a.kind !== "emit" && !(a.kind === "io_effect" && a.bendCallee === "IO.print") &&
        !((a.kind === "halt" || a.kind === "exit") && !called.has(a.ctorAnTT)))) {
    throw new FallbackReason(reason);
  }
  const append = fns.find(f => f.bend === "String.append");
  const calls = new Set<string>();
  const boolChoices = (e: Expr): boolean =>
    (e.head !== "elim" || arms(c.specs, e).type === "Bool") && e.args.every(boolChoices);
  for (const h of thenHelpers) {
    if (!/\.then(?: |$)/.test(c.generated.get(h.antt) ?? "") || h.retAnTT !== step.stepAnTT ||
        !c.specs.defs.get(h.antt)?.clauses.every(row => boolChoices(row.body)) ||
        h.argAnTTs.some(t => t !== "Bool" && t !== "Text")) throw new FallbackReason(reason);
    for (const eq of h.def.eqs) collectTreeNames(eq.r, calls);
  }
  if (!append || !calls.has(append.antt)) throw new FallbackReason(reason);
  for (const af of afters.values()) {
    const resume = model.defsByName.get(af.resumeDefName);
    if (af.ansBend !== "Unit" || af.destructuresAns || !resume) throw new FallbackReason(reason);
    for (const eq of resume.eqs) {
      const arg = unwindLhs(eq.l)[1];
      const answer = arg && peelPa(arg);
      const names = new Set<string>();
      collectTreeNames(eq.r, names);
      if (answer?.k !== "Nm" || names.has(answer.s)) throw new FallbackReason(reason);
    }
  }
  for (const f of fns) {
    if (f === append) continue;
    const flags = f.liveParamTypes.filter(t => t === "Bool").length;
    if (f.resultAnTT !== step.stepAnTT || f.params.length !== f.liveParamTypes.length ||
        !f.catFn.def.clauses.every(row => boolChoices(row.body)) ||
        flags < 1 || flags > 2 || f.liveParamTypes.some(t => t !== "Bool" && t !== "String")) {
      throw new FallbackReason(reason);
    }
    io.add(f.antt);
  }
  return { textJoins: io };
}

/** At most four leaves per clause, each still universally quantified over
 * the text. Substitute before opening any helpers, including resume calls. */
export function splitTextFlags(c: Catalog, def: Definition): Clause[] {
  return def.clauses.flatMap(clause => {
    let rows = [clause];
    for (const [i, p] of clause.patterns.entries()) {
      if (def.types[i] !== "Bool" || c.byCtor.has(p.head)) continue;
      rows = rows.flatMap(row => ["true", "false"].map(tag => {
        const value = expr(tag);
        return {
          patterns: row.patterns.with(i, value),
          body: p.head === "_" ? row.body : replace(row.body, new Map([[p.head, value]]), c.byCtor),
        };
      }));
    }
    return rows;
  });
}
