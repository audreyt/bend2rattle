// not Bend: b2r's proof generator supplies decoder hints and case patterns; Bend checks the resume equations.
import type { Expr } from "../antt.ts";
import { subst } from "../book.ts";
import type { Catalog } from "../catalog.ts";
import { cases, reduce } from "../clauses.ts";
import { io } from "../types.ts";
import type { CrateModel } from "./effects_core.ts";
import { hasEl } from "./spec_common.ts";

type Inputs = Pick<CrateModel, "thenHelpers" | "steps" | "frames" | "afters" | "closures" | "fns" | "typeByAnTT">;

// Even cmp(tail, 0) still distinguishes EQ and GT. Expose one more
// successor, leaving the rest arbitrary. Only the proof size is bounded.
export function walkSplit(name: string, limit: number, indent: string): string {
  const cases = Array.from({ length: limit + 1 }, (_, i) => `${i}n`);
  cases.push(`${limit + 1}n+walk_tail`);
  return `match ${name}:\n` + cases.map(p => `${indent}  case ${p}: {==}`).join("\n");
}

function comparison(c: Catalog, body: Expr) {
  const branch = reduce(c, body);
  const [scrutinee] = branch.args;
  if (branch.head !== "elim" || branch.args.length !== 3 || !scrutinee) return;
  const test = reduce(c, scrutinee);
  const [x, n] = test.args;
  if (test.head !== "ltb" || test.args.length !== 2 || !x || x.args.length ||
      !n || n.args.length || !/^[0-8]$/.test(n.head)) return;
  return { variable: x.head, limit: Number(n.head) };
}

/** The call on the left child is neutral. Its callback must be the source
 * continuation itself, not a case split pointwise equal to it. Split only
 * in the proof of mean_resume, whose other side still runs the target. */
export function walkPlan(c: Catalog, m: Inputs) {
  const [step] = m.steps.values();
  const [frames] = m.frames.values();
  const [after] = m.afters.values();
  if (m.frames.size !== 1 || !frames || m.steps.size !== 1 || !step?.isIO ||
      step.resBend !== "Nat" || step.resAnTT !== "ℕ" || frames.ansAnTT !== "ℕ" ||
      frames.stepAnTT !== step.stepAnTT || m.afters.size !== 1 || !after ||
      after.stepAnTT !== step.stepAnTT || after.ansBend !== "Unit" || after.destructuresAns ||
      m.closures.size || [...m.typeByAnTT.values()].some(t => t.hasHandleCtor) ||
      !step.actions.some(a => a.kind === "io_effect") ||
      step.actions.some(a => a.kind === "io_effect" && a.bendCallee !== "IO.print") ||
      m.thenHelpers.length !== 2 || m.thenHelpers.some(h => h.retAnTT !== step.stepAnTT ||
        !/\.then(?: |$)/.test(c.generated.get(h.antt) ?? "") || h.def.eqs.length !== 1 ||
        !h.def.eqs.every(eq => hasEl(eq.r) && !eq.rawR.includes("String_append")))) return;

  const workers = m.fns.filter(f => f.frame);
  const [worker] = workers;
  if (workers.length !== 1 || !worker?.frame || worker.frame.target !== frames.framesAnTT ||
      worker.resultAnTT !== step.stepAnTT || worker.params.length !== 1 || worker.prefix.length ||
      worker.liveParamTypes.length !== 1 || io(worker.catFn.result) !== "Nat") return;
  const [input] = worker.catFn.def.types;
  const tree = input && m.typeByAnTT.get(input);
  if (!tree || !tree.isData || tree.kind !== "std" || tree.mirrored) return;
  const forks = tree.variants.filter(v => v.liveFieldAnTTs.length === 2 && v.liveFieldAnTTs.every(t => t === tree.antt));
  const [fork] = forks;
  if (!fork || forks.length !== 1) return;

  // Follow the actual Unit resume call back from the join's tested
  // parameter to the saved Nat field. The host reply isn't that Nat.
  const replies = new Map<string, { field: number; limit: number }>();
  const joins = new Set(m.thenHelpers.map(h => h.antt));
  const seen = new Set<string>();
  const unit = c.specs.defs.get(after.resumeDefName);
  if (!unit) return;
  // A single equation can eliminate the saved continuation internally.
  for (const row of unit.clauses.flatMap(clause => cases(c, clause))) {
    const call = row.body;
    if (!joins.has(call.head)) continue;
    const join = c.specs.defs.get(call.head);
    const clause = join?.clauses[0];
    if (!join || !clause) return;
    const test = comparison(c, clause.body);
    if (!test) return;
    const index = clause.patterns.findIndex(p => !p.args.length && p.head === test.variable);
    const saved = call.args[index];
    if (join.types[index] !== "ℕ" || !saved || saved.args.length) return;
    const state = row.patterns[0];
    if (!state) return;
    const field = state.args.findIndex(p => !p.args.length && p.head === saved.head);
    if (c.data.get(after.afterAnTT)?.get(state.head)?.[field] !== "ℕ") return;
    replies.set(state.head, { field, limit: test.limit });
    seen.add(call.head);
  }
  if (seen.size !== joins.size) return;

  const resume = c.specs.defs.get(frames.resumeDefName);
  if (!resume) return;
  const pending = frames.constructors.filter(f => f.fieldAnTTs.includes(tree.antt));
  if (pending.length !== 2 || !pending.some(f => f.fieldAnTTs.length === 1) ||
      !pending.some(f => f.fieldAnTTs.length === 2 && f.fieldAnTTs.includes(frames.framesAnTT))) return;
  // A query for the suspended body only. Never emit this as evidence.
  const result = "Maybe<&1, Nat>";
  const call = `${worker.bend}(${fork.bend}{walk_l, walk_r})(${result}, walk_k)`;
  const body = c.source.continuation(`law walk_query:
  for walk_l: ${tree.bend}
  for walk_r: ${tree.bend}
  for walk_k: Nat -> IO.OP<${result}>
  {${call} == ${call} : IO.OP<${result}>}
`, "b2r_ans");
  if (!body) return;
  const left = new Map<string, { body: string; limit: number }>();
  for (const { tag, fieldAnTTs } of pending) {
    const row = resume.clauses.find(r => r.patterns[0]?.head === tag);
    const test = row && comparison(c, row.body);
    if (!test || test.variable !== row?.patterns[1]?.head) return;
    const stack = fieldAnTTs.indexOf(frames.framesAnTT);
    const done = stack < 0 ? "v => Emit{Some{v}}" : `v => dec_${frames.framesAnTT}(fv${stack}, v)`;
    left.set(tag, { limit: test.limit, body: subst(body, new Map([
      ["walk_r", `fv${fieldAnTTs.indexOf(tree.antt)}`], ["walk_k", `(${done})`],
    ])) });
  }
  return { left, replies };
}
