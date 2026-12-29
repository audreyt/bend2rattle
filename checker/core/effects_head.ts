// not Bend: b2r's untrusted hint generator proposes exhaustive input patterns.
// Bend checks mean_* against the unspecialized source and target equations.
import { expr, type Clause, type Expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { arms, cases, reduce, replace, select } from "../clauses.ts";
import type { CrateModel } from "./effects_core.ts";
import type { decimalLoop } from "./effects_decimal.ts";
import { hasEl } from "./spec_common.ts";

type Inputs = Pick<CrateModel, "thenHelpers" | "steps" | "afters" | "fns" | "frames" | "closures">;

/** Split only when both paths of every test can be exposed from the
 * input, without knowing a reply. A decimal print comes after the tests. */
export function printedHeadPlan(c: Catalog, model: Inputs, decimal: ReturnType<typeof decimalLoop>) {
  const { thenHelpers, steps, afters, fns } = model;
  if (model.frames.size || model.closures.size || thenHelpers.length > 4 ||
      !thenHelpers.some(h => h.def.eqs.some(eq => hasEl(eq.r)))) return;
  const step = steps.get(thenHelpers[0]!.retAnTT);
  if (!step?.isIO || step.resBend !== "Unit" || thenHelpers.some(h =>
      h.retAnTT !== step.stepAnTT || !/\.then(?: |$)/.test(c.generated.get(h.antt) ?? "") ||
      h.def.eqs.some(eq => eq.rawR.includes("String_append")))) return;
  const producers = fns.filter(f => f.resultAnTT === step.stepAnTT);
  const loop = producers[0];
  if (producers.length !== 1 || !loop || loop.params.length !== 1 ||
      loop.liveParamTypes[0] !== "List<&2, Nat>") return;
  const print = step.actions.find(a => a.kind === "io_effect" && a.bendCallee === "IO.print");
  const after = print?.afterAnTT && afters.get(print.afterAnTT);
  if (!print || !after || after.stepAnTT !== step.stepAnTT || after.ansBend !== "Unit" || after.destructuresAns) return;
  const resume = c.specs.defs.get(after.resumeDefName);
  if (!resume) return;

  const def = loop.catFn.def;
  const rows = def.clauses.flatMap(row => cases(c, row));
  if (rows.length !== 2 || !rows.every(r => r.patterns.length === 1 && c.byCtor.get(r.patterns[0]!.head) === def.types[0])) return;
  const cons = rows.find(r => r.patterns[0]!.args.length === 2);
  const nil = rows.find(r => !r.patterns[0]!.args.length);
  if (!cons || !nil || cons.body.head !== (decimal ? "elim" : print.ctorAnTT)) return;
  const [head, tail] = cons.patterns[0]!.args;
  if (!head || !tail || head.head === tail.head ||
      [head, tail].some(x => x.args.length || x.head === "_" || c.byCtor.has(x.head))) return;

  const joins = new Set(thenHelpers.map(h => h.antt));
  const seen = new Set<string>();
  // One path can pass the head and another a small literal to the
  // same join. The shared slot must accommodate both, not just the latter.
  const headSlots = new Map<string, Set<number>>();
  let visits = 0, bound = -1;
  const walk = (term: Expr, joined = false): boolean => {
    if (++visits > 128) return false;
    const node = reduce(c, term);
    const { head: tag, args } = node;
    if (tag === loop.antt) return args.length === 1 && args[0]!.head === "#tail" && !args[0]!.args.length;
    if (joins.has(tag)) {
      const join = c.specs.defs.get(tag);
      seen.add(tag);
      return !!join && walk(select(c, join, args), true);
    }
    if (tag === print.ctorAnTT && args.length === 2) {
      const next = reduce(c, args[1]!);
      if (c.byCtor.get(next.head) !== after.afterAnTT) return false;
      const slots = headSlots.get(next.head) ?? new Set<number>();
      next.args.forEach((arg, i) => {
        if (arg.head === "#head" && !arg.args.length) slots.add(i);
      });
      headSlots.set(next.head, slots);
      const reply = select(c, resume, [next, expr(`#unit${visits}`)]);
      if (decimal && (reply.head === loop.antt || args[0]?.head === decimal.show)) {
        if (!joined || args[0]?.head !== decimal.show || reply.head !== loop.antt) return false;
      }
      return walk(reply, joined);
    }
    if (tag !== "elim") return false;
    const test = reduce(c, args[0]!);
    const [x, y] = test.args;
    if (test.head !== "ltb" || test.args.length !== 2 || !x || !y || x.args.length || y.args.length ||
        !/^[0-8]$/.test(y.head) || (x.head !== "#head" && !/^\d+$/.test(x.head))) return false;
    if (x.head === "#head") bound = Math.max(bound, Number(y.head));
    const branch = arms(c.specs, node);
    return branch.type === "Bool" && branch.rows.every(row => walk(row.body, joined));
  };
  // '#' cannot occur in AnTT names. Neither a shadowing binder nor a
  // suspended Unit reply can stand for the head or the recursive tail.
  const inputs = new Map([[head.head, expr("#head")], [tail.head, expr("#tail")]]);
  if (!walk(replace(cons.body, inputs, c.byCtor)) || bound < 0 || seen.size !== joins.size) return;

  // At k+p versus k, Nat.cmp still distinguishes EQ from GT. Use cases
  // 0..k and (k+1)+p; p and the entire tail remain universally quantified.
  const split: Clause[] = [nil];
  for (let i = 0; i <= bound + 1; i++) {
    let value = i > bound ? head : expr("zero");
    for (let n = 0; n < i; n++) value = expr("suc", value);
    const env = new Map([[head.head, value]]);
    split.push({
      patterns: cons.patterns.map(p => replace(p, env, c.byCtor)),
      body: replace(cons.body, env, c.byCtor),
    });
  }
  return { loop: loop.antt, after, headSlots, rows: split, decimal, bound };
}
