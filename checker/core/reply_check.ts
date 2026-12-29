// not Bend: b2r's own proof generator. These are conjectured decoders, checked by
// Bend against both the actual resume equations and the original caller.
import { expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { reduce, select } from "../clauses.ts";
import type { CrateModel } from "./effects_core.ts";

export interface ReplyCheck {
  readonly after: string;
  readonly sourceLaw: string;
  readonly bodies: ReadonlyMap<string, string>;
  readonly splitTag: string;
  readonly splitProof: string;
}

type ReplyInputs = Pick<CrateModel, "fns" | "thenHelpers" | "frames" | "usesBig" | "steps" | "afters" | "closures">;

// The IO and pure callbacks share the same answer type. Give each continuation
// a meaning before comparing the enclosing IO lambdas: the first applies the
// saved callback; the second tests its answer. Only the latter splits on
// Nat constructors, and neither needs function extensionality.
export function replyCheck(c: Catalog, m: ReplyInputs): ReplyCheck | undefined {
  if (m.fns.length !== 2 || m.thenHelpers.length !== 2 || m.frames.size || m.usesBig) return;
  const observer = m.fns.find(f => f.liveParamTypes.join() === "Bool" && f.resultBend === "IO(Unit)");
  const caller = m.fns.find(f => f.resultBend === "IO(Nat)");
  if (!observer || !caller || m.fns.some(f => f.prefix.length || f.params.length !== f.liveParamTypes.length)) return;
  const step = m.steps.get(caller.resultAnTT);
  if (!step?.isIO || step.resBend !== "Nat") return;
  const calls = step.actions.filter(a => a.kind === "call_handle");
  const effect = calls.find(a => !a.callIsPure);
  const pure = calls.find(a => a.callIsPure);
  if (calls.length !== 2 || !effect?.handleAnTT || !pure?.handleAnTT || !pure.afterAnTT ||
      effect.afterAnTT !== pure.afterAnTT || calls.some(a => a.callArgBends?.join() !== "Nat" || a.callResultBend !== "Nat")) return;
  const after = m.afters.get(pure.afterAnTT);
  if (!after || after.destructuresAns || after.constructors.length !== 2 || after.ansBend !== "Nat") return;
  if ([...m.afters.values()].some(a => a !== after && (a.ansBend !== "Unit" || a.destructuresAns))) return;
  if (m.closures.size !== 2 || [...m.closures.values()].some(cl => !cl.hasHandle || cl.dispatchDefName)) return;

  const saved = ["Bool", "ℕ"];
  const gType = pure.handleAnTT;
  const inputs = [effect.handleAnTT, gType, ...saved];
  // Bind by role, not by field order. Each required role must be unique.
  const same = (xs: string[], ys: string[]) =>
    xs.length === ys.length && new Set(ys).size === ys.length && ys.every(y => xs.includes(y));
  if (!same(caller.catFn.def.types.slice(0, -1), inputs)) return;
  if (!m.thenHelpers.some(h => same(h.argAnTTs, inputs)) || !m.thenHelpers.some(h => same(h.argAnTTs, saved))) return;
  if (m.thenHelpers.some(h => !/\.then(?: |$)/.test(c.generated.get(h.antt) ?? "") ||
      h.retAnTT !== step.stepAnTT || h.def.eqs.some(e => e.rawR.includes("String_append")))) return;
  const first = after.constructors.find(t => same(t.fieldAnTTs, [gType, ...saved]));
  const second = after.constructors.find(t => same(t.fieldAnTTs, saved));
  const resume = c.specs.defs.get(after.resumeDefName);
  if (!first || !second || !resume) return;
  const body = (t: { tag: string; fieldAnTTs: string[] }) => select(c, resume, [
    expr(t.tag, ...t.fieldAnTTs.map((_, i) => expr(`#field${i}`))), expr("#reply"),
  ]);
  if (body(first).head !== pure.ctorAnTT) return;
  const branch = body(second);
  if (branch.head !== "elim" || !branch.args[0]) return;
  const test = reduce(c, branch.args[0]);
  const [value, bound] = test.args;
  if (test.head !== "ltb" || test.args.length !== 2 || value?.head !== "#reply" ||
      !bound || bound.args.length || !/^\d{1,2}$/.test(bound.head)) return;
  const k = Number(bound.head);
  if (k > 16) return; // bound proof size, not the domain of replies

  // The neutral comparison must remain an argument to the original observer.
  // A target elimination returning IO.OP is not definitionally the same thing.
  const notify = (b: string, rest: string) => `${observer.bend}(${b})(Maybe<&1, Nat>, _ => ${rest})`;
  const tail = (y: string, flag: string, input: string) =>
    notify(`Nat.is_lt(${y}, ${k}n)`, notify(flag, `Emit{Some{${input}}}`));
  const candidate = (fields: string[], y: string) =>
    tail(y, `fv${fields.indexOf("Bool")}`, `fv${fields.indexOf("ℕ")}`);
  const g = `hv_${first.fieldAnTTs.indexOf(gType)}`;
  const bodies = new Map([
    [first.tag, candidate(first.fieldAnTTs, `${g}(b2r_ans)`)],
    [second.tag, candidate(second.fieldAnTTs, "b2r_ans")],
  ]);

  // Equal capture types alone cannot tell a repeated flag from a negated one.
  // This eligibility check is not used as evidence by the generated proof.
  const params = caller.catFn.def.types.slice(0, -1).map(t => ["f", "g", "a", "n"][inputs.indexOf(t)]);
  const source = `${caller.bend}(${params.join(", ")})(Maybe<&1, Nat>, v => Emit{Some{v}})`;
  const expected = notify("a", `f(n)(Maybe<&1, Nat>, x => ${tail("g(x)", "a", "n")})`);
  const sourceLaw = `law reply_shape:
  for f: Nat -> IO(Nat)
  for g: Nat -> Nat
  for +a: Bool
  for +n: Nat
  {${source} == ${expected} : IO.OP<Maybe<&1, Nat>>}
def reply_shape(f, g, a, n):
  {==}
`;

  // Base Nat.cmp distinguishes EQ from GT even at k. Split through k and
  // leave the predecessor above k arbitrary. Also discharge the saved flag
  // in the deferred join, which is executed by run, not another decoder.
  const replies = [...Array.from({ length: k + 1 }, (_, i) => `${i}n`), `${k + 1}n+_`];
  const splitProof = [
    `  match fv_${second.fieldAnTTs.indexOf("Bool")} b2r_ans:`,
    ...["True{}", "False{}"].flatMap(b => replies.map(y => `    case ${b} ${y}: {==}`)),
  ].join("\n");
  return { after: after.afterAnTT, sourceLaw, bodies, splitTag: second.tag, splitProof };
}
