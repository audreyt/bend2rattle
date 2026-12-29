// not Bend: b2r's proof generator fills the crate's constructor names into Bend obligations.
import type { Source } from "../book.ts";
import type { CrateModel } from "./effects_core.ts";
import { quote } from "./spec_common.ts";

// Both requests return the same Maybe and use the same resume function.
// Only the saved rest callback distinguishes App.more from the terminal arm.
export function foldStep(
  model: Pick<CrateModel, "fns" | "steps" | "afters" | "closures" | "typeByCode" | "typeByAnTT">,
  source: Source,
) {
  const [fn] = model.fns;
  if (!fn || model.fns.length !== 1 || fn.frame || fn.catFn.caseWrap || fn.fixed.size || fn.prefix.length ||
      fn.params.length !== 4 || fn.liveParamTypes.length !== 4 || fn.argCodes.length !== 4 ||
      fn.argCodes[2] !== "Num" || fn.liveParamTypes[2] !== "Nat" || fn.resultBend !== "IO(Maybe<&1, Nat>)" ||
      model.steps.size !== 1 || model.afters.size !== 1 || model.closures.size !== 3) return;
  const [app, events, , rest] = fn.argCodes.map(code => model.typeByCode.get(code));
  const ctor = app?.variants[0];
  if (app?.bend !== "App<Nat>" || app.variants.length !== 1 || ctor?.bend !== "App" ||
      ctor.liveFieldAnTTs.length !== 2 || events?.bend !== "List<&1, Event>" || !events.decEncName || !rest) return;
  const [view, tick] = ctor.liveFieldAnTTs.map(t => model.typeByAnTT.get(t));
  if (!view?.handleCtorAnTT || !tick?.handleCtorAnTT || !rest.handleCtorAnTT) return;
  const slots = [view.antt, tick.antt, rest.antt];
  if (new Set(slots).size !== slots.length || slots.some(t => {
    const cl = model.closures.get(t);
    return !cl || cl.isIO || cl.dispatchDefName || cl.localCtors.length;
  })) return;

  const step = model.steps.get(fn.resultAnTT);
  const [after] = model.afters.values();
  if (!step?.isIO || step.resBend !== "Maybe<&1, Nat>" || !after || after.stepAnTT !== step.stepAnTT ||
      after.ansAnTT !== step.resAnTT || after.ansBend !== step.resBend || after.constructors.length !== 2) return;
  const done = after.constructors.find(c => !c.fieldAnTTs.length);
  const saved = after.constructors.find(c => c.fieldAnTTs.length === 1 && c.fieldAnTTs[0] === rest.antt);
  const maybe = model.typeByAnTT.get(step.resAnTT);
  const none = maybe?.variants.find(v => v.bend === "None");
  const some = maybe?.variants.find(v => v.bend === "Some");
  if (!saved || !done || !maybe?.encName || !maybe.decName || maybe.bend !== step.resBend ||
      maybe.variants.length !== 2 || !none || !some || some.liveFieldAnTTs.join() !== "ℕ") return;

  const emit = step.actions.find(a => a.kind === "emit");
  const requestFor = (handle: string, args: string[]) => step.actions.find(a =>
    a.kind === "call_handle" && a.callIsPure === false && a.handleAnTT === handle &&
    a.callResultBend === step.resBend && a.fieldAnTTs.join() === [handle, ...args, after.afterAnTT].join());
  const first = requestFor(tick.antt, [events.antt, "ℕ"]);
  const second = requestFor(rest.antt, ["ℕ"]);
  if (!emit || !first || !second || step.actions.some(a =>
    a.kind !== "halt" && a.kind !== "exit" && a !== emit && a !== first && a !== second)) return;

  const link = `law back_${fn.antt}_1:
  for app: App<Nat>
  for events: List<&1, Event>
  for state: Nat
  for rest: Nat -> IO(Maybe<&1, Nat>)
  {${fn.bend}(app, events, state, rest) == App.fold(Nat, app, events, state, rest) : IO(Maybe<&1, Nat>)}
def back_${fn.antt}_1(app, events, state, rest):
  {==}
`;
  if (source.tryLaw(link)) return;

  // Check run before decoding canonical slot zero. Quantify over the whole
  // event mirror and independent ids. Neither state nor events survive tick.
  const v = `M_${view.handleCtorAnTT}{vi}`;
  const t = `M_${tick.handleCtorAnTT}{ti}`;
  const r = `M_${rest.handleCtorAnTT}{ri}`;
  const args = [`Ok{${rest.code}{}, ${r}}`, "Ok{Num{}, state}", `Ok{${events.code}{}, events}`,
    `Ok{${app.code}{}, M_${ctor.antt}{${v}, ${t}}}`];
  const wait = `M_${saved.tag}{${r}}`;
  const end = `M_${done.tag}{}`;
  const nil = `M_${none.antt}{}`;
  const resume = (next: string, reply: string) =>
    `run(d_${after.resumeDefName}(), ${quote(after.resumeDefName)}, [Ok{${maybe.code}{}, ${reply}}, Ok{T_${after.afterAnTT}{}, ${next}}])`;
  const action = (tag: string, ...fields: string[]) => `Ok{${fn.resultCode}{}, M_${tag}{${fields.join(", ")}}}`;
  const request = `law fold_tick:
  for +vi: Nat
  for +ti: Nat
  for +events: ${events.elType}
  for +state: Nat
  for +ri: Nat
  {run(d_${fn.antt}(), ${quote(fn.antt)}, [${args.join(", ")}]) == ${action(first.ctorAnTT, t, "events", "state", wait)} : Val}
def fold_tick(vi, ti, events, state, ri):
  {==}

law fold_none:
  for +ri: Nat
  {${resume(wait, nil)} == ${action(emit.ctorAnTT, nil)} : Val}
def fold_none(ri):
  {==}

law fold_some:
  for +ri: Nat
  for +updated: Nat
  {${resume(wait, `M_${some.antt}{updated}`)} == ${action(second.ctorAnTT, r, "updated", end)} : Val}
def fold_some(ri, updated):
  {==}

law fold_reply:
  for +reply: ${maybe.elType}
  {${resume(end, "reply")} == ${action(emit.ctorAnTT, "reply")} : Val}
def fold_reply(reply):
  {==}
`;
  // Keep the neutral answer folded inside tick's binder. The ordinary
  // mean_resume proofs split it outside that binder for *each* capture.
  const bodies = new Map([
    [saved.tag, "App.more(Nat, hv_0, b2r_ans)(Maybe<&1, Maybe<&1, Nat>>, v => Emit{Some{v}})"],
    [done.tag, "Emit{Some{b2r_ans}}"],
  ]);
  return { entry: fn.antt, link, request, slots, after, bodies };
}
