// not Bend: assemble additional Bend obligations over the effects core's existing crate table.
import type { Source } from "../book.ts";
import type { CrateModel } from "./effects_core.ts";
import { FallbackReason, quote } from "./spec_common.ts";

type WindowModel = Pick<CrateModel, "fns" | "typeByAnTT" | "closures" | "steps" | "afters" | "frames">;

// Only the direct application to the three parameters, not a loop, a wrapper
// around the callback, or another program with the same signature.
function forwardsToNext(source: Source, key: string): boolean {
  const decl = source.book.tlds[key];
  if (decl?.$ !== "Def" || !decl.v || decl.u || decl.i) return false;
  let body = source.bend.term_lower(decl.v);
  for (let i = 0; i < 3; i++) {
    if (body.$ !== "Lam") return false;
    body = body.f;
  }
  for (let i = 2; i >= 0; i--) {
    if (body.$ !== "App" || body.x.$ !== "Var" || body.x.i !== i) return false;
    body = body.f;
  }
  return body.$ === "App" && body.f.$ === "Ref" && body.f.k === "App.next" &&
    (body.x.$ === "ADT" || body.x.$ === "Ref") && body.x.k === "Nat";
}

// The ordinary mean_* proof supplies arbitrary Bend handles in numbered
// slots. Also prove the raw request for arbitrary numbers, before decoding,
// and that every terminal tag emits exactly the answer. No host is run.
export function windowStepProofs(source: Source, model: WindowModel): string[] {
  const fallback = new FallbackReason("App/Window multi-step UI continuation");
  const [fn] = model.fns;
  if (!fn || model.fns.length !== 1 || fn.params.length !== 3 || fn.liveParamTypes.length !== 3 ||
      fn.liveParamTypes[0] !== "Window" || fn.liveParamTypes[2] !== "Maybe<&1, Nat>" ||
      fn.resultBend !== "IO(Unit)" || !forwardsToNext(source, fn.catFn.key) ||
      model.closures.size !== 1 || model.steps.size !== 1 || model.afters.size !== 1 || model.frames.size) {
    throw fallback;
  }
  const [window, callback, state] = fn.catFn.def.types;
  const cb = callback && model.closures.get(callback);
  const maybe = state && model.typeByAnTT.get(state);
  const step = model.steps.get(fn.resultAnTT);
  if (window !== "Window" || !cb || !cb.handleCtor || cb.localCtors.length || cb.dispatchDefName ||
      cb.argBends.join() !== "Window,Nat" || cb.retBend !== "IO(Unit)" ||
      !maybe || !maybe.encName || !step?.isIO || step.resAnTT !== "Unit") throw fallback;

  const [after] = model.afters.values();
  const emit = step.actions.find(a => a.kind === "emit");
  const close = step.actions.find(a => a.kind === "io_effect" && a.bendCallee === "Window.close");
  const call = step.actions.find(a => a.kind === "call_handle" && a.handleAnTT === callback);
  if (!after || after.stepAnTT !== step.stepAnTT || after.ansAnTT !== "Unit" || after.destructuresAns ||
      after.constructors.length > 2 || after.constructors.some(c => c.fieldAnTTs.length) ||
      !emit || !close || !call || close.fieldAnTTs.join() !== `Window,${after.afterAnTT}` || call.callIsPure ||
      call.fieldAnTTs.join() !== `${callback},Window,ℕ,${after.afterAnTT}` ||
      step.actions.some(a => a !== emit && a !== close && a !== call && a.kind !== "halt" && a.kind !== "exit")) {
    throw fallback;
  }

  // The two sites may share a tail, or have distinct tags in None/Some order.
  const [closeEnd, callEnd = closeEnd] = after.constructors;
  if (!closeEnd || !callEnd) throw fallback;
  const w = "M_WindowHandle{wid}";
  const f = `M_${cb.handleCtor}{fid}`;
  const run = (value: string) =>
    `run(d_${fn.antt}(), ${quote(fn.antt)}, [Ok{${maybe.code}{}, ${maybe.encName}(${value})}, Ok{T_${callback}{}, ${f}}, Ok{T_Window{}, ${w}}])`;
  const resume = after.resumeDefName;
  const cases = after.constructors.map(c => `    case M_${c.tag}{}: {==}`).join("\n");
  return [`law window_close_${fn.antt}:
  for +wid: Nat
  for +fid: Nat
  {${run("None{}")} == Ok{${fn.resultCode}{}, M_${close.ctorAnTT}{${w}, M_${closeEnd.tag}{}}} : Val}
def window_close_${fn.antt}(wid, fid):
  {==}

law window_call_${fn.antt}:
  for +wid: Nat
  for +fid: Nat
  for +n: Nat
  {${run("Some{n}")} == Ok{${fn.resultCode}{}, M_${call.ctorAnTT}{${f}, ${w}, n, M_${callEnd.tag}{}}} : Val}
def window_call_${fn.antt}(wid, fid, n):
  {==}

law window_reply_${fn.antt}:
  for +next: M_${after.afterAnTT}
  for +reply: Unit
  {run(d_${resume}(), ${quote(resume)}, [Ok{T_Unit{}, reply}, Ok{T_${after.afterAnTT}{}, next}]) == Ok{${fn.resultCode}{}, M_${emit.ctorAnTT}{reply}} : Val}
def window_reply_${fn.antt}(next, reply):
  match next:
${cases}
`];
}
