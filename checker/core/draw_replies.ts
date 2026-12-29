// not Bend: b2r's proof generator assembles Bend motives and laws from the crate's tags.
import type { AfterMeta, CrateModel } from "./effects_core.ts";
import { quote } from "./spec_common.ts";
import type { viewStep } from "./view_step.ts";

// Recognize the protocol by its actions and capture types, not by the
// caller's name, binder order, or generated continuation numbers. The
// proposed continuations still have to agree with run on *every* reply.
export function drawReplies(
  model: Pick<CrateModel, "steps" | "afters" | "closures" | "typeByAnTT">,
  view?: ReturnType<typeof viewStep>,
) {
  if (model.steps.size !== 1 || model.afters.size !== (view ? 4 : 3) || model.closures.size !== (view ? 3 : 2)) return;
  const [step] = model.steps.values();
  if (!step?.isIO || step.resBend !== "Unit") return;
  const frame = step.actions.find(a => a.bendCallee === "Window.frame");
  const close = step.actions.find(a => a.bendCallee === "Window.close");
  const tick = step.actions.find(a => a.kind === "call_handle" && a.callArgBends?.[0] === "List<&1, Event>");
  const rest = step.actions.find(a => a.kind === "call_handle" && a.callArgBends?.[0] === "Window");
  if (!frame?.afterAnTT || !tick?.afterAnTT || !rest?.afterAnTT || close?.afterAnTT !== rest.afterAnTT ||
      !tick.handleAnTT || !rest.handleAnTT || tick.callIsPure || rest.callIsPure) return;
  const state = tick.callArgBends?.[1];
  if ((state !== "Nat" && state !== "Bool") || tick.callArgBends?.length !== 2 ||
      rest.callArgBends?.length !== 2 || rest.callArgBends[1] !== state ||
      tick.callResultBend !== `Maybe<&1, ${state}>` || rest.callResultBend !== "Unit") return;
  const shown = model.afters.get(frame.afterAnTT);
  const next = model.afters.get(tick.afterAnTT);
  const end = model.afters.get(rest.afterAnTT);
  if (!shown || !next || next.ansBend !== tick.callResultBend || end?.ansBend !== "Unit" ||
      new Set([shown, next, end]).size !== 3 || shown.constructors.length !== 1 ||
      next.constructors.length !== 1 || end.constructors.some(c => c.fieldAnTTs.length)) return;

  const pair = model.typeByAnTT.get(shown.ansAnTT);
  const tuple = pair?.variants[0];
  if (pair?.variants.length !== 1 || tuple?.bend !== "Tuple" || tuple.liveFieldAnTTs.length !== 2) return;
  const [handle, data] = tuple.liveFieldAnTTs;
  if (!handle || !data || frame.fieldAnTTs[0] !== handle) return;
  const window = model.typeByAnTT.get(handle);
  const payload = model.typeByAnTT.get(data);
  const tickFn = model.closures.get(tick.handleAnTT);
  const restFn = model.closures.get(rest.handleAnTT);
  const fields = payload?.variants[0]?.liveFieldBends;
  if (window?.kind !== "handle" || window.bend !== "Window" || !window.handleCtorAnTT ||
      !tickFn?.handleCtor || !restFn?.handleCtor || tickFn.localCtors.length || restFn.localCtors.length ||
      !payload?.encName || !payload.decEncName ||
      payload.variants.length !== 1 || payload.variants[0]?.bend !== "Tuple" ||
      fields?.length !== 2 || fields[0] !== "Image" || fields[1] !== "List<&1, Event>") return;

  const frameFields = shown.constructors[0]!.fieldAnTTs;
  const tickFields = next.constructors[0]!.fieldAnTTs;
  const tickAt = frameFields.indexOf(tick.handleAnTT);
  const stateAt = frameFields.indexOf(state === "Nat" ? "ℕ" : "Bool");
  const restAt = frameFields.indexOf(rest.handleAnTT);
  const returnedAt = tickFields.indexOf(handle);
  const againAt = tickFields.indexOf(rest.handleAnTT);
  if (frameFields.length !== 3 || tickFields.length !== 2 ||
      [tickAt, stateAt, restAt, returnedAt, againAt].some(i => i < 0)) return;

  const slots = [handle, tick.handleAnTT, rest.handleAnTT];
  let requests = "";
  if (view) {
    // The fourth slot belongs only to the pure request. The three values
    // saved by view_request must be exactly the draw protocol's live roles.
    const emit = step.actions.find(a => a.kind === "emit");
    const viewFn = model.closures.get(view.slot);
    const image = model.typeByAnTT.get(frame.fieldAnTTs[1]!);
    const events = model.typeByAnTT.get(tick.fieldAnTTs[1]!);
    const inner = payload.variants[0]!;
    const maybe = model.typeByAnTT.get(next.ansAnTT);
    const none = maybe?.variants.find(v => v.bend === "None");
    const some = maybe?.variants.find(v => v.bend === "Some");
    const [closed, called = closed] = end.constructors;
    if (state !== "Nat" || !emit || !close || !closed || !called || end.constructors.length > 2 ||
        !maybe?.mirrored || !none || !some || !viewFn?.handleCtor || viewFn.localCtors.length ||
        view.window !== handle || view.tick !== tick.handleAnTT || view.rest !== rest.handleAnTT ||
        slots.includes(view.slot) || [shown, next, end].includes(view.after) ||
        [shown, next, end].some(af => af.stepAnTT !== step.stepAnTT) ||
        !image || !events || view.image !== image.antt ||
        inner.liveFieldAnTTs[0] !== image.antt || inner.liveFieldAnTTs[1] !== events.antt ||
        step.actions.some(a => a.kind !== "halt" && a.kind !== "exit" &&
          ![emit, close, rest, tick, frame, view.call].includes(a))) return;
    slots.push(view.slot);

    // Check the raw machine *before* the affine decoder uses canonical
    // per-type slot zero. Each resume starts at the preceding request's
    // captures, but its reply is fresh (in particular returned is not wi).
    const run = (af: AfterMeta, saved: string, reply: string) =>
      `run(d_${af.resumeDefName}(), ${quote(af.resumeDefName)}, [Ok{T_${af.ansAnTT}{}, ${reply}}, Ok{T_${af.afterAnTT}{}, ${saved}}])`;
    const shownArgs: string[] = [];
    shownArgs[tickAt] = view.tickId;
    shownArgs[restAt] = view.restId;
    shownArgs[stateAt] = "state";
    const shownState = `M_${shown.constructors[0]!.tag}{${shownArgs.join(", ")}}`;
    const returned = `M_${window.handleCtorAnTT}{returned}`;
    const nextArgs: string[] = [];
    nextArgs[returnedAt] = returned;
    nextArgs[againAt] = view.restId;
    const nextState = `M_${next.constructors[0]!.tag}{${nextArgs.join(", ")}}`;
    const frameReply = `M_${tuple.antt}{${returned}, M_${inner.antt}{image, events}}`;
    const action = (tag: string, ...args: string[]) => `Ok{T_${step.stepAnTT}{}, M_${tag}{${args.join(", ")}}}`;
    requests = `law step_frame_request:
  for +wi: Nat
  for +ti: Nat
  for +ri: Nat
  for +state: Nat
  for +image: ${image.elType}
  {${run(view.after, view.saved, `M_${view.pairTag}{state, image}`)} == ${action(frame.ctorAnTT, view.windowId, "image", shownState)} : Val}
def step_frame_request(wi, ti, ri, state, image):
  {==}

law step_tick_request:
  for +ti: Nat
  for +ri: Nat
  for +state: Nat
  for +returned: Nat
  for +image: ${image.elType}
  for +events: ${events.elType}
  {${run(shown, shownState, frameReply)} == ${action(tick.ctorAnTT, view.tickId, "events", "state", nextState)} : Val}
def step_tick_request(ti, ri, state, returned, image, events):
  {==}

law step_close_request:
  for +ri: Nat
  for +returned: Nat
  {${run(next, nextState, `M_${none.antt}{}`)} == ${action(close.ctorAnTT, returned, `M_${closed.tag}{}`)} : Val}
def step_close_request(ri, returned):
  {==}

law step_rest_request:
  for +ri: Nat
  for +returned: Nat
  for +state: Nat
  {${run(next, nextState, `M_${some.antt}{state}`)} == ${action(rest.ctorAnTT, view.restId, returned, "state", `M_${called.tag}{}`)} : Val}
def step_rest_request(ri, returned, state):
  {==}

law step_unit_reply:
  for +saved: M_${end.afterAnTT}
  for +reply: Unit
  {${run(end, "saved", "reply")} == ${action(emit.ctorAnTT, "reply")} : Val}
def step_unit_reply(saved, reply):
  match saved:
${end.constructors.map(c => `    case M_${c.tag}{}: {==}`).join("\n")}
`;
  }

  return {
    shown, next, handle, slots, requests,
    mirror: `M_${tuple.antt}{M_${window.handleCtorAnTT}{0n}, ${payload.encName}(reply_payload)}`,
    payloadLaw: payload.decEncName,
    body(af: AfterMeta) {
      // Keep the neutral matches folded under the IO binder. No function
      // extensionality: the two per-answer laws below must prove these choices.
      const run = "(Maybe<&1, Unit>, v => Emit{Some{v}})";
      if (af === shown) return `App.turn(${state}, b2r_ans, hv_${tickAt}, fv${stateAt}, hv_${restAt})${run}`;
      if (af === next) return `App.next(${state}, hv_${returnedAt}, hv_${againAt}, b2r_ans)${run}`;
      if (view && af === end) return "Emit{Some{b2r_ans}}";
    },
  };
}
