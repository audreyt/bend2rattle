// not Bend: b2r's proof generator substitutes the crate's tags into Bend laws.
import type { Source } from "../book.ts";
import type { CrateModel } from "./effects_core.ts";
import { quote } from "./spec_common.ts";

// The view is pure, but its result is a neutral pair. Keep the call to
// Base folded until the separate resume proof can split that pair.
export function viewStep(
  model: Pick<CrateModel, "fns" | "steps" | "afters" | "typeByCode" | "typeByAnTT">,
  source: Source,
) {
  const entries = model.fns.filter(f => model.steps.has(f.resultAnTT));
  const [fn] = entries;
  if (entries.length !== 1 || !fn || fn.frame || fn.fixed.size || fn.prefix.length ||
      fn.params.length !== 4 || fn.argCodes.length !== 4 || fn.argCodes[2] !== "Num" ||
      fn.liveParamTypes[2] !== "Nat") return;
  const [app, window, , rest] = fn.argCodes.map(c => model.typeByCode.get(c));
  const ctor = app?.variants[0];
  if (app?.bend !== "App<Nat>" || app.variants.length !== 1 || !ctor || ctor.bend !== "App" ||
      ctor.liveFieldAnTTs.length !== 2 || window?.bend !== "Window" || !rest) return;
  const [view, tick] = ctor.liveFieldAnTTs.map(t => model.typeByAnTT.get(t));
  if (!view || !tick || [view, tick, window, rest].some(t => !t.hasHandleCtor || t.localCtors.length)) return;
  const step = model.steps.get(fn.resultAnTT);
  if (!step?.isIO || step.resBend !== "Unit") return;
  const calls = step.actions.filter(a => a.kind === "call_handle" && a.handleAnTT === view.antt);
  const [call] = calls;
  if (calls.length !== 1 || !call?.callIsPure || call.fieldAnTTs.length !== 3 ||
      call.fieldAnTTs[1] !== "ℕ" || !call.afterAnTT) return;
  const after = model.afters.get(call.afterAnTT);
  const frame = after?.constructors[0];
  if (!after || after.stepAnTT !== step.stepAnTT || after.constructors.length !== 1 || !frame) return;
  const pair = model.typeByAnTT.get(after.ansAnTT);
  const tuple = pair?.variants[0];
  if (pair?.variants.length !== 1 || tuple?.bend !== "Tuple" ||
      tuple.liveFieldBends.join() !== "Nat,Image") return;

  // Capture order is not call order. Require a bijection, then check the
  // actual entry equation with independent symbolic ids, not four zeroes.
  const roles = [window, tick, rest];
  const indices = roles.map(t => frame.fieldAnTTs.indexOf(t.antt));
  if (frame.fieldAnTTs.length !== roles.length || indices.includes(-1) ||
      new Set(indices).size !== roles.length) return;
  const inFrameOrder = (xs: string[]) => frame.fieldAnTTs.map((_, i) => xs[indices.indexOf(i)]!);
  const vars = frame.fieldAnTTs.map((_, i) => `hv_${i}`);
  const types = inFrameOrder(roles.map(role => role.bend));
  const [w, t, r] = indices.map(i => vars[i]);
  const body = `view_frame(${vars.join(", ")}, b2r_ans)`;
  const link = `law back_${fn.antt}_1:
  for app: App<Nat>
  for window: Window
  for state: Nat
  for rest: Window -> Nat -> IO(Unit)
  {${fn.bend}(app, window, state, rest) == App.step(Nat, app, window, state, rest) : IO(Unit)}
def back_${fn.antt}_1(app, window, state, rest):
  {==}
`;
  if (source.tryLaw(link)) return;

  const windowId = `M_${window.handleCtorAnTT}{wi}`;
  const tickId = `M_${tick.handleCtorAnTT}{ti}`;
  const restId = `M_${rest.handleCtorAnTT}{ri}`;
  const captures = inFrameOrder([windowId, tickId, restId]);
  const saved = `M_${frame.tag}{${captures.join(", ")}}`;
  const head = `M_${view.handleCtorAnTT}{vi}`;
  // run consumes a reversed application spine; constructor fields are forward.
  const args = [`Ok{${app.code}{}, M_${ctor.antt}{${head}, ${tickId}}}`,
    `Ok{${window.code}{}, ${windowId}}`, "Ok{Num{}, state}", `Ok{${rest.code}{}, ${restId}}`];
  const name = quote(fn.antt);
  const request = `def view_frame(${vars.map((v, i) => `${v}: ${types[i]}`).join(", ")}, b2r_ans: Pair(Nat, Image)) -> IO.OP<Maybe<&1, Unit>>:
  App.draw(Nat, ${w}, b2r_ans, ${t}, ${r})(Maybe<&1, Unit>, v => Emit{Some{v}})

law view_dispatch:
  for view: Nat -> Pair(Nat, Image)
  for tick: List<Event> -> Nat -> IO(Maybe<Nat>)
  for window: Window
  for state: Nat
  for rest: Window -> Nat -> IO(Unit)
  {${fn.bend}(App{view, tick}, window, state, rest)(Maybe<&1, Unit>, v => Emit{Some{v}}) == view_frame(${inFrameOrder(["window", "tick", "rest"]).join(", ")}, view(state)) : IO.OP<Maybe<&1, Unit>>}
def view_dispatch(view, tick, window, state, rest):
  {==}

law view_request:
  for +vi: Nat
  for +ti: Nat
  for +wi: Nat
  for +state: Nat
  for +ri: Nat
  {run(def_eqs(spec(), ${name}), ${name}, [${args.reverse().join(", ")}]) == Ok{${fn.resultCode}{}, M_${call.ctorAnTT}{${head}, state, ${saved}}} : Val}
def view_request(vi, ti, wi, state, ri):
  {==}
`;
  return {
    entry: fn.antt, call, after, body, link, request,
    slot: view.antt, window: window.antt, tick: tick.antt, rest: rest.antt,
    saved, pairTag: tuple.antt, image: tuple.liveFieldAnTTs[1], windowId, tickId, restId,
  };
}
