// not Bend: select the two decoder obligations for the existing Bend effects proof generator.
import type { CrateModel, StepActionMeta } from "./effects_core.ts";
import { quote } from "./spec_common.ts";

// Slot zero represents any channel only while no equation can observe or
// manufacture its number. Check patterns and unused terms as well as results.
function opacity(tag: string): string {
  return `def channel_hidden(t: T) -> Bool:
  match t:
    case Nm{s}: Bool.not(String.eq(s, ${quote(tag)}))
    case Nu{_}: True{}
    case Ap{f, x}: Bool.and(channel_hidden(f), channel_hidden(x))
    case ApNl{f, x}: Bool.and(channel_hidden(f), channel_hidden(x))
    case Pa{x}: channel_hidden(x)
    case Op{_, x, y}: Bool.and(channel_hidden(x), channel_hidden(y))
    case Le{_, _, x, y}: Bool.and(channel_hidden(x), channel_hidden(y))
    case El{x, arms}: Bool.and(channel_hidden(x), channel_hidden(arms))
    case Ar{c, _, x, r}: Bool.and(Bool.not(String.eq(c, ${quote(tag)})), Bool.and(channel_hidden(x), channel_hidden(r)))
    case No{}: True{}

def channel_eq(e: Eq) -> Bool:
  Eq{l, r} = e
  Bool.and(channel_hidden(l), channel_hidden(r))

def channel_def(d: DefDecl) -> Bool:
  DefDecl{_, _, _, eqs} = d
  List.all(&2, Eq, channel_eq, eqs)

law channel_opaque:
  {List.all(&2, DefDecl, channel_def, file_defs(spec())) == True{} : Bool}
def channel_opaque():
  {==}
`;
}

// Both direct joins and joins after a spawn require the same receive decoder.
// A spawn can have additional Unit continuations; only the direct join has
// a separate decoder for the entire Unit type.
export function natJoinParts(model: CrateModel) {
  if (model.frames.size || model.thenHelpers.length) return;
  const handles = model.types.filter(t => t.kind === "handle");
  const [channel] = handles;
  if (handles.length !== 1 || channel?.bend !== "Chan(Nat)" || !channel.isDataHandle || !channel.handleCtorAnTT) return;
  const requests = [...model.steps.values()].flatMap(s => s.actions.filter(a => a.kind === "io_effect"));
  const only = (name: string) => {
    const found = requests.filter(a => a.bendCallee === name);
    return found.length === 1 ? found[0] : undefined;
  };
  const recv = only("Chan.recv"), close = only("Chan.close");
  if (!recv || !close || recv.stepAnTT !== close.stepAnTT) return;
  const step = model.steps.get(recv.stepAnTT);
  if (!step?.isIO || step.resBend !== "Nat" || step.resAnTT !== "ℕ") return;
  const continuation = (action: StepActionMeta) => {
    if (!action.afterAnTT || action.fieldAnTTs[0] !== channel.antt || action.fixedTypeArgs?.[0] !== "Nat") return;
    const after = model.afters.get(action.afterAnTT);
    return after?.stepAnTT === action.stepAnTT ? after : undefined;
  };
  const receive = continuation(recv), unit = continuation(close);
  const state = receive?.constructors[0];
  if (receive?.ansBend !== "Maybe<&1, Nat>" || receive.constructors.length !== 1 ||
      !state || state.fieldAnTTs.length !== 1 || state.fieldAnTTs[0] !== channel.antt || unit?.ansBend !== "Unit") return;
  const reply = model.typeByAnTT.get(receive.ansAnTT);
  if (reply?.kind !== "std" || reply.bend !== receive.ansBend || reply.variants.length !== 2) return;
  return { channel, step, recv, close, receive, unit, reply, state, only, requests, opacity: opacity(channel.handleCtorAnTT) };
}

export function planNatJoin(model: CrateModel) {
  const [fn] = model.fns;
  if (model.fns.length !== 1 || !fn || fn.params.length !== 1 ||
      fn.liveParamTypes[0] !== "Chan(Nat)" || fn.catFn.result !== "IO(Nat)" ||
      model.steps.size !== 1 || model.afters.size !== 2 || model.closures.size) return;
  const parts = natJoinParts(model);
  if (!parts || parts.step.stepAnTT !== fn.resultAnTT || parts.channel.antt !== fn.catFn.def.types[0] ||
      parts.requests.length !== 2 || parts.unit.constructors.length !== 1) return;
  const fields = parts.unit.constructors[0]?.fieldAnTTs;
  if (fields?.length !== 1 || fields[0] !== "ℕ") return;
  return { receive: parts.receive, close: parts.unit, opacity: parts.opacity };
}
