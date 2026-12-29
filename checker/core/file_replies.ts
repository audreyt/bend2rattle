// not Bend: b2r's own TypeScript emits Bend terms for the effects core.
// The reply may contain a File, but Val is Data. Keep the actual File out of
// the table and pass it exactly once, alongside the mirror of the reply.
import type { AfterMeta, CrateModel } from "./effects_core.ts";
import { quote } from "./spec_common.ts";

// Fixed protocols always have at least one tag. Share the same Bend law
// with callers that collect a variable number of tags from the crate.
export function opaqueSlot(tag: string, ...more: string[]): string {
  return opaqueSlots([tag, ...more]);
}

// Slot zero represents an arbitrary opaque handle only if no target equation
// can construct a handle or inspect its index. Check both patterns and bodies,
// including the tags of eliminator arms, against the exact parsed file.
export function opaqueSlots(tags: readonly string[]): string {
  const hidden = (s: string) => tags.length === 1 ? `Bool.not(String.eq(${s}, ${quote(tags[0]!)}))`
    : `Bool.not(str_in(${s}, [${tags.map(t => quote(t)).join(", ")}]))`;
  return `def file_slot_hidden(t: T) -> Bool:
  match t:
    case Nm{s}: ${hidden("s")}
    case Nu{_}: True{}
    case Ap{f, x}: Bool.and(file_slot_hidden(f), file_slot_hidden(x))
    case ApNl{f, x}: Bool.and(file_slot_hidden(f), file_slot_hidden(x))
    case Pa{x}: file_slot_hidden(x)
    case Op{_, x, y}: Bool.and(file_slot_hidden(x), file_slot_hidden(y))
    case Le{_, _, x, y}: Bool.and(file_slot_hidden(x), file_slot_hidden(y))
    case El{x, arms}: Bool.and(file_slot_hidden(x), file_slot_hidden(arms))
    case Ar{c, _, x, r}: Bool.and(${hidden("c")}, Bool.and(file_slot_hidden(x), file_slot_hidden(r)))
    case No{}: True{}

def file_eq_opaque(e: Eq) -> Bool:
  Eq{l, r} = e
  Bool.and(file_slot_hidden(l), file_slot_hidden(r))

def file_def_opaque(d: DefDecl) -> Bool:
  DefDecl{_, _, _, eqs} = d
  List.all(&2, Eq, file_eq_opaque, eqs)

law file_handle_opaque:
  {List.all(&2, DefDecl, file_def_opaque, file_defs(spec())) == True{} : Bool}
def file_handle_opaque():
  {==}
`;
}

export function fileReplies(model: CrateModel, deferred: ReadonlySet<string>) {
  const actions = [...model.steps.values()].flatMap((s) => s.actions);
  const continuation = (callee: string) => {
    const action = actions.find((a) => a.bendCallee === callee);
    const af = action?.afterAnTT && model.afters.get(action.afterAnTT);
    if (!af || af.constructors.length !== 1 || model.steps.get(af.stepAnTT)?.resBend !== "Unit") return;
    return af;
  };
  const write = continuation("File.write");
  const close = continuation("File.close");
  const open = continuation("File.open");
  if (!open || !write || !close || close.ansBend !== "Unit" || write.stepAnTT !== close.stepAnTT ||
    write.constructors[0]?.fieldAnTTs.length !== 0) return;
  const pair = model.typeByAnTT.get(write.ansAnTT);
  const tuple = pair?.variants[0];
  if (pair?.variants.length !== 1 || tuple?.bend !== "Tuple" || tuple.liveFieldAnTTs.length !== 2) return;
  const [handle, status] = tuple.liveFieldAnTTs;
  if (!handle || !status) return;
  const file = model.typeByAnTT.get(handle);
  const result = model.typeByAnTT.get(status);
  const captured = close.constructors[0]?.fieldAnTTs;
  if (file?.kind !== "handle" || file.bend !== "File" || !file.handleCtorAnTT || file.localCtors.length ||
    captured?.length !== 1 || captured[0] !== status) return;
  if (!result?.encName || !result.decName || !result.decEncName) return;
  const done = result.variants.find((v) => v.bend === "Done");
  const fail = result.variants.find((v) => v.bend === "Fail");
  const errorType = fail?.liveFieldAnTTs[0];
  const error = errorType && model.typeByAnTT.get(errorType);
  const errorPair = error && error.variants[0];
  if (!done || !fail || !error || !error.encName || !errorPair || errorPair.bend !== "Tuple") return;
  if (done.liveFieldBends.join() !== "Unit" || errorPair.liveFieldBends.join() !== "U32,String") return;
  const targets = model.fns.filter((f) => deferred.has(f.antt) && f.resultAnTT === write.stepAnTT &&
    f.argCodes.length === 1 && f.argCodes[0] === pair.code);
  const target = targets[0];
  if (!target || targets.length !== 1) return;

  const handleMirror = `M_${file.handleCtorAnTT}{0n}`;
  const statusEnc = result.encName;
  const errorEnc = error.encName;
  const opened = model.typeByAnTT.get(open.ansAnTT);
  const success = opened?.variants.find((v) => v.bend === "Done" && v.liveFieldAnTTs[0] === handle);
  const failure = opened?.variants.find((v) => v.bend === "Fail" && v.liveFieldAnTTs[0] === errorType);
  if (!success || !failure || open.stepAnTT !== write.stepAnTT ||
    open.constructors.some((c) => c.fieldAnTTs.some((ft) => ft !== "Text"))) return;

  // An IO.pass suspended on a neutral Result must stay folded in the
  // continuation. Read the Done branch from the actual resume equation.
  // The meaning proof below also runs its Fail branch, not just that hint.
  function pass(af: AfterMeta) {
    if (af === open && success) return { tag: success.antt, type: "File", input: "b2r_ans" };
    if (af === close && done) return { tag: done.antt, type: "Unit", input: "af_0" };
  }

  // The left side of mean_resume, evaluated on *every* source answer.
  // There is only one slot and no handle in the continuation's captures.
  function evaluator(af: AfterMeta, fuel: string) {
    const name = `run_${af.resumeDefName}`;
    const run = (answer: string, slot: string) =>
      `dec_${af.stepAnTT}(${fuel}, run(d_${af.resumeDefName}(), ${quote(af.resumeDefName)}, ` +
      `[Ok{T_${af.ansAnTT}{}, ${answer}}, Ok{T_${af.afterAnTT}{}, next}]), ${slot})`;
    const head = `def ${name}(next: M_${af.afterAnTT}, ans: ${af.ansBend}) -> IO.OP<Maybe<&1, Unit>>:\n  match ans:`;
    if (af === open && success && failure) {
      return `${head}
    case Fail{err}: ${run(`M_${failure.antt}{${errorEnc}(err)}`, "None{}")}
    case Done{f}: ${run(`M_${success.antt}{${handleMirror}}`, "Some{f}")}\n`;
    }
    if (af === write && tuple) {
      return `${head}
    case Tuple{f, r}: ${run(`M_${tuple.antt}{${handleMirror}, ${statusEnc}(r)}`, "Some{f}")}\n`;
    }
  }

  return {
    open, write, close, pass, evaluator, target: target.antt, opacity: opaqueSlot(file.handleCtorAnTT),
    handle, handleMirror, tuple: tuple.antt, statusDecoder: result.decName, statusLaw: result.decEncName,
    // Close keeps the write status in its state. Split that mirror, not
    // the Unit reply; error payloads here are already encoded.
    closeProof: `  match fv_0:
    case M_${fail.antt}{M_${errorPair.antt}{_, _}}: {==}
    case M_${done.antt}{_}: {==}`,
  };
}
