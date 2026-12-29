// not Bend: b2r's effects-core generator binds the crate's names to Bend proof obligations.
import type { Source } from "../book.ts";
import type { CrateModel } from "./effects_core.ts";
import { quote } from "./spec_common.ts";

/**
 * One pure left fold over external callbacks. A finite tuple of handle
 * slots cannot decode its recursive tail. Keep the affine list on the
 * Bend side and a spine of identities on the target side instead.
 */
export function callbackListProof(model: CrateModel, source: Source, deferred: ReadonlySet<string>) {
  const [fn] = model.fns;
  if (!fn || model.fns.length !== 1 || !deferred.has(fn.antt) || deferred.size !== 1 ||
      fn.frame || fn.fixed.size || fn.prefix.length || fn.params.length !== 2 ||
      fn.liveParamTypes[1] !== "Nat" || fn.resultBend !== "Nat" ||
      model.frames.size || model.thenHelpers.length || model.steps.size !== 1 ||
      model.afters.size !== 1 || model.closures.size !== 1) return;

  const list = model.typeByCode.get(fn.argCodes[0] ?? "");
  if (list?.kind !== "std" || !list.mirrored || !list.bend.startsWith("List<") ||
      list.variants.length !== 2) return;
  const nil = list.variants.find(v => v.bend === "Nil");
  const cons = list.variants.find(v => v.bend === "Con");
  if (!nil || !cons || cons.liveFieldAnTTs[1] !== list.antt) return;
  const cb = model.closures.get(cons.liveFieldAnTTs[0] ?? "");
  if (!cb?.handleCtor || cb.isIO || cb.localCtors.length || cb.dispatchDefName) return;

  const step = model.steps.get(fn.resultAnTT);
  if (!step || step.isIO || step.resAnTT !== "ℕ") return;
  const emit = step.actions.find(a => a.kind === "emit");
  const calls = step.actions.filter(a => a.kind === "call_handle");
  const [call] = calls;
  if (!emit || calls.length !== 1 || !call?.callIsPure || call.handleAnTT !== cb.antt ||
      call.fieldAnTTs.length !== 3 || call.fieldAnTTs[1] !== "ℕ" || !call.afterAnTT) return;
  const after = model.afters.get(call.afterAnTT);
  const capture = after?.constructors[0];
  if (!after || after.stepAnTT !== step.stepAnTT || after.ansAnTT !== "ℕ" ||
      after.constructors.length !== 1 || !capture || capture.fieldAnTTs.length !== 1 ||
      capture.fieldAnTTs[0] !== list.antt) return;

  // Select the induction scheme by a source equation, not a name or
  // candidate RHS. Other recurrences retain the ordinary fallback.
  const fs = "List<&1, Nat -> Nat>";
  if (source.tryLaw(`law cb_fold_step:
  for f: Nat -> Nat
  for rest: ${fs}
  for n: Nat
  {${fn.bend}(Con{f, rest}, n) == ${fn.bend}(rest, f(n)) : Nat}
def cb_fold_step(f, rest, n):
  {==}
`)) return;

  const entry = fn.antt;
  const resume = after.resumeDefName;
  const invoke = (xs: string, n: string) =>
    `run(d_${entry}(), ${quote(entry)}, [Ok{Num{}, ${n}}, Ok{${list.code}{}, ${xs}}])`;
  const reply = (next: string, n: string) =>
    `run(d_${resume}(), ${quote(resume)}, [Ok{Num{}, ${n}}, Ok{T_${after.afterAnTT}{}, ${next}}])`;
  const head = `M_${cb.handleCtor}{i}`;
  const state = `M_${capture.tag}{tail}`;
  const text = `
# The callback can only be supplied positionally because these laws
# independently pin its identity, the captured tail and the recursive call.
law cb_request:
  for +i: Nat
  for +tail: ${list.elType}
  for +n: Nat
  {${invoke(`M_${cons.antt}{${head}, tail}`, "n")} == Ok{${fn.resultCode}{}, M_${call.ctorAnTT}{${head}, n, ${state}}} : Val}
def cb_request(i, tail, n):
  {==}

law mean_${resume}:
  for +tail: ${list.elType}
  for +answer: Nat
  {${reply(state, "answer")} == Ok{TC_${entry}{}, MkCall_${entry}{tail, answer}} : Val}
def mean_${resume}(tail, answer):
  {==}

def cb_ids(fs: ${fs}, +i: Nat) -> ${list.elType}:
  match fs:
    case Nil{}: M_${nil.antt}{}
    case Con{_, rest}: M_${cons.antt}{${head}, cb_ids(rest, 1n+i)}

def cb_result(v: Val) -> Maybe<&1, Nat>:
  match v:
    case Ok{${fn.resultCode}{}, M_${emit.ctorAnTT}{n}}: Some{n}
    case _: None{}

def cb_reply(v: Val, f: Nat -> Nat) -> Val:
  match v:
    case Ok{${fn.resultCode}{}, M_${call.ctorAnTT}{_, x, next}}:
      ${reply("next", "f(x)")}
    case _: Bad{}

def cb_enter(v: Val) -> Val:
  match v:
    case Ok{TC_${entry}{}, MkCall_${entry}{tail, n}}:
      ${invoke("tail", "n")}
    case _: Bad{}

def cb_drive(fs: ${fs}, v: Val) -> Maybe<&1, Nat>:
  match fs:
    case Nil{}: cb_result(v)
    case Con{f, rest}: cb_drive(rest, cb_enter(cb_reply(v, f)))

law mean_${entry}:
  for fs: ${fs}
  for +i: Nat
  for n: Nat
  {cb_drive(fs, ${invoke("cb_ids(fs, i)", "n")}) == Some{${fn.bend}(fs, n)} : Maybe<&1, Nat>}
def mean_${entry}(fs, i, n):
  match fs:
    case Nil{}: {==}
    case Con{f, rest}: mean_${entry}(rest, 1n+i, f(n))
`;
  return { step: step.stepAnTT, fn: entry, text };
}
