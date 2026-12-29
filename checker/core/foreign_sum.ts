// not Bend: b2r's TypeScript proof emitter. Bend checks the source and all three run equations.
import type { Catalog } from "../catalog.ts";
import type { CrateModel } from "./effects_core.ts";
import { quote } from "./spec_common.ts";

const result = "Maybe<&1, U32>";
const op = `IO.OP<${result}>`;

// Select at the wrap gate so unrelated programs keep their original diagnostic.
// The two actions can have the same stem. Never infer their order from the
// suffix or the order of declarations. Try the two source equations instead.
export function foreignSumSource(c: Catalog, resume: string) {
  if (c.effects.size !== 2 || c.functions.size !== 1 || c.generated.size !== 1 ||
      !c.generated.get(resume)?.startsWith("resume.")) return;
  const [fn] = c.functions.values();
  const sig = c.specs.defs.get(resume)?.types;
  if (!fn || fn.params.length || fn.prefix.length || fn.frame || !sig || sig.length !== 3 ||
      sig[1] !== "ℕ" || sig[2] !== fn.def.types.at(-1)) return;

  const requests = [...c.effects].map(([tag, key]) => ({ tag, callee: c.source.name(key) }));
  for (const first of requests) {
    const second = requests.find(a => a.callee !== first.callee);
    if (!second) continue;
    const secondCall = `${second.callee}()`;
    const trace = `${first.callee}()(${result}, a => ${secondCall}(${result}, b => Emit{Some{U32.add(a, b)}}))`;
    const sourceLaw = `law foreign_sum_source:
  {${fn.callee}()(${result}, v => Emit{Some{v}}) == ${trace} : ${op}}
def foreign_sum_source():
  {==}
`;
    if (!c.source.tryLaw(sourceLaw)) {
      return { entry: fn.def.name, resume, first: first.tag, second: second.tag, secondCall, sourceLaw };
    }
  }
}

export type ForeignTrace = NonNullable<ReturnType<typeof foreignSumSource>>;

// Both foreign tags must resolve as nullary U32 requests on the same After.
export function foreignSum(m: CrateModel, trace: ForeignTrace) {
  const [fn] = m.fns;
  const [af] = m.afters.values();
  if (!fn || m.fns.length !== 1 || fn.antt !== trace.entry ||
      !af || m.afters.size !== 1 || af.resumeDefName !== trace.resume || af.destructuresAns ||
      af.ansBend !== "U32" || af.ansAnTT !== "ℕ" || af.constructors.length !== 2 ||
      m.frames.size || m.closures.size || m.thenHelpers.length || m.lits.length ||
      m.types.some(t => t.hasHandleCtor) || m.hasHidden) return;

  const empty = af.constructors.find(k => !k.fieldAnTTs.length);
  const saved = af.constructors.find(k => k.fieldAnTTs.length === 1 && k.fieldAnTTs[0] === "ℕ");
  const step = m.steps.get(af.stepAnTT);
  if (!empty || !saved || !step || m.steps.size !== 1 || !step.isIO ||
      fn.resultAnTT !== af.stepAnTT || step.resBend !== "U32" || step.resAnTT !== "ℕ") return;
  const emit = step.actions.find(a => a.kind === "emit");
  const requests = step.actions.filter(a => a.kind === "io_effect");
  if (!emit || requests.length !== 2 ||
      requests.some(a => (a.ctorAnTT !== trace.first && a.ctorAnTT !== trace.second) ||
        !a.bendCallee || a.answerBend !== "U32" || a.fieldAnTTs.length !== 1 ||
        a.fixedTypeArgs?.length || a.afterAnTT !== af.afterAnTT)) return;

  return {
    ...trace, step: af.stepAnTT, after: af.afterAnTT,
    empty: empty.tag, saved: saved.tag, emit: emit.ctorAnTT,
  };
}

export type ForeignSum = NonNullable<ReturnType<typeof foreignSum>>;

// No rewriting under a foreign lambda: decode each reachable suspension
// separately, then prove its meaning pointwise, as for a destructured answer.
export function sumDecoder(s: ForeignSum): string {
  return `def dec_${s.after}(next: M_${s.after}, ans: U32) -> ${op}:
  match next:
    case M_${s.empty}{}:
      ${s.secondCall}(${result}, b => Emit{Some{U32.add(ans, b)}})
    case M_${s.saved}{x}:
      Emit{Some{U32.add(B.u32_from_bin(x), ans)}}
`;
}

export function sumProofs(s: ForeignSum, fuel: string): string {
  const empty = `M_${s.empty}{}`;
  const saved = `M_${s.saved}{B.u32_to_bin(a)}`;
  const value = (tag: string, field: string) => `Ok{T_${s.step}{}, M_${tag}{${field}}}`;
  const resume = (state: string, answer: string) =>
    `run(d_${s.resume}(), ${quote(s.resume)}, [Ok{Big{}, B.u32_to_bin(${answer})}, Ok{T_${s.after}{}, ${state}}])`;
  const decode = (v: string) => `dec_${s.step}(${fuel}, ${v})`;
  const next = resume(empty, "a");
  const last = resume(saved, "b");
  const sum = value(s.emit, "B.u32_to_bin(U32.add(a, b))");

  // The raw equalities are essential: the saved field is quantified over
  // encoded U32s, not arbitrary binary naturals, and decoding alone could
  // conceal an unwrapped sum or a changed suspension with the same meaning.
  return `${s.sourceLaw}
law foreign_sum_start:
  {run(d_${s.entry}(), ${quote(s.entry)}, Nil{}) == ${value(s.first, empty)} : Val}
def foreign_sum_start():
  {==}

law foreign_sum_save:
  for +a: U32
  {${next} == ${value(s.second, saved)} : Val}
def foreign_sum_save(a):
  {==}

law foreign_sum_emit:
  for +a: U32
  for +b: U32
  {${sum} == ${last} : Val}
def foreign_sum_emit(a, b):
  %UL.u32_add_bin(a, b) : {${sum} == ${value(s.emit, "_")} : Val}
  {==}

law mean_${s.resume}_${s.empty}:
  for +a: U32
  {${decode(next)} == dec_${s.after}(${empty}, a) : ${op}}
def mean_${s.resume}_${s.empty}(a):
  %UL.u32_from_to_bin(a) : {${decode(next)} == dec_${s.after}(${empty}, _) : ${op}}
  {==}

law mean_${s.resume}_${s.saved}:
  for +a: U32
  for +b: U32
  {${decode(last)} == dec_${s.after}(${saved}, b) : ${op}}
def mean_${s.resume}_${s.saved}(a, b):
  %foreign_sum_emit(a, b) : {${decode("_")} == dec_${s.after}(${saved}, b) : ${op}}
  %sym(U32, B.u32_from_bin(B.u32_to_bin(a)), a, UL.u32_from_to_bin(a)) : {${decode(sum)} == Emit{Some{U32.add(_, b)}} : ${op}}
  %UL.u32_from_to_bin(U32.add(a, b)) : {${decode(sum)} == Emit{Some{_}} : ${op}}
  {==}
`;
}
