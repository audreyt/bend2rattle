// not Bend: b2r's proof generator selects a wire layout and emits Bend obligations over run.
import type { Catalog } from "../catalog.ts";
import type { CrateModel } from "./effects_core.ts";
import { FallbackReason, quote } from "./spec_common.ts";
import { storedThreshold, thresholdProofs } from "./stored_threshold.ts";

type Inputs = Pick<CrateModel, "steps" | "frames" | "afters" | "closures" | "fns" | "defsByName" | "typeByAnTT" | "usesBig">;

// One local print stored in a one-field box, bound to a single frame.
// The suffix on Continue is a name collision, not an action or an answer type.
export function storedBind(c: Catalog, m: Inputs) {
  const step = m.steps.get("StepUnit");
  const suspended = step?.actions.find(a => a.kind === "stored");
  if (!step || !suspended) return storedThreshold(c, m);
  const frame = m.frames.get("FramesUnitInUnit");
  const after = m.afters.get("AfterUnitInUnit");
  const io = m.closures.get("IOUnit");
  const bind = [...c.generated].find(([, origin]) => origin === "bind.UnitInUnit")?.[0];
  const maker = m.fns.find(f => f.resultAnTT !== step.stepAnTT);
  const entry = m.fns.find(f => f.resultAnTT === step.stepAnTT);
  const box = maker && m.typeByAnTT.get(maker.resultAnTT);
  const hold = box?.variants[0];
  const print = step.actions.find(a => a.kind === "io_effect");
  const sig = (name: string, args: string) => m.defsByName.get(name)?.sig.join() === `${args},StepUnit`;
  const shape = (name: string, fields: readonly string[]) => {
    const schema = c.data.get(name);
    return schema?.size === fields.length && fields.every((fs, i) => schema.get(`${name}${i}`)?.join() === fs);
  };
  if (m.usesBig || c.specs.guards.size || c.generated.size !== 4 || !bind || !sig(bind, "StepUnit,FramesUnitInUnit") ||
      m.steps.size !== 1 || !step.isIO || step.resBend !== "Unit" || step.resAnTT !== "Unit" ||
      step.actions.length !== 6 || !["EmitUnit", "HaltUnit", "ExitUnit", "ContinueUnitInUnit"].every(t => c.data.get("StepUnit")?.has(t)) ||
      c.data.get("StepUnit")?.get("ContinueUnitInUnit")?.join() !== "Unit,FramesUnitInUnit" ||
      print?.ctorAnTT !== "IOPrintUnit" || print.bendCallee !== "IO.print" || print.fieldAnTTs.join() !== "Text,AfterUnitInUnit" ||
      m.frames.size !== 1 || !frame || !sig(frame.resumeDefName, "FramesUnitInUnit,Unit") || !shape("FramesUnitInUnit", [""]) ||
      m.afters.size !== 1 || !after || after.destructuresAns || !sig(after.resumeDefName, "AfterUnitInUnit,Unit") ||
      !shape("AfterUnitInUnit", ["", "", "FramesUnitInUnit,AfterUnitInUnit", "FramesUnitInUnit,FramesUnitInUnit", "FramesUnitInUnit,AfterUnitInUnit"]) ||
      m.closures.size !== 1 || !io?.isIO || !io.dispatchDefName || !sig(io.dispatchDefName, "IOUnit") ||
      io.hasHandle || io.localCtors.length !== 1 || c.data.get("IOUnit")?.get("IOUnit1")?.join() !== "Text" ||
      m.typeByAnTT.get("Unit")?.elType !== "Unit" || m.typeByAnTT.get("Text")?.elType !== "M_Text" ||
      m.fns.length !== 2 || !maker || !entry || !box?.mirrored || box.variants.length !== 1 ||
      !hold || hold.liveFieldAnTTs.join() !== "IOUnit" || hold.allFields.length !== 1 ||
      m.fns.some(f => f.frame || f.params.length !== 1 || f.liveParamTypes.join() !== "String" || f.argCodes.join() !== "T_Text")) {
    throw new FallbackReason(`unsupported stored IO forwarder ${suspended.ctorAnTT}`);
  }
  const start = io.dispatchDefName, pop = frame.resumeDefName, reply = after.resumeDefName;
  return { kind: "print" as const, bind, start, pop, reply,
    deferred: [bind, start, pop, reply], cases: storedCases, calls: storedCalls(bind, start, pop, reply),
    maker: maker.antt, box: box.antt, hold: hold.antt, entry: entry.antt };
}

type Plan = NonNullable<ReturnType<typeof storedBind>>;

// A nested call has a TC tag, not T_StepUnit. Preserve the operation,
// including its actual answer, until the evaluator can run it under bind.
const storedCases = `
  BindStart{p: M_IOUnit, k: M_FramesUnitInUnit}
  BindFrame{r: M_FramesUnitInUnit, x: Unit, k: M_FramesUnitInUnit}
  BindAfter{a: M_AfterUnitInUnit, x: Unit, k: M_FramesUnitInUnit}`;

function storedCalls(bind: string, start: string, pop: string, reply: string) {
  const capture = (name: string, args: string, tag: string) =>
    `case Con{Ok{TC_${name}{}, MkCall_${name}{${args}}}, Con{Ok{T_FramesUnitInUnit{}, k}, Nil{}}}: Ok{TC_${bind}{}, ${tag}{${args}, k}}`;
  return [capture(start, "p", "BindStart"), capture(pop, "r, x", "BindFrame"), capture(reply, "a, x", "BindAfter")];
}

export function storedProofs(plan: Plan, literals: CrateModel["lits"], fuel: string) {
  if (plan.kind === "threshold") return thresholdProofs(plan, fuel);
  if (literals.length !== 1 || literals[0]?.resAnTT !== "Text") {
    throw new FallbackReason("unsupported stored print frame");
  }
  const literal = literals[0].valExpr;
  const { bind, start, pop, reply, maker, box, hold, entry } = plan;
  const run = (name: string, ...args: string[]) => `run(d_${name}(), ${quote(name)}, [${args.reverse().join(", ")}])`;
  const frame = (v: string) => `Ok{T_FramesUnitInUnit{}, ${v}}`;
  const after = (v: string) => `Ok{T_AfterUnitInUnit{}, ${v}}`;
  const step = (v: string) => `Ok{T_StepUnit{}, ${v}}`;
  const answer = "Ok{T_Unit{}, x}";
  const pending = (v: string) => `Ok{TC_${bind}{}, ${v}}`;
  const resume = run(reply, after("a"), answer);
  const popFrame = run(pop, frame("r"), answer);
  const forward = (v: string) => `stored_finish(${run(bind, v, frame("k"))})`;
  const evaluate = `
# Emit under bind calls the frame. It is not the result of the caller.
def stored_finish(v: Val) -> Val:
  match v:
    case Ok{TC_${pop}{}, MkCall_${pop}{r, x}}: ${popFrame}
    case other: other

def stored_force(fuel: Nat, v: Val) -> Val:
  match fuel v:
    case 0n _: Bad{}
    case 1n+_ Ok{T_StepUnit{}, s}: ${step("s")}
    case 1n+_ Ok{TC_${bind}{}, MkCall_${bind}{s, k}}: ${forward(step("s"))}
    case 1n+_ Ok{TC_${bind}{}, BindStart{p, k}}: ${forward(run(start, "Ok{T_IOUnit{}, p}"))}
    case 1n+_ Ok{TC_${bind}{}, BindFrame{r, x, k}}: ${forward(popFrame)}
    case 1n+f Ok{TC_${bind}{}, BindAfter{a, x, k}}: ${forward(`stored_force(f, ${resume})`)}
    case 1n+_ _: Bad{}
`;
  const decoder = `    case 1n+f Ok{T_StepUnit{}, M_ContinueUnitInUnit2{x, a}}:
      dec_StepUnit(f, ${resume})
    case 1n+f Ok{TC_${reply}{}, MkCall_${reply}{a, x}}:
      dec_StepUnit(f, ${resume})`;

  const laws = [`law sig_match_${bind}:
  {def_sig(spec(), ${quote(bind)}) == Some{antt_sig(SigTy{[T_StepUnit{}, T_FramesUnitInUnit{}], T_StepUnit{}})} : Maybe<&2, List<&2, String>>}
def sig_match_${bind}():
  {==}
law def_eqs_${bind}:
  {def_eqs(spec(), ${quote(bind)}) == d_${bind}() : List<&2, Eq>}
def def_eqs_${bind}():
  {==}
law stored_continue:
  for +f: Nat
  for +x: Unit
  for +a: M_AfterUnitInUnit
  {dec_StepUnit(1n+f, ${step("M_ContinueUnitInUnit2{x, a}")}) == dec_StepUnit(f, ${resume}) : IO.OP<Maybe<&1, Unit>>}
def stored_continue(f, x, a):
  {==}
`];
  // Check the raw transitions as well as mean_make and mean_probe. In
  // particular neither Continue case is visited by the two-print trace.
  const text = "Ok{T_Text{}, t}";
  const program = "M_IOUnit1{t}";
  const edges = [
    ["box", run(maker, text), `Ok{T_${box}{}, M_${hold}{${program}}}`],
    ["table", `name(${quote(maker)}, [${text}])`, run(maker, text)],
    ["enter", run(entry, text), pending(`BindStart{${program}, M_FramesUnitInUnit0{}}`)],
    ["start", run(start, `Ok{T_IOUnit{}, ${program}}`), step("M_IOPrintUnit{t, M_AfterUnitInUnit0{}}")],
    ["pop", run(pop, frame("M_FramesUnitInUnit0{}"), answer), step(`M_IOPrintUnit{${literal}, M_AfterUnitInUnit1{}}`)],
  ];
  for (const [label, input, output] of [
    ["emit", "M_EmitUnit{x}", `Ok{TC_${pop}{}, MkCall_${pop}{k, x}}`],
    ["exit", "M_ExitUnit{n}", step("M_ExitUnit{n}")],
    ["halt", "M_HaltUnit{n, t}", step("M_HaltUnit{n, t}")],
    ["print", "M_IOPrintUnit{t, a}", step("M_IOPrintUnit{t, M_AfterUnitInUnit2{k, a}}")],
    ["frame", "M_ContinueUnitInUnit{x, r}", step("M_ContinueUnitInUnit2{x, M_AfterUnitInUnit3{k, r}}")],
    ["after", "M_ContinueUnitInUnit2{x, a}", step("M_ContinueUnitInUnit2{x, M_AfterUnitInUnit4{k, a}}")],
  ] as const) edges.push([`bind_${label}`, run(bind, step(input), frame("k")), output]);
  const arms: string[] = [];
  for (const [index, fields, output] of [
    [0, "", step("M_EmitUnit{x}")],
    [1, "", step("M_EmitUnit{x}")],
    [2, "k, a", pending("BindAfter{a, x, k}")],
    [3, "k, r", pending("BindFrame{r, x, k}")],
    [4, "k, a", pending("BindAfter{a, x, k}")],
  ] as const) {
    const tag = `AfterUnitInUnit${index}`;
    edges.push([`resume_${index}`, run(reply, after(`M_${tag}{${fields}}`), answer), output]);
    arms.push(`${reply}:${tag}`);
  }
  for (const [label, lhs, rhs] of edges) laws.push(`law stored_${label}:
  for +t: M_Text
  for +n: Nat
  for +x: Unit
  for +k: M_FramesUnitInUnit
  for +r: M_FramesUnitInUnit
  for +a: M_AfterUnitInUnit
  {${lhs} == ${rhs} : Val}
def stored_${label}(t, n, x, k, r, a):
  {==}
`);
  // Keep both slots neutral: splitting both would identify them with the
  // sole frame constructor. State the call order independently of forward.
  const inner = run(pop, frame("inner"), answer);
  const first = "M_FramesUnitInUnit0{}";
  const nested = `M_AfterUnitInUnit4{k, M_AfterUnitInUnit3{r, ${first}}}`;
  const print = `IO.print(dec_Text(${literal}))`;
  laws.push(`law stored_force_frame:
  for +f: Nat
  for +inner: M_FramesUnitInUnit
  for +x: Unit
  for +outer: M_FramesUnitInUnit
  {stored_force(1n+f, ${pending("BindFrame{inner, x, outer}")}) == stored_finish(${run(bind, inner, frame("outer"))}) : Val}
def stored_force_frame(f, inner, x, outer):
  {==}

law stored_frame_print:
  for +f: Nat
  for +x: Unit
  for +k: M_FramesUnitInUnit
  {stored_force(1n+f, ${pending(`BindFrame{${first}, x, k}`)}) == ${step(`M_IOPrintUnit{${literal}, M_AfterUnitInUnit2{k, M_AfterUnitInUnit1{}}}`)} : Val}
def stored_frame_print(f, x, k):
  {==}

law stored_nested_frames:
  for +x: Unit
  for +r: M_FramesUnitInUnit
  for +k: M_FramesUnitInUnit
  {stored_force(2n, ${run(reply, after(nested), answer)}) == ${step(`M_IOPrintUnit{${literal}, M_AfterUnitInUnit2{k, M_AfterUnitInUnit2{r, M_AfterUnitInUnit1{}}}}`)} : Val}
def stored_nested_frames(x, r, k):
  {==}

law stored_nested_print:
  for +x: Unit
  for +r: M_FramesUnitInUnit
  for +k: M_FramesUnitInUnit
  {dec_StepUnit(${fuel}, ${step(`M_ContinueUnitInUnit2{x, ${nested}}`)}) == ${print}(Maybe<&1, Unit>, u => ${print}(Maybe<&1, Unit>, v => ${print}(Maybe<&1, Unit>, w => Emit{Some{w}}))) : IO.OP<Maybe<&1, Unit>>}
def stored_nested_print(x, r, k):
  match r k:
    case ${first} ${first}: {==}
`);
  const bindDecoder = `    case 1n+f Ok{TC_${bind}{}, p}:\n      dec_StepUnit(f, stored_force(${fuel}, Ok{TC_${bind}{}, p}))`;
  return { evaluate, decoder, bindDecoder, step: "StepUnit", laws, arms };
}
