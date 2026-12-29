// not Bend: b2r's proof generator connects the crate's dispatch names to Bend laws over run.
import type { Catalog } from "../catalog.ts";
import type { CrateModel } from "./effects_core.ts";
import { quote } from "./spec_common.ts";

type Inputs = Pick<CrateModel, "steps" | "frames" | "afters" | "closures" | "fns" | "defsByName" | "typeByAnTT" | "usesBig">;

// Unlike a recursive worker this frame has no tail. Each outer request
// stores the frame AND the inner continuation for that particular reply.
export function storedThreshold(c: Catalog, m: Inputs) {
  const frame = m.frames.get("FramesNatInBool");
  if (!frame || m.frames.size !== 1 || m.steps.size !== 2 || m.afters.size !== 4 ||
      m.closures.size !== 1 || m.usesBig || c.specs.guards.size || c.generated.size !== 7) return;
  const single = (name: string, fields: string, tag = `${name}0`) => {
    const schema = c.data.get(name);
    return schema?.size === 1 && schema.get(tag)?.join() === fields;
  };
  const sig = (name: string, types: string) => m.defsByName.get(name)?.sig.join() === types;
  const bind = [...c.generated].find(([, origin]) => origin === "bind.NatInBool")?.[0];
  const io = m.closures.get("IONat");
  const start = io?.dispatchDefName;
  const pop = frame.resumeDefName;
  if (!bind || !sig(bind, "StepNat,FramesNatInBool,StepBool") ||
      !sig(pop, "FramesNatInBool,ℕ,StepBool") || frame.ansBend !== "Nat" || !single(frame.framesAnTT, "ℕ") ||
      !io || !start || !sig(start, "IONat,StepNat") || !io.isIO || io.hasHandle || io.bend !== "IO(Nat)" ||
      !single("IONat", "Text", "IONat1") || m.typeByAnTT.get("Text")?.elType !== "M_Text" ||
      m.typeByAnTT.get("Unit")?.elType !== "Unit") return;

  for (const result of ["Nat", "Bool"]) {
    const step = m.steps.get(`Step${result}`);
    const schema = c.data.get(`Step${result}`);
    if (!step?.isIO || step.resBend !== result || step.actions.length !== 5 || !schema ||
        schema.get(`Emit${result}`)?.join() !== (result === "Nat" ? "ℕ" : "Bool") ||
        schema.get(`Halt${result}`)?.join() !== "ℕ,Text" || schema.get(`Exit${result}`)?.join() !== "ℕ") return;
    for (const [answer, tag, callee] of [["Unit", "IOPrint", "IO.print"], ["Nat", "IONow", "IO.now"]] as const) {
      const name = `After${answer}In${result}`;
      const after = m.afters.get(name);
      const action = step.actions.find(a => a.ctorAnTT === `${tag}${result}`);
      if (!after || after.destructuresAns || after.ansBend !== answer ||
          !sig(after.resumeDefName, `${name},${answer === "Nat" ? "ℕ" : "Unit"},Step${result}`) ||
          !single(name, result === "Nat" ? "" : `FramesNatInBool,After${answer}InNat`) ||
          !action || action.bendCallee !== callee || action.answerBend !== answer ||
          action.fieldAnTTs.join() !== (answer === "Unit" ? `Text,${name}` : name)) return;
    }
  }
  const entry = m.fns.find(f => f.resultAnTT === "StepBool");
  const maker = m.fns.find(f => f !== entry);
  const box = maker && m.typeByAnTT.get(maker.resultAnTT);
  const hold = box?.variants[0];
  if (m.fns.length !== 2 || !maker || !entry || !box?.mirrored || box.kind !== "std" ||
      box.variants.length !== 1 || !hold || hold.allFields.length !== 1 ||
      hold.liveFieldBends.join() !== "IO(Nat)" || hold.liveFieldAnTTs.join() !== "IONat" ||
      maker.liveParamTypes.join() !== "String" || maker.argCodes.join() !== "T_Text" ||
      entry.liveParamTypes.join() !== "String,Nat" || entry.argCodes.join() !== "T_Text,Num" ||
      entry.resultBend !== "IO(Bool)" ||
      m.fns.some(f => f.frame || f.fixed.size || f.prefix.length || f.params.length !== f.argCodes.length)) return;

  // A different source can share the wire types. Select this proof only
  // for the two source equations it models, and recheck them in the file.
  const source = `law threshold_source_box:
  for +s: String
  {${maker.bend}(s) == ${hold.bend}{(r => k => IO.print(s)(r, u => IO.now()(r, t => k(t))))} : ${box.bend}}
def threshold_source_box(s):
  {==}

law threshold_source_test:
  for +s: String
  for +n: Nat
  {${entry.bend}(s, n)(Bool, v => Emit{v}) == IO.print(s)(Bool, u => IO.now()(Bool, t => Emit{Nat.is_lt(t, n)})) : IO.OP<Bool>}
def threshold_source_test(s, n):
  {==}
`;
  for (const law of source.split(/\n(?=law )/)) if (c.source.tryLaw(law)) return;
  const reply = (name: string) => m.afters.get(name)!.resumeDefName;
  const unit = reply("AfterUnitInNat"), time = reply("AfterNatInNat");
  const capture = (name: string, args: string, tag: string) =>
    `case Con{Ok{TC_${name}{}, MkCall_${name}{${args}}}, Con{Ok{T_FramesNatInBool{}, k}, Nil{}}}: Ok{TC_${bind}{}, ${tag}{${args}, k}}`;
  return {
    kind: "threshold" as const, frame, bind, start, pop, unit, time, source,
    printReply: reply("AfterUnitInBool"), clockReply: reply("AfterNatInBool"),
    maker: maker.antt, entry: entry.antt, box: box.antt, hold: hold.antt,
    deferred: [bind, start, pop, unit, time],
    cases: `
  BindStart{p: M_IONat, k: M_FramesNatInBool}
  BindUnit{a: M_AfterUnitInNat, u: Unit, k: M_FramesNatInBool}
  BindTime{a: M_AfterNatInNat, t: Nat, k: M_FramesNatInBool}`,
    calls: [capture(start, "p", "BindStart"), capture(unit, "a, u", "BindUnit"), capture(time, "a, t", "BindTime")],
  };
}

type Plan = NonNullable<ReturnType<typeof storedThreshold>>;

export function thresholdProofs(plan: Plan, fuel: string) {
  const { bind, start, pop, unit, time, printReply, clockReply, maker, entry, box, hold } = plan;
  const run = (name: string, ...args: string[]) => `run(d_${name}(), ${quote(name)}, [${args.reverse().join(", ")}])`;
  const frame = (x: string) => `Ok{T_FramesNatInBool{}, ${x}}`;
  const step = (result: string, x: string) => `Ok{T_Step${result}{}, ${x}}`;
  const pending = (x: string) => `Ok{TC_${bind}{}, ${x}}`;
  const rebind = (x: string) => run(bind, x, frame("k"));
  const innerUnit = (a: string) => run(unit, `Ok{T_AfterUnitInNat{}, ${a}}`, "Ok{T_Unit{}, u}");
  const innerTime = (a: string) => run(time, `Ok{T_AfterNatInNat{}, ${a}}`, "Ok{Num{}, t}");
  const begin = (p: string) => run(start, `Ok{T_IONat{}, ${p}}`);
  const text = "Ok{T_Text{}, s}";
  const program = "M_IONat1{s}";
  const evaluate = `def threshold_force(call: DCall_${bind}) -> Val:
  match call:
    case MkCall_${bind}{v, k}: ${rebind(step("Nat", "v"))}
    case BindStart{p, k}: ${rebind(begin("p"))}
    case BindUnit{a, u, k}: ${rebind(innerUnit("a"))}
    case BindTime{a, t, k}: ${rebind(innerTime("a"))}
`;
  const bindDecoder = `    case 1n+f Ok{TC_${bind}{}, p}:
      dec_StepBool(f, threshold_force(p))`;
  const laws = [plan.source, `law sig_match_${bind}:
  {def_sig(spec(), ${quote(bind)}) == Some{antt_sig(SigTy{[T_StepNat{}, T_FramesNatInBool{}], T_StepBool{}})} : Maybe<&2, List<&2, String>>}
def sig_match_${bind}():
  {==}
law def_eqs_${bind}:
  {def_eqs(spec(), ${quote(bind)}) == d_${bind}() : List<&2, Eq>}
def def_eqs_${bind}():
  {==}
`];
  function edge(label: string, vars: string[], lhs: string, rhs: string) {
    const name = `threshold_${label}`;
    laws.push(`law ${name}:
${vars.map(v => `  for +${v}`).join("\n")}
  {${lhs} == ${rhs} : Val}
def ${name}(${vars.map(v => v.split(":")[0]).join(", ")}):
  {==}
`);
  }
  const k = "k: M_FramesNatInBool";
  const s = "s: M_Text", t = "t: Nat", u = "u: Unit", n = "n: Nat";
  const a = "a: M_AfterUnitInNat", b = "b: M_AfterNatInNat";
  edge("box", [s], run(maker, text), `Ok{T_${box}{}, M_${hold}{${program}}}`);
  edge("table", [s], `name(${quote(maker)}, [${text}])`, run(maker, text));
  edge("enter", [s, n], run(entry, text, "Ok{Num{}, n}"), pending(`BindStart{${program}, M_FramesNatInBool0{n}}`));
  edge("start", [s], begin(program), step("Nat", "M_IOPrintNat{s, M_AfterUnitInNat0{}}"));
  edge("pop", [t, n], run(pop, frame("M_FramesNatInBool0{n}"), "Ok{Num{}, t}"), step("Bool", "M_EmitBool{Nat.is_lt(t, n)}"));
  edge("bind_emit", [k, t], rebind(step("Nat", "M_EmitNat{t}")), `Ok{TC_${pop}{}, MkCall_${pop}{k, t}}`);
  edge("bind_halt", [k, n, s], rebind(step("Nat", "M_HaltNat{n, s}")), step("Bool", "M_HaltBool{n, s}"));
  edge("bind_exit", [k, n], rebind(step("Nat", "M_ExitNat{n}")), step("Bool", "M_ExitBool{n}"));
  edge("bind_print", [k, s, a], rebind(step("Nat", "M_IOPrintNat{s, a}")), step("Bool", "M_IOPrintBool{s, M_AfterUnitInBool0{k, a}}"));
  edge("bind_now", [k, b], rebind(step("Nat", "M_IONowNat{b}")), step("Bool", "M_IONowBool{M_AfterNatInBool0{k, b}}"));

  // Do not split a, b or u: a fabricated singleton would then be
  // indistinguishable from the original continuation or host reply.
  edge("inner_unit", [u], innerUnit("M_AfterUnitInNat0{}"), step("Nat", "M_IONowNat{M_AfterNatInNat0{}}"));
  edge("inner_time", [t], innerTime("M_AfterNatInNat0{}"), step("Nat", "M_EmitNat{t}"));
  edge("outer_unit", [k, a, u], run(printReply, "Ok{T_AfterUnitInBool{}, M_AfterUnitInBool0{k, a}}", "Ok{T_Unit{}, u}"),
    pending("BindUnit{a, u, k}"));
  edge("outer_time", [k, b, t], run(clockReply, "Ok{T_AfterNatInBool{}, M_AfterNatInBool0{k, b}}", "Ok{Num{}, t}"),
    pending("BindTime{b, t, k}"));
  edge("force_step", [k, "v: M_StepNat"], `threshold_force(MkCall_${bind}{v, k})`, rebind(step("Nat", "v")));
  edge("force_start", [k, "p: M_IONat"], "threshold_force(BindStart{p, k})", rebind(begin("p")));
  edge("force_unit", [k, a, u], "threshold_force(BindUnit{a, u, k})", rebind(innerUnit("a")));
  edge("force_time", [k, b, t], "threshold_force(BindTime{b, t, k})", rebind(innerTime("b")));
  // The print/clock trace never takes a terminal arm. Check the observable
  // result through the real deferred bind, not just the raw StepBool fields.
  const terminal = (value: string) =>
    `dec_StepBool(${fuel}, name(${quote(bind)}, [${step("Nat", value)}, ${frame("k")}]))`;
  const exit = terminal("M_ExitNat{U32.to_nat(c)}");
  const halt = terminal("M_HaltNat{U32.to_nat(c), m}");
  laws.push(`law threshold_decode_exit:
  for +k: M_FramesNatInBool
  for +c: U32
  {${exit} == Exit{c} : IO.OP<Maybe<&1, Bool>>}
def threshold_decode_exit(k, c):
  %u32_from_to(c) : {${exit} == Exit{_} : IO.OP<Maybe<&1, Bool>>}
  {==}

law threshold_decode_halt:
  for +k: M_FramesNatInBool
  for +c: U32
  for +m: M_Text
  {${halt} == Halt{c, dec_Text(m)} : IO.OP<Maybe<&1, Bool>>}
def threshold_decode_halt(k, c, m):
  %u32_from_to(c) : {${halt} == Halt{_, dec_Text(m)} : IO.OP<Maybe<&1, Bool>>}
  {==}
`);
  laws.push(`law threshold_nat_trace:
  for +s: M_Text
  {dec_StepNat(${fuel}, ${begin(program)}) == IO.print(dec_Text(s))(Maybe<&1, Nat>, u => IO.now()(Maybe<&1, Nat>, t => Emit{Some{t}})) : IO.OP<Maybe<&1, Nat>>}
def threshold_nat_trace(s):
  {==}

law threshold_bool_trace:
  for +s: M_Text
  for +n: Nat
  {dec_StepBool(${fuel}, ${run(entry, text, "Ok{Num{}, n}")}) == IO.print(dec_Text(s))(Maybe<&1, Bool>, u => IO.now()(Maybe<&1, Bool>, t => Emit{Some{Nat.is_lt(t, n)}})) : IO.OP<Maybe<&1, Bool>>}
def threshold_bool_trace(s, n):
  {==}
`);
  const arms = [`${unit}:AfterUnitInNat0`, `${time}:AfterNatInNat0`,
    `${printReply}:AfterUnitInBool0`, `${clockReply}:AfterNatInBool0`];
  return { evaluate, bindDecoder, step: "StepBool", decoder: undefined, laws, arms };
}
