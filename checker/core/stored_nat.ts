// not Bend: b2r proof generator. Bend checks the source order, table, raw edges and decoded IO.
import type { Catalog } from "../catalog.ts";
import type { CrateModel } from "./effects_core.ts";
import { walkSplit } from "./effects_walk.ts";
import { typed } from "./ranges.ts";
import { FallbackReason, peelPa, quote, type Tree } from "./spec_common.ts";

type Inputs = Pick<CrateModel, "steps" | "frames" | "afters" | "closures" | "fns" | "typeByAnTT" | "defsByName" | "usesBig">;

// The suffix 2 distinguishes a return into After from a return into Frames.
// This is not an IO action, nor is the Nat a host response to IO.print.
export function storedNat(c: Catalog, m: Inputs) {
  const step = m.steps.get("StepNat");
  if (!step?.actions.some(a => a.kind === "stored")) return;
  const unit = m.steps.get("StepUnit");
  const closure = m.closures.get("FnNatToIONat");
  const [pop, reply, next, done] = ["FramesNatInNat", "AfterUnitInNat", "AfterNatInNat", "AfterUnitInUnit"]
    .map(t => (m.frames.get(t) ?? m.afters.get(t))?.resumeDefName);
  const apply = closure?.dispatchDefName;
  const note = m.fns.find(f => f.resultAnTT === "StepUnit");
  const entry = m.fns.find(f => f.resultAnTT === "StepNat");
  const make = m.fns.find(f => !m.steps.has(f.resultAnTT));
  const box = make && m.typeByAnTT.get(make.resultAnTT);
  const hold = box?.variants[0];
  const [worker] = c.omitted.keys();
  const generated = (origin: string) => [...c.generated].find(([, v]) => v === origin)?.[0];
  const bind = generated("bind.NatInNat");
  const owner = entry?.catFn.key.slice(2);
  const before = generated(`${owner}.then`);
  const call = generated(`${owner}.then 2`);
  const last = generated(`${owner}.then 3`);
  const shape = (type: string, fields: string[], first = 0) => {
    const data = c.data.get(type);
    return data?.size === fields.length && fields.every((s, i) => data.get(`${type}${i + first}`)?.join() === s);
  };
  const prints = (s: NonNullable<typeof step>, result: string) => s.isIO && s.resBend === result &&
    s.actions.some(a => a.kind === "io_effect" && a.bendCallee === "IO.print" &&
      a.ctorAnTT === `IOPrint${result}` && a.fieldAnTTs.join() === `Text,AfterUnitIn${result}`) &&
    ["Emit", "Halt", "Exit"].every(tag => c.data.get(s.stepAnTT)?.has(tag + result));
  if (m.usesBig || m.steps.size !== 2 || !unit || unit.actions.length !== 4 || !prints(unit, "Unit") ||
      step.actions.length !== 6 || !prints(step, "Nat") ||
      c.data.get("StepNat")?.get("ContinueNatInNat")?.join() !== "ℕ,FramesNatInNat" ||
      m.frames.size !== 1 || m.afters.size !== 3 || m.closures.size !== 1 ||
      !shape("AfterUnitInUnit", [""]) || !shape("FramesNatInNat", ["ℕ"]) ||
      !shape("AfterUnitInNat", ["ℕ", "ℕ", "ℕ,ℕ", "ℕ,FnNatToIONat", "ℕ,FnNatToIONat", "FramesNatInNat,AfterUnitInNat"]) ||
      !shape("AfterNatInNat", ["FramesNatInNat,FramesNatInNat", "FramesNatInNat,AfterNatInNat"]) ||
      !shape("FnNatToIONat", ["ℕ", "ℕ"], 1) || !closure || closure.hasHandle || closure.argBends.join() !== "Nat" ||
      m.typeByAnTT.get("Unit")?.elType !== "Unit" || m.typeByAnTT.get("Text")?.decName !== "dec_Text" ||
      m.fns.length !== 3 || !note || !entry || !make || !box?.mirrored || box.kind !== "std" ||
      box.variants.length !== 1 || !hold || hold.allFields.length !== 1 || hold.liveFieldAnTTs.join() !== "FnNatToIONat" ||
      m.fns.some(f => f.frame || f.fixed.size || f.prefix.length || f.params.length !== f.argCodes.length) ||
      note.liveParamTypes.join() !== "Bool" || entry.liveParamTypes.join() !== "Bool,Nat,Nat" ||
      make.liveParamTypes.join() !== "Bool,Nat" || c.omitted.size !== 1 || !worker || !c.callers.get(worker)?.has(entry.catFn.key) ||
      c.generated.size !== 9 || !pop || !reply || !next || !done || !apply || !bind || !before || !call || !last) {
    throw new FallbackReason("unsupported stored Nat continuation");
  }
  const sigs = new Map<string, string[]>([
    [note.antt, ["Bool", "StepUnit"]], [make.antt, ["Bool", "ℕ", box.antt]],
    [entry.antt, ["Bool", "ℕ", "ℕ", "StepNat"]], [done, ["AfterUnitInUnit", "Unit", "StepUnit"]],
    [apply, ["FnNatToIONat", "ℕ", "StepNat"]], [bind, ["StepNat", "FramesNatInNat", "StepNat"]],
    [pop, ["FramesNatInNat", "ℕ", "StepNat"]], [next, ["AfterNatInNat", "ℕ", "StepNat"]],
    [reply, ["AfterUnitInNat", "Unit", "StepNat"]], [last, ["ℕ", "ℕ", "StepNat"]],
    [before, ["ℕ", "FnNatToIONat", "StepNat"]], [call, ["ℕ", "FnNatToIONat", "StepNat"]],
  ]);
  for (const [name, sig] of sigs) {
    if (m.defsByName.get(name)?.sig.join() !== sig.join()) throw new FallbackReason(`stored Nat signature ${name}`);
  }
  // A proposed cutoff only determines a proof split. The source equation
  // below must agree even with neutral n and a completely unknown callback.
  function cutoff(name: string) {
    const find = (t: Tree): string | undefined => {
      const node = peelPa(t);
      if (node.k === "El") return node.arms.length === 1 ? find(node.arms[0]!.body) : undefined;
      if (node.k !== "Le") return;
      const test = peelPa(node.x);
      if (test.k !== "Ap") return;
      const lhs = peelPa(test.f), rhs = peelPa(test.x);
      const head = lhs.k === "Ap" && peelPa(lhs.f);
      return head && head.k === "Nm" && head.s === "ltb" && rhs.k === "Nu" ? rhs.s : find(node.t);
    };
    const eq = m.defsByName.get(name)?.eqs[0];
    const s = eq && find(eq.r);
    if (!s || !/^[0-8]$/.test(s)) throw new FallbackReason(`stored Nat comparison in ${name}`);
    return Number(s);
  }
  const run = c.source.name(worker);
  const link = `law back_${entry.antt}_1:
  for b: Bool
  for n: Nat
  for k: Nat
  {${entry.bend}(b, n, k)(Nat, v => Emit{v}) == ${run}(${make.bend}(b, k), n, Nat, v => Emit{v}) : IO.OP<Nat>}
def back_${entry.antt}_1(b, n, k):
  {==}
`;
  const firstCut = cutoff(entry.antt), secondCut = cutoff(before), answerCut = cutoff(pop), finalCut = cutoff(last);
  const check = (x: string, limit: number, tail: string) =>
    `IO.bind(Unit, Nat, ${note.bend}(Nat.is_lt(${x}, ${limit}n)), u => ${tail})`;
  const post = check("x", answerCut, check("n", finalCut, "IO.pure(Nat, x)"));
  const body = check("n", firstCut, check("n", secondCut, `IO.bind(Nat, Nat, g(n), +x => ${post})`));
  const order = `law hook_order:
  for +n: Nat
  for g: Nat -> IO(Nat)
  {${run}(${hold.bend}{g}, n, Nat, v => Emit{v}) == ${body}(Nat, v => Emit{v}) : IO.OP<Nat>}
def hook_order(n, g):
  {==}
`;
  return { note, entry, make, box, hold, link, sigs, pop, next, apply, reply, bind, before, call, last, done,
    firstCut, secondCut, answerCut, finalCut, order, post };
}

type Plan = NonNullable<ReturnType<typeof storedNat>>;

// The guard and the evaluator must use exactly the same maker. Its table
// entry is separately equated to run, before decoding the function field.
export function natBox(p: Plan, b: string, k: string) {
  return `M_${p.hold.antt}{Bool.pick(M_FnNatToIONat, ${b}, M_FnNatToIONat1{${k}}, M_FnNatToIONat2{${k}})}`;
}

// Keep the pending inner call *and* the outer frame. The table receives
// application arguments in source order; run takes the reversed spine.
function captures(p: Plan) {
  return [
    [p.apply, "HookApply", "g: M_FnNatToIONat, n: Nat"],
    [p.pop, "HookFrame", "r: M_FramesNatInNat, x: Nat"],
    [p.reply, "HookPrint", "a: M_AfterUnitInNat, u: Unit"],
    [p.next, "HookNext", "q: M_AfterNatInNat, x: Nat"],
  ] as const;
}

export function natCases(p: Plan) {
  return captures(p).map(([, tag, fields]) => `\n  ${tag}{${fields}, outer: M_FramesNatInNat}`).join("");
}

export function natCalls(p: Plan) {
  return captures(p).map(([name, tag, fields]) => {
    const args = fields.split(", ").map(s => s.split(":")[0]).join(", ");
    return `case Con{Ok{TC_${name}{}, MkCall_${name}{${args}}}, Con{Ok{T_FramesNatInNat{}, outer}, Nil{}}}: Ok{TC_${p.bind}{}, ${tag}{${args}, outer}}`;
  });
}

export function natProofs(p: Plan, model: CrateModel, fuel: string) {
  const { note, entry, make, box, hold, sigs, pop, next, apply, reply, bind, before, call, last, done } = p;
  const { firstCut, secondCut, answerCut, finalCut } = p;
  const [yes, hook] = model.lits;
  if (model.lits.length !== 2 || yes?.resAnTT !== "Text" || hook?.resAnTT !== "Text" ||
      model.thenHelpers.length !== 3 || model.hides.length) throw new FallbackReason("stored Nat literals or helpers");
  const out = [p.link, p.order];
  const arms: string[] = [];
  const code = (t: string) => model.typeByAnTT.get(t)!.code;
  const ok = (t: string, x: string) => `Ok{${code(t)}{}, ${x}}`;
  const run = (name: string, ...args: string[]) => {
    const sig = sigs.get(name)!;
    if (args.length !== sig.length - 1) throw new RangeError(`stored Nat arguments for ${name}`);
    const values = args.map((v, i) => ok(sig[i]!, v)).reverse();
    return `run(d_${name}(), ${quote(name)}, [${values.join(", ")}])`;
  };
  const defer = (name: string, fields: string) => `Ok{TC_${name}{}, MkCall_${name}{${fields}}}`;
  const pending = (payload: string) => `Ok{TC_${bind}{}, ${payload}}`;
  const step = (s: string) => ok("StepNat", s);
  const print = (a: string, text = yes.valExpr) => step(`M_IOPrintNat{${text}, ${a}}`);
  const frame = "M_FramesNatInNat0{n}";
  const result = "Maybe<&1, Nat>";
  const io = `IO.OP<${result}>`;
  const finish = `${result}, v => Emit{Some{v}}`;
  for (const [name, sig] of sigs) {
    const args = sig.slice(0, -1).map(t => `${code(t)}{}`).join(", ");
    out.push(`law sig_match_${name}:
  {def_sig(spec(), ${quote(name)}) == Some{antt_sig(SigTy{[${args}], ${code(sig.at(-1)!)}{}})} : Maybe<&2, List<&2, String>>}
def sig_match_${name}():
  {==}
law def_eqs_${name}:
  {def_eqs(spec(), ${quote(name)}) == d_${name}() : List<&2, Eq>}
def def_eqs_${name}():
  {==}
`);
  }

  // Raw edges distinguish the two checks even when both print identical
  // text. hook_order prevents a permutation justifying itself by changing
  // the cutoffs on both sides of one of these edges.
  const variables = {
    b: "Bool", n: "Nat", x: "Nat", k: "Nat", t: "M_Text", g: "M_FnNatToIONat", u: "Unit",
    r: "M_FramesNatInNat", outer: "M_FramesNatInNat", a: "M_AfterUnitInNat", q: "M_AfterNatInNat",
  };
  function edge(label: string, params: (keyof typeof variables)[], left: string, right: string, proof = "{==}") {
    out.push(`law hook_${label}:
${params.map(v => `  for +${v}: ${variables[v]}`).join("\n")}
  {${left} == ${right} : Val}
def hook_${label}(${params.join(", ")}):
  ${proof}
`);
  }
  const flags = "match b:\n    case True{}: {==}\n    case False{}: {==}";
  const choose = (v: string, n: number, yes: string, no: string) =>
    `Bool.pick(Val, Nat.is_lt(${v}, ${n}n), ${yes}, ${no})`;
  const split = (v: string, n: number) => walkSplit(v, n, "  ");
  edge("table", ["b", "k"], `name(${quote(make.antt)}, [Ok{Boo{}, b}, Ok{Num{}, k}])`, run(make.antt, "b", "k"), flags);
  for (const [b, g] of [["True{}", "M_FnNatToIONat1{k}"], ["False{}", "M_FnNatToIONat2{k}"]] as const) {
    edge(`enter_${b.slice(0, -2)}`, ["n", "k"], run(entry.antt, b, "n", "k"),
      choose("n", firstCut, print(`M_AfterUnitInNat4{n, ${g}}`), defer(before, `n, ${g}`)), split("n", firstCut));
  }
  edge("before", ["n", "g"], run(before, "n", "g"),
    choose("n", secondCut, print("M_AfterUnitInNat3{n, g}"), defer(call, "n, g")), split("n", secondCut));
  edge("call", ["n", "g"], run(call, "n", "g"), pending(`HookApply{g, n, ${frame}}`));
  edge("add", ["n", "k"], run(apply, "M_FnNatToIONat1{k}", "n"), step("M_EmitNat{Nat.add(n, k)}"));
  edge("print", ["n", "k"], run(apply, "M_FnNatToIONat2{k}", "n"), print("M_AfterUnitInNat0{k}", hook.valExpr));
  arms.push(`${apply}:FnNatToIONat1`, `${apply}:FnNatToIONat2`);
  edge("answer", ["n", "x"], run(pop, frame, "x"),
    choose("x", answerCut, print("M_AfterUnitInNat2{n, x}"), defer(last, "n, x")), split("x", answerCut));
  arms.push(`${pop}:FramesNatInNat0`);
  edge("last", ["n", "x"], run(last, "n", "x"),
    choose("n", finalCut, print("M_AfterUnitInNat1{x}"), step("M_EmitNat{x}")), split("n", finalCut));
  edge("done", ["u"], run(done, "M_AfterUnitInUnit0{}", "u"), ok("StepUnit", "M_EmitUnit{u}"));
  arms.push(`${done}:AfterUnitInUnit0`);
  for (const [label, input, output] of [
    ["emit", "M_EmitNat{x}", defer(pop, "outer, x")],
    ["halt", "M_HaltNat{n, t}", step("M_HaltNat{n, t}")],
    ["exit", "M_ExitNat{n}", step("M_ExitNat{n}")],
    ["print", "M_IOPrintNat{t, a}", print("M_AfterUnitInNat5{outer, a}", "t")],
    ["frame", "M_ContinueNatInNat{x, r}", step("M_ContinueNatInNat2{x, M_AfterNatInNat0{outer, r}}")],
    ["next", "M_ContinueNatInNat2{x, q}", step("M_ContinueNatInNat2{x, M_AfterNatInNat1{outer, q}}")],
  ] as const) edge(`bind_${label}`, ["outer", "n", "t", "a", "x", "r", "q"], run(bind, input, "outer"), output);
  for (const [index, fields, output] of [
    [0, "k", step("M_EmitNat{k}")],
    [1, "x", step("M_EmitNat{x}")],
    [2, "n, x", defer(last, "n, x")],
    [3, "n, g", defer(call, "n, g")],
    [4, "n, g", defer(before, "n, g")],
    [5, "outer, a", pending("HookPrint{a, u, outer}")],
  ] as const) {
    const tag = `AfterUnitInNat${index}`;
    edge(`reply_${index}`, ["u", "k", "x", "n", "g", "outer", "a"], run(reply, `M_${tag}{${fields}}`, "u"), output);
    arms.push(`${reply}:${tag}`);
  }
  edge("inner", ["outer", "r", "x"], run(next, "M_AfterNatInNat0{outer, r}", "x"), pending("HookFrame{r, x, outer}"));
  edge("nested", ["outer", "q", "x"], run(next, "M_AfterNatInNat1{outer, q}", "x"), pending("HookNext{q, x, outer}"));
  arms.push(`${next}:AfterNatInNat0`, `${next}:AfterNatInNat1`);

  // Evaluate the inner thunk to a Step before passing it to the actual
  // bind equations. Stop at a request, never at its captured return value.
  const push = (inner: string) => `run(d_${bind}(), ${quote(bind)}, [Ok{T_FramesNatInNat{}, outer}, ${inner}])`;
  const force = (inner: string) => `hook_force(f, ${push(`hook_force(f, ${inner})`)})`;
  const direct = [
    [before, "n", "g"], [call, "n", "g"], [last, "n", "x"], [apply, "g", "n"],
    [pop, "r", "x"], [reply, "a", "u"], [next, "q", "x"],
  ] as const;
  const forced = direct.map(([name, a, b]) =>
    `    case 1n+f ${defer(name, `${a}, ${b}`)}: hook_force(f, ${run(name, a, b)})`);
  const via = [...direct.map(([name]) => name), bind].map(name =>
    `    case 1n+f Ok{TC_${name}{}, p}: dec_StepNat(f, hook_force(${fuel}, Ok{TC_${name}{}, p}))`);
  out.push(`def hook_force(fuel: Nat, v: Val) -> Val:
  match fuel v:
    case 0n _: Bad{}
    case 1n+_ Ok{T_StepNat{}, s}: Ok{T_StepNat{}, s}
${forced.join("\n")}
    case 1n+f ${defer(bind, "s, outer")}: hook_force(f, ${push(step("s"))})
    case 1n++f ${pending("HookApply{g, n, outer}")}: ${force(run(apply, "g", "n"))}
    case 1n++f ${pending("HookFrame{r, x, outer}")}: ${force(run(pop, "r", "x"))}
    case 1n++f ${pending("HookPrint{a, u, outer}")}: ${force(run(reply, "a", "u"))}
    case 1n++f ${pending("HookNext{q, x, outer}")}: ${force(run(next, "q", "x"))}
    case 1n+_ _: Bad{}

def dec_StepNat(fuel: Nat, v: Val) -> ${io}:
  match fuel v:
    case 0n _: Emit{None{}}
    case 1n+_ ${step("M_EmitNat{x}")}: Emit{Some{x}}
    case 1n+_ ${step("M_HaltNat{c, t}")}: Halt{U32.from_nat(c), dec_Text(t)}
    case 1n+_ ${step("M_ExitNat{c}")}: Exit{U32.from_nat(c)}
    case 1n+f ${step("M_IOPrintNat{t, a}")}: IO.print(dec_Text(t))(${result}, u => dec_StepNat(f, ${run(reply, "a", "u")}))
    case 1n+f ${step("M_ContinueNatInNat{x, r}")}: dec_StepNat(f, ${run(pop, "r", "x")})
    case 1n+f ${step("M_ContinueNatInNat2{x, q}")}: dec_StepNat(f, ${run(next, "q", "x")})
${via.join("\n")}
    case 1n+_ _: Emit{None{}}

def dec_StepUnit(fuel: Nat, v: Val) -> IO.OP<Maybe<&1, Unit>>:
  match fuel v:
    case 0n _: Emit{None{}}
    case 1n+_ Ok{T_StepUnit{}, M_EmitUnit{u}}: Emit{Some{u}}
    case 1n+_ Ok{T_StepUnit{}, M_HaltUnit{c, t}}: Halt{U32.from_nat(c), dec_Text(t)}
    case 1n+_ Ok{T_StepUnit{}, M_ExitUnit{c}}: Exit{U32.from_nat(c)}
    case 1n+f Ok{T_StepUnit{}, M_IOPrintUnit{t, a}}: IO.print(dec_Text(t))(Maybe<&1, Unit>, u => dec_StepUnit(f, ${run(done, "a", "u")}))
    case 1n+_ _: Emit{None{}}

def dec_FnNatToIONat(g: M_FnNatToIONat) -> Nat -> IO(Nat):
  match g:
    case M_FnNatToIONat1{k}: n => IO.pure(Nat, Nat.add(n, k))
    case M_FnNatToIONat2{k}: n => IO.bind(Unit, Nat, IO.print(dec_Text(${hook.valExpr})), u => IO.pure(Nat, k))

def hook_box(v: Val) -> Maybe<&1, ${box.bend}>:
  match v:
    case Ok{T_${box.antt}{}, M_${hold.antt}{g}}: Some{${hold.bend}{dec_FnNatToIONat(g)}}
    case _: None{}
`);
  out.push(`law hook_continue:
  for +f: Nat
  for +x: Nat
  for +q: M_AfterNatInNat
  {dec_StepNat(1n+f, ${step("M_ContinueNatInNat2{x, q}")}) == dec_StepNat(f, ${run(next, "q", "x")}) : ${io}}
def hook_continue(f, x, q):
  {==}
`);
  // These are independent of the reachable probe trace. Keep both stack
  // slots neutral and check the actual recursive resumption under bind.
  for (const [label, ty, tag, inner] of [
    ["frame", "M_FramesNatInNat", "HookFrame", pop],
    ["next", "M_AfterNatInNat", "HookNext", next],
    ["print", "M_AfterUnitInNat", "HookPrint", reply],
    ["apply", "M_FnNatToIONat", "HookApply", apply],
  ] as const) {
    out.push(`law hook_force_${label}:
  for +f: Nat
  for +r: ${ty}
  for +x: ${inner === reply ? "Unit" : "Nat"}
  for +outer: M_FramesNatInNat
  {hook_force(1n+f, ${pending(`${tag}{r, x, outer}`)}) == hook_force(f, ${push(`hook_force(f, ${run(inner, "r", "x")})`)}) : Val}
def hook_force_${label}(f, r, x, outer):
  {==}
`);
  }
  // Cross both decoder steps, so a special case in the TC_bind decoder
  // cannot make the one-step Continue equation vacuous. These equations
  // include the actual rebind, not just the shape of the captured thunk.
  for (const [i, ty, inner] of [[0, "M_FramesNatInNat", pop], [1, "M_AfterNatInNat", next]] as const) {
    const value = step(`M_ContinueNatInNat2{x, M_AfterNatInNat${i}{outer, r}}`);
    const remaining = `Nat.sub(${fuel}, 1n)`;
    const resumed = `hook_force(${remaining}, ${run(inner, "r", "x")})`;
    out.push(`law hook_resume_${i}:
  for +f: Nat
  for +x: Nat
  for +r: ${ty}
  for +outer: M_FramesNatInNat
  {dec_StepNat(2n+f, ${value}) == dec_StepNat(f, hook_force(${remaining}, ${push(resumed)})) : ${io}}
def hook_resume_${i}(f, x, r, outer):
  {==}
`);
  }
  // As in walkSplit, expose one successor past the last comparison.
  // The final arm binds an arbitrary tail, not a largest test input.
  const pats = (limit: number, tail: string) =>
    [...Array.from({ length: limit + 1 }, (_, i) => `${i}n`), `${limit + 1}n+${tail}`];
  const grid = (prefix: string, a: number, b: number) => pats(a, "left_tail").flatMap(l =>
    pats(b, "right_tail").map(r => `    case ${prefix}${l} ${r}: {==}`)).join("\n");
  const nCut = Math.max(firstCut, secondCut, answerCut, finalCut);
  out.push(`law hook_suffix:
  for +n: Nat
  for +x: Nat
  {dec_StepNat(${fuel}, ${run(pop, frame, "x")}) == ${p.post}(${finish}) : ${io}}
def hook_suffix(n, x):
  match n x:
${grid("", finalCut, answerCut)}

law mean_${note.antt}:
  for +b: Bool
  {dec_StepUnit(${fuel}, ${run(note.antt, "b")}) == ${note.bend}(b)(Maybe<&1, Unit>, v => Emit{Some{v}}) : IO.OP<Maybe<&1, Unit>>}
def mean_${note.antt}(b):
  ${flags}

law mean_${make.antt}:
  for +b: Bool
  for +k: Nat
  {hook_box(${run(make.antt, "b", "k")}) == Some{${make.bend}(b, k)} : Maybe<&1, ${box.bend}>}
def mean_${make.antt}(b, k):
  ${flags}

law mean_${apply}:
  for +g: M_FnNatToIONat
  for +n: Nat
  {dec_StepNat(${fuel}, ${run(apply, "g", "n")}) == dec_FnNatToIONat(g)(n)(${finish}) : ${io}}
def mean_${apply}(g, n):
  match g:
    case M_FnNatToIONat1{k}: {==}
    case M_FnNatToIONat2{k}: {==}

law mean_${entry.antt}:
  for +b: Bool
  for +n: Nat
  for +k: Nat
  {dec_StepNat(${fuel}, ${run(entry.antt, "b", "n", "k")}) == ${entry.bend}(b, n, k)(${finish}) : ${io}}
def mean_${entry.antt}(b, n, k):
  match b n k:
${grid("True{} ", nCut, answerCut)}
${grid("False{} ", nCut, answerCut)}
`);
  const types = [note, make, entry].map(f =>
    typed(f.antt, "rg_needs", f.params, f.resultBend, `${f.bend}(${f.params.map(a => a.name).join(", ")})`));
  return { out, types, arms, checked: [...sigs.keys()] };
}
