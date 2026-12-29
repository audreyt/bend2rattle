// not Bend: b2r's own proof generator. The schema selects obligations, never proves them.
import type { Catalog } from "../catalog.ts";
import type { CrateModel } from "./effects_core.ts";
import { typed } from "./ranges.ts";
import { quote } from "./spec_common.ts";
import { callbackMap, mapProofs } from "./callback_map.ts";

export type CallbackShape = Pick<CrateModel, "steps" | "frames" | "afters" | "closures" | "fns" | "defsByName">;

export function callbackFrames(catalog: Catalog, model: CallbackShape) {
  const { steps, frames, afters, closures, fns, defsByName } = model;
  if (steps.size !== 1 || frames.size !== 1 || afters.size !== 1 || closures.size !== 1 ||
      catalog.specs.guards.size) return;
  if (fns.length === 3) return callbackMap(catalog, model);

  // One unary endomorphism, a self-capturing constructor, and a pending second
  // application. Distinguish the two dispatchers by signature, not file order.
  if (fns.length !== 2 || catalog.generated.size !== 4) return;
  const [step] = steps.values(), [frame] = frames.values(), [after] = afters.values(), [fn] = closures.values();
  if (!step || step.isIO || step.resAnTT !== "ℕ" || step.resBend !== "Nat" || !frame || !after ||
      !fn?.handleCtor || fn.isIO || fn.localCtors.length !== 1 || fn.argBends.join() !== "Nat" || fn.retBend !== "Nat") return;
  const F = fn.antt, S = step.stepAnTT, R = frame.framesAnTT, A = after.afterAnTT;
  const wrap = fn.localCtors[0];
  if (!wrap || wrap.fieldAnTTs.join() !== F || catalog.data.get(F)?.get(fn.handleCtor)?.join() !== "ℕ") return;
  const last = frame.constructors.find(c => c.fieldAnTTs.join() === F);
  const push = frame.constructors.find(c => c.fieldAnTTs.join() === `${R},${F}` || c.fieldAnTTs.join() === `${F},${R}`);
  const done = after.constructors.find(c => !c.fieldAnTTs.length);
  const more = after.constructors.find(c => c.fieldAnTTs.join() === R);
  if (frame.constructors.length !== 2 || after.constructors.length !== 2 || !last || !push || !done || !more) return;
  const emit = step.actions.find(a => a.kind === "emit");
  const calls = step.actions.filter(a => a.kind === "call_handle");
  const [call] = calls;
  if (!emit || !call?.callIsPure || calls.length !== 1 || call.fieldAnTTs.join() !== `${F},ℕ,${A}` ||
      step.actions.some(a => a.kind === "continue" || a.kind === "io_effect")) return;

  const pop = frame.resumeDefName, reply = after.resumeDefName;
  const signature = (name: string, ...args: string[]) => defsByName.get(name)?.sig.join() === [...args, S].join();
  const dispatch = [...catalog.generated].filter(([, origin]) => origin.startsWith("apply."));
  const apply = dispatch.find(([n]) => signature(n, F, "ℕ"))?.[0];
  const into = dispatch.find(([n]) => signature(n, F, "ℕ", R))?.[0];
  if (!apply || !into || !signature(pop, R, "ℕ") || !signature(reply, A, "ℕ")) return;
  if (fns.some(f => f.frame || f.fixed.size || f.prefix.length || f.params.length !== 3 ||
      f.resultBend !== "Nat" || f.liveParamTypes[0] !== "Nat" || f.liveParamTypes[2] !== "Nat" ||
      !signature(f.antt, "ℕ", F, "ℕ"))) return;
  const rec = fns.find(f => catalog.callers.get(f.catFn.key)?.has(f.catFn.key));
  const entry = fns.find(f => f !== rec);
  if (!rec || !entry || !catalog.callers.get(rec.catFn.key)?.has(entry.catFn.key)) return;

  // Keep other source programs with the same wire types on their old path.
  // These are source-only applicability checks; the file below still proves
  // both meanings from run, including the recursive argument and the wrapper.
  for (const [left, right] of [
    [`${rec.bend}(0n, f, x)`, "f(x)"],
    [`${rec.bend}(1n+n, f, x)`, `${rec.bend}(n, t => f(f(t)), x)`],
    [`${entry.bend}(n, f, x)`, `${rec.bend}(n, f, x)`],
  ]) {
    if (catalog.source.tryLaw(`law cb_shape:
  for n: Nat
  for f: Nat -> Nat
  for x: Nat
  {${left} == ${right} : Nat}
def cb_shape(n, f, x):
  {==}
`)) return;
  }
  return { kind: "double" as const, F, S, R, A, rec, entry, apply, into, pop, reply, handle: fn.handleCtor, wrap: wrap.tag,
    done: done.tag, more: more.tag, last: last.tag, push: push.tag, stackFirst: push.fieldAnTTs[0] === R,
    emit: emit.ctorAnTT, call: call.ctorAnTT };
}

type Machine = NonNullable<ReturnType<typeof callbackFrames>>;

export function callbackProofs(m: Machine) {
  const { F, S, R, A, rec, entry, into, pop, reply, handle, more, last, push, emit, call } = m;
  const item = m.kind === "map" ? `T_${m.L}` : "Num";
  const dispatchArgs = [`T_${F}`, item];
  const args = m.kind === "map" ? dispatchArgs : ["Num", ...dispatchArgs];
  const signatures = new Map<string, string[]>([[rec.antt, args], [entry.antt, args]]);
  if (m.kind === "double") signatures.set(m.apply, dispatchArgs);
  signatures.set(into, [...dispatchArgs, `T_${R}`]);
  signatures.set(pop, [`T_${R}`, item]);
  signatures.set(reply, [`T_${A}`, "Num"]);
  const out: string[] = [];
  for (const [name, codes] of signatures) {
    const sig = `SigTy{[${codes.map(c => `${c}{}`).join(", ")}], T_${S}{}}`;
    out.push(`law sig_match_${name}:
  {def_sig(spec(), ${quote(name)}) == Some{antt_sig(${sig})} : Maybe<&2, List<&2, String>>}
def sig_match_${name}():
  {==}
law def_eqs_${name}:
  {def_eqs(spec(), ${quote(name)}) == d_${name}() : List<&2, Eq>}
def def_eqs_${name}():
  {==}
`);
  }

  const run = (name: string, ...values: string[]) => {
    const codes = signatures.get(name);
    if (!codes || codes.length !== values.length) throw new RangeError(`callback signature: ${name}`);
    const vs = values.map((v, i) => `Ok{${codes[i]}{}, ${v}}`).reverse().join(", ");
    return `run(d_${name}(), ${quote(name)}, [${vs}])`;
  };
  if (m.kind === "map") {
    const proof = mapProofs(m, run);
    return { ...proof, out: [...out, ...proof.out], checked: [...signatures.keys()] };
  }
  const { apply, wrap, done } = m;
  const pushed = `M_${push}{${m.stackFirst ? "r, p" : "p, r"}}`;
  // Observe the result by equality with an arbitrary y. Only the mirror
  // data are copied. The callback environment and arguments to k are erased.
  const host = "-h: Nat -> Nat -> Nat";
  out.push(`def cb_fn(c: M_${F}, ${host}, k: @-f: (Nat -> Nat) -> Data) -> Data:
  match c:
    case M_${handle}{i}: k(h(i))
    case M_${wrap}{p}: cb_fn(p, h, f => k(t => f(f(t))))

law cb_diagonal:
  for +c: M_${F}
  for ${host}
  for -k: @-f: (Nat -> Nat) -> @-g: (Nat -> Nat) -> Data
  {cb_fn(c, h, f => cb_fn(c, h, g => k(f, g))) == cb_fn(c, h, f => k(f, f)) : Data}
def cb_diagonal(c, h, k):
  match c:
    case M_${handle}{i}: {==}
    case M_${wrap}{p}: cb_diagonal(p, h, f => g => k(t => f(f(t)), u => g(g(u))))

def cb_stack(r0: M_${R}, ${host}, -x: Nat, -y: Nat) -> Data:
  match r0:
    case M_${last}{p}: cb_fn(p, h, f => {f(x) == y : Nat})
    case ${pushed}: cb_fn(p, h, f => cb_stack(r, h, f(x), y))

def cb_after(a: M_${A}, ${host}, -x: Nat, -y: Nat) -> Data:
  match a:
    case M_${done}{}: {x == y : Nat}
    case M_${more}{r}: cb_stack(r, h, x, y)

def cb_observe(v: Val, ${host}, -y: Nat) -> Data:
  match v:
    case Ok{T_${S}{}, M_${emit}{x}}: {x == y : Nat}
    case Ok{T_${S}{}, M_${call}{M_${handle}{i}, x, a}}: cb_after(a, h, h(i, x), y)
    case Ok{TC_${rec.antt}{}, MkCall_${rec.antt}{n, c, x}}: cb_fn(c, h, f => {${rec.bend}(n, f, x) == y : Nat})
    case Ok{TC_${apply}{}, MkCall_${apply}{c, x}}: cb_fn(c, h, f => {f(x) == y : Nat})
    case Ok{TC_${into}{}, MkCall_${into}{c, x, r}}: cb_fn(c, h, f => cb_stack(r, h, f(x), y))
    case Ok{TC_${pop}{}, MkCall_${pop}{r, x}}: cb_stack(r, h, x, y)
    case _: Empty
`);

  const binders = [`  for ${host}`, "  for -y: Nat"].join("\n");
  const stack = `M_${R}`;
  const fn = `M_${F}`;
  // Meaning alone cannot rule out a stutter (e.g. defer the same call).
  // Prove the actual one-step transitions too, before interpreting them.
  const defer = (name: string, args: string) => `Ok{TC_${name}{}, MkCall_${name}{${args}}}`;
  const request = (next: string) => `Ok{T_${S}{}, M_${call}{M_${handle}{i}, x, ${next}}}`;
  for (const [edge, lhs, rhs] of [
    ["enter", run(entry.antt, "n", "p", "x"), defer(rec.antt, "n, p, x")],
    ["descend", run(rec.antt, "1n+n", "p", "x"), defer(rec.antt, `n, M_${wrap}{p}, x`)],
    ["start", run(rec.antt, "0n", "p", "x"), defer(apply, "p, x")],
    ["base", run(apply, `M_${handle}{i}`, "x"), request(`M_${done}{}`)],
    ["call", run(into, `M_${handle}{i}`, "x", "r"), request(`M_${more}{r}`)],
    ["save", run(apply, `M_${wrap}{p}`, "x"), defer(into, `p, x, M_${last}{p}`)],
    ["push", run(into, `M_${wrap}{p}`, "x", "r"), defer(into, `p, x, ${pushed}`)],
    ["last", run(pop, `M_${last}{p}`, "x"), defer(apply, "p, x")],
    ["pop", run(pop, pushed, "x"), defer(into, "p, x, r")],
    ["return", run(reply, `M_${more}{r}`, "x"), defer(pop, "r, x")],
    ["finish", run(reply, `M_${done}{}`, "x"), `Ok{T_${S}{}, M_${emit}{x}}`],
  ]) {
    out.push(`law cb_edge_${edge}:
  for +n: Nat
  for +p: ${fn}
  for +x: Nat
  for +r: ${stack}
  for +i: Nat
  {${lhs} == ${rhs} : Val}
def cb_edge_${edge}(n, p, x, r, i):
  {==}
`);
  }
  const arms: string[] = [];
  for (const name of [apply, into]) {
    const under = name === into;
    const post = (v: string) => under ? `cb_stack(r, h, ${v}, y)` : `{${v} == y : Nat}`;
    out.push(`law mean_${name}:
  for +c: ${fn}
  for +x: Nat
${under ? `  for +r: ${stack}\n` : ""}${binders}
  {cb_observe(${run(name, "c", "x", ...(under ? ["r"] : []))}, h, y) == cb_fn(c, h, f => ${post("f(x)")}) : Data}
def mean_${name}(c, x, ${under ? "r, " : ""}h, y):
  match c:
    case M_${handle}{i}: {==}
    case M_${wrap}{p}: cb_diagonal(p, h, f => g => ${post("g(f(x))")})
`);
    arms.push(`${name}:${handle}`, `${name}:${wrap}`);
  }
  out.push(`law mean_${pop}:
  for +r0: ${stack}
  for +x: Nat
${binders}
  {cb_observe(${run(pop, "r0", "x")}, h, y) == cb_stack(r0, h, x, y) : Data}
def mean_${pop}(r0, x, h, y):
  match r0:
    case M_${last}{p}: {==}
    case ${pushed}: {==}

law mean_${reply}:
  for +a: M_${A}
  for +x: Nat
${binders}
  {cb_observe(${run(reply, "a", "x")}, h, y) == cb_after(a, h, x, y) : Data}
def mean_${reply}(a, x, h, y):
  match a:
    case M_${done}{}: {==}
    case M_${more}{r}: {==}
`);
  arms.push(`${pop}:${last}`, `${pop}:${push}`, `${reply}:${done}`, `${reply}:${more}`);

  const types: string[] = [];
  for (const f of [rec, entry]) {
    const name = f.antt;
    const params = ["Nat", "Nat -> Nat", "Nat"].map((type, i) => ({ name: `a${i}`, type, erased: false, proof: false }));
    types.push(typed(name, "rg_needs", params, "Nat", `${f.bend}(a0, a1, a2)`));
    out.push(`law mean_${name}:
  for +n: Nat
  for +c: ${fn}
  for +x: Nat
${binders}
  {cb_observe(${run(name, "n", "c", "x")}, h, y) == cb_fn(c, h, f => {${f.bend}(n, f, x) == y : Nat}) : Data}
def mean_${name}(n, c, x, h, y):
  ${f === rec ? "match n:\n    case 0n: {==}\n    case 1n+p: {==}" : "{==}"}

law cb_input_${name}:
  for +n: Nat
  for -f: Nat -> Nat
  for +x: Nat
  for -y: Nat
  {cb_observe(${run(name, "n", `M_${handle}{0n}`, "x")}, i => f, y) == {${f.bend}(n, f, x) == y : Nat} : Data}
def cb_input_${name}(n, f, x, y):
  mean_${name}(n, M_${handle}{0n}, x, i => f, y)
`);
  }
  return { out, types, arms, checked: [...signatures.keys()] };
}
