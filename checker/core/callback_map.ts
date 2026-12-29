// not Bend: b2r's proof generator instantiates Bend laws at the crate's constructors and signatures.
import type { Catalog } from "../catalog.ts";
import type { CallbackShape } from "./callback_frames.ts";
import { typed } from "./ranges.ts";

const list = "List<&1, Nat>";

// Called only for a single pure-frame candidate with three program functions.
// The catalog identifies the original of the stacked worker, not its name.
export function callbackMap(catalog: Catalog, model: CallbackShape) {
  const { steps, frames, afters, closures, fns, defsByName } = model;
  const [step] = steps.values(), [frame] = frames.values(), [after] = afters.values(), [fn] = closures.values();
  if (!step || step.isIO || step.resBend !== list || !frame || !after || catalog.generated.size !== 2 ||
      !fn?.handleCtor || fn.dispatchDefName || fn.isIO || fn.localCtors.length ||
      fn.argBends.join() !== "Nat" || fn.retBend !== "Nat") return;
  const F = fn.antt, L = step.resAnTT, S = step.stepAnTT, R = frame.framesAnTT, A = after.afterAnTT;
  if (catalog.byTarget.get(L) !== list || catalog.data.get(F)?.get(fn.handleCtor)?.join() !== "ℕ" || frame.ansBend !== list ||
      after.ansBend !== "Nat" || frame.constructors.length !== 2 || after.constructors.length !== 2) return;
  const variants = catalog.variants(list, L);
  const nil = variants.find(v => v.key === "Nil"), cons = variants.find(v => v.key === "Con");
  if (!nil || !cons || catalog.data.get(L)?.get(cons.tag)?.join() !== `ℕ,${L}`) return;
  const last = frame.constructors.find(c => c.fieldAnTTs.join() === "ℕ");
  const push = frame.constructors.find(c => c.fieldAnTTs.join() === `${R},ℕ`);
  const first = after.constructors.find(c => c.fieldAnTTs.join() === `${F},${L}`);
  const more = after.constructors.find(c => c.fieldAnTTs.join() === `${F},${R},${L}`);
  const emit = step.actions.find(a => a.kind === "emit");
  const calls = step.actions.filter(a => a.kind === "call_handle");
  const [call] = calls;
  if (!last || !push || !first || !more || !emit || calls.length !== 1 || !call?.callIsPure ||
      call.fieldAnTTs.join() !== `${F},ℕ,${A}` || step.actions.some(a => a.kind === "continue")) return;

  const pop = frame.resumeDefName, reply = after.resumeDefName;
  const signature = (name: string, ...args: string[]) => defsByName.get(name)?.sig.join() === [...args, S].join();
  if (!signature(pop, R, L) || !signature(reply, A, "ℕ") ||
      fns.some(f => f.fixed.size || f.prefix.length || f.params.length !== 2 || f.catFn.caseWrap ||
        f.liveParamTypes[1] !== list || f.resultBend !== list)) return;
  const worker = fns.find(f => f.frame?.target === R);
  if (!worker || !signature(worker.antt, F, L, R)) return;
  const rec = fns.find(f => !f.frame && f.catFn.key === worker.catFn.key);
  const entry = fns.find(f => !f.frame && f.catFn.key !== worker.catFn.key);
  if (!rec || !entry || !signature(rec.antt, F, L) || !signature(entry.antt, F, L) ||
      !catalog.callers.get(rec.catFn.key)?.has(rec.catFn.key) ||
      !catalog.callers.get(rec.catFn.key)?.has(entry.catFn.key)) return;

  // Select a recurrence from the original book alone. These probes confer
  // no credit: the universal mean laws below must hold for the actual run.
  for (const [left, right] of [
    [`${rec.bend}(f, Nil{})`, "Nil{}"],
    [`${rec.bend}(f, Con{x, xs})`, `Con{f(x), ${rec.bend}(f, xs)}`],
    [`${entry.bend}(f, xs)`, `${rec.bend}(f, xs)`],
  ] as const) {
    if (catalog.source.tryLaw(`law map_shape:
  for f: Nat -> Nat
  for x: Nat
  for xs: ${list}
  {${left} == ${right} : ${list}}
def map_shape(f, x, xs):
  {==}
`)) return;
  }
  return { kind: "map" as const, F, L, S, R, A, rec, entry, into: worker.antt, pop, reply,
    handle: fn.handleCtor, nil: nil.tag, cons: cons.tag, first: first.tag, more: more.tag,
    last: last.tag, push: push.tag, emit: emit.ctorAnTT, call: call.ctorAnTT };
}

type Machine = NonNullable<ReturnType<typeof callbackMap>>;
type Run = (name: string, ...values: string[]) => string;

export function mapProofs(m: Machine, run: Run) {
  const { L, S, R, A, rec, entry, into, pop, reply, handle, nil, cons, first, more, last, push, emit, call } = m;
  const c = `M_${handle}{i}`, empty = `M_${nil}{}`, cell = `M_${cons}{x, xs}`;
  const initial = `M_${first}{${c}, xs}`, stacked = `M_${more}{${c}, r, xs}`;
  const base = `M_${last}{x}`, pushed = `M_${push}{r, x}`;
  const defer = (name: string, args: string) => `Ok{TC_${name}{}, MkCall_${name}{${args}}}`;
  const done = (xs: string) => `Ok{T_${S}{}, M_${emit}{${xs}}}`;
  const request = (a: string) => `Ok{T_${S}{}, M_${call}{${c}, x, ${a}}}`;
  const out: string[] = [];
  // Exact edges prevent stuttering and pin both copies of the handle,
  // even when distinct handles would return the same value.
  for (const [edge, lhs, rhs] of [
    ["enter", run(entry.antt, c, "xs"), defer(rec.antt, `${c}, xs`)],
    ["empty", run(rec.antt, c, empty), done(empty)],
    ["first", run(rec.antt, c, cell), request(initial)],
    ["next", run(into, c, cell, "r"), request(stacked)],
    ["unwind", run(into, c, empty, "r"), defer(pop, `r, ${empty}`)],
    ["save", run(reply, initial, "x"), defer(into, `${c}, xs, ${base}`)],
    ["push", run(reply, stacked, "x"), defer(into, `${c}, xs, ${pushed}`)],
    ["pop", run(pop, pushed, "xs"), defer(pop, `r, ${cell}`)],
    ["finish", run(pop, base, "xs"), done(cell)],
  ] as const) {
    out.push(`law map_edge_${edge}:
  for +i: Nat
  for +x: Nat
  for +xs: M_${L}
  for +r: M_${R}
  {${lhs} == ${rhs} : Val}
def map_edge_${edge}(i, x, xs, r):
  {==}
`);
  }

  // The host and result are erased. Never duplicate a live Bend function
  // or affine list. A stack denotes prepending earlier replies to ANY suffix.
  const host = "-h: Nat -> Nat -> Nat";
  const target = `-y: M_${L}`;
  const mapped = `enc_${L}(${rec.bend}(h(i), dec_${L}(xs)))`;
  const answered = `M_${cons}{x, ${mapped}}`;
  const observe = (value: string) => `{${value} == y : M_${L}}`;
  out.push(`def map_stack(s: M_${R}, xs: M_${L}) -> M_${L}:
  match s:
    case ${base}: ${cell}
    case ${pushed}: map_stack(r, ${cell})

def map_after(a: M_${A}, -x: Nat, ${host}, ${target}) -> Data:
  match a:
    case ${initial}: ${observe(answered)}
    case ${stacked}: ${observe(`map_stack(r, ${answered})`)}

def map_observe(v: Val, ${host}, ${target}) -> Data:
  match v:
    case ${done("xs")}: ${observe("xs")}
    case ${request("a")}: map_after(a, h(i, x), h, y)
    case ${defer(rec.antt, `${c}, xs`)}: ${observe(mapped)}
    case ${defer(into, `${c}, xs, r`)}: ${observe(`map_stack(r, ${mapped})`)}
    case ${defer(pop, "r, xs")}: ${observe("map_stack(r, xs)")}
    case _: Empty

law mean_${pop}:
  for +s: M_${R}
  for +xs: M_${L}
  for ${host}
  for ${target}
  {map_observe(${run(pop, "s", "xs")}, h, y) == ${observe("map_stack(s, xs)")} : Data}
def mean_${pop}(s, xs, h, y):
  match s:
    case ${base}: {==}
    case ${pushed}: {==}

law mean_${reply}:
  for +a: M_${A}
  for +x: Nat
  for ${host}
  for ${target}
  {map_observe(${run(reply, "a", "x")}, h, y) == map_after(a, x, h, y) : Data}
def mean_${reply}(a, x, h, y):
  match a:
    case ${initial}: {==}
    case ${stacked}: {==}
`);
  for (const name of [entry.antt, rec.antt, into]) {
    const under = name === into;
    const value = under ? `map_stack(r, ${mapped})` : name === entry.antt
      ? `enc_${L}(${entry.bend}(h(i), dec_${L}(xs)))` : mapped;
    out.push(`law mean_${name}:
  for +i: Nat
  for +xs: M_${L}
${under ? `  for +r: M_${R}\n` : ""}  for ${host}
  for ${target}
  {map_observe(${run(name, c, "xs", ...(under ? ["r"] : []))}, h, y) == ${observe(value)} : Data}
def mean_${name}(i, xs, ${under ? "r, " : ""}h, y):
  ${name === entry.antt ? "{==}" : `match xs:\n    case ${empty}: {==}\n    case M_${cons}{head, tail}: {==}`}
`);
  }
  const input = `map_observe(${run(entry.antt, c, `enc_${L}(xs)`)}, j => f, y)`;
  out.push(`law map_input:
  for +i: Nat
  for -f: Nat -> Nat
  for xs: ${list}
  for ${target}
  {${input} == ${observe(`enc_${L}(${entry.bend}(f, xs))`)} : Data}
def map_input(i, f, xs, y):
  %dec_enc_${L}(xs) : {${input} == ${observe(`enc_${L}(${entry.bend}(f, _))`)} : Data}
  {==}
`);
  // A non-palindromic witness for the stack convention: one earlier
  // answer, then two equal inputs. Neither reversal nor deduplication fits.
  const pair = (x: string) => `M_${cons}{${x}, M_${cons}{${x}, ${empty}}}`;
  out.push(`law map_order:
  for +i: Nat
  for +z: Nat
  for +x: Nat
  for ${host}
  for ${target}
  {map_observe(${run(into, c, pair("x"), `M_${last}{z}`)}, h, y) == ${observe(`M_${cons}{z, ${pair("h(i, x)")}}`)} : Data}
def map_order(i, z, x, h, y):
  {==}
`);
  const params = ["Nat -> Nat", list].map((type, i) => ({ name: `a${i}`, type, erased: false, proof: false }));
  const types = [rec, entry].map(f => typed(f.antt, "rg_needs", params, list, `${f.bend}(a0, a1)`));
  const arms = [`${pop}:${last}`, `${pop}:${push}`, `${reply}:${first}`, `${reply}:${more}`];
  return { out, types, arms };
}
