// not Bend: b2r's TypeScript bridge emits crate-specific continuation equalities for Bend to check.
import type { Source, Term } from "../book.ts";
import { io } from "../types.ts";
import type { CrateModel } from "./effects_core.ts";
import { opaqueSlot } from "./file_replies.ts";
import { quote } from "./spec_common.ts";

function bare(t: Term): Term {
  while (t.$ === "Ann") t = t.x;
  return t;
}

function call(t: Term, key: string, arity: number) {
  const args: Term[] = [];
  t = bare(t);
  while (t.$ === "App") {
    args.unshift(bare(t.x));
    t = bare(t.f);
  }
  if (t.$ === "Ref" && t.k === key && args.length === arity) return args;
}

function binder(t: Term) {
  if (t.$ === "Lam" && "i" in t && typeof t.i === "number") return { level: t.i, body: bare(t.f) };
}

// Read the original binds before the translator shares their tails. In
// particular, the same name can denote a different reply at every open.
function sequence(source: Source, key: string, handler: string) {
  const decl = source.book.tlds[key];
  if (decl?.$ !== "Def" || !decl.v) return;
  const path = binder(bare(source.bend.term_lower(decl.v)));
  if (!path) return;
  const modes: string[] = [];
  const scores = new Map<number, string>();
  let body = path.body;
  for (;;) {
    const first = call(body, "IO.bind", 4);
    if (!first) break;
    const open = call(first[2]!, "File.open", 2);
    const reply = binder(first[3]!);
    if (!open || !reply || open[0]?.$ !== "Var" || open[0].i !== path.level || open[1]?.$ !== "Lit") return;
    const next = call(reply.body, "IO.bind", 4);
    if (!next) return;
    const arg = call(next[2]!, handler, 1)?.[0];
    const score = binder(next[3]!);
    if (!score || arg?.$ !== "Var" || arg.i !== reply.level) return;
    scores.set(score.level, `score${modes.length}`);
    modes.push(source.show(open[1]));
    body = score.body;
  }
  const result = call(body, "IO.pure", 2)?.[1];
  if (!result || modes.length < 2) return;

  // No request, free variable or discarded score in the final Nat expression.
  const used = new Set<number>();
  function render(t: Term): string | undefined {
    if (t.$ === "Var") {
      used.add(t.i);
      return scores.get(t.i);
    }
    if (t.$ === "Lit") return source.show(t);
    for (const op of ["Nat.add", "Nat.mul"]) {
      const args = call(t, op, 2);
      if (!args) continue;
      const x = render(args[0]!);
      const y = render(args[1]!);
      if (x && y) return `${op}(${x}, ${y})`;
    }
  }
  const value = render(result);
  if (value && used.size === modes.length) return { modes, value };
}

const op = "IO.OP<Maybe<&1, Nat>>";

// Both laws use exactly the same bridge, even when a particular handler
// ignores the error code. Rewrite on the source side, never in the table.
function meaning(name: string, fields: string[], types: string[], answer: string,
  left: (r: string) => string, right: (r: string) => string) {
  const fail = left("Fail{Tuple{code, msg}}");
  const vars = fields.map((f, i) => `  for +${f}: ${types[i]}\n`).join("");
  return `law mean_${name}:
${vars}  for reply: ${answer}
  {${left("reply")} == ${right("reply")} : ${op}}
def mean_${name}(${[...fields, "reply"].join(", ")}):
  match reply:
    case Done{f}: {==}
    case Fail{Tuple{+code, +msg}}:
      %u32_from_to(code) : {${fail} == ${right("Fail{Tuple{_, msg}}")} : ${op}}
      %dec_enc_Text(msg) : {${fail} == ${right("Fail{Tuple{U32.from_nat(U32.to_nat(code)), _}}")} : ${op}}
      {==}
`;
}

export function fileRows(model: CrateModel, source: Source, handle: string, deferred: ReadonlySet<string>, fuel: string) {
  if (model.steps.size !== 1 || model.afters.size !== 2 || model.closures.size || model.frames.size ||
      model.usesBig || model.hasHidden || model.fns.length !== 2) return;
  const file = model.typeByAnTT.get(handle);
  if (file?.kind !== "handle" || file.bend !== "File" || !file.handleCtorAnTT || file.localCtors.length) return;
  const step = [...model.steps.values()][0]!;
  if (!step.isIO || step.resBend !== "Nat" || step.resAnTT !== "ℕ") return;
  const after = (callee: string) => {
    const tag = step.actions.find(a => a.bendCallee === callee)?.afterAnTT;
    if (tag) return model.afters.get(tag);
  };
  const open = after("File.open");
  const unit = after("File.close");
  if (!open || !unit || after("IO.print") !== unit || unit.ansBend !== "Unit" || unit.destructuresAns ||
      open.stepAnTT !== step.stepAnTT || unit.stepAnTT !== step.stepAnTT ||
      step.actions.some(a => a.kind === "io_effect" && !["File.open", "File.close", "IO.print"].includes(a.bendCallee!))) return;
  const result = model.typeByAnTT.get(open.ansAnTT);
  const done = result?.variants.find(v => v.bend === "Done" && v.liveFieldAnTTs.join() === handle);
  const fail = result?.variants.find(v => v.bend === "Fail" && v.liveFieldAnTTs.length === 1);
  if (!done || !fail || result?.variants.length !== 2) return;
  const error = model.typeByAnTT.get(fail.liveFieldAnTTs[0]!);
  const pair = error?.variants[0];
  if (!error?.encName || error.variants.length !== 1 || pair?.bend !== "Tuple" ||
      pair.liveFieldBends.join() !== "U32,String") return;

  if (model.fns.some(f => f.frame || f.params.length !== 1 || f.prefix.length || f.fixed.size ||
      f.argCodes.length !== 1 || f.resultAnTT !== step.stepAnTT || io(f.catFn.result) !== "Nat" || deferred.has(f.antt))) return;
  const entry = model.fns.find(f => f.liveParamTypes[0] === "String");
  const handler = model.fns.find(f => f.argCodes[0] === result.code);
  if (!entry || !handler || entry === handler) return;
  const row = sequence(source, entry.catFn.key, handler.catFn.key);
  if (!row || row.modes.length !== open.constructors.length) return;
  const simple = (t: string) => t === "Text" || t === "ℕ";
  if (unit.constructors.some(c => !c.fieldAnTTs.every(simple)) ||
      model.thenHelpers.some(h => !deferred.has(h.antt) || h.retAnTT !== step.stepAnTT || !h.argAnTTs.every(simple))) return;

  // No file is live across an open. Only the mirror enters Val; only the
  // actual successful reply supplies the unique affine slot to dec_Step.
  const bridge = `def run_file_reply(reply: ${open.ansBend}, k: Val -> Maybe<&1, File> -> ${op}) -> ${op}:
  match reply:
    case Done{f}: k(Ok{${result.code}{}, M_${done.antt}{M_${file.handleCtorAnTT}{0n}}}, Some{f})
    case Fail{Tuple{code, msg}}: k(Ok{${result.code}{}, M_${fail.antt}{${error.encName}(Tuple{code, msg})}}, None{})
`;
  const run = (fn: string, args: string) => (r: string) =>
    `run_file_reply(${r}, val => slot => dec_${step.stepAnTT}(${fuel}, run(d_${fn}(), ${quote(fn)}, [val${args}]), slot))`;
  const handlerLaw = meaning(handler.antt, [], [], open.ansBend, run(handler.antt, ""),
    r => `${handler.bend}(${r})(Maybe<&1, Nat>, v => Emit{Some{v}})`);

  const cases: string[] = [];
  const laws: string[] = [];
  const arms: string[] = [];
  for (let i = 0; i < row.modes.length; i++) {
    // Each prefix has a unique layout; the last open does not save the path.
    const path = i + 1 < row.modes.length;
    const layout = [...(path ? ["Text"] : []), ...Array<string>(i).fill("ℕ")];
    const matches = open.constructors.filter(c => c.fieldAnTTs.join() === layout.join());
    const c = matches[0];
    if (!c || matches.length !== 1) return;
    const fields = [...(path ? ["path"] : []), ...Array.from({ length: i }, (_, j) => `score${j}`)];
    const state = `M_${c.tag}{${fields.join(", ")}}`;
    let tail = `Emit{Some{${row.value}}}`;
    for (let j = row.modes.length - 1; j >= i; j--) {
      tail = `${handler.bend}(${j === i ? "reply" : `reply${j}`})(Maybe<&1, Nat>, score${j} => ${tail})`;
      if (j !== i) tail = `File.open(dec_Text(path), ${row.modes[j]})(Maybe<&1, Nat>, reply${j} => ${tail})`;
    }
    // tableRanges reads the pattern on its own line, as for other dec_After arms.
    cases.push(`    case M_${c.tag}{${fields.map(f => `+${f}`).join(", ")}}:\n      ${tail}`);
    arms.push(`${open.resumeDefName}:${c.tag}`);
    laws.push(meaning(`${open.resumeDefName}_${c.tag}`, fields, layout.map(t => model.typeByAnTT.get(t)!.elType),
      open.ansBend, run(open.resumeDefName, `, Ok{T_${open.afterAnTT}{}, ${state}}`),
      r => `dec_${open.afterAnTT}(${state}, ${r})`));
  }
  const decoder = `def dec_${open.afterAnTT}(next: M_${open.afterAnTT}, reply: ${open.ansBend}) -> ${op}:
  match next:
${cases.join("\n")}
`;
  return { open, unit, decoder, bridge, arms, laws, handler, handlerLaw, opacity: opaqueSlot(file.handleCtorAnTT) };
}
