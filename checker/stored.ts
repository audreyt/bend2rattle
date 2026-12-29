// not Bend: b2r's fallback reader opens parsed AnTT equations, not source bodies.
import { expr, type Definition, type Expr } from "./antt.ts";
import { reduce, select, type Scope } from "./clauses.ts";
import type { Reader } from "./reader.ts";
import { reject } from "./source.ts";
import { arrow, io, unparen } from "./types.ts";

const same = (a: Expr, b: Expr) => JSON.stringify(a) === JSON.stringify(b);

// A step can be forwarded through a stack of the same result type. Check the
// forwarding equations even for Continue cases not taken by this particular
// stored action. The # symbols cannot occur in parsed AnTT. In particular, an
// arbitrary old continuation must be resumed with the *actual* reply before
// reattaching the caller's stack, not replaced by a known continuation.
export function checkForwarder({ c, used }: Reader, bind: Definition, answer?: string) {
  const [step, frames] = bind.types;
  const tags = step && c.data.get(step);
  if (!step || !tags || !c.isStep(step) || !frames?.startsWith("Frames") ||
      bind.types.length !== 3 || bind.types[2] !== step) reject(`unsupported forwarder ${bind.name}`);
  const resume = (target: string) => {
    const matches = [...c.generated].filter(([name, origin]) =>
      origin.startsWith("resume.") && c.specs.defs.get(name)?.types[0] === target);
    const name = matches[0]?.[0];
    const def = name && c.specs.defs.get(name);
    if (!def || matches.length !== 1 || def.types.length !== 3 || def.types[2] !== step || def.typeParams?.length) {
      reject(`ambiguous or missing resume for ${target}`);
    }
    return def;
  };
  const pop = resume(frames);
  if (answer !== undefined && pop.types[1] !== answer) reject(`wrong answer for ${frames}`);
  const stack = expr("#stack"), next = expr("#next"), reply = expr("#reply");
  for (const [tag, fields] of tags) {
    const args = fields.map((_, i) => expr(`#field${i}`));
    const input = expr(tag, ...args);
    const out = select(c, bind, [input, stack], used);
    if (tag.startsWith("Emit")) {
      if (fields.length !== 1 || fields[0] !== pop.types[1] || !same(out, expr(pop.name, stack, ...args))) {
        reject(`changed return in ${bind.name}`);
      }
      continue;
    }
    if (tag.startsWith("Exit") || tag.startsWith("Halt")) {
      if (!same(out, input)) reject(`changed termination in ${bind.name}`);
      continue;
    }
    const from = fields.at(-1);
    const forwarded = tags.get(out.head);
    const to = forwarded?.at(-1);
    const state = out.args.at(-1);
    const isContinue = tag.startsWith("Continue");
    // Only an internal return through this frame can switch tags.
    if (!from || !to?.startsWith("After") || !state || c.byCtor.get(state.head) !== to ||
        !forwarded || forwarded.length !== fields.length || forwarded[0] !== fields[0] ||
        (isContinue && (fields.length !== 2 || !out.head.startsWith("Continue"))) ||
        (!(isContinue && from === frames) && (!from.startsWith("After") || out.head !== tag)) ||
        !same(out, expr(out.head, ...args.slice(0, -1), state))) reject(`changed request ${tag} in ${bind.name}`);
    const before = resume(from), after = resume(to);
    const captured = c.data.get(to)?.get(state.head);
    if (before.types[1] !== after.types[1] || (isContinue && fields[0] !== before.types[1]) ||
        captured?.length !== 2 || captured[0] !== frames || captured[1] !== from ||
        !same(state, expr(state.head, stack, args.at(-1) ?? reject("missing continuation")))) {
      reject(`changed continuation for ${tag} in ${bind.name}`);
    }
    const wrapped = expr(state.head, stack, next);
    const actual = select(c, after, [wrapped, reply], used);
    if (!same(actual, expr(bind.name, expr(before.name, next, reply), stack))) {
      reject(`changed forwarding in ${bind.name}: resume for ${tag}`);
    }
  }
}

// Only a local unary closure with the same answer as its caller. In
// particular this is not a rule for start.IO, host handles or .into.
export function storedApplication(reader: Reader, e: Expr, type: string, scope: Scope) {
  const { c, used } = reader;
  const bind = c.specs.defs.get(e.head);
  const [op, stack] = e.args;
  if (!bind || !op || !stack || e.args.length !== 2 || bind.types.length !== 3 || bind.typeParams?.length) return;
  const [step, frame, result] = bind.types;
  if (!step || step !== result || !c.data.has(step) || !c.isStep(step) || !frame?.startsWith("Frames")) return;
  const call = reduce(c, op);
  const dispatch = c.specs.defs.get(call.head);
  const origin = c.generated.get(call.head);
  if (!dispatch || !origin?.startsWith("apply.") || origin.includes(".into.") || dispatch.typeParams?.length) return;
  const f = call.args[0];
  const local = f && !f.args.length && scope.get(f.head);
  if (!local || local.inline || local.erased || call.args.length !== 2) return;
  const fn = unparen(local.type);
  const { inputs, result: program } = arrow(fn);
  const answer = io(program);
  const [input] = inputs;
  if (!fn.startsWith("@") || !answer || !input || inputs.length !== 1 || type !== `IO.OP<${answer}>` || c.label(type) !== step) return;
  const closure = c.label(fn);
  const tags = c.data.get(closure);
  if (!tags || tags.has(`${closure}Handle`) || dispatch.types.length !== 3 ||
      dispatch.types[0] !== closure || dispatch.types[1] !== c.target(input) || dispatch.types[2] !== step) return;
  // Reader.closure must decode the tags with this very dispatcher.
  for (const [name, origin] of c.generated) {
    if (name !== dispatch.name && origin.startsWith("apply.") && !origin.includes(".into.") &&
        c.specs.defs.get(name)?.types[0] === closure) reject(`ambiguous dispatcher for ${closure}`);
  }
  const state = reduce(c, stack);
  if (c.byCtor.get(state.head) !== frame || c.data.get(frame)?.get(state.head)?.length !== state.args.length) return;
  checkForwarder(reader, bind, c.target(answer));
  // A neutral application proves no dispatcher case. Every closure tag
  // still needs independent grounding at construction in the reader.
  used.add(dispatch.name);
  return { call, program, state, frame, answer };
}
