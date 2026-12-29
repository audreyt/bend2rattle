// not Bend: b2r's fallback reader opens AnTT equations; Bend checks the resulting caller law.
import { expr, type Definition, type Expr } from "./antt.ts";
import type { Catalog } from "./catalog.ts";
import { arms, reduce, select, type Scope } from "./clauses.ts";
import type { Reader } from "./reader.ts";
import { reject } from "./source.ts";
import { checkForwarder } from "./stored.ts";

// A match on a call normally stays a match. For a stored program, keeping
// its field abstract loses the local constructor needed by start. Open just
// one non-dispatching producer, never a recursive search for a constructor.
function openBox(c: Catalog, e: Expr): Expr {
  const x = e.args[0];
  if (e.head !== "elim" || !x || e.args.length !== 2) return e;
  const producer = c.functions.get(x.head);
  if (!producer || producer.frame || producer.caseWrap || producer.def.typeParams?.length) return e;
  const [row] = producer.def.clauses;
  if (!row || producer.def.clauses.length !== 1 || (!c.byCtor.has(row.body.head) && row.body.head !== "let") ||
      row.patterns.some((p) => p.args.length || c.byCtor.has(p.head))) return e;
  const { type } = arms(c.specs, e);
  if (producer.def.types.at(-1) !== type || c.data.get(type)?.size !== 1) return e;
  const box = select(c, producer.def, x.args);
  if (c.byCtor.get(box.head) !== type) return e;
  return reduce(c, expr("elim", box, ...e.args.slice(1)));
}

// Each non-terminal branch must actually have been opened on this path.
// Halt and Exit need no reply; check their forwarding even when the local
// program never stops early. The # names cannot occur in parsed AnTT.
function checkBranches(c: Catalog, bind: Definition, seen: Set<string>) {
  const [source, , target] = bind.types;
  const tags = source && c.data.get(source);
  if (!source || !target || !tags) reject(`missing step types for ${bind.name}`);
  for (const [tag, fields] of tags) {
    const terminal = ["Halt", "Exit"].find((k) => tag === k + source.slice(4));
    if (!terminal) {
      if (!seen.has(tag)) reject(`unread case ${bind.name}:${tag}`);
      continue;
    }
    const xs = fields.map((_, i) => expr(`#field${i}`));
    const actual = select(c, bind, [expr(tag, ...xs), expr("#stack")]);
    const expected = expr(terminal + target.slice(4), ...xs);
    if (c.data.get(target)?.get(expected.head)?.join() !== fields.join() ||
        JSON.stringify(actual) !== JSON.stringify(expected)) reject(`changed forwarding of ${tag}`);
  }
}

// Evaluate bind(start(local), frame), then bind(resume(inner, reply), frame).
// Never identify Step<A> with IO.OP<A>: the former can still make requests.
// Reading the *outer* step follows the actual forwarding continuation and
// eventually the frame, with the reader's ordinary fresh binders and fuel.
export function readStoredBind(reader: Reader, term: Expr, type: string, scope: Scope, active: Map<string, Set<string>>): string | undefined {
  const c = reader.c;
  if (term.head === "elim") {
    const body = term.args[1]?.args[1];
    if (!body || term.args.length !== 2 || !c.generated.get(reduce(c, body).head)?.startsWith("bind.")) return;
  }
  const e = openBox(c, term);
  if (!c.generated.get(e.head)?.startsWith("bind.") || e.args.length !== 2) return;
  const bind = c.specs.defs.get(e.head);
  const [call, stack] = e.args;
  if (!bind || bind.typeParams?.length || !call || !stack) return;
  const [source, frames, target] = bind.types;
  if (bind.types.length !== 3 || !source || !target || !frames?.startsWith("Frames") ||
      !c.data.has(source) || !c.isStep(source) || !c.data.has(target) || !c.isStep(target)) return;
  const changing = source !== target;
  if (changing && (target !== c.label(type) || frames !== `Frames${source.slice(4)}In${target.slice(4)}`)) return;
  const op = reduce(c, call);
  const frame = reduce(c, stack);
  const origin = c.generated.get(op.head);
  if (!origin || !/^(start|resume)\./.test(origin)) return;
  const start = origin?.startsWith("start.");
  const seen = active.get(bind.name);
  if (changing && (start ? seen : !seen || !origin.startsWith("resume.After"))) return;
  const dispatch = c.specs.defs.get(op.head);
  const first = op.args[0];
  if (!dispatch || dispatch.typeParams?.length || !first ||
      op.args.length !== (start ? 1 : 2) || dispatch.types.length !== op.args.length + 1 ||
      dispatch.types.at(-1) !== source || c.byCtor.get(frame.head) !== frames ||
      c.data.get(frames)?.get(frame.head)?.length !== frame.args.length) return;
  const state = openBox(c, reduce(c, first));
  const domain = dispatch.types[0];
  if (!domain || c.byCtor.get(state.head) !== domain || state.head === `${domain}Handle` ||
      c.data.get(domain)?.get(state.head)?.length !== state.args.length) return;
  const step = select(c, dispatch, [state, ...op.args.slice(1)], reader.used);
  if (c.byCtor.get(step.head) !== source || c.data.get(source)?.get(step.head)?.length !== step.args.length) {
    reject(`unresolved stored step ${step.head}`);
  }
  // Same-result bind has recursive Continue cases: check the forwarding
  // equations symbolically, even when the local start never reaches them.
  if (!changing) checkForwarder(reader, bind);
  const forwarded = select(c, bind, [step, frame], reader.used);
  if (!changing) return reader.read(forwarded, type, scope);
  if (seen) {
    seen.add(step.head);
    return reader.read(forwarded, type, scope);
  }
  const path = new Set([step.head]);
  active.set(bind.name, path);
  try {
    const result = reader.read(forwarded, type, scope);
    checkBranches(c, bind, path);
    return result;
  } finally {
    active.delete(bind.name);
  }
}
