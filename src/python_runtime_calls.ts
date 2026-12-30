// not Bend: b2r's TypeScript backend decides how each definition runs in Python.
// Python has a short stack and no tail calls. A definition that only calls itself last
// is a loop. Any other recursion is a generator, whose waiting calls _run keeps in a list.
import { components } from "./graph.ts";
import type { IrDef, IrExpr, IrModule } from "./ir.ts";
import { mentions } from "./preconditions.ts";

/** Python stops at 100 levels of indentation. What is deeper than this becomes a function of its own. */
export const NESTING = 40;
/** The most frames that calls of plain functions can need, whatever the input is. */
const FRAMES = 64;

export interface PythonCall {
  /** It calls itself last. */
  readonly loops: boolean;
  /** It is a generator, for _run. */
  readonly suspends: boolean;
}

/** The parts of an expression, and whether the answer of each is that of the whole. */
function parts(e: IrExpr): readonly { readonly part: IrExpr; readonly last: boolean }[] {
  const all = (last: boolean, ...es: readonly IrExpr[]) => es.map((part) => ({ part, last }));
  switch (e.kind) {
    case "Ctor": case "Prim": case "Call": return all(false, ...e.args);
    case "Let": return [...all(false, ...e.bindings.map((b) => b.value)), ...all(true, e.body)];
    case "If": return [...all(false, e.cond), ...all(!e.strict, e.thenBranch, e.elseBranch)];
    case "Match": return [...all(false, e.scrutinee), ...all(true, ...e.arms.map((a) => a.body))];
    default: return [];
  }
}

interface SelfCalls { readonly last: boolean; readonly inner: boolean }

/** Whether some calls of `fn` to itself are the last thing that it does, and whether some are not. */
function selfCalls(e: IrExpr, fn: string, last = true): SelfCalls {
  const found = parts(e).map((p) => selfCalls(p.part, fn, last && p.last));
  const own = e.kind === "Call" && e.fn === fn;
  return { last: (own && last) || found.some((f) => f.last), inner: (own && !last) || found.some((f) => f.inner) };
}

const nesting = (e: IrExpr): number =>
  Math.max(0, ...parts(e).map((p) => nesting(p.part))) + (e.kind === "Match" || (e.kind === "If" && !e.strict) ? 1 : 0);

/** `printed` has the definitions with a body of their own in Python, which calls nothing. */
export function planCalls(ir: IrModule, printed?: { has(name: string): boolean }): ReadonlyMap<string, PythonCall> {
  const defs = new Map(ir.defs.map((d) => [d.shortName, d]));
  const calls = new Map(ir.defs.map((d) => [d.shortName, new Set<string>()]));
  for (const [name, found] of calls) if (!printed?.has(name)) mentions(defs.get(name)!.body, (e) => {
    if (e.kind === "Call" && defs.has(e.fn)) found.add(e.fn);
    return false;
  });
  const plan = new Map<string, PythonCall>();
  const frames = new Map<string, number>();
  // Each group comes after those that it calls.
  for (const group of components(defs.keys(), (name) => calls.get(name)!)) {
    const members = group.map((name): readonly [IrDef, SelfCalls, number] => {
      const def = defs.get(name)!;
      return printed?.has(name) ? [def, { last: false, inner: false }, 0] : [def, selfCalls(def.body, name), nesting(def.body)];
    });
    const outside = [...new Set(group.flatMap((name) => [...calls.get(name)!]))].filter((name) => !group.includes(name));
    const cost = (suspends: boolean) => Math.max(0, ...outside.map((name) => {
      const own = plan.get(name)!.suspends;
      // Generators run side by side. A plain function has to start _run for one.
      return frames.get(name)! + (own ? (suspends ? -1 : 1) : 0);
    })) + 1 + Math.max(0, ...members.map(([, , deep]) => Math.floor(deep / (NESTING - 2))));
    const suspends = group.length > 1 || cost(false) > FRAMES ||
      // A part of a body that became a function cannot continue the loop around it.
      members.some(([, self, deep]) => self.inner || (self.last && deep >= NESTING - 2));
    for (const [def, self] of members) {
      plan.set(def.shortName, { loops: self.last, suspends });
      frames.set(def.shortName, cost(suspends));
    }
  }
  return plan;
}
