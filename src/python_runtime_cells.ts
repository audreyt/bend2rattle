// not Bend: b2r's TypeScript backend holds the cells of shared arrays in one Python tuple.
// The IR has a linked list of them, which each access takes apart. As in wasm_arrays.ts,
// only the three operations that ir.cellStore names change, and nothing else may look inside.
import type { IrAdt, IrDef, IrModule } from "./ir.ts";
import { mentions } from "./preconditions.ts";

export interface PythonCells {
  /** The type whose only visible value is the store without a cell. */
  readonly adt: string;
  /** The body of each operation, on its parameters p0, p1, ... */
  readonly bodies: ReadonlyMap<string, readonly string[]>;
}

export const RULED_OUT = "raise _b.ValueError('a case that the source types rule out')";

export function pythonCells(ir: IrModule): PythonCells | undefined {
  const store = ir.cellStore;
  const cells = store && ir.adtByName.get(store.cells);
  if (!cells) return;
  const holds = (def: IrDef, ...params: readonly string[]) =>
    def.params.length === params.length && def.params.every(({ type }, i) =>
      params[i] === "cells" ? type.kind === "Adt" && type.name === cells.shortName : params[i] === "index" ? type.kind === "Nat" : true);
  /** The operation answers with a value and the store after it. */
  const pairs = (def: IrDef) => {
    const answer: IrAdt | undefined = def.returnType.kind === "Adt" ? ir.adtByName.get(def.returnType.name) : undefined;
    const last = answer?.ctors[0]?.fields[1]?.type;
    return answer?.ctors.length === 1 && answer.ctors[0]!.fields.length === 2 && last?.kind === "Adt" && last.name === cells.shortName;
  };
  const bodies = new Map<string, readonly string[]>();
  for (const [name, fits, body] of [
    [store.allocate, (d: IrDef) => holds(d, "block", "cells") && pairs(d), ["return (0, _b.len(p1), (*p1, p0))"]],
    [store.take, (d: IrDef) => holds(d, "index", "cells") && pairs(d),
      ["if p0 >= _b.len(p1):", `    ${RULED_OUT}`, "return (0, p1[p0], p1[:p0] + p1[p0 + 1:])"]],
    [store.put, (d: IrDef) => holds(d, "index", "block", "cells") && d.returnType.kind === "Adt" && d.returnType.name === cells.shortName,
      ["if p0 > _b.len(p2):", `    ${RULED_OUT}`, "return (*p2[:p0], p1, *p2[p0:])"]],
  ] as const) {
    if (name === undefined) continue;
    const def = ir.defByName.get(name);
    if (!def || !fits(def)) return;
    bodies.set(name, body);
  }
  const inspected = ir.defs.some((d) => !bodies.has(d.shortName) && (
    mentions(d.body, (e) => (e.kind === "Ctor" && e.adt === cells.shortName && e.args.length > 0) ||
      (e.kind === "Match" && e.arms.some(({ pattern: p }) => p.kind === "Ctor" && p.adt === cells.shortName)))));
  return inspected ? undefined : { adt: cells.shortName, bodies };
}
