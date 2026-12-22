import type { IrDef, IrExpr, IrModule } from "./ir.ts";
import { Names } from "./names.ts";

// Two things hold in Bend that the target has to be told: a Nat has no upper
// bound that a proof can see, while a u64 has one, and the index of a type can
// rule out a branch. For each function that adds, multiplies or has such a
// branch, itself or through a call, derive a second function with the same
// shape. It says whether every result fits and no impossible branch is taken.
const LIMIT: IrExpr = { kind: "NatLit", value: 1n << 64n };
const TRUE: IrExpr = { kind: "BoolLit", value: true };

const isTrue = (e: IrExpr) => e.kind === "BoolLit" && e.value;

const all = (conditions: readonly IrExpr[]): IrExpr =>
  conditions.filter((c) => !isTrue(c)).reduceRight<IrExpr>(
    (rest, c) => (isTrue(rest) ? c : { kind: "Prim", op: "Bool.and", args: [c, rest] }), TRUE);

const grows = (e: IrExpr) => e.kind === "Prim" && (e.op === "Nat.add" || e.op === "Nat.mul");

/** Whether some expression in it passes the test. */
export function mentions(node: unknown, test: (e: IrExpr) => boolean): boolean {
  if (typeof node !== "object" || node === null) return false;
  return test(node as IrExpr) || Object.values(node).some((child) => mentions(child, test));
}

/** The conditions, by the short name of the function that each belongs to. */
export function preconditions(ir: IrModule): ReadonlyMap<string, IrDef> {
  const needed = new Set<string>();
  for (let before = -1; before !== needed.size;) {
    before = needed.size;
    for (const def of ir.defs) {
      if (mentions(def.body, (e) => grows(e) || e.kind === "Impossible" || (e.kind === "Call" && needed.has(e.fn)))) needed.add(def.shortName);
    }
  }
  // Base has a Nat.read.fits. No name in Bend has a space.
  const nameOf = (shortName: string) => `${shortName} fits`;

  const fits = (e: IrExpr): IrExpr => {
    switch (e.kind) {
      case "Prim":
        return all([...e.args.map(fits), ...(grows(e) ? [{ kind: "Prim", op: "Nat.is_lt", args: [e, LIMIT] } as IrExpr] : [])]);
      case "Call":
        return all([...e.args.map(fits), ...(needed.has(e.fn) ? [{ kind: "Call", fn: nameOf(e.fn), args: e.args } as IrExpr] : [])]);
      case "Ctor":
        return all(e.args.map(fits));
      case "Impossible":
        return { kind: "BoolLit", value: false };
      case "If": {
        const [yes, no] = [fits(e.thenBranch), fits(e.elseBranch)];
        const branches: IrExpr = isTrue(yes) && isTrue(no) ? TRUE
          : { kind: "If", cond: e.cond, thenBranch: yes, elseBranch: no, resultType: { kind: "Bool" } };
        return all([fits(e.cond), branches]);
      }
      case "Let": {
        const body = fits(e.body);
        return all([...e.bindings.map((b) => fits(b.value)), isTrue(body) ? TRUE : { ...e, body }]);
      }
      case "Match": {
        const arms = e.arms.map((a) => ({ ...a, body: fits(a.body) }));
        return all([fits(e.scrutinee), arms.every((a) => isTrue(a.body)) ? TRUE : { ...e, arms }]);
      }
      default:
        return TRUE;
    }
  };

  const taken = new Names([
    ...ir.defs.map((d) => d.anttName),
    ...ir.adts.flatMap((a) => [a.shortName, ...a.ctors.map((c) => c.shortName)]),
    ...(ir.trees?.sizes.values() ?? []),
    ...ir.adts.flatMap((a) => a.anyName ?? []),
    ...Object.values(ir.support ?? {}),
    ...ir.defs.flatMap((d) => d.params.map((p) => p.rustName)),
  ]);
  const conditions = new Map<string, IrDef>();
  for (const def of ir.defs) {
    if (!needed.has(def.shortName)) continue;
    const anttName = taken.condition(def.anttName);
    conditions.set(def.shortName, {
      ...def, shortName: nameOf(def.shortName), anttName, returnType: { kind: "Bool" }, body: fits(def.body), calls: new Set(),
    });
  }
  return conditions;
}
