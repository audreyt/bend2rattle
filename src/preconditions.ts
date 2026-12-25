import type { IrDef, IrExpr, IrModule, IrType } from "./ir.ts";
import { Names } from "./names.ts";
import type { StructuralTypes } from "./structural.ts";

// Two things hold in Bend that the target has to be told: a Nat has no upper
// bound that a proof can see, while a u64 has one, and the index of a type can
// rule out a branch. For each function that adds, multiplies or has such a
// branch, itself or through a call, derive a second function with the same
// shape. It says whether every result fits and no impossible branch is taken.
const LIMIT: IrExpr = { kind: "NatLit", value: 1n << 64n };
const TRUE: IrExpr = { kind: "BoolLit", value: true };

const grows = (e: IrExpr) => e.kind === "Prim" && (e.op === "Nat.add" || e.op === "Nat.mul");

/** Whether some expression in it passes the test. */
export function mentions(node: unknown, test: (e: IrExpr) => boolean): boolean {
  if (typeof node !== "object" || node === null) return false;
  return test(node as IrExpr) || Object.values(node).some((child) => mentions(child, test));
}

// Both the precondition and the number of calls follow the same branches
// as the program. Include work in the arguments before the call itself.
function collect(empty: IrExpr, op: "Bool.and" | "Nat.add", own: (e: IrExpr) => IrExpr) {
  const combine = (parts: IrExpr[]) => parts.reduceRight<IrExpr>((rest, part) =>
    part === empty ? rest : rest === empty ? part : { kind: "Prim", op, args: [part, rest] }, empty);
  const visit = (e: IrExpr): IrExpr => {
    switch (e.kind) {
      case "Prim":
      case "Call":
      case "Ctor":
        return combine([...e.args.map(visit), own(e)]);
      case "If": {
        const [yes, no] = [visit(e.thenBranch), visit(e.elseBranch)];
        const branches: IrExpr = yes === empty && no === empty ? empty
          : { ...e, thenBranch: yes, elseBranch: no, resultType: { kind: op === "Bool.and" ? "Bool" : "Nat" } };
        return combine([visit(e.cond), branches]);
      }
      case "Let": {
        const body = visit(e.body);
        return combine([...e.bindings.map((b) => visit(b.value)), body === empty ? empty : { ...e, body }]);
      }
      case "Match": {
        const arms = e.arms.map((a) => ({ ...a, body: visit(a.body) }));
        return combine([visit(e.scrutinee), arms.every((a) => a.body === empty) ? empty : { ...e, arms }]);
      }
      default:
        return own(e);
    }
  };
  return visit;
}

// A later argument can grow without bound. Count this call plus every
// recursive call below it instead of packing the argument sizes into a Nat.
export function callCount(def: IrDef): IrDef {
  const shortName = `${def.shortName} calls`;
  const zero: IrExpr = { kind: "NatLit", value: 0n };
  const one: IrExpr = { kind: "NatLit", value: 1n };
  const count = collect(zero, "Nat.add", (e) =>
    e.kind === "Call" && e.fn === def.shortName ? { ...e, fn: shortName } : zero);
  return {
    ...def, shortName, anttName: `${def.anttName}-calls`, returnType: { kind: "Nat" },
    body: { kind: "Prim", op: "Nat.add", args: [one, count(def.body)] }, calls: new Set(),
  };
}

/** The definitions that compute a sum, product, impossible branch, or call another guarded one. */
export function guardedDefs(ir: Pick<IrModule, "defs">): Set<string> {
  const needed = new Set<string>();
  for (let before = -1; before !== needed.size;) {
    before = needed.size;
    for (const def of ir.defs) {
      if (mentions(def.body, (e) => grows(e) || e.kind === "Impossible" || (e.kind === "Call" && needed.has(e.fn)))) needed.add(def.shortName);
    }
  }
  return needed;
}

// Primitives whose AnTT model puts an operand inside a cond branch even though
// Rust evaluates it unconditionally. Binding a guarded operand first keeps the
// spec and its `_fits` guard aligned without weakening guard checking.
const HIDDEN_OPERAND: Readonly<Record<string, { readonly index: number; readonly type: IrType }>> = {
  "U32.div": { index: 0, type: { kind: "U32" } },
  "U32.mod": { index: 0, type: { kind: "U32" } },
  "U32.shln": { index: 0, type: { kind: "U32" } },
  "U32.shrn": { index: 0, type: { kind: "U32" } },
  "F32.atan2": { index: 1, type: { kind: "F32" } },
};

const needsGuard = (e: IrExpr, needed: ReadonlySet<string>) =>
  mentions(e, (x) => grows(x) || x.kind === "Impossible" || (x.kind === "Call" && needed.has(x.fn)));

const isMatch = (e: IrExpr): boolean => e.kind === "Let" ? isMatch(e.body) : e.kind === "Match";

/** Bind guarded operands of conditional primitives before the primitive itself. */
export function hoistGuardedOperands(ir: IrModule, types: StructuralTypes): void {
  const needed = guardedDefs(ir);
  if (!needed.size) return;
  for (const def of ir.defs) {
    if (!needed.has(def.shortName)) continue;
    const locals = types.names.locals(def.params.map((p) => p.rustName));
    mentions(def.body, (e) => {
      if (e.kind === "Var") locals.claim(e.name);
      else if (e.kind === "Let") for (const b of e.bindings) locals.claim(b.name);
      else if (e.kind === "Match") {
        for (const a of e.arms) {
          if (a.pattern.kind === "Ctor") for (const b of a.pattern.binds) locals.claim(b);
          else if ((a.pattern.kind === "NatSucc" || a.pattern.kind === "Wildcard") && a.pattern.bind) locals.claim(a.pattern.bind);
        }
      }
      return false;
    });
    const rewrite = (e: IrExpr): IrExpr => {
      switch (e.kind) {
        case "Prim": {
          const args = e.args.map(rewrite);
          const hidden = HIDDEN_OPERAND[e.op];
          const operand = hidden && args[hidden.index];
          if (!hidden || !operand || operand.kind === "Var" || !needsGuard(operand, needed)) {
            return args.every((a, i) => a === e.args[i]) ? e : { ...e, args };
          }
          const bindings: Extract<IrExpr, { kind: "Let" }>["bindings"] = [];
          const next = [...args];
          // Preserve left-to-right evaluation when hoisting a later operand.
          if (hidden.index > 0) {
            for (let i = 0; i < hidden.index; i++) {
              const prev = next[i]!;
              if (prev.kind === "Var" || prev.kind === "NatLit" || prev.kind === "U32Lit" || prev.kind === "F32Lit" || prev.kind === "BoolLit") continue;
              const name = locals.claim("b2r_arg");
              bindings.push({ name, value: prev, ...(isMatch(prev) ? { type: hidden.type } : {}) });
              next[i] = { kind: "Var", name };
            }
          }
          const name = locals.claim("b2r_arg");
          bindings.push({ name, value: operand, ...(isMatch(operand) ? { type: hidden.type } : {}) });
          next[hidden.index] = { kind: "Var", name };
          return { kind: "Let", bindings, body: { ...e, args: next } };
        }
        case "Call":
        case "Ctor": {
          const args = e.args.map(rewrite);
          return args.every((a, i) => a === e.args[i]) ? e : { ...e, args };
        }
        case "If": {
          const [cond, thenBranch, elseBranch] = [rewrite(e.cond), rewrite(e.thenBranch), rewrite(e.elseBranch)];
          return cond === e.cond && thenBranch === e.thenBranch && elseBranch === e.elseBranch ? e : { ...e, cond, thenBranch, elseBranch };
        }
        case "Let": {
          const bindings = e.bindings.map((b) => {
            const value = rewrite(b.value);
            return value === b.value ? b : { ...b, value };
          });
          const body = rewrite(e.body);
          return body === e.body && bindings.every((b, i) => b === e.bindings[i]) ? e : { ...e, bindings, body };
        }
        case "Match": {
          const scrutinee = rewrite(e.scrutinee);
          const arms = e.arms.map((a) => {
            const body = rewrite(a.body);
            return body === a.body ? a : { ...a, body };
          });
          return scrutinee === e.scrutinee && arms.every((a, i) => a === e.arms[i]) ? e : { ...e, scrutinee, arms };
        }
        default:
          return e;
      }
    };
    def.body = rewrite(def.body);
  }
}

/** The conditions, by the short name of the function that each belongs to. */
export function preconditions(ir: IrModule): ReadonlyMap<string, IrDef> {
  const needed = guardedDefs(ir);
  // Base has a Nat.read.fits. No name in Bend has a space.
  const nameOf = (shortName: string) => `${shortName} fits`;
  const fits = collect(TRUE, "Bool.and", (e) => {
    if (grows(e)) return { kind: "Prim", op: "Nat.is_lt", args: [e, LIMIT] };
    if (e.kind === "Call" && needed.has(e.fn)) return { ...e, fn: nameOf(e.fn) };
    if (e.kind === "Impossible") return { kind: "BoolLit", value: false };
    return TRUE;
  });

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
