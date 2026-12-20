import type { IrExpr, IrPrimitiveOp, IrType } from "./ir.ts";
import { productPattern, slots, stored } from "./dependent-layout.ts";
import type { Layout } from "./dependent-layout.ts";
import { at, bool, unsupported, variable } from "./dependent-terms.ts";
import type { Value } from "./dependent-terms.ts";

export type Next = (expr: IrExpr) => IrExpr;
export type Evaluate = (term: Value, goal: Layout | undefined, next: Next) => IrExpr;

export function prim(op: IrPrimitiveOp, ...args: IrExpr[]): IrExpr {
  return { kind: "Prim", op, args };
}

export function literal(value: bigint): IrExpr {
  return { kind: "NatLit", value };
}

function equalBool(left: IrExpr, right: IrExpr): IrExpr {
  if (right.kind === "BoolLit") return right.value ? left : prim("Bool.not", left);
  return { kind: "If", resultType: bool, cond: left, thenBranch: right, elseBranch: prim("Bool.not", right) };
}

// Every continuation returns Option<entry result>. This keeps failed
// predicates, arithmetic overflow and rejected inner calls on the same path.
export class Checks {
  readonly reject: IrExpr;

  constructor(private readonly resultType: IrType, private readonly evaluate: Evaluate) {
    if (resultType.kind !== "Maybe") unsupported("dependent", "missing checked result");
    this.reject = { kind: "NoneLit", inner: resultType.inner };
  }

  guard(cond: IrExpr, thenBranch: IrExpr): IrExpr {
    return { kind: "If", resultType: this.resultType, cond, thenBranch, elseBranch: this.reject };
  }

  add(left: IrExpr, right: IrExpr, next: Next): IrExpr {
    const room = prim("Nat.sub", literal((1n << 64n) - 1n), left);
    return this.guard(prim("Nat.is_le", right, room), next(prim("Nat.add", left, right)));
  }

  validate(layout: Layout, value: IrExpr, next: Next): IrExpr {
    switch (layout.kind) {
      case "plain":
      case "erased": return next(value);
      case "equation":
        return this.evaluate(layout.left, undefined, left =>
          this.evaluate(layout.right, undefined, right => {
            const valid = layout.domain === "Nat" ? prim("Nat.is_eq", left, right) : equalBool(left, right);
            return this.guard(valid, next(value));
          }));
      case "product": {
        const live = slots(layout);
        const visit = (i: number, payload: IrExpr): IrExpr => {
          const field = layout.fields[i];
          if (!field) return next(payload);
          return this.validate(field.layout, variable(field.name), inner =>
            visit(i + 1, live.length === 1 && stored(field.layout) ? inner : payload));
        };
        if (live.length === 1) {
          const name = at(live, 0).name;
          return { kind: "Let", bindings: [{ name, value }], body: visit(0, variable(name)) };
        }
        const destructure = (x: IrExpr): IrExpr => ({
          kind: "Match", scrutinee: x,
          arms: [{ pattern: productPattern(layout), body: visit(0, x) }],
        });
        if (value.kind === "Var") return destructure(value);
        const name = `pair_${at(live, 0).name}`;
        return { kind: "Let", bindings: [{ name, value }], body: destructure(variable(name)) };
      }
    }
  }

  finish(layout: Layout, value: IrExpr): IrExpr {
    // Returning a borrowed slice would leak a lifetime into the Option ABI.
    // Materialize the owned vector once before checking its dependent index.
    const payload: IrExpr = stored(layout) && layout.repr.kind === "List" && value.kind === "Var"
      ? prim("List.append", value, { kind: "ListNil", elem: layout.repr.inner })
      : value;
    return this.validate(layout, payload, checked => ({ kind: "SomeLit", value: checked }));
  }
}
