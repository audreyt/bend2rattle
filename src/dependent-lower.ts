import type { IrExpr, IrPrimitiveOp } from "./ir.ts";
import type { Boundary } from "./dependent.ts";
import { Checks, literal, prim } from "./dependent-checks.ts";
import type { Evaluate, Next } from "./dependent-checks.ts";
import { plain, stored } from "./dependent-layout.ts";
import type { Layout } from "./dependent-layout.ts";
import { cases } from "./dependent-match.ts";
import { at, bool, close, nat, Terms, unsupported, variable } from "./dependent-terms.ts";
import type { Live, Spine, Value } from "./dependent-terms.ts";

const primitives = new Map<string, IrPrimitiveOp>([
  ["Nat.is_eq", "Nat.is_eq"], ["Nat.is_le", "Nat.is_le"], ["Nat.is_lt", "Nat.is_lt"],
  ["Nat.is_ge", "Nat.is_ge"], ["Nat.is_gt", "Nat.is_gt"], ["Nat.min", "Nat.min"],
  ["Nat.max", "Nat.max"], ["Bool.not", "Bool.not"], ["Bool.and", "Bool.and"],
  ["Bool.or", "Bool.or"], ["List.length", "List.length"], ["List.append", "List.append"],
]);

interface Operand {
  readonly term: Value;
  readonly goal?: Layout;
}

export class Lower {
  private readonly checks: Checks;

  constructor(
    private readonly terms: Terms,
    private readonly signatures: ReadonlyMap<string, Boundary>,
    private readonly boundary: Boundary,
  ) {
    this.checks = new Checks(boundary.def.returnType, this.evaluate);
  }

  body(): IrExpr {
    const { entry, args, domains, result } = this.boundary;
    const input = (i: number): IrExpr => {
      const domain = domains[i];
      if (domain) {
        const arg = at(args, i);
        return this.checks.validate(domain, "expr" in arg ? arg.expr : literal(0n), () => input(i + 1));
      }
      // Proof terms, including recursive proofs and rewrite motives, do not
      // execute. Re-evaluate the claimed equation on the actual inputs.
      if (result.kind === "equation") {
        return this.checks.finish(result, { kind: "BoolLit", value: true });
      }
      const body = this.terms.head(close(entry.body), args);
      return this.lower(body, result, value => this.checks.finish(result, value));
    };
    return input(0);
  }

  private readonly evaluate: Evaluate = (term, goal, next) =>
    this.lower(this.terms.head(term), goal, next);

  private lower(node: Live | Spine, goal: Layout | undefined, next: Next): IrExpr {
    if ("expr" in node) return next(node.expr);
    const { term, env, args } = node;
    switch (term.$) {
      case "Mat":
        return cases(this.terms, node, (handler, spine) =>
          this.lower(this.terms.head(handler, spine), goal, next));
      case "Ctr": {
        if (args.length) unsupported(term.k, "applied constructor");
        const fields = term.x.map(x => close(x, env));
        switch (term.k) {
          case "Zero": return next(literal(0n));
          case "Succ": return this.evaluate(at(fields, 0), plain(nat), x =>
            x.kind === "NatLit" ? next(literal(x.value + 1n)) : this.checks.add(x, literal(1n), next));
          case "True":
          case "False": return next({ kind: "BoolLit", value: term.k === "True" });
          case "Nil":
          case "Con": {
            if (!goal || !stored(goal) || goal.repr.kind !== "List") unsupported(term.k, "need list domain");
            const elem = goal.repr.inner;
            if (term.k === "Nil") return next({ kind: "ListNil", elem });
            return this.evaluate(at(fields, 0), plain(elem), head =>
              this.evaluate(at(fields, 1), goal, tail => next({ kind: "ListCons", elem, head, tail })));
          }
          default: {
            if (goal?.kind !== "product" || goal.constructor !== term.k) {
              unsupported(term.k, "need concrete product domain");
            }
            return this.operands(this.storedArgs(fields, goal.fields.map(f => f.layout)), values => {
              if (values.length === 1) return next(at(values, 0));
              if (goal.repr.kind !== "Adt") unsupported(term.k, "invalid product layout");
              const adt = goal.repr.name;
              return next({ kind: "Ctor", adt, ctor: `Make${adt}`, args: values });
            });
          }
        }
      }
      case "Ref": {
        const sig = this.signatures.get(term.k);
        if (sig) return this.call(sig, args, next);
        return this.primitive(term.k, args, next);
      }
      default: return unsupported(this.boundary.entry.name, `residual runtime term ${term.$}`);
    }
  }

  private operands(operands: readonly Operand[], next: (values: IrExpr[]) => IrExpr): IrExpr {
    const visit = (values: IrExpr[]): IrExpr => {
      const arg = operands[values.length];
      if (!arg) return next(values);
      return this.evaluate(arg.term, arg.goal, x => visit([...values, x]));
    };
    return visit([]);
  }

  private storedArgs(args: readonly Value[], domains: readonly Layout[]): Operand[] {
    if (args.length !== domains.length) unsupported(this.boundary.entry.name, "partial application");
    return domains.flatMap((goal, i) => stored(goal) ? [{ term: at(args, i), goal }] : []);
  }

  private call(sig: Boundary, args: readonly Value[], next: Next): IrExpr {
    this.boundary.def.calls.add(sig.entry.name);
    const operands = this.storedArgs(args, sig.domains);
    return this.operands(operands, values => {
      const bind = this.terms.fresh();
      return {
        kind: "Match", scrutinee: { kind: "Call", fn: sig.entry.name, args: values },
        arms: [
          { pattern: { kind: "None" }, body: this.checks.reject },
          { pattern: { kind: "Some", bind }, body: next(variable(bind)) },
        ],
      };
    });
  }

  private primitive(name: string, args: readonly Value[], next: Next): IrExpr {
    const def = this.terms.bundle.book.tlds[name];
    if (def?.$ !== "Def" || !def.b || def.n !== args.length) unsupported(name, "unknown operation or arity");
    if (name === "Bool.pick") {
      return this.evaluate(at(args, 1), plain(bool), cond => ({
        kind: "If", cond, resultType: this.boundary.def.returnType,
        thenBranch: this.evaluate(at(args, 2), undefined, next),
        elseBranch: this.evaluate(at(args, 3), undefined, next),
      }));
    }
    const operands: Operand[] = [];
    let t = this.terms.bundle.bend.term_lower(def.T);
    for (const term of args) {
      if (t.$ !== "All") unsupported(name, "incomplete primitive telescope");
      if (t.q.$ !== "None") operands.push({ term });
      t = t.B;
    }
    return this.operands(operands, values => {
      const x = at(values, 0);
      if (name === "Nat.add") return this.checks.add(x, at(values, 1), next);
      if (name === "Nat.sub") return next(subtract(x, at(values, 1)));
      if (name === "Nat.is_ne") return next(prim("Bool.not", prim("Nat.is_eq", ...values)));
      const op = primitives.get(name) ?? unsupported(name, "unsupported dependent primitive");
      return next(prim(op, ...values));
    });
  }
}

function subtract(x: IrExpr, y: IrExpr): IrExpr {
  return { kind: "If", resultType: nat, cond: prim("Nat.is_le", y, x),
    thenBranch: prim("Nat.sub", x, y), elseBranch: literal(0n) };
}
