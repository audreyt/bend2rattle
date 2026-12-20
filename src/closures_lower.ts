import type { IrDef, IrExpr, IrPrimitiveOp } from "./ir.ts";
import type { LoadedBendBundle, LTerm } from "./loader.ts";
import { Bend2RattleUnsupportedError as Unsupported } from "./unsupported.ts";
import {
  arrow, bind, define, dispatch, Families, key, reads, valueType, variable,
  type Arrow, type Binding, type Signature, type Source, type Value, type ValueType,
} from "./closures_ir.ts";

type Scope = ReadonlyMap<number, Binding>;
const bool = { kind: "Bool" } as const;
const nat = { kind: "Nat" } as const;

// Only total scalar operations across the full target domain. In particular
// no hidden integer bound may be lost when a function becomes a value.
const scalarOps: readonly IrPrimitiveOp[] = [
  "Bool.and", "Bool.or", "Bool.not", "Nat.is_eq", "Nat.is_lt",
  "Nat.is_le", "Nat.is_gt", "Nat.is_ge",
];
const primitives = new Map<string, IrPrimitiveOp>(scalarOps.map(op => [op, op]));

function signature(name: string, type: LTerm, arity: number): Signature {
  const params: Binding[] = [];
  let current = type;
  while (params.length < arity) {
    if (current.$ !== "All") throw new Unsupported(name, "missing parameter type");
    params.push(bind(`p${params.length}`, valueType(current.A), current.q.$));
    current = current.B;
  }
  return { name, params, result: valueType(current) };
}

export function sources(bundle: LoadedBendBundle): Source[] {
  if (bundle.lawsNamespace !== null || bundle.kernelNamespace || bundle.book.open || bundle.book.hols) {
    throw new Unsupported("closures", "expected one closed, checked kernel without laws or proof files");
  }
  const defs: Source[] = [];
  for (const name of new Set(bundle.book.order)) {
    if (bundle.baseNames.has(name)) continue;
    const d = bundle.book.tlds[name];
    if (d?.$ !== "Def" || !d.v || d.i || d.u || d.b || !/^[a-z][a-z0-9_]*$/.test(name) ||
        /^(b2r_|[pv]\d+$|argument$|environment$|unsafe$|extern$)/.test(name)) {
      throw new Unsupported(name, "expected a local snake_case runtime definition");
    }
    defs.push({ ...signature(name, bundle.bend.term_lower(d.T), d.n), body: bundle.bend.term_lower(d.v) });
  }
  if (!defs.length) throw new Unsupported("closures", "empty module");
  return defs;
}

function conditional(cond: IrExpr, yes: Value, no: Value): Value {
  if (key(yes.type) !== key(no.type)) throw new Unsupported("if", "branch type mismatch");
  return { type: yes.type, expr: {
    kind: "If", resultType: yes.type, cond, thenBranch: yes.expr, elseBranch: no.expr,
  } };
}

function cases(t: Extract<LTerm, { $: "Mat" }>, cond: Value, branch: (term: LTerm) => Value): Value {
  const other = t.m;
  if (cond.type.kind !== "Bool" || other.$ !== "Mat" || other.m.$ !== "Efq" ||
      !((t.k === "True" && other.k === "False") || (t.k === "False" && other.k === "True"))) {
    throw new Unsupported("closure match", "expected two explicit Bool branches");
  }
  return t.k === "True" ? conditional(cond.expr, branch(t.h), branch(other.h))
    : conditional(cond.expr, branch(other.h), branch(t.h));
}

function literal(t: Extract<LTerm, { $: "Ctr" }>): Value {
  if (t.k === "True" || t.k === "False") return { type: bool, expr: { kind: "BoolLit", value: t.k === "True" } };
  let n = 0n;
  let cur: LTerm = t;
  while (cur.$ === "Ctr" && cur.k === "Succ" && cur.x[0]) {
    n++;
    cur = cur.x[0];
  }
  if (cur.$ !== "Ctr" || cur.k !== "Zero") throw new Unsupported(t.k, "expected a natural literal");
  return { type: nat, expr: { kind: "NatLit", value: n } };
}

export class Converter {
  readonly families = new Families();
  private readonly signatures = new Map<string, Signature>();
  private next = 0;

  constructor(bundle: LoadedBendBundle, defs: readonly Source[]) {
    for (const def of defs) this.signatures.set(def.name, def);
    for (const name of primitives.keys()) {
      const d = bundle.book.tlds[name];
      if (d?.$ === "Def" && d.b && bundle.baseNames.has(name)) {
        this.signatures.set(name, signature(name, bundle.bend.term_lower(d.T), d.n));
      }
    }
  }

  lower(def: Source): IrDef {
    // The checker compiles a match on a parameter into Mat *instead of*
    // Lam. Use the declared arity, not the length of the arrow spine.
    const enter = (t: LTerm, scope: Scope, pos: number): Value => {
      const p = def.params[pos];
      if (!p) return this.expr(t, scope, def.result);
      if (t.$ === "Mat") {
        return cases(t, { type: p.type, expr: variable(p.name) }, h => enter(h, scope, pos + 1));
      }
      if (t.$ !== "Lam") throw new Unsupported(def.name, "missing parameter binder");
      return enter(t.f, new Map(scope).set(t.i, p), pos + 1);
    };
    return define(def, def.result, enter(def.body, new Map(), 0).expr);
  }

  private expr(t: LTerm, scope: Scope, expected?: ValueType): Value {
    const result = this.lowerTerm(t, scope, expected);
    if (expected && key(result.type) !== key(expected)) {
      throw new Unsupported("closure", `expected ${key(expected)}, found ${key(result.type)}`);
    }
    return result;
  }

  private lowerTerm(t: LTerm, scope: Scope, expected?: ValueType): Value {
    switch (t.$) {
      case "Var": {
        const p = scope.get(t.i);
        if (!p) throw new Unsupported(t.k, "unbound runtime variable");
        return { type: p.type, expr: variable(p.name) };
      }
      case "Ctr": return literal(t);
      case "Ann": return this.expr(t.x, scope, valueType(t.T));
      case "Let": {
        const inner = new Map(scope);
        const bindings = t.v.map((v, j) => {
          const i = t.i[j];
          const q = t.q[j];
          if (i === undefined || !q) throw new Unsupported("let", "missing binder");
          const x = this.expr(v, scope);
          const p = bind(`v${this.next++}`, x.type, q.$);
          inner.set(i, p);
          return { name: p.name, value: x.expr };
        });
        const body = this.expr(t.f, inner, expected);
        return { type: body.type, expr: { kind: "Let", bindings, body: body.expr } };
      }
      case "Mat":
      case "Lam": {
        if (expected?.kind !== "Adt") throw new Unsupported(t.$, "closure needs an arrow type in context");
        const p = bind(`v${this.next++}`, expected.input);
        const body = t.$ === "Mat"
          ? cases(t, { type: p.type, expr: variable(p.name) }, h => this.expr(h, scope, expected.output))
          : this.expr(t.f, new Map(scope).set(t.i, p), expected.output);
        const { vars } = reads(body.expr);
        const fields = [...scope.values()].filter(b => vars.has(b.name))
          .map(binder => ({ binder, value: variable(binder.name) }));
        return this.families.pack(expected, fields, vars.has(p.name) ? {
          kind: "Let", bindings: [{ name: p.name, value: variable("argument") }], body: body.expr,
        } : body.expr);
      }
      case "App":
      case "Ref": return this.application(t, scope, expected);
      default: throw new Unsupported("closure expression", t.$);
    }
  }

  private application(t: LTerm, scope: Scope, expected?: ValueType): Value {
    let head = t;
    const args: LTerm[] = [];
    while (head.$ === "App") {
      args.unshift(head.x);
      head = head.f;
    }
    let value: Value;
    if (head.$ === "Ref" && head.k === "Bool.pick") {
      const [domain, cond, yes, no] = args.splice(0, 4);
      if (!domain || !cond || !yes || !no) throw new Unsupported(head.k, "partial pick");
      const type = valueType(domain);
      value = conditional(this.expr(cond, scope, bool).expr, this.expr(yes, scope, type), this.expr(no, scope, type));
    } else if (head.$ === "Ref") {
      const sig = this.signatures.get(head.k);
      if (!sig) throw new Unsupported(head.k, "unsupported operation or internal reference to an external entry");
      const supplied = args.splice(0, sig.params.length).map((x, i) => this.expr(x, scope, sig.params[i]?.type));
      value = this.reference(sig, supplied);
    } else if (head.$ === "Mat" && args.length === 1 && args[0]) {
      value = cases(head, this.expr(args[0], scope, bool), h => this.expr(h, scope, expected));
      args.shift();
    } else {
      value = this.expr(head, scope);
    }
    for (const arg of args) {
      if (value.type.kind !== "Adt") throw new Unsupported("apply", "not a closure");
      const x = this.expr(arg, scope, value.type.input);
      value = { type: value.type.output, expr: { kind: "Call", fn: dispatch(value.type), args: [value.expr, x.expr] } };
    }
    return value;
  }

  private reference(sig: Signature, supplied: readonly Value[]): Value {
    const missing = sig.params[supplied.length];
    if (!missing) {
      const op = primitives.get(sig.name);
      const args = supplied.map(a => a.expr);
      return { type: sig.result, expr: op ? { kind: "Prim", op, args } : { kind: "Call", fn: sig.name, args } };
    }
    if (missing.quant !== "Lone") throw new Unsupported(sig.name, "partial application of unrestricted parameter");
    const fields = supplied.map(v => ({ binder: bind(`v${this.next++}`, v.type), value: v.expr }));
    const body = this.reference(sig, [
      ...fields.map(({ binder }) => ({ type: binder.type, expr: variable(binder.name) })),
      { type: missing.type, expr: variable("argument") },
    ]);
    const type: Arrow = arrow(missing.type, body.type);
    return this.families.pack(type, fields, body.expr);
  }
}
