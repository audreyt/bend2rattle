import type { IrAdt, IrAdtCtor, IrDef, IrExpr, IrModule, IrPattern, IrType } from "./ir.ts";
import type { StructuralTypes } from "./structural.ts";
import { at, first, label, nat, type } from "./cell_store.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

// At the boundary a value contains arrays. Inside it contains their
// indices. A block differs from an ordinary tree only at its leaves.
export class CellTypes {
  readonly trees = new Map<string, IrAdt>();
  readonly inside = new Map<string, IrAdt>();
  private readonly pairs = new Map<string, IrAdt>();

  constructor(readonly ir: IrModule, private readonly types: StructuralTypes) {
    const arrays = ir.adts.filter((a) => a.fullName === "Array");
    const changed = new Set(ir.adts.filter((a) => a.fullName === "IO.OP" || a.fullName === "Array").map((a) => a.shortName));
    for (let size = -1; size !== changed.size;) {
      size = changed.size;
      for (const a of ir.adts) {
        if (a.ctors.some((c) => c.fields.some((f) => changed.has(label(f.type))))) changed.add(a.shortName);
      }
    }
    for (const a of ir.adts) {
      if (!changed.has(a.shortName) || a.fullName === "Array") continue;
      if (a.given) throw new Bend2RattleUnsupportedError(a.shortName, "a suspended function captures shared arrays");
      this.inside.set(a.shortName, this.copy(a, "Local"));
    }
    for (const a of arrays) {
      const element = at(first(a).fields, 0).type;
      this.trees.set(a.shortName, changed.has(label(element)) ? this.copy(a, "Tree") : a);
    }
    for (const [name, a] of this.inside) this.fill(a, this.original(name), (t) => this.inner(t));
    for (const [name, tree] of this.trees) {
      if (tree.shortName !== name) this.fill(tree, this.original(name), (t) => label(t) === name ? type(tree.shortName) : this.inner(t));
    }
  }

  original(name: string): IrAdt {
    const a = this.ir.adtByName.get(name);
    if (!a) throw new TypeError(`missing datatype ${name}`);
    return a;
  }

  private copy(a: IrAdt, prefix: string): IrAdt {
    const pair = prefix === "Local" && a.fullName === "Sigma";
    const suffix = pair ? first(a).fields.map((f) => this.ir.adtByName.get(label(f.type))?.fullName === "Array" ? "Id" : label(f.type)).join("") : "";
    const shortName = this.types.names.specs.claim(pair ? `Pair${suffix}` : prefix + a.shortName, "", 2, this.types.names.rust);
    const b: IrAdt = { shortName, fullName: shortName, kind: a.kind, ctors: a.ctors.map((c) => ({
      fullName: c.fullName, shortName: this.types.claim(pair ? `Tuple${suffix}` : prefix + c.shortName), fields: [],
    })) };
    this.types.adtByName.set(shortName, b);
    return b;
  }

  private fill(target: IrAdt, a: IrAdt, field: (t: IrType) => IrType) {
    target.ctors.forEach((c, i) => {
      c.fields = at(a.ctors, i).fields.map((f) => ({ ...f, type: field(f.type) }));
    });
  }

  inner(t: IrType): IrType {
    if (t.kind !== "Adt") return t;
    if (this.trees.has(t.name)) return nat;
    const a = this.inside.get(t.name);
    return a ? type(a.shortName) : t;
  }

  // In Base, the array is a tree but the element written to it can
  // itself be an array. Only the latter is an index.
  base(d: IrDef): IrDef {
    const result = this.original(label(d.returnType));
    const array = result.fullName === "Array" ? result : this.original(label(at(first(result).fields, 0).type));
    const element = at(first(array).fields, 0).type;
    const params = d.params.map((p) => ({ ...p, type: label(p.type) === label(element) ? this.inner(p.type) : this.raw(p.type) }));
    return { ...d, params, returnType: this.raw(d.returnType), body: this.rawBody(d.body) };
  }

  raw(t: IrType): IrType {
    if (t.kind !== "Adt") return t;
    const tree = this.trees.get(t.name);
    if (tree) return type(tree.shortName);
    const a = this.original(t.name);
    if (!this.inside.has(t.name) || a.fullName !== "Sigma") return this.inner(t);
    const fields = first(a).fields;
    const array = label(at(fields, 0).type);
    if (!this.trees.has(array)) return this.inner(t);
    const field = (v: IrType) => label(v) === array ? this.raw(v) : this.inner(v);
    if (fields.every((f) => label(field(f.type)) === label(f.type))) return t;
    let pair = this.pairs.get(t.name);
    if (!pair) {
      pair = this.copy(a, "Tree");
      this.pairs.set(t.name, pair);
      this.fill(pair, a, field);
    }
    return type(pair.shortName);
  }

  variant<T extends Extract<IrExpr | IrPattern, { kind: "Ctor" }>>(e: T, raw = false): T {
    const a = this.original(e.adt);
    const dest = raw ? label(this.raw(type(e.adt))) : this.inside.get(e.adt)?.shortName;
    if (!dest || dest === e.adt) return e;
    const b = this.types.adtByName.get(dest);
    if (!b) throw new TypeError(`missing layout ${dest}`);
    const c: IrAdtCtor = at(b.ctors, a.ctors.findIndex((c) => c.shortName === e.ctor));
    return { ...e, adt: dest, ctor: c.shortName };
  }

  rawBody(e: IrExpr): IrExpr {
    const walk = (x: IrExpr) => this.rawBody(x);
    switch (e.kind) {
      case "Let": return { ...e, bindings: e.bindings.map((b) => ({ ...b, value: walk(b.value), type: b.type && this.raw(b.type) })), body: walk(e.body) };
      case "Match": return { ...e, scrutinee: walk(e.scrutinee), arms: e.arms.map(({ pattern, body }) => ({
        pattern: pattern.kind === "Ctor" ? this.variant(pattern, true) : pattern, body: walk(body),
      })) };
      case "If": return { ...e, resultType: this.raw(e.resultType), cond: walk(e.cond), thenBranch: walk(e.thenBranch), elseBranch: walk(e.elseBranch) };
      case "Ctor": return { ...this.variant(e, true), args: e.args.map(walk) };
      case "Prim": case "Call": return { ...e, args: e.args.map(walk) };
      default: return e;
    }
  }
}
