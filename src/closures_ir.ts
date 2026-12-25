import { toAnttIdent, toSnakeIdent } from "./ir.ts";
import type { IrAdt, IrDef, IrExpr, IrModule, IrParam, IrType } from "./ir.ts";
import type { LTerm } from "./loader.ts";
import { dependencyOrder } from "./templates.ts";
import { Bend2RattleUnsupportedError as Unsupported } from "./unsupported.ts";

export type Scalar = { readonly kind: "Bool" } | { readonly kind: "Nat" };
export interface Arrow {
  readonly kind: "Adt";
  readonly name: string;
  readonly input: ValueType;
  readonly output: ValueType;
}
export type ValueType = Scalar | Arrow;
export interface Value {
  readonly type: ValueType;
  readonly expr: IrExpr;
}
export interface Binding extends IrParam {
  readonly type: ValueType;
}
export interface Signature {
  readonly name: string;
  readonly params: readonly Binding[];
  readonly result: ValueType;
}
export interface Source extends Signature {
  readonly body: LTerm;
}

// Prefix encoding: Bool and Nat are leaves, Closure always has two children.
export function key(t: ValueType): string {
  return t.kind === "Adt" ? t.name : t.kind;
}

export function arrow(input: ValueType, output: ValueType): Arrow {
  return { kind: "Adt", name: `Closure${key(input)}${key(output)}`, input, output };
}

export function valueType(t: LTerm): ValueType {
  if (t.$ === "Ref" && (t.k === "Bool" || t.k === "Nat")) return { kind: t.k };
  if (t.$ === "All" && t.q.$ === "Lone") return arrow(valueType(t.A), valueType(t.B));
  throw new Unsupported("closure type", "expected Bool, Nat or an affine, nondependent arrow");
}

export function bind(name: string, type: ValueType, quant: IrParam["quant"] = "Lone"): Binding {
  if (quant === "None" || (type.kind === "Adt" && quant !== "Lone")) {
    throw new Unsupported(name, "erased binder or non-affine closure");
  }
  return { name, rustName: name, type, quant };
}

export function variable(name: string): IrExpr {
  return { kind: "Var", name };
}

// Every lexical binder has a fresh target name. Intersecting these reads
// with the creation scope therefore excludes both shadowing and locals.
export function reads(expr: IrExpr) {
  const vars = new Set<string>();
  const calls = new Set<string>();
  function visit(e: IrExpr): void {
    switch (e.kind) {
      case "Var": vars.add(e.name); return;
      case "Call": calls.add(e.fn); e.args.forEach(visit); return;
      case "Ctor":
      case "Prim": return e.args.forEach(visit);
      case "Let": e.bindings.forEach(b => visit(b.value)); return visit(e.body);
      case "If": visit(e.cond); visit(e.thenBranch); return visit(e.elseBranch);
      case "Match": visit(e.scrutinee); return e.arms.forEach(a => visit(a.body));
      case "SomeLit": return visit(e.value);
      case "NoneLit":
      case "NatLit":
      case "BoolLit": return;
      default: throw new Unsupported("closure IR", e.kind);
    }
  }
  visit(expr);
  return { vars, calls };
}

export function define(sig: Pick<Signature, "name" | "params">, returnType: IrType, body: IrExpr): IrDef {
  const internal = sig.name.startsWith("b2r_");
  return {
    fullName: sig.name, shortName: sig.name,
    rustName: internal ? sig.name : toSnakeIdent(sig.name),
    anttName: internal ? sig.name : toAnttIdent(sig.name), params: [...sig.params], returnType, body,
    calls: reads(body).calls, recursive: false,
  };
}

interface Family {
  readonly type: Arrow;
  readonly adt: IrAdt;
  readonly arms: Extract<IrExpr, { kind: "Match" }>["arms"];
}

export function dispatch(type: Arrow | IrAdt): string {
  return `b2r_apply_${toSnakeIdent("shortName" in type ? type.shortName : type.name)}`;
}

// One tagged union and one consuming dispatcher per structural signature.
// A site's fields are the values evaluated at creation, not substitutions
// to re-evaluate in a later caller's environment.
export class Families {
  private readonly entries = new Map<string, Family>();
  private next = 0;

  pack(type: Arrow, fields: readonly { readonly binder: Binding; readonly value: IrExpr }[], body: IrExpr): Value {
    const adt = type.name;
    let family = this.entries.get(adt);
    if (!family) {
      family = { type, adt: { fullName: adt, shortName: adt, kind: "enum", ctors: [] }, arms: [] };
      this.entries.set(adt, family);
    }
    const ctor = `Site${this.next++}`;
    family.adt.ctors.push({ fullName: ctor, shortName: ctor, fields: fields.map(f => f.binder) });
    const binds = fields.map(f => f.binder.name);
    family.arms.push({ pattern: { kind: "Ctor", adt, ctor, binds }, body });
    return { type, expr: { kind: "Ctor", adt, ctor, args: fields.map(f => f.value) } };
  }

  finish(definitions: readonly IrDef[]): IrModule {
    const adtByName = new Map<string, IrAdt>();
    const active = new Set<string>();
    const add = (t: IrType): void => {
      if (t.kind !== "Adt" || adtByName.has(t.name)) return;
      const family = this.entries.get(t.name);
      if (!family) throw new Unsupported(t.name, "no concrete closure site; external pointers require a contract");
      if (active.has(t.name)) throw new Unsupported(t.name, "recursive closure environment");
      active.add(t.name);
      for (const ctor of family.adt.ctors) for (const field of ctor.fields) add(field.type);
      active.delete(t.name);
      adtByName.set(t.name, family.adt);
    };
    const all = [...definitions];
    for (const { type, arms } of this.entries.values()) {
      const params = [bind("environment", type), bind("argument", type.input)];
      all.push(define({ name: dispatch(type), params }, type.output, {
        kind: "Match", scrutinee: variable("environment"), arms,
      }));
    }
    const defs = dependencyOrder(all);
    const defByName = new Map<string, IrDef>();
    const rust = new Set<string>();
    const antt = new Set(["str_eq", "str_is_empty"]);
    for (const d of defs) {
      for (const fn of d.calls) {
        if (!defByName.has(fn)) throw new Unsupported(d.shortName, `cyclic or unresolved dispatch to ${fn}`);
      }
      if (rust.has(d.rustName) || antt.has(d.anttName)) throw new Unsupported(d.shortName, "name collision");
      rust.add(d.rustName);
      antt.add(d.anttName);
      for (const p of d.params) add(p.type);
      add(d.returnType);
      defByName.set(d.shortName, d);
    }
    const adts = [...adtByName.values()];
    const ctorToAdt: IrModule["ctorToAdt"] = new Map();
    for (const adt of adts) {
      for (const ctor of adt.ctors) ctorToAdt.set(ctor.shortName, { adt, ctor });
    }
    return {
      adts, adtByName, ctorToAdt, defs, defByName, laws: [], specialized: [], erasedTypeDefs: [],
      stringLiterals: new Map(), usesListLastStr: false, usesListContainsStr: false,
      listGetElems: new Set(), recursiveGroups: [], ownedMode: false,
    };
  }
}
