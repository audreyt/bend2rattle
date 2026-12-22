import { toSnakeIdent, type IrAdt, type IrAdtCtor, type IrType } from "./ir.ts";
import { F32_OPERATIONS } from "./f32.ts";
import type { LoadedBendBundle, LTerm } from "./loader.ts";
import { Bend2RattleUnsupportedError as Unsupported } from "./unsupported.ts";

// Structural mode gives every closed Bend type one target datatype. List,
// String and Maybe are ordinary types here, as they are in Base, so a Base
// definition can be translated from its own source. Only the types below
// have a native representation.
const NATIVE: Readonly<Record<string, IrType>> = {
  Bool: { kind: "Bool" }, Nat: { kind: "Nat" }, U32: { kind: "U32" }, Char: { kind: "Char" }, F32: { kind: "F32" },
};
const NAMES: Readonly<Record<string, string>> = { Sigma: "Pair", String: "Text" };

const bool: IrType = { kind: "Bool" };
const nat: IrType = { kind: "Nat" };
const u32: IrType = { kind: "U32" };

// Bend's own compiler runs these on machine words. Each has the same meaning
// as its definition in Base; the differential tests compare the two.
export const NATIVE_OPERATIONS: Readonly<Record<string, { readonly args: readonly IrType[]; readonly result: IrType }>> = {
  "Bool.and": { args: [bool, bool], result: bool }, "Bool.or": { args: [bool, bool], result: bool },
  "Bool.not": { args: [bool], result: bool },
  ...Object.fromEntries(["add", "sub", "mul", "min", "max"].map((op) => [`Nat.${op}`, { args: [nat, nat], result: nat }])),
  ...Object.fromEntries(["add", "sub", "mul", "div", "mod", "and", "or", "xor"].map((op) => [`U32.${op}`, { args: [u32, u32], result: u32 }])),
  ...Object.fromEntries(["is_eq", "is_lt", "is_le", "is_gt", "is_ge"].flatMap((op) => [
    [`Nat.${op}`, { args: [nat, nat], result: bool }], [`U32.${op}`, { args: [u32, u32], result: bool }],
  ])),
  "U32.not": { args: [u32], result: u32 }, "U32.shl": { args: [u32], result: u32 }, "U32.shr": { args: [u32], result: u32 },
  "U32.inc": { args: [u32], result: u32 },
  "U32.shln": { args: [u32, nat], result: u32 }, "U32.shrn": { args: [u32, nat], result: u32 },
  "U32.to_nat": { args: [u32], result: nat }, "U32.from_nat": { args: [nat], result: u32 },
  ...F32_OPERATIONS,
};

/** Handled by the frontend itself, so not expanded from Base. */
export function isNative(name: string): boolean {
  return Object.hasOwn(NATIVE_OPERATIONS, name) || ["Bool.pick", "Nat.cmp", "U32.cmp", "Nat.divmod"].includes(name);
}

export function telescope(type: LTerm): { readonly binders: Extract<LTerm, { $: "All" }>[]; readonly result: LTerm } {
  const binders: Extract<LTerm, { $: "All" }>[] = [];
  let result = type;
  while (result.$ === "All") {
    binders.push(result);
    result = result.B;
  }
  return { binders, result };
}

export function unapply(term: LTerm): { readonly head: LTerm; readonly args: LTerm[] } {
  const args: LTerm[] = [];
  let head = term;
  while (head.$ === "App") {
    args.unshift(head.x);
    head = head.f;
  }
  return { head, args };
}

export function hasVariable(term: unknown): boolean {
  if (Array.isArray(term)) return term.some(hasVariable);
  if (typeof term !== "object" || term === null) return false;
  return ("$" in term && term.$ === "Var") || Object.values(term).some(hasVariable);
}

// Only closed terms are substituted, so no binder can capture anything.
export function substitute(term: LTerm, i: number, by: LTerm): LTerm {
  const walk = (t: unknown): unknown => {
    if (Array.isArray(t)) return t.map(walk);
    if (typeof t !== "object" || t === null) return t;
    if ("$" in t && t.$ === "Var" && "i" in t && t.i === i) return by;
    return Object.fromEntries(Object.entries(t).map(([k, v]) => [k, walk(v)]));
  };
  return walk(term) as LTerm;
}

export function mentions(term: unknown, i: number): boolean {
  if (Array.isArray(term)) return term.some((t) => mentions(t, i));
  if (typeof term !== "object" || term === null) return false;
  return ("$" in term && term.$ === "Var" && "i" in term && term.i === i) ||
    Object.values(term).some((t) => mentions(t, i));
}

export interface StructuralCtor extends IrAdtCtor {
  /** For each source field, whether the target has no such field. */
  readonly erased: readonly boolean[];
}

export class StructuralTypes {
  readonly adtByName = new Map<string, IrAdt>();
  private readonly byKey = new Map<string, IrType>();
  private readonly ctorNames = new Set<string>();

  constructor(private readonly bundle: LoadedBendBundle) {}

  /** Unfold type-level definitions, such as Pair or Set, at the head. */
  normalize(term: LTerm): LTerm {
    if (term.$ === "Ann") return this.normalize(term.x);
    const { head, args } = unapply(term);
    if (head.$ === "Lam" && args.length > 0) {
      return this.normalize(apply(substitute(head.f, head.i, args[0]!), args.slice(1)));
    }
    if (head.$ === "Mat" && args.length > 0) {
      const scrutinee = this.normalize(args[0]!);
      if (scrutinee.$ !== "Ctr") return term;
      const rest = args.slice(1);
      return this.normalize(scrutinee.k === head.k
        ? apply(head.h, [...scrutinee.x, ...rest])
        : apply(head.m, [scrutinee, ...rest]));
    }
    if (head.$ === "Ref") {
      const def = this.bundle.book.tlds[head.k];
      if (def?.$ === "Def" && def.v && this.isTypeLevel(head.k)) {
        return this.normalize(apply(this.bundle.bend.term_lower(def.v, 0), args));
      }
      if (def?.$ === "ADT" && args.length === 0) return { $: "ADT", k: head.k, x: [], r: [] };
    }
    return term;
  }

  isTypeLevel(name: string): boolean {
    const def = this.bundle.book.tlds[name];
    return def?.$ === "Def" && telescope(this.bundle.bend.term_lower(def.T, 0)).result.$ === "Typ";
  }

  isFunction(type: LTerm): boolean {
    return this.normalize(type).$ === "All";
  }

  /** A name that is the same for equal closed types, and readable. */
  name(term: LTerm, ctx: string): string {
    const type = this.normalize(term);
    if (type.$ !== "ADT") throw new Unsupported(ctx, `no target type for ${this.show(type)}`);
    if (Object.hasOwn(NATIVE, type.k)) return type.k;
    const prefix = this.bundle.kernelNamespace ? `${this.bundle.kernelNamespace}.` : "";
    const local = type.k.startsWith(prefix) ? type.k.slice(prefix.length) : type.k;
    const base = (NAMES[type.k] ?? local).replaceAll(".", "_");
    return base + this.typeArguments(type, ctx).map((a) => this.name(a, ctx)).join("");
  }

  resolve(term: LTerm, ctx: string): IrType {
    const type = this.normalize(term);
    if (type.$ !== "ADT") throw new Unsupported(ctx, `no target type for ${this.show(type)}`);
    if (Object.hasOwn(NATIVE, type.k)) return NATIVE[type.k]!;
    const name = this.name(type, ctx);
    const key = `${type.k} ${name}`;
    const known = this.byKey.get(key);
    if (known) return known;
    if (this.adtByName.has(name) || this.ctorNames.has(name)) throw new Unsupported(ctx, `type name collision: ${name}`);
    const source = this.bundle.book.tlds[type.k];
    if (source?.$ !== "ADT") throw new Unsupported(ctx, `type '${type.k}' has no constructors to translate`);
    if (source.c.length === 0) throw new Unsupported(ctx, `empty type '${type.k}' has no runtime value`);
    const suffix = this.typeArguments(type, ctx).map((a) => this.name(a, ctx)).join("");
    const result: IrType = { kind: "Adt", name };
    const ctors: StructuralCtor[] = [];
    const single = source.c.length === 1;
    const adt: IrAdt = { fullName: type.k, shortName: name, kind: "enum", ctors };
    // Register before visiting the fields: they can mention this type.
    this.byKey.set(key, result);
    this.adtByName.set(name, adt);
    for (const ctor of source.c) {
      let tele = this.bundle.bend.term_lower(ctor.T, 0);
      for (const arg of type.x) {
        if (tele.$ !== "All") throw new Unsupported(ctx, `constructor '${ctor.k}' has too few parameters`);
        tele = substitute(tele.B, tele.i, arg);
      }
      const fields: IrAdtCtor["fields"] = [];
      const erased: boolean[] = [];
      for (const field of telescope(tele).binders) {
        const gone = field.q.$ === "None" || this.normalize(field.A).$ === "Eql";
        erased.push(gone);
        if (gone) continue;
        fields.push({ name: field.k, rustName: toSnakeIdent(field.k), type: this.resolve(field.A, `${name}.${ctor.k}.${field.k}`) });
      }
      const local = ctor.k.slice(ctor.k.lastIndexOf(".") + 1);
      // Types and constructors share one namespace in the specs.
      const plain = local + suffix;
      const shortName = this.adtByName.has(plain) || this.ctorNames.has(plain) ? `Mk${plain}` : plain;
      if (this.adtByName.has(shortName) || this.ctorNames.has(shortName)) {
        throw new Unsupported(ctx, `constructor name collision: ${plain}`);
      }
      this.ctorNames.add(shortName);
      ctors.push({ fullName: ctor.k, shortName, fields, erased });
    }
    if (single && ctors[0]!.fields.length > 0) adt.kind = "struct";
    return result;
  }

  ctor(type: IrType, fullName: string, ctx: string): { readonly adt: IrAdt; readonly ctor: StructuralCtor } {
    const adt = type.kind === "Adt" ? this.adtByName.get(type.name) : undefined;
    const ctor = adt?.ctors.find((c) => c.fullName === fullName);
    if (!adt || !ctor) throw new Unsupported(ctx, `constructor '${fullName}' does not belong to its expected type`);
    return { adt, ctor: ctor as StructuralCtor };
  }

  // Quantities and value indices leave no trace at runtime. A family such as
  // the second component of Sigma must not depend on its argument.
  private typeArguments(type: Extract<LTerm, { $: "ADT" }>, ctx: string): LTerm[] {
    const source = this.bundle.book.tlds[type.k];
    if (source?.$ !== "ADT") return [];
    const { binders } = telescope(this.bundle.bend.term_lower(source.T, 0));
    return type.x.flatMap((arg, i) => {
      const { binders: inner, result } = telescope(binders[i]!.A);
      if (result.$ !== "Typ") return [];
      let body = arg;
      for (const _ of inner) {
        body = this.normalizeFamily(body);
        if (body.$ !== "Lam") throw new Unsupported(ctx, `cannot apply type family ${this.show(arg)}`);
        if (mentions(body.f, body.i)) throw new Unsupported(ctx, `${type.k} whose second type depends on its first value`);
        body = body.f;
      }
      return [body];
    });
  }

  private normalizeFamily(term: LTerm): LTerm {
    return term.$ === "Lam" ? term : this.normalize(term);
  }

  private show(term: LTerm): string {
    return `'${this.bundle.bend.term_show(term)}'`;
  }
}

export function apply(f: LTerm, args: readonly LTerm[]): LTerm {
  return args.reduce<LTerm>((g, x) => ({ $: "App", f: g, x }), f);
}
