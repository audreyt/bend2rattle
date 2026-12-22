import { toSnakeIdent, type IrAdt, type IrAdtCtor, type IrExpr, type IrType } from "./ir.ts";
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
const NAMES: Readonly<Record<string, string>> = { Sigma: "Pair", String: "Text", "IO.OP": "Step" };

/** Names that every spec file imports, so that a type or constructor of the source needs another. */
const IMPORTED = new Set(["Bool", "List", "Option", "None", "Some", "Type"]);
const rename = (name: string) => (IMPORTED.has(name) ? `Own${name}` : name);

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
  /** Types chosen by an index, such as Word(n), with the cases of each. */
  private readonly families = new Map<string, readonly string[]>();
  private readonly familyOf = new Map<string, string>();

  constructor(private readonly bundle: LoadedBendBundle) {
    for (const [name, def] of Object.entries(bundle.book.tlds)) {
      if (def?.$ !== "Def" || !def.v || !this.isTypeLevel(name)) continue;
      const { binders } = telescope(bundle.bend.term_lower(def.T, 0));
      if (binders.length === 0 || binders.some((b) => telescope(b.A).result.$ === "Typ")) continue;
      const cases = this.cases(bundle.bend.term_lower(def.v, 0));
      if (!cases || cases.length < 2 || cases.some((c) => this.familyOf.has(c))) continue;
      this.families.set(name, cases);
      for (const c of cases) this.familyOf.set(c, name);
    }
  }

  /** The datatypes that a type-level match chooses from, if it does only that. */
  private cases(term: LTerm): string[] | undefined {
    if (term.$ === "Lam") return this.cases(term.f);
    if (term.$ === "Efq") return [];
    if (term.$ === "Mat") {
      const [first, rest] = [this.cases(term.h), this.cases(term.m)];
      return first && rest && [...first, ...rest];
    }
    const type = this.normalize(term);
    return type.$ === "ADT" && !Object.hasOwn(NATIVE, type.k) && type.x.every((x) => !this.isType(x)) ? [type.k] : undefined;
  }

  private isType(term: LTerm): boolean {
    const { $ } = this.normalize(term);
    return $ === "ADT" || $ === "All" || $ === "Typ" || $ === "Eql";
  }

  // The index decides only which constructors can occur, so one datatype with
  // all of them serves every index.
  private family(type: LTerm): string | undefined {
    if (type.$ === "ADT") return this.familyOf.get(type.k);
    const { head } = unapply(type);
    return head.$ === "Ref" && this.families.has(head.k) ? head.k : undefined;
  }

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
      if (this.families.has(head.k)) return term;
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

  /** The A of an IO(A). */
  program(type: LTerm): LTerm | undefined {
    const { head, args } = unapply(type.$ === "Ann" ? type.x : type);
    return head.$ === "Ref" && head.k === "IO" && args.length === 1 ? args[0] : undefined;
  }

  /** The type of an IO action that Bend's runtime performs, not one that Base defines. */
  effect(name: string): LTerm | undefined {
    const def = this.bundle.book.tlds[name];
    return def?.$ === "Def" && def.i && this.bundle.baseNames.has(name) ? this.bundle.bend.term_lower(def.T, 0) : undefined;
  }

  // Base declares File, Socket and the like with no constructor. Only the
  // runtime makes them, so the target holds a number that the host chose.
  private handle(type: LTerm): { readonly k: string; readonly args: readonly LTerm[] } | undefined {
    const { head, args } = unapply(type);
    if (head.$ !== "Ref" || !this.bundle.baseNames.has(head.k)) return;
    const def = this.bundle.book.tlds[head.k];
    return def?.$ === "Def" && !def.v && !def.i && this.isTypeLevel(head.k) ? { k: head.k, args } : undefined;
  }

  /** A name that is the same for equal closed types, and readable. */
  name(term: LTerm, ctx: string): string {
    const result = this.program(term);
    if (result) return `IO${this.name(result, ctx)}`;
    const type = this.normalize(term);
    if (type.$ === "All") {
      const { binders, result: to } = this.arrow(type, ctx);
      return `Fn${binders.map((b) => this.name(b.A, ctx)).join("")}To${this.name(to, ctx)}`;
    }
    const handle = this.handle(type);
    if (handle) return this.localName(handle.k) + handle.args.map((a) => this.name(a, ctx)).join("");
    const family = this.family(type);
    if (family) return rename(this.localName(family));
    if (type.$ !== "ADT") throw new Unsupported(ctx, `no target type for ${this.show(type)}`);
    if (Object.hasOwn(NATIVE, type.k)) return type.k;
    const base = this.localName(type.k);
    return rename(base + this.typeArguments(type, ctx).map((a) => this.name(a, ctx)).join(""));
  }

  private localName(fullName: string): string {
    const prefix = this.bundle.kernelNamespace ? `${this.bundle.kernelNamespace}.` : "";
    const local = fullName.startsWith(prefix) ? fullName.slice(prefix.length) : fullName;
    return (NAMES[fullName] ?? local).replaceAll(".", "_");
  }

  resolve(term: LTerm, ctx: string): IrType {
    const result = this.program(term);
    const type = this.normalize(term);
    if (result || type.$ === "All") return this.given(term, ctx);
    const handle = this.handle(type);
    if (handle) {
      const name = this.name(type, ctx);
      if (!this.adtByName.has(name)) {
        const adt = this.open(name, handle.k, ctx);
        adt.kind = "struct";
        adt.handle = true;
        adt.ctors.push({ fullName: handle.k, shortName: this.claim(`${name}Handle`, ctx), fields: [{ name: "id", rustName: "id", type: { kind: "Nat" } }] });
      }
      return { kind: "Adt", name };
    }
    const family = this.family(type);
    if (family) {
      return this.register(family, this.name(type, ctx), "", this.families.get(family)!.map((k) => ({ k })), ctx);
    }
    if (type.$ !== "ADT") throw new Unsupported(ctx, `no target type for ${this.show(type)}`);
    if (Object.hasOwn(NATIVE, type.k)) return NATIVE[type.k]!;
    const suffix = this.typeArguments(type, ctx).map((a) => this.name(a, ctx)).join("");
    return this.register(type.k, this.name(type, ctx), suffix, [type], ctx);
  }

  /** What an IO(A) does next: it is done, halts, or needs something done. */
  step(term: LTerm, ctx: string): IrType {
    return this.resolve({ $: "ADT", k: "IO.OP", x: [this.program(term)!], r: [] }, ctx);
  }

  private arrow(type: LTerm, ctx: string) {
    const { binders, result } = telescope(type);
    if (binders.some((b, n) => b.q.$ === "None" || binders.slice(n + 1).some((c) => mentions(c.A, b.i)) || mentions(result, b.i))) {
      throw new Unsupported(ctx, `function value of a dependent type ${this.show(type)}`);
    }
    return { binders, result };
  }

  // A function or an IO program that comes from outside. The target cannot run
  // it, so it holds a number and asks the host to.
  private given(term: LTerm, ctx: string): IrType {
    const name = this.name(term, ctx);
    if (!this.adtByName.has(name)) {
      const { binders, result } = this.program(term) ? { binders: [], result: term } : this.arrow(this.normalize(term), ctx);
      const answer = this.program(result);
      const adt = this.open(name, name, ctx);
      adt.kind = "struct";
      adt.handle = true;
      adt.ctors.push({ fullName: name, shortName: this.claim(`${name}Handle`, ctx), fields: [{ name: "id", rustName: "id", type: { kind: "Nat" } }] });
      adt.given = {
        params: binders.map((b) => this.resolve(b.A, ctx)), io: answer !== undefined,
        answer: this.resolve(answer ?? result, ctx), answerName: this.name(answer ?? result, ctx), program: this.program(term) && term,
      };
    }
    return { kind: "Adt", name };
  }

  /** A new datatype whose constructors the caller adds. */
  open(name: string, fullName: string, ctx: string): IrAdt {
    if (this.adtByName.has(name) || this.ctorNames.has(name)) throw new Unsupported(ctx, `type name collision: ${name}`);
    const adt: IrAdt = { fullName, shortName: name, kind: "enum", ctors: [] };
    this.adtByName.set(name, adt);
    return adt;
  }

  /** Reserve the name of a constructor. */
  claim(name: string, ctx: string): string {
    if (this.adtByName.has(name) || this.ctorNames.has(name)) throw new Unsupported(ctx, `constructor name collision: ${name}`);
    this.ctorNames.add(name);
    return name;
  }

  /** The types of an action's live arguments and of its answer, for these arguments. */
  signature(name: string, args: readonly LTerm[], ctx: string) {
    let type = this.effect(name)!;
    let label = name.split(".").map((part) => part[0]!.toUpperCase() + part.slice(1)).join("").replaceAll("_", "");
    const params: { readonly name: string; readonly type: IrType; readonly value: LTerm }[] = [];
    let n = 0;
    for (; type.$ === "All"; n++) {
      const value = args[n];
      if (!value) throw new Unsupported(ctx, `${name} without all of its arguments`);
      if (type.q.$ === "None") {
        label += this.name(value, ctx);
        type = substitute(type.B, type.i, value);
      } else {
        params.push({ name: type.k, type: this.resolve(type.A, ctx), value });
        type = type.B;
      }
    }
    const answer = this.program(type);
    if (!answer) throw new Unsupported(ctx, `${name} is not an IO action`);
    return { label, params, answer: this.resolve(answer, ctx), answerName: this.name(answer, ctx), arity: n };
  }

  /** One datatype with the constructors of each source, whose arguments are left open if none are given. */
  private register(
    fullName: string, name: string, suffix: string, sources: readonly { readonly k: string; readonly x?: readonly LTerm[] }[], ctx: string,
  ): IrType {
    const key = `${fullName} ${name}`;
    const known = this.byKey.get(key);
    if (known) return known;
    if (this.adtByName.has(name) || this.ctorNames.has(name)) throw new Unsupported(ctx, `type name collision: ${name}`);
    const found = sources.flatMap(({ k, x }) => {
      const source = this.bundle.book.tlds[k];
      if (source?.$ !== "ADT") throw new Unsupported(ctx, `type '${k}' has no constructors to translate`);
      const parameters = telescope(this.bundle.bend.term_lower(source.T, 0)).binders.length;
      return source.c.map((ctor) => ({ ctor, args: x ?? Array<undefined>(parameters).fill(undefined) }));
    });
    if (found.length === 0) throw new Unsupported(ctx, `empty type '${fullName}' has no runtime value`);
    const result: IrType = { kind: "Adt", name };
    const ctors: StructuralCtor[] = [];
    const adt: IrAdt = { fullName, shortName: name, kind: "enum", ctors };
    // Register before visiting the fields: they can mention this type.
    this.byKey.set(key, result);
    this.adtByName.set(name, adt);
    for (const { ctor, args } of found) {
      let tele = this.bundle.bend.term_lower(ctor.T, 0);
      for (const arg of args) {
        if (tele.$ !== "All") throw new Unsupported(ctx, `constructor '${ctor.k}' has too few parameters`);
        tele = arg ? substitute(tele.B, tele.i, arg) : tele.B;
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
      const plain = rename(local + suffix);
      const shortName = this.adtByName.has(plain) || this.ctorNames.has(plain) ? `Mk${plain}` : plain;
      if (this.adtByName.has(shortName) || this.ctorNames.has(shortName)) {
        throw new Unsupported(ctx, `constructor name collision: ${plain}`);
      }
      this.ctorNames.add(shortName);
      ctors.push({ fullName: ctor.k, shortName, fields, erased });
    }
    if (ctors.length === 1 && ctors[0]!.fields.length > 0) adt.kind = "struct";
    return result;
  }

  /** Any value of a type, for a branch that cannot be reached. */
  inhabitant(type: IrType, seen: ReadonlySet<string> = new Set()): IrExpr | undefined {
    switch (type.kind) {
      case "Bool": return { kind: "BoolLit", value: false };
      case "Nat": return { kind: "NatLit", value: 0n };
      case "U32":
      case "Char": return { kind: "U32Lit", value: 0 };
      case "F32": return { kind: "F32Lit", bits: 0 };
      case "Adt": {
        if (seen.has(type.name)) return;
        const inner = new Set([...seen, type.name]);
        for (const ctor of this.adtByName.get(type.name)?.ctors ?? []) {
          const args = ctor.fields.map((f) => this.inhabitant(f.type, inner));
          if (args.every((x) => x !== undefined)) return { kind: "Ctor", adt: type.name, ctor: ctor.shortName, args };
        }
        return;
      }
      default: return;
    }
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
