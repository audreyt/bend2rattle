import { instantiateType, stripPrefix, toAnttIdent, toSnakeIdent, typeMap, type IrAdt, type IrAdtCtor, type IrDef, type IrExpr, type IrType } from "./ir.ts";
import { F32_OPERATIONS } from "./f32.ts";
import { bits32 } from "./words.ts";
import type { BendCtr, LoadedBendBundle, LTerm } from "./loader.ts";
import { fieldNames, Names, type StructuralNames } from "./names.ts";
import { Bend2RattleUnsupportedError as Unsupported } from "./unsupported.ts";

export const TYPE_VAR_PREFIX = "#T:";

export function typeVar(name: string): LTerm {
  return { $: "Ref", k: `${TYPE_VAR_PREFIX}${name}` };
}

export function typeVarName(term: LTerm): string | undefined {
  return term.$ === "Ref" && term.k.startsWith(TYPE_VAR_PREFIX) ? term.k.slice(TYPE_VAR_PREFIX.length) : undefined;
}

export function hasTypeVar(term: unknown): boolean {
  if (Array.isArray(term)) return term.some(hasTypeVar);
  if (typeof term !== "object" || term === null) return false;
  if ("$" in term && term.$ === "Ref" && "k" in term && typeof term.k === "string") return term.k.startsWith(TYPE_VAR_PREFIX);
  return Object.values(term).some(hasTypeVar);
}

/** A clean AnTT + Rust identifier for a type parameter binder. */
export function claimTypeParam(raw: string, used: Names): string {
  const cleaned = raw.replace(/[^A-Za-z0-9_]/g, "");
  const base = cleaned && /^[A-Za-z]/.test(cleaned)
    ? cleaned.charAt(0).toUpperCase() + cleaned.slice(1)
    : "T";
  return used.claim(base, "", 2);
}

// Structural mode gives every closed Bend type one target datatype. List,
// String and Maybe are ordinary types here, as they are in Base, so a Base
// definition can be translated from its own source. Only the types below
// have a native representation.
const NATIVE: Readonly<Record<string, IrType>> = {
  Bool: { kind: "Bool" }, Nat: { kind: "Nat" }, U32: { kind: "U32" }, Char: { kind: "Char" }, F32: { kind: "F32" },
};
const NATIVE_CONSTRUCTORS: Readonly<Record<string, readonly string[]>> = {
  Bool: ["True", "False"], Nat: ["Zero", "Succ"], U32: ["U32"], Char: ["Chr"], F32: ["F32"],
};
const NAMES: Readonly<Record<string, string>> = { Sigma: "Pair", String: "Text", "IO.OP": "Step", "#Hidden": "Hidden" };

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
  return Object.hasOwn(NATIVE_OPERATIONS, name) || ["Bool.pick", "Nat.cmp", "U32.cmp", "Nat.divmod", "Nat.double"].includes(name);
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

// A type or a quantity has no payload, even without a leading minus.
export function isStatic(type: LTerm): boolean {
  const { result } = telescope(type);
  return result.$ === "Typ" || result.$ === "Qnt";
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

// Resolve variables in their own scope. A binder is in scope in the body,
// not in the domain of an arrow or the values of a parallel let.
export function freeVariables(term: LTerm, lookup: (i: number) => LTerm | undefined): LTerm {
  const walk = (t: unknown, bound: ReadonlySet<number>): unknown => {
    if (Array.isArray(t)) return t.map((x) => walk(x, bound));
    if (typeof t !== "object" || t === null) return t;
    let inner = bound;
    if ("$" in t && "i" in t) {
      if (t.$ === "Var" && typeof t.i === "number") return bound.has(t.i) ? t : lookup(t.i) ?? t;
      if (typeof t.i === "number") inner = new Set([...bound, t.i]);
      if (Array.isArray(t.i)) inner = new Set([...bound, ...t.i]);
    }
    return Object.fromEntries(Object.entries(t).map(([k, v]) => [k, walk(v, k === "B" || k === "f" ? inner : bound)]));
  };
  return walk(term, new Set()) as LTerm;
}

export function substitute(term: LTerm, i: number, by: LTerm): LTerm {
  return freeVariables(term, (j) => j === i ? by : undefined);
}

export function mentions(term: unknown, i: number): boolean {
  if (Array.isArray(term)) return term.some((t) => mentions(t, i));
  if (typeof term !== "object" || term === null) return false;
  return ("$" in term && term.$ === "Var" && "i" in term && term.i === i) ||
    Object.values(term).some((t) => mentions(t, i));
}

export function collectNames(term: unknown, found = new Set<string>()): Set<string> {
  if (typeof term !== "object" || term === null) return found;
  if ("$" in term && term.$ === "Ref" && "k" in term && typeof term.k === "string") found.add(term.k);
  Object.values(term).forEach((t) => collectNames(t, found));
  return found;
}

export interface StructuralCtor extends IrAdtCtor {
  /** An erased field with data in it, which two values can differ in. */
  readonly lost?: string | undefined;
  /** For each source field, whether the target has no such field. */
  readonly erased: readonly boolean[];
}

// A type bound by a pattern, not a free choice of a generic function.
const HIDDEN = { $: "Ref", k: "#Hidden" } satisfies LTerm;

// A later field can prove what an earlier type field stands for. Only
// use a closed witness: an index in this pattern must not escape it.
export function witnesses(fields: readonly Extract<LTerm, { $: "All" }>[]): (LTerm | undefined)[] {
  return fields.map(({ A, i }) => {
    if (A.$ !== "Typ") return;
    for (const { A: eq } of fields) {
      if (eq.$ !== "Eql" || eq.T.$ !== "Typ") continue;
      const known = eq.a.$ === "Var" && eq.a.i === i ? eq.b : eq.b.$ === "Var" && eq.b.i === i ? eq.a : undefined;
      if (known && !mentions(freeVariables(known, () => ANY), ANY.i)) return known;
    }
    return HIDDEN;
  });
}

/** The types that a match on a value chooses from, by their names. */
interface Union {
  readonly name: string;
  readonly types: Map<string, LTerm>;
  complete: boolean;
}

/** The type of a proof. Fields and parameters drop it, so it only remains where a type has to stand. */
const PROOF = "EqProof";

/** Stands for any value on which a type depends. */
const ANY = { $: "Var", k: "_", i: -1 } satisfies LTerm;

const isStuck = (type: LTerm): boolean => type.$ === "App" && unapply(type).head.$ === "Mat";

export class StructuralTypes {
  readonly adtByName = new Map<string, IrAdt>();
  readonly functionTypes = new Map<string, LTerm>();
  private readonly naming = new Set<string>();
  /** Types chosen by an index, such as Word(n), with the cases of each. */
  readonly families = new Map<string, readonly string[]>();
  readonly familyOf = new Map<string, string>();
  private readonly unions = new Map<string, Union>();
  private readonly recursive = new Set<string>();
  /** Field types before the constructor hides its type arguments. */
  readonly packed = new WeakMap<StructuralCtor, (args: readonly LTerm[]) => readonly IrType[]>();
  readonly conversions = new Map<string, IrDef>();
  /** Types whose constructors are known, but not yet whether they have a value. */
  private readonly unchecked: IrAdt[] = [];
  readonly withoutValue = new Map<string, readonly IrAdtCtor[]>();
  private nesting = 0;
  private freshLevel = 1_000_000;

  constructor(private readonly bundle: LoadedBendBundle, readonly names: StructuralNames) {
    const recursive = new Set<string>();
    for (const [name, def] of Object.entries(bundle.book.tlds)) {
      if (def?.$ !== "Def" || !def.v || !this.isTypeLevel(name)) continue;
      const body = bundle.bend.term_lower(def.v, 0);
      const refs = new Set<string>();
      collectNames(body, refs);
      if (refs.has(name)) {
        recursive.add(name);
        if (def.u) this.recursive.add(name);
      }
      const { binders } = telescope(bundle.bend.term_lower(def.T, 0));
      if (binders.length === 0 || binders.some((b) => telescope(b.A).result.$ === "Typ")) continue;
      const cases = [...new Set(this.cases(body))];
      if (cases.length < 2 || cases.some((c) => this.familyOf.has(c))) continue;
      this.families.set(name, cases);
      for (const c of cases) this.familyOf.set(c, name);
    }
    // A family used only at fixed depths can reduce as usual. Decide
    // which need a shared recursive layout before registering any of them.
    if (recursive.size) for (const def of Object.values(bundle.book.tlds)) {
      if (def.$ !== "Def") continue;
      const { binders, result } = telescope(bundle.bend.term_lower(def.T));
      for (const t of [...binders.map((b) => b.A), result]) {
        const { head } = unapply(t);
        if (head.$ === "Ref" && recursive.has(head.k) && this.normalize(t) === t) this.recursive.add(head.k);
      }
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
    // An argument that is a stuck match can still be a type. Ask the
    // declaration, not the shape of the argument, before dropping it.
    if (type.$ !== "ADT" || Object.hasOwn(NATIVE, type.k) || this.typeArguments(type).length) return;
    const source = this.bundle.book.tlds[type.k];
    return source?.$ === "ADT" && source.c.length ? [type.k] : undefined;
  }

  // The index decides only which constructors can occur, so one datatype with
  // all of them serves every index.
  private family(type: LTerm): string | undefined {
    if (type.$ === "ADT") return this.familyOf.get(type.k);
    const { head } = unapply(type);
    return head.$ === "Ref" && this.families.has(head.k) ? head.k : undefined;
  }

  /** Unfold type-level definitions, such as Pair or Set, at the head. */
  normalize(term: LTerm, keepIO = false): LTerm {
    const next = (t: LTerm) => this.normalize(t, keepIO);
    if (term.$ === "Ann") return next(term.x);
    if (term.$ === "Rwt") return next(term.f);
    const { head, args } = unapply(term);
    if (head.$ === "Let") {
      // Do not expand shared computations inside an erased equality.
      let tail = head.f;
      while (tail.$ === "Let") tail = tail.f;
      if (tail.$ === "Eql") return tail;
      return next(apply(freeVariables(head.f, (i) => head.v[head.i.indexOf(i)]), args));
    }
    if (head.$ === "Lam" && args.length > 0) {
      // Substitute together. An argument can have a free level with the
      // same number as a later binder of the definition.
      const values = new Map<number, LTerm>();
      let body: LTerm = head;
      while (body.$ === "Lam" && values.size < args.length) {
        values.set(body.i, args[values.size]!);
        body = body.f;
      }
      return next(apply(freeVariables(body, (i) => values.get(i)), args.slice(values.size)));
    }
    if (head.$ === "Mat" && args.length > 0) {
      let scrutinee = this.normalize(args[0]!);
      // Unfold only the character a type actually inspects.
      if (scrutinee.$ === "Text") {
        const c = scrutinee.value.codePointAt(0);
        scrutinee = c === undefined ? { $: "Ctr", k: "SNil", x: [] } : { $: "Ctr", k: "SCon", x: [
          { $: "Ctr", k: "Chr", x: [bits32("U32", c)] }, { $: "Text", value: scrutinee.value.slice(c > 0xffff ? 2 : 1) },
        ] };
      }
      if (scrutinee.$ !== "Ctr") return term;
      const rest = args.slice(1);
      return next(scrutinee.k === head.k
        ? apply(head.h, [...scrutinee.x, ...rest])
        : apply(head.m, [scrutinee, ...rest]));
    }
    if (head.$ === "Ref") {
      // The result at a known depth must have the same layout as the
      // recursive call that builds it, not a tower of unrolled pairs.
      if (this.families.has(head.k) || this.recursive.has(head.k) || (keepIO && head.k === "IO")) return term;
      const def = this.bundle.book.tlds[head.k];
      if (def?.$ === "Def" && def.v && this.isTypeLevel(head.k)) {
        const unfolded = next(apply(this.bundle.bend.term_lower(def.v, (this.freshLevel += 1000)), args));
        return isStuck(unfolded) ? term : unfolded;
      }
      if (def?.$ === "ADT" && args.length === 0) return { $: "ADT", k: head.k, x: [], r: [] };
    }
    return term;
  }

  // A match on a value that is not known yet gives one of several types. The
  // target holds such a value in a datatype with a constructor for each.
  private union(type: LTerm, ctx: string): Union | undefined {
    const { head, args } = unapply(type);
    let body = type;
    let name = "";
    if (head.$ === "Ref" && this.isTypeLevel(head.k)) {
      const def = this.bundle.book.tlds[head.k];
      if (def?.$ !== "Def" || !def.v) return;
      const { binders } = telescope(this.bundle.bend.term_lower(def.T, 0));
      if (args.length !== binders.length) throw new Unsupported(ctx, `type family ${head.k} needs ${binders.length} arguments, got ${args.length}`);
      const params = args.filter((_, n) => telescope(binders[n]!.A).result.$ === "Typ");
      name = this.names.type(head.k, this.localName(head.k), params.map((a) => this.name(a, ctx)));
      const known = this.unions.get(name);
      if (known) return known;
      // One union serves all indices. A partly known first use must not
      // remove alternatives needed by later callers.
      const indices = args.map((a, n) => isStatic(binders[n]!.A) ? a : ANY);
      body = apply(this.bundle.bend.term_lower(def.v, 0), indices);
    } else if (!isStuck(type)) return;
    const types = new Map<string, LTerm>();
    const union: Union = { name, types, complete: false };
    // A type can mention itself, so its name has to be known first.
    if (name) this.unions.set(name, union);
    for (const choice of this.choices(body)) {
      const chosen = this.name(choice, ctx);
      if (chosen !== name) types.set(chosen, choice);
    }
    if (name) {
      union.complete = true;
      return union;
    }
    const choices = [...types.keys()];
    return { name: this.names.type("anonymous union", "", choices.flatMap((t, i) => i ? ["Or", t] : [t])), types, complete: true };
  }

  private choices(term: LTerm): LTerm[] {
    const type = this.normalize(term);
    if (!isStuck(type)) return [type];
    const { head, args } = unapply(type);
    const found: LTerm[] = [];
    let arm = head;
    for (; arm.$ === "Mat"; arm = arm.m) {
      const fields = Array.from({ length: this.bundle.book.ctrs[arm.k]!.n }, () => ANY);
      found.push(...this.choices(apply(arm.h, [...fields, ...args.slice(1)])));
    }
    return arm.$ === "Efq" ? found : [...found, ...this.choices(apply(arm, args))];
  }

  /** Whether it has free indices. An arrow can bind its own. */
  isOpen(type: LTerm): boolean {
    return mentions(freeVariables(type, () => ANY), ANY.i);
  }

  /** Erase free indices only. */
  withoutValues(type: LTerm, ctx: string): LTerm {
    if (this.isOpen(type) && this.isFunction(type)) throw new Unsupported(ctx, "type argument is not closed");
    return freeVariables(type, () => ANY);
  }

  // Only type arguments count: a growing value index keeps the same layout.
  grows(arg: LTerm, i: number): boolean {
    return arg.$ === "ADT" && this.typeArguments(arg).some((a) =>
      a.$ === "Var" ? a.i === i : this.grows(a, i));
  }

  // Grow<A> with a Grow<Pair<A, A>> inside would need a target type for every size.
  private checkGrowth(type: string, ctor: BendCtr, parameters: number, ctx: string): void {
    const { binders } = telescope(this.bundle.bend.term_lower(ctor.T, 0));
    for (const field of binders.slice(parameters)) {
      if (field.q.$ === "None" || field.A.$ !== "ADT" || field.A.k !== type) continue;
      for (const [i, arg] of field.A.x.entries()) {
        const b = binders[i];
        if (b?.A.$ === "Typ" && this.grows(arg, b.i)) {
          throw new Unsupported(ctx, `type argument ${b.k} grows inside ${type}.${ctor.k}`);
        }
      }
    }
  }

  isTypeLevel(name: string): boolean {
    const def = this.bundle.book.tlds[name];
    return def?.$ === "Def" && telescope(this.bundle.bend.term_lower(def.T, 0)).result.$ === "Typ";
  }

  isProof(type: LTerm): boolean {
    const normal = this.normalize(type);
    return normal.$ === "All" ? this.isProof(telescope(normal).result) : normal.$ === "Eql";
  }

  /** The one value of the type of a proof. */
  shown(type: IrType | undefined): IrExpr | undefined {
    const adt = type?.kind === "Adt" ? this.adtByName.get(type.name) : undefined;
    if (adt?.fullName !== "equality proof") return;
    return { kind: "Ctor", adt: adt.shortName, ctor: adt.ctors[0]!.shortName, args: [] };
  }

  /** Whether a type only says that something holds, so that a value of it has no data. */
  isProposition(type: LTerm): boolean {
    return this.content(type, new Set()) === "proof";
  }

  /** Whether a type carries no runtime data (only proofs, Unit, or Empty). */
  isNonData(type: LTerm): boolean {
    return this.content(type, new Set()) !== "data";
  }

  /** Whether `name` is a safe, branching or recursive value-indexed Type-level predicate (returning propositions / Unit / Empty, not data). */
  isPredicateDef(name: string): boolean {
    const def = this.bundle.book.tlds[name];
    if (def?.$ !== "Def" || !def.v || def.x || def.u || !this.isTypeLevel(name)) return false;
    const { binders } = telescope(this.bundle.bend.term_lower(def.T, 0));
    if (!binders.length) return false;
    if (binders.some((b) => b.q.$ === "None" || isStatic(b.A) || this.isFunction(b.A) || this.takesCallback(b.A))) return false;
    const applied = apply(this.bundle.bend.term_lower(def.v, 0), binders.map(() => ANY));
    if (!this.recursive.has(name) && !isStuck(this.normalize(applied))) return false;
    return this.choices(applied).every((c) => this.content(c, new Set([name])) !== "data");
  }

  /** Whether `type` is an application of a value-indexed Type-level predicate. */
  isPredicate(type: LTerm): boolean {
    const { head, args } = unapply(type);
    return head.$ === "Ref" && args.length > 0 && this.isPredicateDef(head.k);
  }

  private content(type: LTerm, seen: Set<string>): "proof" | "data" | "nothing" {
    const normal = this.normalize(type);
    if (normal.$ === "Eql") return "proof";
    if (normal.$ === "All") {
      // A function to Empty denies something.
      const { result } = telescope(normal);
      const end = this.normalize(result);
      return end.$ === "ADT" && end.k === "Empty" ? "proof" : this.content(result, seen);
    }
    let parts: Iterable<LTerm>;
    if (normal.$ === "ADT") {
      if (normal.k === "Unit" || normal.k === "Empty") return "nothing";
      if (normal.k !== "Sigma" && normal.k !== "Either") return "data";
      parts = normal.x.slice(-2).map((t) => (t.$ === "Lam" ? t.f : t));
    } else {
      const { head, args } = unapply(normal);
      const def = head.$ === "Ref" && this.isTypeLevel(head.k) ? this.bundle.book.tlds[head.k] : undefined;
      if (head.$ !== "Ref" || def?.$ !== "Def" || !def.v) return "data";
      if (seen.has(head.k)) return "nothing";
      seen.add(head.k);
      parts = this.choices(apply(this.bundle.bend.term_lower(def.v, 0), args));
    }
    const found = new Set([...parts].map((t) => this.content(t, seen)));
    return found.has("data") ? "data" : found.has("proof") ? "proof" : "nothing";
  }

  isFunction(type: LTerm): boolean {
    return this.normalize(type).$ === "All";
  }

  // A record containing a callback needs the same treatment as a direct
  // callback argument. Its consumer can run at the construction site.
  takesCallback(term: LTerm): boolean {
    const type = this.normalize(term);
    if (type.$ !== "ADT") return type.$ === "All";
    const source = this.bundle.book.tlds[type.k];
    return source?.$ === "ADT" && source.c.some((c) =>
      this.fields(c, type.x).some((b) => b.q.$ !== "None" && this.isFunction(b.A)));
  }

  /** The constructors of a datatype, as its source declares them. */
  declared(name: string): readonly BendCtr[] {
    const source = this.bundle.book.tlds[name];
    return source?.$ === "ADT" ? source.c : [];
  }

  fields(ctor: BendCtr, args: readonly (LTerm | undefined)[]) {
    const { binders } = telescope(this.bundle.bend.term_lower(ctor.T, 0));
    const offset = binders.length - ctor.n;
    const fields = binders.slice(offset);
    if (!args.length) return fields;
    const params = new Map(binders.slice(0, offset).map((b, n) => [b.i, args[n]]));
    return fields.map((b) => ({ ...b, A: freeVariables(b.A, (i) => params.get(i)) }));
  }

  // Expose arrows hidden behind a name, but leave IO for the step translation.
  // An alias starts counting its binders at zero again.
  arrows(type: LTerm, depth = 0): LTerm {
    if (this.program(type)) return type;
    if (type.$ === "All" && type.i === depth) return { ...type, B: this.arrows(type.B, depth + 1) };
    // A type alias starts its own levels at zero. Keep arguments from
    // the caller out of that range until all the new arrows have levels.
    const saved = new Map<number, LTerm>();
    const safe = freeVariables(type, (i) => {
      if (i < 0 || i >= depth) return;
      const key = -2_000_000 - i;
      saved.set(key, { $: "Var", k: "_", i });
      return { $: "Var", k: "_", i: key };
    });
    const arrow = this.normalize(safe);
    if (arrow.$ !== "All") return type;
    const rename = (t: LTerm, level: number, scope: Map<number, LTerm>): LTerm => {
      if (t.$ !== "All") return freeVariables(t, (i) => scope.get(i));
      const inner = new Map(scope).set(t.i, { $: "Var", k: t.k, i: level });
      return { ...t, i: level, A: rename(t.A, level, scope), B: rename(t.B, level + 1, inner) };
    };
    return this.arrows(rename(arrow, depth, saved), depth);
  }

  /** The A of an IO(A). */
  program(type: LTerm): LTerm | undefined {
    const { head, args } = unapply(this.normalize(type, true));
    return head.$ === "Ref" && head.k === "IO" && args.length === 1 ? args[0] : undefined;
  }

  /** The type of an IO action that has no definition in Bend: Base's own ones, and foreign effects. */
  effect(name: string): LTerm | undefined {
    const def = this.bundle.book.tlds[name];
    return def?.$ === "Def" && def.i ? this.bundle.bend.term_lower(def.T, 0) : undefined;
  }

  // Base declares File, Socket and the like with no constructor. Only the
  // runtime makes them, so the target holds a number that the host chose.
  private handle(type: LTerm): { readonly k: string; readonly args: readonly LTerm[] } | undefined {
    const { head, args } = unapply(type);
    if (head.$ === "Ref" && head.k === HIDDEN.k) return { k: head.k, args };
    if (head.$ !== "Ref" || !this.bundle.baseNames.has(head.k)) return;
    const def = this.bundle.book.tlds[head.k];
    return def?.$ === "Def" && !def.v && !def.i && this.isTypeLevel(head.k) ? { k: head.k, args } : undefined;
  }

  /** A name that is the same for equal closed types, and readable. */
  name(term: LTerm, ctx: string): string {
    const result = this.program(term);
    if (result) return this.names.type("IO program", "IO", [this.name(result, ctx)]);
    const type = this.normalize(term);
    const tv = typeVarName(type);
    if (tv) return tv;
    if (type.$ === "Ref" && type.k.startsWith("#Param")) return type.k.slice(1);
    if (type.$ === "All") {
      if (hasTypeVar(type)) {
        throw new Unsupported(ctx, "generic function type cannot be defunctionalized; specialize it to concrete types first");
      }
      const key = JSON.stringify(type);
      if (this.naming.has(key)) throw new Unsupported(ctx, "function type unfolds into itself");
      this.naming.add(key);
      const { binders, result: to } = telescope(this.arrows(type));
      const args = binders.filter((b) => this.passed(b) === "value").map((b) => this.name(b.A, ctx));
      const signature = binders.map((b) => this.passed(b)).join(" ");
      const name = this.names.type(`host function ${signature}`, "Fn", [...args, "To", this.name(to, ctx)]);
      this.naming.delete(key);
      return name;
    }
    const handle = this.handle(type);
    if (handle) return this.names.type(handle.k, this.localName(handle.k), handle.args.map((a) => this.name(a, ctx)));
    const family = this.family(type);
    if (family) return this.names.type(family, this.localName(family), []);
    const union = this.union(type, ctx);
    if (union) return union.complete && union.types.size === 1 ? [...union.types.keys()][0]! : union.name;
    if (type.$ === "Eql" || isStatic(type)) return this.names.type("equality proof", PROOF, []);
    if (type.$ !== "ADT") throw new Unsupported(ctx, `no target type for ${this.show(type)}`);
    if (Object.hasOwn(NATIVE, type.k)) return type.k;
    const base = this.localName(type.k);
    return this.names.type(type.k, base, this.typeArguments(type).map((a) => this.name(a, ctx)));
  }

  private localName(fullName: string): string {
    return Object.hasOwn(NAMES, fullName) ? NAMES[fullName]! : this.names.local(fullName);
  }

  resolve(term: LTerm, ctx: string): IrType {
    this.nesting++;
    const type = this.translate(term, ctx);
    // Types can contain each other, so wait until all of them are complete.
    if (--this.nesting === 0 && this.unchecked.length > 0) this.findEmpty();
    return type;
  }

  private translate(term: LTerm, ctx: string): IrType {
    const result = this.program(term);
    const type = this.normalize(term);
    const tv = typeVarName(type);
    if (tv) return { kind: "TypeVar", name: tv };
    if (result || type.$ === "All") return this.given(term, ctx);
    const handle = this.handle(type);
    if (handle) {
      const name = this.name(type, ctx);
      if (!this.adtByName.has(name)) {
        const adt = this.open(name, handle.k);
        adt.kind = "struct";
        adt.handle = true;
        adt.ctors.push({ fullName: handle.k, shortName: this.claim(`${name}Handle`), fields: [{ name: "id", rustName: "id", type: { kind: "Nat" } }] });
      }
      return { kind: "Adt", name };
    }
    const family = this.family(type);
    if (family) {
      return this.register(family, this.name(type, ctx), "", this.families.get(family)!.map((k) => ({ k })), ctx);
    }
    const union = this.union(type, ctx);
    if (union) {
      const [only, ...others] = union.types.values();
      if (!only) throw new Unsupported(ctx, `no target type for ${this.show(type)}`);
      if (others.length === 0) return this.resolve(only, ctx);
      if (!this.adtByName.get(union.name)?.union) {
        const head = unapply(type).head;
        const adt = this.open(union.name, head.$ === "Ref" ? head.k : union.name);
        adt.union = true;
        for (const [name, choice] of union.types) {
          const field = { name: "value", rustName: "value", type: this.resolve(choice, ctx) };
          adt.ctors.push({ fullName: `${union.name}.${name}`, shortName: this.claim(`${union.name}${name}`), fields: [field] });
        }
      }
      return { kind: "Adt", name: union.name };
    }
    if (type.$ === "Eql" || isStatic(type)) {
      const name = this.name(type, ctx);
      if (!this.adtByName.has(name)) {
        this.open(name, "equality proof").ctors.push({ fullName: `${PROOF}.Shown`, shortName: this.claim("Shown"), fields: [] });
      }
      return { kind: "Adt", name };
    }
    if (type.$ !== "ADT") throw new Unsupported(ctx, `no target type for ${this.show(type)}`);
    if (Object.hasOwn(NATIVE, type.k)) return NATIVE[type.k]!;
    const tArgs = this.typeArguments(type);
    if (tArgs.some(hasTypeVar)) return this.registerGeneric(type, tArgs, ctx);
    const suffix = tArgs.map((a) => this.name(a, ctx)).join("");
    return this.register(type.k, this.name(type, ctx), suffix, [type], ctx);
  }

  /**
   * What Rattle lacks of a type: the functions and programs that the kernel does not make and,
   * for an equation, all NaNs but one and the erased fields. Without them a law can hold for
   * every value there and still be false in Bend.
   */
  lacks(type: IrType, equation: boolean, seen = new Set<string>()): string | undefined {
    if (equation && type.kind === "F32") return "every NaN";
    if (type.kind !== "Adt") return;
    if (type.typeArgs) {
      for (const arg of type.typeArgs) {
        const found = this.lacks(arg, equation, seen);
        if (found) return found;
      }
    }
    if (seen.has(type.name)) return;
    seen.add(type.name);
    const given = this.functionTypes.get(type.name);
    if (given) return `every value of ${this.show(given)}`;
    const ctors: readonly StructuralCtor[] = (this.adtByName.get(type.name)?.ctors ?? []) as StructuralCtor[];
    for (const { fullName, lost, fields } of ctors) {
      if (equation && lost) return `the erased field ${lost} of ${fullName}`;
      for (const field of fields) {
        const found = this.lacks(field.type, equation, seen);
        if (found) return found;
      }
    }
  }

  /**
   * What Rattle adds to a law binder's type that Bend forbids: an indexed datatype family
   * (`Word(n)`), a tagged union over a dependent type-level definition (`Match(p, s)`), or
   * a datatype whose constructors carry erased proposition/index constraints (`Expr<t>`).
   * Quantifying over the widened type can turn a true Bend law into a false one in Rattle.
   */
  widens(term: LTerm, ctx: string, checkedIndices?: ReadonlySet<string>, seen = new Set<string>()): string | undefined {
    const type = this.normalize(term);
    if (this.program(term) || type.$ === "All" || this.handle(type) || type.$ === "Eql" || isStatic(type)) return;
    const family = this.family(type);
    if (family) return checkedIndices?.has(this.name(type, ctx)) ? undefined : `the indexed family ${family}`;
    const union = this.union(type, ctx);
    if (union) {
      if (union.types.size > 1) return checkedIndices?.has(union.name) ? undefined : `the dependent type ${union.name}`;
      for (const choice of union.types.values()) {
        const inner = this.widens(choice, ctx, checkedIndices, seen);
        if (inner) return inner;
      }
      return;
    }
    if (type.$ !== "ADT" || Object.hasOwn(NATIVE, type.k)) return;
    const key = this.name(type, ctx);
    if (seen.has(key)) return;
    seen.add(key);
    const ctors = this.declared(type.k);
    for (const ctor of ctors) {
      const fields = this.fields(ctor, type.x);
      if (fields.some((f) => this.isProposition(f.A))) {
        return `the erased constraint on ${ctor.k}`;
      }
      for (const f of fields) {
        if (f.q.$ === "None" || isStatic(f.A) || this.isProposition(f.A)) continue;
        const inner = this.widens(f.A, ctx, checkedIndices, seen);
        if (inner) return inner;
      }
    }
  }

  /** What an IO(A) does next: it is done, halts, or needs something done. */
  step(term: LTerm, ctx: string): IrType {
    return this.resolve({ $: "ADT", k: "IO.OP", x: [this.program(term)!], r: [] }, ctx);
  }

  /** What a caller has at run time for a parameter of a function value. */
  private passed(binder: Extract<LTerm, { $: "All" }>): "value" | "proof" | "nothing" {
    return binder.q.$ === "None" ? "nothing" : isStatic(binder.A) || this.isProof(binder.A) ? "proof" : "value";
  }

  // A function or an IO program that comes from outside. The target cannot run
  // it, so it holds a number and asks the host to.
  private given(term: LTerm, ctx: string): IrType {
    const name = this.name(term, ctx);
    if (!this.adtByName.has(name)) {
      this.functionTypes.set(name, term);
      const { binders, result } = telescope(this.arrows(term));
      const answer = this.program(result);
      const adt = this.open(name, name);
      adt.kind = "struct";
      adt.handle = true;
      adt.ctors.push({ fullName: name, shortName: this.claim(`${name}Handle`), fields: [{ name: "id", rustName: "id", type: { kind: "Nat" } }] });
      adt.given = {
        passed: binders.map((b) => this.passed(b)), io: answer !== undefined,
        params: binders.filter((b) => this.passed(b) === "value").map((b) => this.resolve(b.A, ctx)),
        answer: this.resolve(answer ?? result, ctx), program: this.program(term) && term,
      };
    }
    return { kind: "Adt", name };
  }

  /** A new datatype whose constructors the caller adds. */
  open(name: string, fullName: string): IrAdt {
    const adt: IrAdt = { fullName, shortName: name, kind: "enum", ctors: [] };
    this.adtByName.set(name, adt);
    return adt;
  }

  /** Reserve the name of a constructor. */
  claim(name: string): string {
    return this.names.specs.claim(name, "");
  }

  /** The types of an action's live arguments and of its answer, for these arguments. */
  signature(name: string, args: readonly LTerm[], ctx: string) {
    let type = this.effect(name)!;
    let label = stripPrefix(name, this.bundle.kernelNamespace).split(/[.:/]/).map((part) => part.charAt(0).toUpperCase() + part.slice(1)).join("").replaceAll(/\W|_/g, "");
    const params: { readonly name: string; readonly type: IrType; readonly value: LTerm }[] = [];
    let n = 0;
    for (; type.$ === "All"; n++) {
      const value = args[n];
      if (!value) throw new Unsupported(ctx, `${name} without all of its arguments`);
      if (type.q.$ === "None" || isStatic(type.A)) {
        if (type.q.$ === "None" && type.A.$ === "Typ") label += this.name(value, ctx);
        type = substitute(type.B, type.i, value);
      } else {
        params.push({ name: type.k, type: this.resolve(type.A, ctx), value });
        type = type.B;
      }
    }
    const answer = this.program(type);
    if (!answer) throw new Unsupported(ctx, `${name} is not an IO action`);
    return { label, params, answer: this.resolve(answer, ctx), arity: n };
  }

  /** A parametric datatype parameterized by its type arguments, used whenever an argument mentions a type variable. */
  private registerGeneric(type: Extract<LTerm, { $: "ADT" }>, tArgs: readonly LTerm[], ctx: string): IrType {
    const source = this.bundle.book.tlds[type.k];
    if (source?.$ !== "ADT") throw new Unsupported(ctx, `type '${type.k}' has no constructors to translate`);
    const { binders } = telescope(this.bundle.bend.term_lower(source.T, 0));
    const resolvedArgs = tArgs.map((a) => this.resolve(a, ctx));
    const name = this.names.type(`generic ${type.k}`, this.localName(type.k), []);
    const result: IrType = { kind: "Adt", name, typeArgs: resolvedArgs };
    if (this.adtByName.has(name)) return result;
    const tpScope = this.names.typeParams([name]);
    const typeParams: string[] = [];
    const canonicalArgs: LTerm[] = binders.map((b, n) => {
      if (this.typeBox(b.A, type.x[n])) {
        throw new Unsupported(ctx, `generic type box in '${type.k}' is unsupported`);
      }
      if (telescope(b.A).result.$ === "Typ") {
        const tp = claimTypeParam(b.k, tpScope);
        typeParams.push(tp);
        if (b.A.$ === "Typ") return typeVar(tp);
        const fam = this.normalize(this.familyBody(b.A, type.x[n]!));
        if (mentions(fam, ANY.i)) {
          throw new Unsupported(ctx, `dependent type family in generic '${type.k}' is unsupported`);
        }
        return telescope(b.A).binders.reduceRight<LTerm>((f) => ({ $: "Lam", k: "_", i: -2, f }), typeVar(tp));
      }
      return ANY;
    });
    if (typeParams.length !== resolvedArgs.length) {
      throw new Unsupported(ctx, `type parameter count mismatch for generic '${type.k}'`);
    }
    const ctors: StructuralCtor[] = [];
    const adt: IrAdt = { fullName: type.k, shortName: name, kind: "enum", ctors, typeParams };
    this.adtByName.set(name, adt);
    for (const ctor of source.c) {
      this.checkGrowth(type.k, ctor, canonicalArgs.length, ctx);
      const fields: IrAdtCtor["fields"] = [];
      const fieldScope = fieldNames();
      let lost: string | undefined;
      const erased: boolean[] = [];
      const bindersC = this.fields(ctor, canonicalArgs);
      for (const field of bindersC) {
        const noData = isStatic(field.A) || this.isProof(field.A);
        const gone = field.q.$ === "None" || noData;
        if (gone && !noData) lost ??= field.k;
        erased.push(gone);
        if (gone) continue;
        fields.push({ name: field.k, rustName: fieldScope.claim(toSnakeIdent(field.k)), type: this.resolve(field.A, `${name}.${ctor.k}.${field.k}`) });
      }
      const shortName = this.names.ctor(name, ctor.k, "");
      ctors.push({ fullName: ctor.k, shortName, fields, erased, lost });
    }
    if (ctors.length === 1 && ctors[0]!.fields.length > 0) adt.kind = "struct";
    this.unchecked.push(adt);
    return result;
  }

  /** One datatype with the constructors of each source, whose arguments are left open if none are given. */
  private register(
    fullName: string, name: string, suffix: string, sources: readonly { readonly k: string; readonly x?: readonly LTerm[] }[], ctx: string,
  ): IrType {
    const result: IrType = { kind: "Adt", name };
    if (this.adtByName.has(name)) return result;
    const found = sources.flatMap(({ k, x }) => {
      const source = this.bundle.book.tlds[k];
      if (source?.$ !== "ADT") throw new Unsupported(ctx, `type '${k}' has no constructors to translate`);
      // All value indices share this layout. A field whose type depends on
      // one must hold every choice, even if the first use fixes the index.
      const { binders } = telescope(this.bundle.bend.term_lower(source.T, 0));
      const args = binders.map((b, n) => isStatic(b.A) || this.typeBox(b.A, x?.[n]) ? x?.[n] : ANY);
      return source.c.map((ctor) => ({ ctor, args }));
    });
    const ctors: StructuralCtor[] = [];
    const adt: IrAdt = { fullName, shortName: name, kind: "enum", ctors };
    // Register before visiting the fields: they can mention this type.
    this.adtByName.set(name, adt);
    for (const { ctor, args } of found) {
      this.checkGrowth(fullName, ctor, args.length, ctx);
      const fields: IrAdtCtor["fields"] = [];
      const fieldScope = fieldNames();
      let lost: string | undefined;
      const erased: boolean[] = [];
      const hidden = new Map<number, number>();
      const binders = this.fields(ctor, args);
      const types = witnesses(binders);
      const replace = (type: LTerm, values?: readonly LTerm[]) => {
        for (const [i, n] of hidden) type = substitute(type, i, values?.[n] ?? types[n]!);
        return type;
      };
      for (const [n, field] of binders.entries()) {
        const noData = isStatic(field.A) || this.isProof(field.A);
        const gone = field.q.$ === "None" || noData;
        if (gone && !noData) lost ??= field.k;
        erased.push(gone);
        if (gone && field.A.$ === "Typ") hidden.set(field.i, n);
        if (gone) continue;
        fields.push({ name: field.k, rustName: fieldScope.claim(toSnakeIdent(field.k)), type: this.resolve(replace(field.A), `${name}.${ctor.k}.${field.k}`) });
      }
      const shortName = this.names.ctor(name, ctor.k, suffix);
      const entry = { fullName: ctor.k, shortName, fields, erased, lost };
      if (hidden.size) this.packed.set(entry, (values) =>
        binders.flatMap((b, n) => erased[n] ? [] : [this.resolve(replace(b.A, values), ctx)]));
      ctors.push(entry);
    }
    if (ctors.length === 1 && ctors[0]!.fields.length > 0) adt.kind = "struct";
    this.unchecked.push(adt);
    return result;
  }

  // A host value has an id. A value made here has a known type: keep the
  // value itself, with a tag. The program can carry it but cannot inspect it.
  hide(value: IrExpr, from: IrType, to: IrType, calls: Set<string>, ctx: string): IrExpr {
    const name = (t: IrType) => t.kind === "Adt" ? t.name : t.kind;
    if (name(from) === name(to)) return value;
    const target = to.kind === "Adt" && this.adtByName.get(to.name);
    if (target && target.fullName === HIDDEN.k) {
      target.kind = "enum";
      const tag = `Hidden${name(from)}`;
      let ctor = target.ctors.find((c) => c.fullName === tag);
      if (!ctor) target.ctors.push(ctor = { fullName: tag, shortName: this.claim(tag), fields: [{ name: "value", rustName: "value", type: from }] });
      return { kind: "Ctor", adt: target.shortName, ctor: ctor.shortName, args: [value] };
    }
    // For List<A> and the like only the elements are hidden. Rebuild the
    // same constructors, once per pair of concrete and abstract types.
    const source = from.kind === "Adt" && this.adtByName.get(from.name);
    if (target && target.given) throw new Unsupported(ctx, `a function or IO program cannot change its interface from ${name(from)} to ${name(to)} when its type is hidden`);
    if (!source || !target || source.fullName !== target.fullName || target.handle || source.empty || target.empty) {
      throw new Unsupported(ctx, `cannot hide the type of ${name(from)} inside ${name(to)}`);
    }
    const fn = `hide.${source.shortName}.as.${target.shortName}`;
    calls.add(fn);
    if (!this.conversions.has(fn)) {
      const body: Extract<IrExpr, { kind: "Match" }> = { kind: "Match", scrutinee: { kind: "Var", name: "value" }, arms: [] };
      const inner = new Set<string>();
      this.conversions.set(fn, {
        fullName: fn, shortName: fn, rustName: toSnakeIdent(fn), anttName: toAnttIdent(fn), body, calls: inner,
        params: [{ name: "value", rustName: "value", quant: "Lone", type: from }], returnType: to, recursive: false,
      });
      for (const ctor of source.ctors) {
        const dest = target.ctors.find((c) => c.fullName === ctor.fullName);
        if (!dest || dest.fields.length !== ctor.fields.length) throw new Unsupported(ctx, `cannot hide erased fields of ${ctor.fullName}`);
        const binds = ctor.fields.map((_, n) => `field${n}`);
        const args = ctor.fields.map((f, n) => this.hide({ kind: "Var", name: binds[n]! }, f.type, dest.fields[n]!.type, inner, ctx));
        body.arms.push({
          pattern: { kind: "Ctor", adt: source.shortName, ctor: ctor.shortName, binds },
          body: { kind: "Ctor", adt: target.shortName, ctor: dest.shortName, args },
        });
      }
    }
    return { kind: "Call", fn, args: [value] };
  }

  // A type has no value if each of its constructors needs one that has none.
  private findEmpty(): void {
    const filled = new Set<string>();
    const unchecked = new Set(this.unchecked.map((adt) => adt.shortName));
    const hasValue = (type: IrType) => type.kind !== "Adt" || filled.has(type.name) ||
      (!unchecked.has(type.name) && !this.adtByName.get(type.name)!.empty);
    for (let before = -1; before !== filled.size;) {
      before = filled.size;
      for (const adt of this.unchecked) if (adt.ctors.some((c) => c.fields.every((f) => hasValue(f.type)))) filled.add(adt.shortName);
    }
    for (const adt of this.unchecked.splice(0)) {
      if (filled.has(adt.shortName)) continue;
      adt.empty = true;
      this.withoutValue.set(adt.shortName, adt.ctors);
      adt.ctors = [{ fullName: `${adt.fullName}.Never`, shortName: this.claim(`${adt.shortName}Never`), fields: [] }];
    }
  }

  /** The constructors of the source, which an empty type does not have in the target. */
  private constructors(adt: IrAdt): readonly IrAdtCtor[] {
    return this.withoutValue.get(adt.shortName) ?? adt.ctors;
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
        const adt = this.adtByName.get(type.name);
        const tmap = adt?.typeParams && type.typeArgs ? typeMap(adt.typeParams, type.typeArgs) : new Map<string, IrType>();
        for (const ctor of adt?.ctors ?? []) {
          const args = ctor.fields.map((f) => this.inhabitant(instantiateType(f.type, tmap), inner));
          if (args.every((x) => x !== undefined)) {
            return { kind: "Ctor", adt: type.name, ctor: ctor.shortName, ...(type.typeArgs?.length && { typeArgs: type.typeArgs }), args };
          }
        }
        return;
      }
      default: return;
    }
  }

  /** The target datatype for a type that depends on a value. */
  unionOf(type: IrType): IrAdt | undefined {
    const adt = type.kind === "Adt" ? this.adtByName.get(type.name) : undefined;
    return adt?.union ? adt : undefined;
  }

  /** The one type of a union that has this constructor, or that has none at all. */
  choose(union: IrAdt, term: LTerm, ctx: string): IrAdtCtor {
    const constructor = term.$ === "Ctr" || term.$ === "Mat" ? term.k : undefined;
    const has = (type: IrType): boolean => {
      if (type.kind !== "Adt") return constructor !== undefined && (NATIVE_CONSTRUCTORS[type.kind] ?? []).includes(constructor);
      const adt = this.adtByName.get(type.name)!;
      return constructor === undefined ? adt.empty === true : this.constructors(adt).some((c) => c.fullName === constructor);
    };
    const choices = union.ctors.filter((c) => has(c.fields[0]!.type));
    const [found, other] = choices;
    if (other) {
      const note = this.bundle.bend.notes.get(term)?.();
      const type = term.$ === "Ctr" ? note : note?.$ === "All" ? note.A : undefined;
      if (type) {
        // Inspect one layer of a recursive family, leaving the children
        // in their shared representation.
        const { head, args } = unapply(type);
        const def = head.$ === "Ref" && this.recursive.has(head.k) && this.bundle.book.tlds[head.k];
        const choice = def && def.$ === "Def" && def.v
          ? apply(this.bundle.bend.term_lower(def.v), args) : type;
        const name = this.name(choice, ctx);
        const chosen = choices.find((c) => c.fullName === `${union.shortName}.${name}`);
        if (chosen) return chosen;
        // The checker may expose another layer inside a pair. Its field
        // still has the recursive family's shared representation.
        const record = this.normalize(choice);
        if (record.$ === "ADT") {
          const source = this.bundle.book.tlds[record.k];
          const ctor = source?.$ === "ADT" && source.c.find((c) => c.k === constructor);
          if (ctor) {
            const fields = this.fields(ctor, record.x).filter((b) => b.q.$ !== "None" && !isStatic(b.A) && !this.isProof(b.A));
            const matches = choices.filter((c) => {
              const field = c.fields[0]!.type;
              const adt = field.kind === "Adt" && this.adtByName.get(field.name);
              if (!adt || adt.fullName !== record.k) return false;
              const dest = this.constructors(adt).find((d) => d.fullName === constructor);
              return dest && dest.fields.length === fields.length && dest.fields.every(({ type }, n) => {
                const child = this.name(fields[n]!.A, ctx);
                if (type.kind !== "Adt") return child === type.kind;
                return child === type.name || this.unionOf(type)?.ctors.some((a) => a.fullName === `${type.name}.${child}`);
              });
            });
            if (matches.length === 1) return matches[0]!;
          }
        }
      }
    }
    if (!found || other) throw new Unsupported(ctx, `${found ? "more than one" : "no"} type of ${union.shortName} has the constructor ${constructor ?? "of an empty match"}`);
    return found;
  }

  ctor(type: IrType, fullName: string, ctx: string): { readonly adt: IrAdt; readonly ctor: StructuralCtor } {
    const adt = type.kind === "Adt" ? this.adtByName.get(type.name) : undefined;
    const ctor = adt && this.constructors(adt).find((c) => c.fullName === fullName);
    if (!adt || !ctor) throw new Unsupported(ctx, `constructor '${fullName}' does not belong to its expected type`);
    return { adt, ctor: ctor as StructuralCtor };
  }

  // A one-constructor record containing only types is a type argument
  // in disguise. Keep its contents both in the key and in the fields.
  private typeBox(domain: LTerm, arg?: LTerm): arg is Extract<LTerm, { $: "Ctr" }> {
    if (arg?.$ !== "Ctr" || !arg.x.length) return false;
    const type = this.normalize(domain);
    const source = type.$ === "ADT" && this.bundle.book.tlds[type.k];
    if (!source || source.$ !== "ADT" || source.c.length !== 1 || type.$ !== "ADT") return false;
    const ctor = source.c[0]!;
    return ctor.k === arg.k && this.fields(ctor, type.x).every((b) => b.A.$ === "Typ");
  }

  // Quantities and value indices leave no trace at runtime. A family such as
  // the second component of Sigma has one target type for all its arguments.
  private typeArguments(type: Extract<LTerm, { $: "ADT" }>): LTerm[] {
    const source = this.bundle.book.tlds[type.k];
    if (source?.$ !== "ADT") return [];
    const { binders } = telescope(this.bundle.bend.term_lower(source.T, 0));
    return type.x.flatMap((arg, i) => {
      const domain = binders[i]!.A;
      if (this.typeBox(domain, arg)) return arg.x;
      return telescope(domain).result.$ === "Typ" ? [this.familyBody(domain, arg)] : [];
    });
  }

  // Name a family at unknown indices. For a family over types, put a
  // distinct placeholder in each slot. Only the name uses these arguments.
  familyBody(domain: LTerm, arg: LTerm): LTerm {
    return apply(arg, telescope(domain).binders.map((b, i) => b.A.$ === "Typ" ? { $: "Ref", k: `#Param${i}` } : ANY));
  }

  private show(term: LTerm): string {
    return `'${this.bundle.bend.term_show(term)}'`;
  }
}

export function apply(f: LTerm, args: readonly LTerm[]): LTerm {
  return args.reduce<LTerm>((g, x) => ({ $: "App", f: g, x }), f);
}
