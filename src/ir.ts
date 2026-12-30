// not Bend: lower the verified compiler's LTerm graph into b2r's existing TypeScript IR.
import type { BendADT, BendDef, LTerm, LoadedBendBundle, Quant } from "./loader.ts";
import { JOIN, NeedsClosures, PROGRAM, prepareDefinitions } from "./specialize.ts";
import { fieldNames, isReservedType, lawNames, literalName, Names, qualifyPrefix, spelling, stripPrefix, StructuralNames, toAnttIdent, toSnakeIdent } from "./names.ts";
export { qualifyPrefix, stripPrefix, toAnttIdent, toSnakeIdent };
import { components } from "./graph.ts";
import { shareArrays } from "./cells.ts";
import { sequenceCalls, waitingCalls } from "./applications.ts";
import { hoistGuardedOperands, mentions } from "./preconditions.ts";
import { LawLimitBuilder } from "./law_limits.ts";
import { childField, decreasingParameter, layoutAdts, checkTreeRecursion, splitWrappedRecursion, takesApart, type TreeLayout } from "./recursive.ts";
import { dependencyOrder, templateArguments } from "./templates.ts";
import { decodeStringLit, decodeU32Lit, LiteralPool } from "./string-literals.ts";
import { claimTypeParam, collectNames, freeVariables, isStatic, mentions as usesBinder, NATIVE_OPERATIONS, StructuralTypes, substitute, telescope, typeVar, type StructuralCtor } from "./structural.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";
import { checkBaseUnsafe, refuseBaseUnsafeReason, type CheckContext } from "../checker/policy/base_unsafe_policy.ts";
export { Bend2RattleUnsupportedError };

export const MAX_SAFE_NAT = 9007199254740991n;

export type IrType =
  | { kind: "Bool" }
  | { kind: "Nat" }
  | { kind: "U32" }
  /** A Unicode scalar value, held as its code point. */
  | { kind: "Char" }
  | { kind: "F32" }
  | { kind: "String" }
  | { kind: "Maybe"; inner: IrType }
  | { kind: "List"; inner: IrType }
  | { kind: "TypeVar"; name: string }
  | { kind: "Adt"; name: string; typeArgs?: readonly IrType[] };

export function typeMap(params: readonly string[] | undefined, args: readonly IrType[] | undefined): Map<string, IrType> {
  const map = new Map<string, IrType>();
  if (params && args) {
    for (let i = 0; i < params.length && i < args.length; i++) map.set(params[i]!, args[i]!);
  }
  return map;
}

export function instantiateType(t: IrType, map: ReadonlyMap<string, IrType>): IrType {
  if (map.size === 0) return t;
  switch (t.kind) {
    case "TypeVar":
      return map.get(t.name) ?? t;
    case "Maybe":
      return { kind: "Maybe", inner: instantiateType(t.inner, map) };
    case "List":
      return { kind: "List", inner: instantiateType(t.inner, map) };
    case "Adt":
      return t.typeArgs?.length
        ? { kind: "Adt", name: t.name, typeArgs: t.typeArgs.map((a) => instantiateType(a, map)) }
        : t;
    default:
      return t;
  }
}

export function typeVarsInType(t: IrType, out: Set<string> = new Set()): Set<string> {
  switch (t.kind) {
    case "TypeVar":
      out.add(t.name);
      return out;
    case "Maybe":
    case "List":
      return typeVarsInType(t.inner, out);
    case "Adt":
      t.typeArgs?.forEach((a) => typeVarsInType(a, out));
      return out;
    default:
      return out;
  }
}

export function adtsInType(t: IrType, out: string[] = []): string[] {
  switch (t.kind) {
    case "Maybe":
    case "List":
      return adtsInType(t.inner, out);
    case "Adt":
      out.push(t.name);
      t.typeArgs?.forEach((a) => adtsInType(a, out));
      return out;
    default:
      return out;
  }
}

/** Field types; a user ADT can own a tree in recursive mode. */
export function isScalarType(t: IrType): boolean {
  return t.kind === "Bool" || t.kind === "Nat" || t.kind === "Adt";
}

/** Element types supported for List<T> / Maybe<T> in the boot subset. */
export function isContainerElementType(t: IrType): boolean {
  return t.kind === "Bool" || t.kind === "Nat" || t.kind === "String" || t.kind === "Adt";
}

export interface IrAdtField {
  name: string;
  rustName: string;
  type: IrType;
}

export interface IrAdtCtor {
  fullName: string;
  shortName: string;
  fields: IrAdtField[];
}

export interface IrAdt {
  fullName: string;
  shortName: string;
  kind: "enum" | "struct";
  ctors: IrAdtCtor[];
  /** Type parameters when this ADT is polymorphic (e.g. `Queue<A>`). */
  typeParams?: readonly string[];
  /** Made only by the host, which the target sees as a number. */
  handle?: boolean;
  /** No value exists. Contracts give every type a value all the same, so the one constructor is for the specs. */
  empty?: boolean;
  /** For a type that each constructor leads back to: any value, which its model has to name. */
  any?: IrExpr;
  anyName?: string;
  /** For a type that depends on a value: a constructor for each type it can be, which Bend does not have. */
  union?: boolean;
  /** For a handle of a function or an IO program: how the host is to call it. */
  given?: {
    /** What each parameter is in Bend, and the types of those that are values. */
    readonly passed: readonly ("value" | "proof" | "nothing")[]; readonly params: readonly IrType[];
    readonly answer: IrType; readonly io: boolean; readonly program?: LTerm | undefined;
    start?: string;
    apply?: string;
  };
}

const sameType = (a: IrType, b: IrType): boolean => {
  if (a.kind !== b.kind) return false;
  if (a.kind === "TypeVar" && b.kind === "TypeVar") return a.name === b.name;
  if (a.kind === "Adt" && b.kind === "Adt") {
    if (a.name !== b.name) return false;
    const aa = a.typeArgs ?? [];
    const ba = b.typeArgs ?? [];
    return aa.length === ba.length && aa.every((t, i) => sameType(t, ba[i]!));
  }
  if ((a.kind === "Maybe" && b.kind === "Maybe") || (a.kind === "List" && b.kind === "List")) {
    return sameType(a.inner, b.inner);
  }
  return true;
};

export interface IrParam {
  name: string;
  rustName: string;
  quant: Quant["$"];
  type: IrType;
}

export type IrPrimitiveOp =
  | "Bool.and"
  | "Bool.or"
  | "Bool.not"
  | "Bool.pick"
  | "Nat.is_eq"
  | "Nat.is_lt"
  | "Nat.is_le"
  | "Nat.is_gt"
  | "Nat.is_ge"
  | "Nat.max"
  | "Nat.min"
  | "Nat.add"
  | "Nat.sub"
  | "Nat.mul"
  | "Nat.div"
  | "Nat.mod"
  | `U32.${"add" | "sub" | "mul" | "div" | "mod" | "and" | "or" | "xor" | "not" | "shl" | "shr" | "inc" | "shln" | "shrn" |
      "is_eq" | "is_lt" | "is_le" | "is_gt" | "is_ge" | "to_nat" | "from_nat"}`
  | `F32.${"add" | "sub" | "mul" | "div" | "mod" | "neg" | "abs" | "sqrt" | "floor" | "ceil" | "trunc" |
      "exp" | "log" | "log2" | "log10" | "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "sinh" | "cosh" | "tanh" | "atan2" | "pow" |
      "is_eq" | "is_ne" | "is_lt" | "is_le" | "is_gt" | "is_ge" | "to_u32" | "bits" | "of_bits runtime"}`
  | "U32.to_f32"
  | "Nat.show"
  | "String.eq"
  | "String.starts_with"
  | "String.is_empty"
  | "String.append"
  | "List.last_str"
  | "List.contains_str"
  | "List.length"
  | "List.get"
  | "List.head"
  | "List.append"
  | "List.is_empty";

export type IrExpr =
  | { kind: "Var"; name: string }
  | { kind: "BoolLit"; value: boolean }
  | { kind: "NatLit"; value: bigint }
  | { kind: "U32Lit"; value: number }
  | { kind: "F32Lit"; bits: number }
  /** A branch that the source types rule out. `value` stands in for it in the specs. */
  | { kind: "Impossible"; value: IrExpr; resultType: IrType }
  | { kind: "StrLit"; value: string }
  | { kind: "NoneLit"; inner: IrType }
  | { kind: "SomeLit"; value: IrExpr }
  | { kind: "ListLit"; items: IrExpr[] }
  | { kind: "ListNil"; elem: IrType }
  | { kind: "ListCons"; elem: IrType; head: IrExpr; tail: IrExpr }
  | { kind: "Ctor"; adt: string; ctor: string; typeArgs?: readonly IrType[]; args: IrExpr[] }
  | { kind: "Prim"; op: IrPrimitiveOp; args: IrExpr[]; elem?: IrType }
  /**
   * For a lexicographic call, the original patterns through the first smaller argument.
   * `bang` for a source `f!(..)`. It asks for another place to run, and changes no answer.
   */
  | { kind: "Call"; fn: string; typeArgs?: readonly IrType[]; args: IrExpr[]; patternArgs?: readonly string[]; bang?: true }
  /** `strict` for `Bool.pick`: evaluates both branches before choosing. */
  | { kind: "If"; resultType: IrType; cond: IrExpr; thenBranch: IrExpr; elseBranch: IrExpr; literal?: boolean; strict?: boolean }
  /**
   * `parallel` for a source `a b = f(x) g(y)`: all that is left of it is in this one Let, and no
   * value mentions the name of another. `strict` for bindings from an expanded call, which must
   * run even when unused. A value that needs no computation is not bound at all.
   */
  | { kind: "Let"; bindings: { name: string; value: IrExpr; type?: IrType }[]; body: IrExpr; parallel?: true; strict?: true }
  | {
      kind: "Match";
      scrutinee: IrExpr;
      arms: { pattern: IrPattern; body: IrExpr }[];
    };

export type IrPattern =
  | { kind: "Wildcard"; bind?: string }
  | { kind: "Bool"; value: boolean }
  | { kind: "None" }
  | { kind: "Some"; bind: string }
  | { kind: "ListNil" }
  | { kind: "ListCons"; head: string; tail: string }
  | { kind: "NatZero" }
  | { kind: "NatSucc"; bind: string }
  | { kind: "Ctor"; adt: string; ctor: string; binds: string[] };

export interface IrDef {
  fullName: string;
  shortName: string;
  rustName: string;
  anttName: string;
  typeParams?: readonly string[];
  params: IrParam[];
  returnType: IrType;
  body: IrExpr;
  calls: Set<string>;
  /** True when this definition belongs to a (possibly mutual) recursion group. */
  recursive: boolean;
  /** A short, escaped preview of a generated literal. */
  literal?: string;
  /** One decreasing parameter (the first if absent), or the parameters in order. */
  decreasing?: number | "lexicographic";
}

// Each computed argument adds a contract and intermediate ranges to the
// same recursion goal. Eight simultaneous updates already exhaust grind
// for a histogram, even though each update is small.
export function wideStep(def: IrDef): boolean {
  return def.params.length >= 8 && mentions(def.body, (e) =>
    e.kind === "Call" && e.fn === def.shortName && e.args.filter((a) => a.kind !== "Var").length >= 8);
}

// Cut large terms before deriving preconditions. Each part goes through
// the same emitter, termination check and contract checks as its caller.
function proofParts(def: IrDef, names: StructuralNames): IrDef[] {
  const wide = wideStep(def);
  // A box and a constructor at each level can reach the prover's depth
  // limit of 64. Keep short literals together.
  const deep = (e: IrExpr, depth: number): boolean =>
    e.kind === "Ctor" && (depth >= 32 || e.args.some((a) => deep(a, depth + 1)));
  if (!wide && !deep(def.body, 0)) return [];
  const parts: IrDef[] = [];
  const add = (suffix: string, types: readonly IrType[], returnType: IrType, body: IrExpr) => {
    const key = `${def.shortName}.${suffix}`;
    const name = names.generated(`part ${key}`, key);
    const params = types.map((type, i) => ({ name: `arg${i}`, rustName: `arg${i}`, quant: "Lone" as const, type }));
    const part: IrDef = {
      shortName: name, fullName: name, ...names.fn(name, name),
      params, returnType, body, recursive: false, calls: new Set(),
    };
    parts.push(part);
    return name;
  };

  // Prove repeated word and float operations once. Their callers need
  // only congruence, not all the cases of wrapping and rounding.
  const ops = new Map<IrPrimitiveOp, string>();
  const cut = (e: IrExpr, depth: number): IrExpr => {
    if (e.kind === "Ctor") {
      // Leave room in each piece for the operations that build its fields.
      if (depth >= 12 && !mentions(e, (x) => x.kind === "Var" || (x.kind === "Call" && x.fn === def.shortName))) {
        const body = cut(e, 0);
        const fn = add(`part${parts.length + 1}`, [], { kind: "Adt", name: e.adt }, body);
        return { kind: "Call", fn, args: [] };
      }
      return { ...e, args: e.args.map((a) => cut(a, depth + 1)) };
    }
    if (!wide) return e;
    const visit = (a: IrExpr) => cut(a, 0);
    switch (e.kind) {
      case "Prim": {
        const args = e.args.map(visit);
        const sig = NATIVE_OPERATIONS[e.op];
        if (!sig || !(e.op.startsWith("U32.") || e.op.startsWith("F32."))) return { ...e, args };
        let fn = ops.get(e.op);
        if (!fn) {
          fn = add(e.op, sig.args, sig.result, {
            ...e, args: sig.args.map((_, i) => ({ kind: "Var", name: `arg${i}` })),
          });
          ops.set(e.op, fn);
        }
        return { kind: "Call", fn, args };
      }
      case "Call": return { ...e, args: e.args.map(visit) };
      case "If": return { ...e, cond: visit(e.cond), thenBranch: visit(e.thenBranch), elseBranch: visit(e.elseBranch) };
      case "Let": return { ...e, bindings: e.bindings.map((b) => ({ ...b, value: visit(b.value) })), body: visit(e.body) };
      case "Match": return { ...e, scrutinee: visit(e.scrutinee), arms: e.arms.map((a) => ({ ...a, body: visit(a.body) })) };
      default: return e;
    }
  };
  const body = cut(def.body, 0);
  if (!parts.length) return [];
  def.body = body;
  for (const d of [def, ...parts]) {
    d.calls.clear();
    mentions(d.body, (e) => {
      if (e.kind === "Call") d.calls.add(e.fn);
      return false;
    });
  }
  return parts;
}

export type IrProp =
  /** `differs` for a law that says `{a != b : T}`. */
  | { kind: "Eq"; lhs: IrExpr; rhs: IrExpr; eqType: IrType; differs?: boolean }
  | { kind: "Or"; left: IrProp; right: IrProp }
  | { kind: "And"; left: IrProp; right: IrProp }
  | { kind: "Exists"; name: string; type: IrType; body: IrProp }
  | { kind: "ForAll"; name: string; type: IrType; body: IrProp }
  | { kind: "Implies"; premise: IrProp; body: IrProp }
  | { kind: "False" }
  | { kind: "True" }
  | { kind: "PredCall"; name: string; args: IrExpr[] }
  | { kind: "PredMatch"; scrutinee: IrExpr; arms: { pattern: IrPattern; body: IrProp }[] };

export interface IrPredicate {
  fullName: string;
  shortName: string;
  anttName: string;
  params: IrParam[];
  body: IrProp;
  calls: Set<string>;
  recursive: boolean;
}

export interface IrLawBinder {
  name: string;
  type: IrType;
}

export type IrLimit = Extract<IrProp, { kind: "Eq" }>;

export interface IrLaw {
  fullName: string;
  shortName: string;
  clauseName?: string;
  rustName?: string;
  typeParams?: readonly string[];
  binders: IrLawBinder[];
  /** Domain limits added for U32, Char, Word(n), and compound types holding them. */
  limits?: IrLimit[];
  hypotheses: IrProp[];
  conclusion: IrProp;
}

/** The answer is already in the step. No action is needed. */
export const CONTINUE = "b2r.continue";

/** An IO program's requests, and the function that goes on after each. */
export interface IrProgram {
  /** The datatype of what the program does next. */
  readonly step: string;
  readonly requests: readonly { readonly ctor: string; readonly action: string; readonly answer: IrType; readonly resume: string }[];
}

export interface IrModule {
  /** Before arrays became cells, if they did. */
  readonly shared?: IrModule;
  /** The list of array blocks and its operations, when shared arrays use a cell store. */
  readonly cellStore?: {
    readonly cells: string;
    readonly block: IrType;
    readonly allocate?: string | undefined;
    readonly take?: string | undefined;
    readonly put?: string | undefined;
  };
  /** Source `!` calls whose function was expanded in place, so no call is left to mark. */
  readonly lostMarks?: readonly string[];
  readonly support?: ReturnType<StructuralNames["support"]>;
  readonly renamed?: ReadonlyMap<string, string>;
  readonly programs?: readonly IrProgram[];
  readonly continueAction?: string;
  readonly trees?: TreeLayout;
  /** Every datatype is a target datatype, and subtraction stops at zero. */
  readonly structural?: boolean;
  readonly anttNames?: ReadonlySet<string>;
  adts: IrAdt[];
  adtByName: Map<string, IrAdt>;
  ctorToAdt: Map<string, { adt: IrAdt; ctor: IrAdtCtor }>;
  defs: IrDef[];
  defByName: Map<string, IrDef>;
  erasedTypeDefs: string[];
  specialized: readonly string[];
  /** Generic definitions that nothing uses at a type, so that there is none to translate them for. */
  uncalled?: readonly string[];
  /** Spec-only Type 0 predicates referenced by laws. */
  predicates?: IrPredicate[];
  laws: IrLaw[];
  /** Laws using custom propositions that Rattle cannot state; left in Bend only. */
  skippedLaws?: readonly { readonly name: string; readonly reason: string }[];
  /** Domain-limit helpers emitted in specs/Lib.antt for structural laws. */
  limitDefs?: readonly IrDef[];
  limitDefByName?: ReadonlyMap<string, IrDef>;
  stringLiterals: Map<string, string>;
  usesListLastStr: boolean;
  usesListContainsStr: boolean;
  /** Element types used with List.get / List.head ("Nat" | "Bool" | "String" | "Adt:Name"). */
  listGetElems: Set<string>;
  /** Strongly connected components of the call graph that contain a cycle. */
  recursiveGroups: string[][];
  /** Owned String/Vec returns (String.append, Nat.show, list construction, List returns). */
  ownedMode: boolean;
}

function unapply(term: LTerm): { head: LTerm; args: LTerm[] } {
  const args: LTerm[] = [];
  let cur = term;
  while (cur.$ === "App") {
    args.push(cur.x);
    cur = cur.f;
  }
  args.reverse();
  return { head: cur, args };
}

function decodeNatLit(term: LTerm): bigint | null {
  let n = 0n;
  let cur = term;
  while (true) {
    if (cur.$ === "Ctr" && cur.k === "Zero" && cur.x.length === 0) return n;
    if (cur.$ === "Ctr" && cur.k === "Succ" && cur.x.length === 1) {
      n += 1n;
      cur = cur.x[0]!;
      continue;
    }
    // Bend spells a literal above 256 as U32.to_nat of a constant word.
    if (cur.$ === "App" && cur.f.$ === "Ref" && cur.f.k === "U32.to_nat") {
      const word = decodeU32Lit(cur.x);
      return word === null ? null : n + BigInt(word);
    }
    return null;
  }
}

function isTypeReturn(term: LTerm): boolean {
  let cur = term;
  while (cur.$ === "All") cur = cur.B;
  return cur.$ === "Typ";
}

function splitAll(term: LTerm): {
  binders: { q: Quant["$"]; name: string; i: number; typeTerm: LTerm }[];
  ret: LTerm;
} {
  const binders: { q: Quant["$"]; name: string; i: number; typeTerm: LTerm }[] = [];
  let cur = term;
  while (cur.$ === "All") {
    binders.push({ q: cur.q.$, name: cur.k, i: cur.i, typeTerm: cur.A });
    cur = cur.B;
  }
  return { binders, ret: cur };
}

function parseIrType(
  term: LTerm,
  ctx: string,
  kernelNs: string,
  knownAdts: Set<string>,
): IrType {
  if (term.$ === "Ann") return parseIrType(term.x, ctx, kernelNs, knownAdts);
  if (term.$ === "Ref") {
    if (term.k === "Bool") return { kind: "Bool" };
    if (term.k === "Nat") return { kind: "Nat" };
    if (term.k === "String") return { kind: "String" };
    if (knownAdts.has(term.k)) return { kind: "Adt", name: stripPrefix(term.k, kernelNs) };
    throw new Bend2RattleUnsupportedError(ctx, `unsupported type reference '${term.k}'`);
  }
  if (term.$ === "ADT") {
    if (term.k === "Bool" && term.x.length === 0) return { kind: "Bool" };
    if (term.k === "Nat" && term.x.length === 0) return { kind: "Nat" };
    if (term.k === "String" && term.x.length === 0) return { kind: "String" };
    if (term.k === "Maybe" && term.x.length === 2) {
      const inner = parseIrType(term.x[1]!, ctx, kernelNs, knownAdts);
      if (!isContainerElementType(inner)) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `Maybe<${inner.kind}> is outside the boot subset (inner must be Bool/Nat/String/Adt)`,
        );
      }
      return { kind: "Maybe", inner };
    }
    if (term.k === "List" && term.x.length === 2) {
      const inner = parseIrType(term.x[1]!, ctx, kernelNs, knownAdts);
      if (!isContainerElementType(inner)) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `List<${inner.kind}> is outside the boot subset (inner must be Bool/Nat/String/Adt)`,
        );
      }
      return { kind: "List", inner };
    }
    if (knownAdts.has(term.k)) {
      if (term.x.length !== 0) {
        throw new Bend2RattleUnsupportedError(ctx, `parameterized user ADT '${term.k}' is unsupported`);
      }
      return { kind: "Adt", name: stripPrefix(term.k, kernelNs) };
    }
    throw new Bend2RattleUnsupportedError(ctx, `unsupported ADT '${term.k}'`);
  }
  if (term.$ === "All") {
    throw new Bend2RattleUnsupportedError(
      ctx,
      "higher-order function types are unsupported in Bend2Rattle subset",
    );
  }
  if (term.$ === "App") {
    throw new Bend2RattleUnsupportedError(
      ctx,
      "parameterized or compound type (such as Pair, Vector, or a type application) is outside default mode",
    );
  }
  throw new Bend2RattleUnsupportedError(ctx, `unsupported type AST node '${term.$}'`);
}

/** The predicate of an instance of List.contains for texts. */
function stringListContains(name: string, bundle: LoadedBendBundle): LTerm | undefined {
  if (!name.startsWith("List.contains~")) return;
  const [element, predicate] = templateArguments(bundle, name);
  return (element?.$ === "Ref" || element?.$ === "ADT") && element.k === "String" ? predicate : undefined;
}

function flattenMatchChain(term: LTerm): {
  branches: { ctorKey: string; handler: LTerm }[];
  fallback: LTerm;
} {
  const branches: { ctorKey: string; handler: LTerm }[] = [];
  let cur = term;
  while (cur.$ === "Mat") {
    branches.push({ ctorKey: cur.k, handler: cur.h });
    cur = cur.m;
  }
  return { branches, fallback: cur };
}

function peelLambdas(
  term: LTerm,
  count: number,
): { binds: { name: string; i: number }[]; body: LTerm } {
  const binds: { name: string; i: number }[] = [];
  let cur = term;
  for (let n = 0; n < count; n++) {
    if (cur.$ === "Lam") {
      binds.push({ name: cur.k, i: cur.i });
      cur = cur.f;
    } else {
      break;
    }
  }
  return { binds, body: cur };
}

function variableNames(node: unknown, found = new Set<string>()): ReadonlySet<string> {
  if (typeof node !== "object" || node === null) return found;
  const expr = node as IrExpr;
  if (expr.kind === "Var") found.add(expr.name);
  for (const child of Object.values(node)) variableNames(child, found);
  return found;
}

// Only a return in tail position can give control back to the host.
function deferReturns(def: IrDef, resume: string, step: string, ctor: string): void {
  const defer = (e: IrExpr): IrExpr => {
    switch (e.kind) {
      case "Let": return { ...e, body: defer(e.body) };
      case "If": return { ...e, thenBranch: defer(e.thenBranch), elseBranch: defer(e.elseBranch) };
      case "Match": return { ...e, arms: e.arms.map((a) => ({ ...a, body: defer(a.body) })) };
      case "Call": return e.fn === resume ? { kind: "Ctor", adt: step, ctor, args: [e.args[1]!, e.args[0]!] } : e;
      default: return e;
    }
  };
  def.body = defer(def.body);
  if (mentions(def.body, (e) => e.kind === "Call" && e.fn === resume)) {
    throw new Bend2RattleUnsupportedError(def.shortName, "IO frame resumed inside another expression");
  }
  def.calls.delete(resume);
}

export function extractIrModule(
  bundle: LoadedBendBundle,
  options: { readonly recursive?: boolean; readonly structural?: boolean; readonly inlineLaws?: boolean } = {},
  relays: ReadonlySet<string> = new Set(),
  boxed = false,
): IrModule {
  try {
    return lowerModule(bundle, options, relays, boxed, false);
  } catch (error) {
    if (options.structural && error instanceof NeedsClosures) {
      return lowerModule(bundle, options, relays, boxed, true);
    }
    if (!options.structural && error instanceof Bend2RattleUnsupportedError && !error.message.includes("--structural")) {
      const prefix = `[Bend2Rattle unsupported] ${error.context}: `;
      const detail = error.message.startsWith(prefix) ? error.message.slice(prefix.length) : error.message;
      throw new Bend2RattleUnsupportedError(
        error.context,
        `${detail} (default mode only covers the small boot subset; pass --structural to translate the full Bend language)`,
      );
    }
    throw error;
  }
}

function lowerModule(
  bundle: LoadedBendBundle,
  options: { readonly recursive?: boolean; readonly structural?: boolean; readonly inlineLaws?: boolean },
  relays: ReadonlySet<string>,
  boxed: boolean, closures: boolean,
): IrModule {
  const { book, bend, libraryNames, kernelNamespace, lawsNamespace } = bundle;
  const kPrefix = qualifyPrefix(kernelNamespace);
  const lPrefix = lawsNamespace !== null ? qualifyPrefix(lawsNamespace) : null;

  const isKernelSymbol = (name: string): boolean => {
    if (libraryNames.has(name)) return false;
    if (lPrefix !== null && lPrefix !== "" && name.startsWith(lPrefix)) return false;
    if (kPrefix === "") return true;
    return name.startsWith(kPrefix);
  };

  const isLawSymbol = (name: string): boolean => {
    if (libraryNames.has(name) || lPrefix === null) return false;
    if (lPrefix === "") return !isKernelSymbol(name);
    return name.startsWith(lPrefix);
  };

  const orderedNames = [...new Set(book.order)];
  const structural = options.structural ? new StructuralTypes(bundle, new StructuralNames(bundle, isKernelSymbol, boxed)) : undefined;

  const rawAdts: [string, BendADT][] = [];
  const knownAdts = new Set<string>();
  for (const name of orderedNames) {
    if (!isKernelSymbol(name)) continue;
    const tld = book.tlds[name];
    if (!structural && tld && tld.$ === "ADT") {
      if (tld.n !== 0) {
        throw new Bend2RattleUnsupportedError(
          name,
          `parameterized ADT (arity ${tld.n}) is unsupported in Bend2Rattle subset`,
        );
      }
      rawAdts.push([name, tld]);
      knownAdts.add(name);
    }
  }

  const adtByName = new Map<string, IrAdt>();
  const ctorToAdt = new Map<string, { adt: IrAdt; ctor: IrAdtCtor }>();

  for (const [fullName, raw] of rawAdts) {
    const shortName = stripPrefix(fullName, kernelNamespace);
    if (isReservedType(shortName)) {
      throw new Bend2RattleUnsupportedError(shortName, "type name collides with Rust's prelude or support code; use --structural");
    }
    const ctors: IrAdtCtor[] = [];
    for (const c of raw.c) {
      const loweredC = bend.term_lower(c.T, 0);
      const { binders } = splitAll(loweredC);
      const fields: IrAdtField[] = [];
      const fieldUsed = new Names();
      for (const b of binders) {
        if (b.q === "None") {
          throw new Bend2RattleUnsupportedError(
            `${shortName}.${c.k}`,
            `erased/dependent field '${b.name}' in ADT constructor is unsupported`,
          );
        }
        const ft = parseIrType(b.typeTerm, `${shortName}.${c.k}.${b.name}`, kernelNamespace, knownAdts);
        if (!isScalarType(ft)) {
          throw new Bend2RattleUnsupportedError(
            `${shortName}.${c.k}.${b.name}`,
            `field type '${ft.kind}' inside user ADT is unsupported in the boot subset (only scalar Bool/Nat/Adt fields; keep strings and lists in top-level tables)`,
          );
        }
        fields.push({ name: b.name, rustName: fieldUsed.claim(toSnakeIdent(b.name)), type: ft });
      }
      ctors.push({
        fullName: c.k,
        shortName: stripPrefix(c.k, kernelNamespace),
        fields,
      });
    }
    if (ctors.length === 0) {
      throw new Bend2RattleUnsupportedError(shortName, "empty (zero-constructor) ADT is unsupported");
    }
    const isSingleRecord = ctors.length === 1 && ctors[0]!.fields.length > 0;
    const irAdt: IrAdt = {
      fullName,
      shortName,
      kind: isSingleRecord ? "struct" : "enum",
      ctors,
    };
    adtByName.set(shortName, irAdt);
    for (const ctor of ctors) {
      ctorToAdt.set(ctor.fullName, { adt: irAdt, ctor });
    }
  }

  // Structural types are discovered while lowering, so their layout comes last.
  let layout: ReturnType<typeof layoutAdts> = structural ? { adts: [] } : layoutAdts(adtByName, options.recursive ? "direct" : "none");
  const parseType = (term: LTerm, ctx: string): IrType => {
    if (structural) return structural.resolve(term, ctx);
    const t = parseIrType(term, ctx, kernelNamespace, knownAdts);
    if ((t.kind === "List" || t.kind === "Maybe") && t.inner.kind === "Adt" &&
        layout.trees?.owned.has(t.inner.name)) {
      throw new Bend2RattleUnsupportedError(ctx, `${t.kind} of tree values is unsupported`);
    }
    return t;
  };

  const rawDefs: [string, BendDef][] = [];
  const propCandidates: [string, BendDef][] = [];
  const erasedTypeDefs: string[] = [];
  const uncalled: string[] = [];
  const uncalledFull: string[] = [];
  const erasedTypeFullNames = new Set<string>();

  for (const name of orderedNames) {
    if (!isKernelSymbol(name)) continue;
    const tld = book.tlds[name];
    if (!tld || tld.$ !== "Def") continue;
    if (tld.x > 0) {
      // Only the instances of a template are definitions.
      if (!book.tmps[name]) {
        uncalled.push(stripPrefix(name, kernelNamespace));
        uncalledFull.push(name);
      }
      continue;
    }
    if (tld.u && !structural) {
      throw new Bend2RattleUnsupportedError(name, "@unsafe definition is forbidden");
    }
    if (!tld.b && tld.i !== undefined) {
      if (structural) continue; // The host performs it.
      throw new Bend2RattleUnsupportedError(name, "foreign imported definition is forbidden");
    }
    if (tld.v === null) {
      throw new Bend2RattleUnsupportedError(name, "kernel definition has no body");
    }
    const loweredT = bend.term_lower(tld.T, 0);
    // A type or an equality proof is nothing at run time, so no code there can use it.
    if (isTypeReturn(loweredT) || (structural && (isStatic(loweredT) || structural.isProof(splitAll(loweredT).ret)))) {
      erasedTypeDefs.push(stripPrefix(name, kernelNamespace));
      erasedTypeFullNames.add(name);
      continue;
    }
    if (structural && structural.isProposition(splitAll(loweredT).ret)) {
      propCandidates.push([name, tld]);
      continue;
    }
    rawDefs.push([name, tld]);
  }
  // Drop compound proposition helpers only when no kept runtime definition reaches them.
  if (propCandidates.length > 0) {
    const propByName = new Map(propCandidates);
    const reachable = new Set<string>();
    const queue = rawDefs.map(([name]) => name);
    for (let idx = 0; idx < queue.length; idx++) {
      const def = book.tlds[queue[idx]!];
      if (def?.$ !== "Def" || !def.v) continue;
      const refs = new Set<string>();
      collectNames(bend.term_lower(def.v, 0), refs);
      for (const ref of refs) {
        if (reachable.has(ref)) continue;
        reachable.add(ref);
        if (propByName.has(ref) || book.tlds[ref]?.$ === "Def") queue.push(ref);
      }
    }
    const keptProps = new Set(propCandidates.filter(([name]) => reachable.has(name)).map(([name]) => name));
    for (const [name] of propCandidates) {
      if (!keptProps.has(name)) {
        erasedTypeDefs.push(stripPrefix(name, kernelNamespace));
        erasedTypeFullNames.add(name);
      }
    }
    if (keptProps.size > 0) {
      const keep = new Map<string, BendDef>([...rawDefs, ...propCandidates.filter(([name]) => keptProps.has(name))]);
      rawDefs.length = 0;
      for (const name of orderedNames) {
        const def = keep.get(name);
        if (def) rawDefs.push([name, def]);
      }
    }
  }

  /** What `{a != b : T}` stands for: a function from the equation to Empty. */
  const differs = (type: LTerm) => type.$ === "All" && type.A.$ === "Eql" && type.B.$ === "ADT" && type.B.k === "Empty";
  /** Substitute local `let` abbreviations before normalizing a law proposition. */
  const unlet = (term: LTerm): LTerm => {
    let cur = term;
    while (cur.$ === "Let") {
      const bindings = cur;
      cur = freeVariables(bindings.f, (i) => bindings.v[bindings.i.indexOf(i)]);
    }
    return cur;
  };
  /** The equations, or choices of two, that a proposition is made of. Nothing for any other type. */
  const conditions = (term: LTerm): LTerm[] | undefined => {
    const type = structural!.normalize(unlet(term));
    if (type.$ === "Eql") return [type];
    if (type.$ === "All") {
      const denied = { ...type, A: structural!.normalize(unlet(type.A)), B: structural!.normalize(unlet(type.B)) };
      return differs(denied) ? [denied] : undefined;
    }
    if (type.$ !== "ADT") return;
    if (type.k === "Either") {
      const [a, b] = type.x.slice(-2).map(conditions);
      if (a?.length !== 1 || b?.length !== 1) return;
      return [{ $: "App", f: { $: "App", f: { $: "Ref", k: "Or" }, x: a[0]! }, x: b[0]! }];
    }
    const [left, right] = type.k === "Sigma" ? type.x.slice(-2) : [];
    if (!left || right?.$ !== "Lam" || usesBinder(right.f, right.i)) return;
    // The items of a list can end in Unit, which says nothing.
    const parts = [left, right.f].map((t) => structural!.normalize(unlet(t))).map((t) => (t.$ === "ADT" && t.k === "Unit" ? [] : conditions(t)));
    return parts.every((p) => p !== undefined) && parts.flat().length ? parts.flat() : undefined;
  };
  let levels = 2_000_000;
  /** The fields of a record with proofs in it that a law can state, such as `for n: Nat where P(n)` gives. */
  const provedFields = (type: LTerm): { readonly ctor: string; readonly fields: readonly Extract<LTerm, { $: "All" }>[] } | undefined => {
    const record = structural!.normalize(type);
    const source = record.$ === "ADT" ? book.tlds[record.k] : undefined;
    if (record.$ !== "ADT" || source?.$ !== "ADT" || source.c.length !== 1) return;
    const ctor = source.c[0]!;
    // Levels of their own, because the arguments can mention the variables of the law.
    const { binders } = telescope(bend.term_lower(ctor.T, (levels += 1000)));
    const args = new Map(binders.slice(0, source.n).map((b, n) => [b.i, record.x[n]!]));
    const fields = binders.slice(source.n).map((b) => ({ ...b, A: freeVariables(b.A, (i) => args.get(i)) }));
    const proofs = fields.filter((f) => structural!.isProposition(f.A));
    // A pair can hold another one, as in `&x: Nat -> &y: Nat -> P(x, y)`.
    const deeper = record.k === "Sigma" && fields.some((f) => provedFields(f.A));
    return (proofs.length > 0 || deeper) && proofs.every((f) => conditions(f.A)) ? { ctor: ctor.k, fields } : undefined;
  };
  // Say what a condition stands for. Proofs have no content in the target, so
  // the name of a proposition would only say that there is a proof.
  const clause = (binder: Extract<LTerm, { $: "All" }>, rest: LTerm, inside: readonly string[] = []): LTerm => {
    const parts = conditions(binder.A);
    if (parts) return parts.reduceRight<LTerm>((B, A) => ({ ...binder, A, B }), rest);
    const record = provedFields(binder.A);
    if (record && !inside.includes(record.ctor)) {
      const pair = record.ctor === "Tuple";
      const value: LTerm = { $: "Ctr", k: record.ctor, x: record.fields.map((f) => (conditions(f.A) ? { $: "Rfl" } : { $: "Var", k: f.k, i: f.i })) };
      bend.notes.set(value, () => binder.A);
      const whole: LTerm = { $: "App", f: { $: "Lam", k: binder.k, i: binder.i, f: rest }, x: value };
      return record.fields.reduceRight<LTerm>((B, f) => clause({ ...f, k: pair ? binder.k : `${binder.k}_${f.k}` }, B, pair ? inside : [...inside, record.ctor]), whole);
    }
    if (structural!.isProposition(binder.A) || structural!.isPredicate(binder.A)) return { ...binder, A: spellOutEnd(binder.A, binder.k), B: rest };
    return { ...binder, B: rest };
  };
  const spellOutEnd = (raw: LTerm, name: string): LTerm => {
    const type = structural!.normalize(unlet(raw));
    if (structural!.isPredicate(type)) return type;
    if (type.$ === "Eql") return type;
    if (type.$ === "ADT" && (type.k === "Empty" || type.k === "Unit")) return type;
    if (type.$ === "All") {
      const A = structural!.normalize(unlet(type.A));
      const B = structural!.normalize(unlet(type.B));
      const denied = { ...type, A, B };
      if (differs(denied)) return denied;
      if (structural!.isProposition(A)) {
        return { ...type, A: spellOutEnd(A, name), B: spellOutEnd(B, name) };
      }
      if (structural!.isProposition(B) || (B.$ === "ADT" && B.k === "Empty")) {
        return { ...type, B: spellOutEnd(B, name) };
      }
    }
    if (type.$ === "ADT" && type.k === "Either") {
      const [a, b] = type.x.slice(-2);
      return { $: "App", f: { $: "App", f: { $: "Ref", k: "Or" }, x: spellOutEnd(a!, name) }, x: spellOutEnd(b!, name) };
    }
    if (type.$ === "ADT" && type.k === "Sigma") {
      const [left, right] = type.x.slice(-2);
      if (left && right?.$ === "Lam") {
        if (!usesBinder(right.f, right.i) && structural!.isProposition(left)) {
          const rhs = structural!.normalize(unlet(right.f));
          if (rhs.$ === "ADT" && rhs.k === "Unit") return spellOutEnd(left, name);
          return { ...type, x: [...type.x.slice(0, -2), spellOutEnd(left, name), { ...right, f: spellOutEnd(right.f, name) }] };
        }
        if (!structural!.isProposition(left)) {
          return { ...type, x: [...type.x.slice(0, -2), left, { ...right, f: spellOutEnd(right.f, name) }] };
        }
      }
    }
    return type;
  };
  const spellOut = (raw: LTerm, name: string): LTerm => {
    const type = unlet(raw);
    const parts = conditions(type);
    if (!parts && type.$ === "All") return clause(type, spellOut(type.B, name));
    return spellOutEnd(type, name);
  };
  const peelTypeParams = (raw: LTerm): { readonly typeParams: readonly string[]; readonly type: LTerm } => {
    const typeParams: string[] = [];
    const tpScope = structural!.names.typeParams();
    const walk = (term: LTerm): LTerm => {
      const t = unlet(term);
      if (t.$ !== "All") return t;
      const dom = structural!.normalize(unlet(t.A));
      if (dom.$ === "Qnt") return walk(substitute(t.B, t.i, { $: "Qua", q: { $: "Many" } }));
      if (dom.$ === "Typ") {
        const tp = claimTypeParam(t.k, tpScope);
        typeParams.push(tp);
        return walk(substitute(t.B, t.i, typeVar(tp)));
      }
      return { ...t, B: walk(t.B) };
    };
    return { typeParams, type: walk(raw) };
  };
  const effectiveLawNs = lawsNamespace ?? (options.inlineLaws && structural ? kernelNamespace : null);
  const inlineLawNames = options.inlineLaws && structural && lawsNamespace === null
    ? orderedNames.filter((name) => {
      if (!isKernelSymbol(name)) return false;
      const tld = book.tlds[name];
      if (tld?.$ !== "Def" || tld.l !== true) return false;
      return structural.isProposition(bend.term_lower(tld.T, 0));
    })
    : [];
  const selectedLaws = lawsNamespace === null ? inlineLawNames : orderedNames.filter(isLawSymbol);
  const skippedLaws: { name: string; reason: string }[] = [];
  let firstSkippedLawError: unknown;
  const isSkippableCustomPropError = (err: unknown): err is Bend2RattleUnsupportedError =>
    err instanceof Bend2RattleUnsupportedError && (
      err.message.includes("unsupported law proposition shape") ||
      err.message.includes("cannot state condition") ||
      err.message.includes("unsupported predicate match") ||
      err.message.includes("cannot lower predicate")
    );
  const lawTypes = selectedLaws.flatMap((name) => {
    const tld = book.tlds[name];
    if (tld?.$ !== "Def") return [];
    const rawType = bend.term_lower(tld.T, 0);
    if (!structural) return [{ name, type: rawType, typeParams: [] }];
    try {
      const { typeParams, type } = peelTypeParams(rawType);
      return [{ name, type: spellOut(type, `law ${stripPrefix(name, lawsNamespace ?? kernelNamespace)}`), typeParams }];
    } catch (err) {
      if (lawsNamespace === null && err instanceof Bend2RattleUnsupportedError) return [];
      if (lawsNamespace !== null && isSkippableCustomPropError(err)) {
        firstSkippedLawError ??= err;
        skippedLaws.push({ name: stripPrefix(name, lawsNamespace), reason: err.message });
        return [];
      }
      throw err;
    }
  });
  const collectPredBodies = (terms: readonly LTerm[]): { readonly name: string; readonly type: LTerm }[] => {
    if (!structural) return [];
    const seen = new Set<string>();
    const extra: { readonly name: string; readonly type: LTerm }[] = [];
    const visit = (node: unknown): void => {
      if (Array.isArray(node)) { node.forEach(visit); return; }
      if (typeof node !== "object" || node === null) return;
      if ("$" in node && node.$ === "Ref" && "k" in node && typeof node.k === "string") {
        const k = node.k;
        if (!seen.has(k) && structural.isPredicateDef(k)) {
          seen.add(k);
          const def = book.tlds[k];
          if (def?.$ === "Def" && def.v) {
            const body = bend.term_lower(def.v, 0);
            extra.push({ name: k, type: body });
            visit(body);
          }
        }
        return;
      }
      for (const v of Object.values(node)) visit(v);
    };
    terms.forEach(visit);
    return extra;
  };
  const predScans = collectPredBodies(lawTypes.map((l) => l.type));
  const prepared = prepareDefinitions(bundle, rawDefs, structural, relays, closures, structural ? [...lawTypes, ...predScans] : undefined);
  interface Rest {
    readonly resume: string;
    readonly suffix: string;
    readonly result: string;
    readonly adt: IrAdt;
    readonly step: IrType;
    readonly answer: IrType;
    readonly arms: { pattern: IrPattern; body: IrExpr }[];
    readonly calls: Set<string>;
  }
  const rests = new Map<string, Rest>();
  const frames = new Map<string, Rest>();
  const typeName = (t: IrType) => t.kind === "Adt" ? t.name : t.kind;
  const restFor = (kind: "Frames" | "After", step: Extract<IrType, { kind: "Adt" }>, answer: IrType): Rest => {
    const types = structural!;
    const emitted = types.adtByName.get(step.name)?.ctors.find((c) => c.fullName === "Emit")?.fields[0]?.type;
    if (!emitted) throw new Bend2RattleUnsupportedError(step.name, "missing IO result");
    const result = typeName(emitted);
    const parts = [typeName(answer), "In", result];
    const name = types.names.type(`IO ${kind}`, kind, parts);
    const known = rests.get(name);
    if (known) return known;
    const resume = types.names.generated(`resume ${name}`, `resume.${name}`);
    const rest = { adt: types.open(name, name), step, answer, resume, suffix: parts.join(""), result, arms: [], calls: new Set<string>() };
    rests.set(name, rest);
    return rest;
  };
  const sigByFullName = new Map<
    string,
    { shortName: string; rustName: string; anttName: string; typeParams?: readonly string[]; params: IrParam[]; returnType: IrType }
  >();
  /** Positions of proofs and other erased arguments, which structural mode drops. */
  const proofs = new Map<string, readonly boolean[]>();
  // Allocate all callees before their parameters, including forward calls.
  const targets = new Map(prepared.definitions.map(({ name }) => {
    const local = structural?.names.local(name) ?? stripPrefix(name, kernelNamespace);
    return [name, structural?.names.fn(name, local) ?? { rustName: toSnakeIdent(local), anttName: toAnttIdent(local) }];
  }));
  // Captured variables and the inputs of a resume function share a scope.
  const controls = structural?.names.locals() ?? new Names();
  const nextParam = controls.claim("b2r_next");
  const answerParam = controls.claim("b2r_answer");
  for (const { name: fullName, type: loweredT, typeParams, frame, body } of prepared.definitions) {
    const shortName = structural?.names.sourceName(fullName) ?? stripPrefix(fullName, kernelNamespace);
    const { binders: source, ret } = splitAll(loweredT);
    const isProof = source.map((b) => {
      if (!structural) return false;
      if (b.q === "None" || isStatic(b.typeTerm) || structural.isProof(b.typeTerm)) return true;
      // A function on types has no runtime representation. If it never
      // occurs in the specialized body, no caller has to supply it.
      if (!closures || b.typeTerm.$ !== "All" || usesBinder(body, b.i)) return false;
      const { binders, ret } = splitAll(b.typeTerm);
      return ret.$ === "Typ" || binders.some((arg) => arg.typeTerm.$ === "Typ");
    });
    if (structural) proofs.set(fullName, isProof);
    const binders = source.filter((_, n) => !isProof[n]);
    const params: IrParam[] = [];
    const seenParamNames = structural?.names.locals([nextParam, answerParam, ...(typeParams ?? [])]) ?? new Names();
    for (const b of binders) {
      if (b.q === "None") {
        throw new Bend2RattleUnsupportedError(
          shortName,
          `erased/type parameter '${b.name}' in runtime kernel function is unsupported`,
        );
      }
      const pType = parseType(b.typeTerm, `${shortName}(${b.name})`);
      const rustParam = seenParamNames.claim(b.name === "_" ? `arg${params.length}` : toSnakeIdent(b.name));
      params.push({ name: spelling(b.name), rustName: rustParam, quant: b.q, type: pType });
    }
    const result: LTerm = frame ? { $: "App", f: { $: "Ref", k: "IO" }, x: frame.result } : ret;
    const returnType = structural?.program(result) ? structural.step(result, `${shortName} return`) : parseType(result, `${shortName} return`);
    if (frame && structural && returnType.kind === "Adt") {
      const answer = structural.resolve(frame.answer, shortName);
      const rest = restFor("Frames", returnType, answer);
      frames.set(fullName, rest);
      const rustName = seenParamNames.claim(toSnakeIdent(frame.under.k));
      params.push({ name: frame.under.k, rustName, quant: "Many", type: { kind: "Adt", name: rest.adt.shortName } });
    }
    sigByFullName.set(fullName, {
      shortName,
      ...targets.get(fullName)!,
      ...(typeParams?.length && { typeParams }),
      params,
      returnType,
    });
  }

  const seenRust = new Set<string>();
  const seenAntt = new Set<string>();
  for (const sig of sigByFullName.values()) {
    if (seenRust.has(sig.rustName)) {
      throw new Bend2RattleUnsupportedError(sig.shortName, `Rust name collision: ${sig.rustName}`);
    }
    if (seenAntt.has(sig.anttName)) {
      throw new Bend2RattleUnsupportedError(sig.shortName, `AnTT name collision: ${sig.anttName}`);
    }
    seenRust.add(sig.rustName);
    seenAntt.add(sig.anttName);
  }

  const stringLiterals = new Map<string, string>();
  const literals = structural && new LiteralPool(structural);
  const literalNames = new Names();
  const registerStringLit = (val: string): void => {
    if (stringLiterals.has(val)) return;
    stringLiterals.set(val, literalNames.claim(literalName(val)));
  };

  let usesListLastStr = false;
  let usesListContainsStr = false;
  let usesStringAppend = false;
  let usesNatShow = false;
  let usesListConstruction = false;
  const listGetElems = new Set<string>();
  /** The names after `!` where lowering leaves something other than a call. */
  const lostMarks = new Set<string>();

  // Keep lexical identities distinct after snake-case conversion. In particular,
  // shadowing a child must never give a different value its descent evidence.
  const localName = (name: string, env: ReadonlyMap<number, string>): string => {
    const base = toSnakeIdent(name);
    if (structural) return structural.names.locals([...env.values(), nextParam, answerParam]).claim(base, "_", 1);
    if (!layout.trees && !structural) {
      if (base === "_") return base;
      const taken = new Set(env.values());
      let result = base;
      let suffix = 0;
      while (taken.has(result)) result = `${base}_${++suffix}`;
      return result;
    }
    const taken = new Set([...env.values(), ...seenRust, ...seenAntt]);
    let result = base;
    let suffix = 0;
    while (result === "_" || taken.has(result)) result = `${base}_${++suffix}`;
    return result;
  };

  // Structural mode chooses constructors by type. The specializer has given
  // every binder of a definition its own index, so one map serves them all.
  const variableTypes = new Map<number, IrType>();
  const expressionTypes = new WeakMap<IrExpr, IrType>();
  const typed = (expr: IrExpr, type: IrType): IrExpr => {
    expressionTypes.set(expr, type);
    return expr;
  };
  const typeOf = (expr: IrExpr, ctx: string): IrType => {
    const type = inferType(expr);
    if (!type) throw new Bend2RattleUnsupportedError(ctx, `cannot infer the type of ${expr.kind}`);
    return type;
  };
  const inferType = (expr: IrExpr): IrType | undefined => {
    const known = expressionTypes.get(expr);
    if (known) return known;
    switch (expr.kind) {
      case "BoolLit": return { kind: "Bool" };
      case "NatLit": return { kind: "Nat" };
      case "U32Lit": return { kind: "U32" };
      case "F32Lit": return { kind: "F32" };
      case "Ctor": return { kind: "Adt", name: expr.adt, ...(expr.typeArgs?.length && { typeArgs: expr.typeArgs }) };
      case "If":
      case "Impossible": return expr.resultType;
      case "Let": return inferType(expr.body);
      case "Match": return expr.arms[0] && inferType(expr.arms[0].body);
      case "Prim": {
        const op = NATIVE_OPERATIONS[expr.op];
        if (op) return op.result;
        if (expr.op === "Nat.div" || expr.op === "Nat.mod") return { kind: "Nat" };
      }
    }
    return undefined;
  };
  let temporaries = 0;
  const temporaryNames = structural?.names.locals([...sigByFullName.values()].flatMap((s) => s.params.map((p) => p.rustName)));
  // AnTT checks an elimination against its result type. A let would lose it.
  const binding = (name: string, value: IrExpr, type: IrType | undefined) => {
    let result = value;
    while (result.kind === "Let") result = result.body;
    return type && result.kind === "Match" ? { name, value, type } : { name, value };
  };
  // Name a value unless it is a variable already, so that it is evaluated once.
  const named = (value: IrExpr, ctx: string, body: (name: IrExpr) => IrExpr): IrExpr => {
    if (value.kind === "Var" || value.kind === "NatLit" || value.kind === "U32Lit" || value.kind === "F32Lit") return body(value);
    const name = temporaryNames!.claim(`b2r_value${temporaries++}`);
    const type = typeOf(value, ctx);
    return { kind: "Let", bindings: [binding(name, value, type)], body: body(typed({ kind: "Var", name }, type)) };
  };
  const isEmpty = (type: IrType): boolean => type.kind === "Adt" && structural!.adtByName.get(type.name)!.empty === true;
  // No code runs after a value of an empty type. The one arm is for the specs.
  const emptyMatch = (value: IrExpr, resultType: IrType | undefined, ctx: string): IrExpr => {
    const type = typeOf(value, ctx);
    const adt = type.kind === "Adt" && structural!.adtByName.get(type.name);
    const result = resultType && structural!.inhabitant(resultType);
    if (!adt || !resultType || !result) throw new Bend2RattleUnsupportedError(ctx, "match on an empty type whose result has no known type");
    return named(value, ctx, (scrutinee) => ({
      kind: "Match", scrutinee,
      arms: [{ pattern: { kind: "Ctor", adt: adt.shortName, ctor: adt.ctors[0]!.shortName, binds: [] }, body: typed({ ...result }, resultType) }],
    }));
  };
  // Bend knows which type a union holds, so the other cases cannot occur.
  const openUnion = (
    value: IrExpr, union: IrAdt, held: IrAdtCtor, resultType: IrType | undefined, ctx: string, body: (value: IrExpr) => IrExpr,
  ): IrExpr => {
    const other = resultType && structural!.inhabitant(resultType);
    if (!resultType || !other) throw new Bend2RattleUnsupportedError(ctx, "match whose impossible branch has no known type");
    const name = temporaryNames!.claim(`b2r_value${temporaries++}`);
    return named(value, ctx, (scrutinee) => ({
      kind: "Match", scrutinee,
      arms: union.ctors.map((c) => ({
        pattern: { kind: "Ctor", adt: union.shortName, ctor: c.shortName, binds: [c === held ? name : "b2r_unused"] },
        body: c === held ? body(typed({ kind: "Var", name }, held.fields[0]!.type)) : { kind: "Impossible", value: other, resultType },
      })),
    }));
  };
  // Bend puts no mark on a value whose type depends on another, but the target
  // does. Add or remove it where such a type meets one of the types it can be.
  const holds = (union: IrAdt | undefined, type: IrType) => union?.ctors.find((c) => sameType(c.fields[0]!.type, type));
  const convert = (value: IrExpr, expected: IrType | undefined, ctx: string, callsOut: Set<string>): IrExpr => {
    const actual = expected && structural && inferType(value);
    if (!actual || !expected || sameType(actual, expected)) return value;
    const [into, from] = [structural!.unionOf(expected), structural!.unionOf(actual)];
    const put = holds(into, actual);
    if (into && put) return { kind: "Ctor", adt: into.shortName, ctor: put.shortName, args: [value] };
    const held = holds(from, expected);
    if (from && held) return openUnion(value, from, held, expected, ctx, (v) => v);
    // Two instances of the same datatype can hold different representations of
    // a dependent type. Rebuild each constructor once, converting its fields.
    if (actual.kind === "Adt" && expected.kind === "Adt") {
      const a = structural!.adtByName.get(actual.name);
      const b = structural!.adtByName.get(expected.name);
      if (a && b && a.fullName === b.fullName && !a.handle && !b.handle && !a.empty && !b.empty &&
          a.ctors.length === b.ctors.length &&
          a.ctors.every((src, j) => src.fullName === b.ctors[j]!.fullName && src.fields.length === b.ctors[j]!.fields.length)) {
        const reaches = (root: IrAdt, target: string, seen = new Set<string>()): boolean => {
          if (seen.has(root.shortName)) return false;
          seen.add(root.shortName);
          return root.ctors.some((c) => c.fields.some((f) => {
            if (f.type.kind !== "Adt") return false;
            if (f.type.name === target) return true;
            const child = structural!.adtByName.get(f.type.name);
            return child ? reaches(child, target, seen) : false;
          }));
        };
        if (reaches(a, a.shortName)) {
          const fn = `convert.${a.shortName}.to.${b.shortName}`;
          callsOut.add(fn);
          if (!structural!.conversions.has(fn)) {
            const body: Extract<IrExpr, { kind: "Match" }> = { kind: "Match", scrutinee: { kind: "Var", name: "value" }, arms: [] };
            const inner = new Set<string>();
            const { rustName, anttName } = structural!.names.fn(fn, fn);
            structural!.conversions.set(fn, {
              fullName: fn, shortName: fn, rustName, anttName, body, calls: inner,
              params: [{ name: "value", rustName: "value", quant: "Lone", type: actual }], returnType: expected, recursive: false,
            });
            try {
              for (const [j, src] of a.ctors.entries()) {
                const dest = b.ctors[j]!;
                const binds = src.fields.map((_, n) => `field${n}`);
                const args = src.fields.map((f, i) => convert(typed({ kind: "Var", name: binds[i]! }, f.type), dest.fields[i]!.type, ctx, inner));
                body.arms.push({
                  pattern: { kind: "Ctor", adt: a.shortName, ctor: src.shortName, binds },
                  body: { kind: "Ctor", adt: b.shortName, ctor: dest.shortName, args },
                });
              }
            } catch (e) {
              structural!.conversions.delete(fn);
              throw e;
            }
          }
          return typed({ kind: "Call", fn, args: [value] }, expected);
        }
        const arms = a.ctors.map((src, j) => {
          const dest = b.ctors[j]!;
          const binds = src.fields.map(() => temporaryNames!.claim(`b2r_value${temporaries++}`));
          const args = src.fields.map((f, i) => convert(typed({ kind: "Var", name: binds[i]! }, f.type), dest.fields[i]!.type, ctx, callsOut));
          return {
            pattern: { kind: "Ctor" as const, adt: a.shortName, ctor: src.shortName, binds },
            body: { kind: "Ctor", adt: b.shortName, ctor: dest.shortName, args } satisfies IrExpr,
          };
        });
        return typed({ kind: "Match", scrutinee: value, arms }, expected);
      }
    }
    // An expanded callee can be the first place a callback becomes visible.
    // Sequence its callers too, rather than treating the step as its answer.
    const step = actual.kind === "Adt" && structural!.adtByName.get(actual.name);
    if (!closures && step && step.fullName === "IO.OP" && step.ctors[0]?.fields[0] && sameType(step.ctors[0].fields[0].type, expected)) {
      throw new NeedsClosures(ctx, "a caller must wait for a callback");
    }
    const name = (t: IrType) => t.kind === "Adt" ? t.name : t.kind;
    if (step && step.fullName === "IO.OP") {
      throw new Bend2RattleUnsupportedError(ctx, `calls a callback or IO operation inside a generic function, producing an effect Step instead of ${name(expected)}; specialize the function to concrete types first`);
    }
    throw new Bend2RattleUnsupportedError(ctx, `cannot convert ${name(actual)} to ${name(expected)}`);
  };
  const prim = (op: IrPrimitiveOp, ...args: IrExpr[]): IrExpr => ({ kind: "Prim", op, args });

  // The three-way and two-result operations of Base, in terms of native ones.
  const lowerCompare = (kind: "Nat" | "U32", a: IrExpr, b: IrExpr, ctx: string): IrExpr => {
    const type = structural!.resolve({ $: "Ref", k: "Cmp" }, ctx);
    const answer = (name: string): IrExpr => {
      const { adt, ctor } = structural!.ctor(type, name, ctx);
      return { kind: "Ctor", adt: adt.shortName, ctor: ctor.shortName, args: [] };
    };
    return named(a, ctx, (x) => named(b, ctx, (y) => ({
      kind: "If", resultType: type, cond: prim(`${kind}.is_lt`, x, y), thenBranch: answer("LT"),
      elseBranch: { kind: "If", resultType: type, cond: prim(`${kind}.is_eq`, x, y), thenBranch: answer("EQ"), elseBranch: answer("GT") },
    })));
  };
  const lowerDivmod = (a: IrExpr, b: IrExpr, ctx: string): IrExpr => {
    const natural: LTerm = { $: "Ref", k: "Nat" };
    const type = structural!.resolve({ $: "App", f: { $: "App", f: { $: "Ref", k: "Pair" }, x: natural }, x: natural }, ctx);
    const { adt, ctor } = structural!.ctor(type, "Tuple", ctx);
    const pair = (...args: IrExpr[]): IrExpr => ({ kind: "Ctor", adt: adt.shortName, ctor: ctor.shortName, args });
    return named(a, ctx, (x) => named(b, ctx, (y) => ({
      kind: "If", resultType: type, cond: prim("Nat.is_eq", y, { kind: "NatLit", value: 0n }),
      thenBranch: pair({ kind: "NatLit", value: 0n }, x), elseBranch: pair(prim("Nat.div", x, y), prim("Nat.mod", x, y)),
    })));
  };

  // The arguments of a dispatcher can themselves be captured by another one.
  const locals = structural?.names.locals([nextParam, answerParam, ...[...sigByFullName.values()].flatMap((s) => s.params.map((p) => p.rustName))]) ?? controls;
  const stackParam = locals.claim("b2r_stack");
  const fnParam = locals.claim("b2r_fn");
  const idParam = locals.claim("b2r_id");

  // A suspended computation keeps only the variables its body reads.
  type Branches = Pick<Rest, "adt" | "arms" | "calls" | "step">;
  const capture = (rest: Branches, body: IrExpr, env: ReadonlyMap<string, IrType>): Extract<IrExpr, { kind: "Ctor" }> => {
    const name = rest.adt.shortName;
    const used = variableNames(body);
    const captured = [...env].filter(([n]) => used.has(n)).map(([name, type]) => ({ name, type }));
    if (captured.some((c) => typeVarsInType(c.type).size > 0)) {
      throw new Bend2RattleUnsupportedError(name, "closure inside a generic function cannot capture a generic value; specialize it to concrete types first");
    }
    const state = structural!.claim(`${name}${rest.adt.ctors.length}`);
    rest.adt.ctors.push({ fullName: state, shortName: state, fields: captured.map((c) => ({ name: c.name, rustName: c.name, type: c.type })) });
    rest.arms.push({ pattern: { kind: "Ctor", adt: name, ctor: state, binds: captured.map((c) => c.name) }, body });
    return { kind: "Ctor", adt: name, ctor: state, args: captured.map((c) => typed({ kind: "Var", name: c.name }, c.type)) };
  };
  const scopeTypes = (env: Map<number, string>) => new Map([...env].map(([i, name]) => [name, variableTypes.get(i)!]));

  // An IO program stops at each request. What is left to do becomes a value
  // that holds the variables it needs, and a function that goes on from there.
  const lowerRest = (
    rest: Rest, next: Extract<LTerm, { $: "Lam" }>, env: Map<number, string>, ctx: string, mode: "runtime" | "law",
  ): Extract<IrExpr, { kind: "Ctor" }> => {
    const inner = new Map(env);
    const bind = localName(next.k, inner);
    inner.set(next.i, bind);
    variableTypes.set(next.i, rest.answer);
    const body = lowerExpr(next.f, inner, ctx, mode, rest.calls, rest.step);
    const value = typed({ kind: "Var", name: answerParam }, rest.answer);
    return capture(rest, { kind: "Let", bindings: [{ name: bind, value }], body }, scopeTypes(env));
  };
  const actions = new Map<string, string>();
  const byCtor = new Map<string, Request>();
  const requests = new Map<string, { ctor: string; action: string; answer: IrType; resume: string }[]>();
  interface Request<Field extends { name: string; type: IrType } = { name: string; type: IrType }> {
    readonly action: string;
    readonly label: string;
    readonly params: readonly Field[];
    readonly answer: IrType;
  }
  const request = (
    { action, label, params, answer }: Request, step: Extract<IrType, { kind: "Adt" }>,
    save: (rest: Rest) => IrExpr, values: () => IrExpr[],
  ): IrExpr => {
    const stepAdt = structural!.adtByName.get(step.name)!;
    const rest = restFor("After", step, answer);
    const name = rest.adt.shortName;
    const state = save(rest);
    const key = JSON.stringify([step.name, action, label, name, params.map((p) => p.type)]);
    let ctor = actions.get(key);
    if (!ctor) {
      ctor = structural!.claim(`${label}${rest.result}`);
      actions.set(key, ctor);
      byCtor.set(ctor, { action, label, params, answer });
      const fields = fieldNames();
      stepAdt.ctors.push({
        fullName: action, shortName: ctor,
        fields: [...params.map((p) => ({ name: p.name, rustName: fields.claim(toSnakeIdent(p.name)), type: p.type })),
          { name: "next", rustName: fields.claim("next"), type: { kind: "Adt", name } }],
      });
      const known = requests.get(step.name) ?? [];
      requests.set(step.name, [...known, { ctor, action, answer, resume: rest.resume }]);
    }
    return { kind: "Ctor", adt: step.name, ctor, args: [...values(), state] };
  };
  // App.loop closes both on exhausted fuel and on None. A known Some can
  // leave the second site unvisited on read-back. Share only the closed
  // x => Emit{x} continuation, never the request or its window argument.
  const closeReturns = new Map<Rest, { readonly owner: string; readonly ctor: string }>();
  const lowerRequest = (
    action: Request<{ name: string; type: IrType; value: LTerm }>, next: LTerm | undefined,
    env: Map<number, string>, ctx: string, mode: "runtime" | "law", callsOut: Set<string>, step: IrType | undefined,
  ): IrExpr => {
    if (next?.$ !== "Lam" || step?.kind !== "Adt") {
      throw new Bend2RattleUnsupportedError(ctx, `${action.action} without a known continuation`);
    }
    return request(action, step, (rest) => {
      const body = next.f;
      if (mode !== "runtime" || action.action !== "Window.close" ||
          body.$ !== "Ctr" || body.k !== "Emit" || body.x.length !== 1 ||
          body.x[0]?.$ !== "Var" || body.x[0].i !== next.i) {
        return lowerRest(rest, next, env, ctx, mode);
      }
      const prior = closeReturns.get(rest);
      if (prior?.owner === ctx) return { kind: "Ctor", adt: rest.adt.shortName, ctor: prior.ctor, args: [] };
      const state = lowerRest(rest, next, env, ctx, mode);
      if (!state.args.length) closeReturns.set(rest, { owner: ctx, ctor: state.ctor });
      return state;
    }, () => action.params.map((p) => lowerExpr(p.value, env, ctx, mode, callsOut, p.type)));
  };

  // An IO program as a value: the host's own, or one of these, which holds the
  // variables that it needs. A function starts it.
  const starts = new Map<string, Branches>();
  const lowerProgram = (
    program: LTerm, env: Map<number, string>, ctx: string, mode: "runtime" | "law", expected: IrType | undefined,
  ): IrExpr => {
    const adt = expected?.kind === "Adt" ? structural!.adtByName.get(expected.name) : undefined;
    if (!adt?.given?.program) throw new Bend2RattleUnsupportedError(ctx, "IO program of unknown type");
    if (closures) {
      const start = application(adt, ctx);
      adt.kind = "enum";
      return capture(start, lowerExpr(program, new Map(env), ctx, mode, start.calls, start.step), scopeTypes(env));
    }
    let start = starts.get(adt.shortName);
    if (!start) {
      const step = structural!.step(adt.given.program, ctx);
      adt.given.start = structural!.names.generated(`start ${adt.shortName}`, `start.${adt.shortName}`);
      const bind = "b2r_unused";
      adt.kind = "enum";
      start = { adt, step, calls: new Set(), arms: [{
        pattern: { kind: "Ctor", adt: adt.shortName, ctor: adt.ctors[0]!.shortName, binds: [bind] },
        body: { kind: "Impossible", value: structural!.inhabitant(step)!, resultType: step },
      }] };
      starts.set(adt.shortName, start);
    }
    const body = lowerExpr(program, new Map(env), ctx, mode, start.calls, start.step);
    return capture(start, body, scopeTypes(env));
  };

  const param = (name: string, rustName: string, type: IrType): IrParam => ({ name, rustName, quant: "Many", type });
  const applications = new Map<string, Branches & { readonly args: IrParam[] }>();
  const pendingIO = new Map<string, { source: IrAdt; frame: Rest }>();
  const dispatcher = (adt: IrAdt) => {
    const kind = adt.given!.program ? "start" : "apply";
    return adt.given![kind] ??= structural!.names.generated(`${kind} ${adt.shortName}`, `${kind}.${adt.shortName}`);
  };
  const application = (adt: IrAdt, ctx: string) => {
    const known = applications.get(adt.shortName);
    if (known) return known;
    const given = adt.given;
    const type = structural?.functionTypes.get(adt.shortName);
    if (!structural || !given || !type) throw new Bend2RattleUnsupportedError(ctx, "function value of unknown type");
    const result = splitAll(structural.arrows(type)).ret;
    const step = given.io ? structural.step(result, ctx) : given.answer;
    // An inner closure can capture an argument of the outer dispatcher.
    const args = given.params.map((t, i) => param(`arg${i}`, locals.claim(`b2r_arg${i}`), t));
    const branches: Branches & { readonly args: IrParam[] } = { adt, step, args, arms: [], calls: new Set() };
    applications.set(adt.shortName, branches);
    return branches;
  };

  const lowerClosure = (term: LTerm, adt: IrAdt, env: Map<number, string>, ctx: string): IrExpr => {
    const type = structural?.functionTypes.get(adt.shortName);
    if (!type || !adt.given) throw new Bend2RattleUnsupportedError(ctx, "function value of unknown type");
    const { args, body } = prepared.invoke(term, type);
    const branches = application(adt, ctx);
    const inner = new Map(env);
    // Re-entering the same dispatcher must not shadow a captured argument.
    const aliases: { name: string; value: IrExpr }[] = [];
    for (const [id, name] of env) {
      if (!branches.args.some((p) => p.rustName === name)) continue;
      const alias = locals.claim(name);
      aliases.push({ name: alias, value: typed({ kind: "Var", name }, variableTypes.get(id)!) });
      inner.set(id, alias);
    }
    const scope = scopeTypes(inner);
    let n = 0;
    for (const [i, arg] of args.entries()) {
      if (adt.given.passed[i] !== "value") continue;
      const p = branches.args[n++]!;
      inner.set(arg.i, p.rustName);
      variableTypes.set(arg.i, p.type);
    }
    adt.kind = "enum";
    const value = capture(branches, lowerExpr(body, inner, ctx, "runtime", branches.calls, branches.step), scope);
    const used = variableNames(value);
    const kept = aliases.filter((a) => used.has(a.name));
    return kept.length ? { kind: "Let", bindings: kept, body: value } : value;
  };

  // A tagged field can be a function at one index and data at another.
  // Never guess between two different calling conventions.
  const functionChoice = (union: IrAdt, ctx: string) => {
    const choices = union.ctors.filter((c) => {
      const type = c.fields[0]!.type;
      return type.kind === "Adt" && structural!.adtByName.get(type.name)?.given;
    });
    if (choices.length > 1) throw new Bend2RattleUnsupportedError(ctx, `ambiguous function type in ${union.shortName}`);
    return choices[0];
  };

  // What several branches of an IO program go on with is a function of its own.
  // It takes the variables that it needs, and the answer if it uses that.
  const joins = new Map<number, { readonly fn: string; readonly captured: readonly IrExpr[]; readonly answer: IrType | undefined; readonly step: IrType }>();
  const joinDefs = new Set<string>();
  const lowerJoin = (
    [type, rest, branches]: readonly LTerm[], env: Map<number, string>, ctx: string, mode: "runtime" | "law", callsOut: Set<string>, step: IrType | undefined,
  ): IrExpr => {
    if (!type || rest?.$ !== "Lam" || branches?.$ !== "Lam" || !step) throw new Bend2RattleUnsupportedError(ctx, "branches without a known continuation");
    const fullName = structural!.names.generated(`join ${ctx} ${rest.i}`, `${ctx}.then`);
    // A variable can have the name already.
    const inScope = new Set(env.values());
    let target = structural!.names.fn(fullName, structural!.names.local(fullName));
    for (let n = 2; inScope.has(target.rustName) || inScope.has(target.anttName); n++) {
      target = structural!.names.fn(`${fullName} beside a variable ${n}`, structural!.names.local(fullName));
    }
    const answer = structural!.resolve(type, ctx);
    const inner = new Map(env);
    const bind = localName(rest.k, inner);
    inner.set(rest.i, bind);
    variableTypes.set(rest.i, answer);
    const calls = new Set<string>();
    const body = lowerExpr(rest.f, inner, ctx, mode, calls, step);
    const used = variableNames(body);
    const captured = [...env].filter(([, n]) => used.has(n)).map(([i, n]) => ({ name: n, type: variableTypes.get(i)! }));
    const def: IrDef = {
      fullName, shortName: structural!.names.sourceName(fullName), ...target,
      params: [...captured, ...(used.has(bind) ? [{ name: bind, type: answer }] : [])].map((p) => ({ ...p, rustName: p.name, quant: "Many" })),
      returnType: step, body, calls, recursive: false,
    };
    defs.push(def);
    defByName.set(def.shortName, def);
    joinDefs.add(def.shortName);
    joins.set(branches.i, {
      fn: def.shortName, captured: captured.map((c) => typed({ kind: "Var", name: c.name }, c.type)), answer: used.has(bind) ? answer : undefined, step,
    });
    return lowerExpr(branches.f, env, ctx, mode, callsOut, step);
  };

  const lowerStructuralCtor = (
    term: Extract<LTerm, { $: "Ctr" }>, env: Map<number, string>, ctx: string, mode: "runtime" | "law",
    callsOut: Set<string>, expected: IrType | undefined,
  ): IrExpr => {
    if (term.k === "U32") {
      const value = decodeU32Lit(term);
      if (value === null) throw new Bend2RattleUnsupportedError(ctx, "U32 built from a word that is not a literal");
      return { kind: "U32Lit", value };
    }
    if (term.k === "F32") {
      const bits = decodeU32Lit(term, "F32");
      if (bits === null) throw new Bend2RattleUnsupportedError(ctx, "F32 built from a word that is not a literal");
      return { kind: "F32Lit", bits };
    }
    if (term.k === "Chr") {
      const code = lowerExpr(term.x[0]!, env, ctx, mode, callsOut, { kind: "U32" });
      return typed({ ...code }, { kind: "Char" });
    }
    const union = expected && structural!.unionOf(expected);
    let type = union ? structural!.choose(union, term, ctx).fields[0]!.type : expected;
    if (!type || type.kind !== "Adt") {
      const source = book.ctrs[term.k];
      if (!source) throw new Bend2RattleUnsupportedError(ctx, `unknown constructor '${term.k}'`);
      // After inlining a bind, the scrutinee can be a bare constructor.
      // Its declaration still has open parameters, but its use does not.
      type = structural!.resolve(bend.notes.get(term)?.() ?? splitAll(bend.term_lower(source.T, 0)).ret, ctx);
    }
    // A proof can rewrite the type of a value to one without values. Nothing gets there.
    if (type.kind === "Adt" && isEmpty(type) && !structural!.withoutValue.get(type.name)?.some((c) => c.fullName === term.k)) {
      return { kind: "Impossible", value: structural!.inhabitant(type)!, resultType: type };
    }
    const { adt, ctor } = structural!.ctor(type, term.k, ctx);
    if (term.x.length !== ctor.erased.length) {
      throw new Bend2RattleUnsupportedError(ctx, `constructor ${term.k} has ${term.x.length} arguments, not ${ctor.erased.length}`);
    }
    const live = term.x.filter((_, n) => !ctor.erased[n]);
    const tmap = type.kind === "Adt" && adt.typeParams?.length && type.typeArgs ? typeMap(adt.typeParams, type.typeArgs) : new Map<string, IrType>();
    if (adt.empty) {
      const n = ctor.fields.findIndex((f) => isEmpty(instantiateType(f.type, tmap)));
      return emptyMatch(lowerExpr(live[n]!, env, ctx, mode, callsOut, instantiateType(ctor.fields[n]!.type, tmap)), type, ctx);
    }
    const packed = structural!.packed.get(ctor)?.(term.x);
    const args = live.map((x, n) => {
      const target = instantiateType(ctor.fields[n]!.type, tmap);
      const source = packed?.[n] ?? target;
      const value = lowerExpr(x, env, ctx, mode, callsOut, source);
      return packed ? structural!.hide(value, source, target, callsOut, ctx) : value;
    });
    return { kind: "Ctor", adt: adt.shortName, ctor: ctor.shortName, ...(type.kind === "Adt" && type.typeArgs?.length && { typeArgs: type.typeArgs }), args };
  };

  const lowerExpr = (
    term: LTerm, env: Map<number, string>, ctx: string, mode: "runtime" | "law", callsOut: Set<string>, expected?: IrType,
  ): IrExpr => {
    const adt = expected?.kind === "Adt" && structural?.adtByName.get(expected.name);
    if (adt && adt.union && mode === "runtime") {
      const { head, args } = unapply(term);
      const arity = head.$ === "Ref" ? proofs.get(head.k)?.length ?? NATIVE_OPERATIONS[head.k]?.args?.length : undefined;
      if (term.$ === "Lam" || term.$ === "Mat" || term.$ === "Efq" || (arity !== undefined && args.length < arity)) {
        const choice = functionChoice(adt, ctx);
        if (choice) return convert(lowerExpr(term, env, ctx, mode, callsOut, choice.fields[0]!.type), expected, ctx, callsOut);
      }
    }
    if (closures && adt && adt.given && term.$ !== "Var" && term.$ !== "Let" && term.$ !== "Ann" && mode === "runtime") {
      const { head } = unapply(term);
      if (head.$ !== "Ref" || head.k !== PROGRAM) return lowerClosure(term, adt, env, ctx);
    }
    try {
      return structural?.shown(expected) ?? convert(lowerTerm(term, env, ctx, mode, callsOut, expected), expected, ctx, callsOut);
    } catch (error) {
      if (!closures && adt && adt.given && mode === "runtime" && error instanceof Bend2RattleUnsupportedError) {
        throw new NeedsClosures(ctx, "stored function or IO program");
      }
      throw error;
    }
  };

  const lowerTerm = (
    term: LTerm,
    env: Map<number, string>,
    ctx: string,
    mode: "runtime" | "law",
    callsOut: Set<string>,
    expected?: IrType,
  ): IrExpr => {
    if ((term.$ === "Text" || term.$ === "Values") && literals) {
      const { type, expr } = literals.use(term, callsOut);
      return typed(expr, type);
    }
    if (term.$ === "Ann") {
      const annType = parseType(term.T, ctx);
      return lowerExpr(term.x, env, ctx, mode, callsOut, annType);
    }
    if (term.$ === "Rfl" && structural && expected) {
      for (const c of structural.unionOf(expected)?.ctors ?? []) {
        const proof = structural.shown(c.fields[0]!.type);
        if (proof) return proof;
      }
    }
    if (term.$ === "Var") {
      const bound = env.get(term.i);
      const type = variableTypes.get(term.i);
      if (bound !== undefined && type) return typed({ kind: "Var", name: bound }, type);
      if (bound !== undefined) return { kind: "Var", name: bound };
      if (structural) throw new Bend2RattleUnsupportedError(ctx, `erased variable '${term.k}' used as a value`);
      return { kind: "Var", name: term.k };
    }

    if (term.$ === "Ctr") {
      if (term.k === "True" && term.x.length === 0) return { kind: "BoolLit", value: true };
      if (term.k === "False" && term.x.length === 0) return { kind: "BoolLit", value: false };
      if (term.k === "Zero" || term.k === "Succ") {
        const natVal = decodeNatLit(term);
        if (natVal !== null) {
          if (mode === "runtime" && natVal > MAX_SAFE_NAT) {
            throw new Bend2RattleUnsupportedError(
              ctx,
              `Nat literal ${natVal} exceeds JS safe integer u64 cap (${MAX_SAFE_NAT})`,
            );
          }
          return { kind: "NatLit", value: natVal };
        }
        if (term.k === "Succ" && term.x.length === 1) {
          return {
            kind: "Prim",
            op: "Nat.add",
            args: [
              lowerExpr(term.x[0]!, env, ctx, mode, callsOut, { kind: "Nat" }),
              { kind: "NatLit", value: 1n },
            ],
          };
        }
        throw new Bend2RattleUnsupportedError(ctx, "non-literal Succ{...} expression is unsupported");
      }
      if (structural) return lowerStructuralCtor(term, env, ctx, mode, callsOut, expected);
      if (term.k === "SNil" || term.k === "SCon") {
        const strVal = decodeStringLit(term, ctx);
        if (strVal !== null) {
          registerStringLit(strVal);
          return { kind: "StrLit", value: strVal };
        }
        throw new Bend2RattleUnsupportedError(
          ctx,
          "non-literal String constructor expression is unsupported",
        );
      }
      if (term.k === "None" && term.x.length === 0) {
        const inner = expected?.kind === "Maybe" ? expected.inner : ({ kind: "String" } as IrType);
        return { kind: "NoneLit", inner };
      }
      if (term.k === "Some" && term.x.length === 1) {
        const innerExpected = expected?.kind === "Maybe" ? expected.inner : undefined;
        return {
          kind: "SomeLit",
          value: lowerExpr(term.x[0]!, env, ctx, mode, callsOut, innerExpected),
        };
      }
      if (term.k === "Nil" && term.x.length === 0) {
        if (mode === "runtime") {
          usesListConstruction = true;
          const elem = expected?.kind === "List" ? expected.inner : ({ kind: "String" } as IrType);
          return { kind: "ListNil", elem };
        }
        return { kind: "ListLit", items: [] };
      }
      if (term.k === "Con" && term.x.length === 2) {
        if (mode === "runtime") {
          usesListConstruction = true;
          const elem = expected?.kind === "List" ? expected.inner : ({ kind: "String" } as IrType);
          const head = lowerExpr(term.x[0]!, env, ctx, mode, callsOut, elem);
          const tail = lowerExpr(term.x[1]!, env, ctx, mode, callsOut, expected);
          return { kind: "ListCons", elem, head, tail };
        }
        const items: IrExpr[] = [];
        let cur: LTerm = term;
        while (cur.$ === "Ctr" && cur.k === "Con" && cur.x.length === 2) {
          items.push(lowerExpr(cur.x[0]!, env, ctx, mode, callsOut));
          cur = cur.x[1]!;
        }
        if (!(cur.$ === "Ctr" && cur.k === "Nil" && cur.x.length === 0)) {
          throw new Bend2RattleUnsupportedError(ctx, "non-finite List constructor tail in law");
        }
        return { kind: "ListLit", items };
      }
      const userCtor = ctorToAdt.get(term.k);
      if (userCtor) {
        if (term.x.length !== userCtor.ctor.fields.length) {
          throw new Bend2RattleUnsupportedError(
            ctx,
            `constructor ${term.k} arity mismatch (${term.x.length} vs ${userCtor.ctor.fields.length})`,
          );
        }
        return {
          kind: "Ctor",
          adt: userCtor.adt.shortName,
          ctor: userCtor.ctor.shortName,
          args: term.x.map((a, i) =>
            lowerExpr(a, env, ctx, mode, callsOut, userCtor.ctor.fields[i]!.type),
          ),
        };
      }
      throw new Bend2RattleUnsupportedError(ctx, `unsupported constructor '${term.k}'`);
    }

    if (term.$ === "Switch" && literals) {
      const branch = (body: LTerm) => lowerExpr(body, env, ctx, mode, callsOut, expected);
      const rows = term.rows.map(({ test, body }) => ({
        cond: lowerExpr(test, env, ctx, mode, callsOut, { kind: "Bool" }), thenBranch: branch(body),
      }));
      const fallback = branch(term.fallback);
      const resultType = expected ?? typeOf(fallback, ctx);
      const chain = () => literals.cases(rows, fallback, resultType, callsOut);
      // In a case for k+1, a recursive call on k is a call on the
      // predecessor. Keep one structural match so AnTT can see it.
      const sig = sigByFullName.get(ctx);
      if (sig && callsOut.has(sig.shortName)) {
        const pred = localName("pred", env);
        let target: IrExpr | undefined;
        let zero = fallback;
        for (const { cond, thenBranch } of rows) {
          if (cond.kind !== "Prim" || cond.op !== "Nat.is_eq") continue;
          const [x, n] = cond.args;
          if (x?.kind !== "Var" || n?.kind !== "NatLit") continue;
          if (n.value === 0n) zero = thenBranch;
          const index = sig.params.findIndex((p) => p.rustName === x.name);
          if (index < 0 || thenBranch.kind !== "Call" || thenBranch.fn !== sig.shortName) continue;
          const arg = thenBranch.args[index];
          if (arg?.kind !== "NatLit" || arg.value + 1n !== n.value) continue;
          thenBranch.args[index] = { kind: "Var", name: pred };
          target = x;
        }
        if (target) return { kind: "Match", scrutinee: target, arms: [
          { pattern: { kind: "NatZero" }, body: zero },
          { pattern: { kind: "NatSucc", bind: pred }, body: chain() },
        ] };
      }
      return chain();
    }
    if (term.$ === "Let") {
      const nextEnv = new Map(env);
      const bindings: Extract<IrExpr, { kind: "Let" }>["bindings"] = [];
      for (let j = 0; j < term.k.length; j++) {
        const val = lowerExpr(term.v[j]!, nextEnv, ctx, mode, callsOut);
        const nm = localName(term.k[j]!, nextEnv);
        const type = structural && typeOf(val, ctx);
        bindings.push(binding(nm, val, type));
        nextEnv.set(term.i[j]!, nm);
        if (type) variableTypes.set(term.i[j]!, type);
      }
      const body = lowerExpr(term.f, nextEnv, ctx, mode, callsOut, expected);
      return { kind: "Let", bindings, body, ...(term.p && { parallel: true }), ...(term.e && { strict: true }) };
    }

    if (term.$ === "Ref") {
      if (erasedTypeFullNames.has(term.k)) {
        throw new Bend2RattleUnsupportedError(ctx, `erased type-level def '${term.k}' used in value position`);
      }
      const sig = sigByFullName.get(term.k);
      if (sig) {
        if (sig.params.length !== 0) {
          throw new NeedsClosures(
            ctx,
            `unapplied function reference '${sig.shortName}' (higher-order usage unsupported)`,
          );
        }
        callsOut.add(sig.shortName);
        return typed({ kind: "Call", fn: sig.shortName, args: [], ...(term.b && { bang: true }) }, sig.returnType);
      }
      throw new NeedsClosures(ctx, `unsupported bare reference '${term.k}'`);
    }

    if (term.$ === "App") {
      const natVal = decodeNatLit(term);
      if (natVal !== null) return { kind: "NatLit", value: natVal };
      const { head, args } = unapply(term);
      const join = head.$ === "Var" ? joins.get(head.i) : undefined;
      if (join) {
        callsOut.add(join.fn);
        return typed({ kind: "Call", fn: join.fn, args: [
          ...join.captured, ...(join.answer ? [lowerExpr(args[0]!, env, ctx, mode, callsOut, join.answer)] : []),
        ] }, join.step);
      }
      // A result behind a type alias can itself be a function. Separate
      // the call's arguments from those supplied to its result.
      const sig = head.$ === "Ref" && structural ? sigByFullName.get(head.k) : undefined;
      const arity = sig && head.$ === "Ref" ? proofs.get(head.k)?.length ?? sig.params.length : 0;
      const returned = sig && args.length > arity ? sig.returnType : undefined;
      const type = head.$ === "Var" ? variableTypes.get(head.i) : returned;
      const frame = frames.get(ctx);
      if (frame && type?.kind === "Adt" && type.name === frame.adt.shortName && args.length === 1) {
        const fn = frame.resume;
        callsOut.add(fn);
        return typed({ kind: "Call", fn, args: [
          lowerExpr(head, env, ctx, mode, callsOut, type), lowerExpr(args[0]!, env, ctx, mode, callsOut, frame.answer),
        ] }, frame.step);
      }
      const union = type && structural?.unionOf(type);
      const choice = union && functionChoice(union, ctx);
      const callable = choice?.fields[0]?.type ?? type;
      const given = callable?.kind === "Adt" ? structural?.adtByName.get(callable.name)?.given : undefined;
      if (choice && !closures) throw new NeedsClosures(ctx, "application of a tagged function");
      const supplied = returned ? args.slice(arity) : args;
      const next = supplied.at(-1);
      const tail = next?.$ === "Lam" && next.f.$ === "Ctr" && next.f.k === "Emit" &&
        next.f.x[0]?.$ === "Var" && next.f.x[0].i === next.i;
      if (callable?.kind === "Adt" && given && (supplied.length === given.passed.length ||
          (closures && given.io && supplied.length === given.passed.length + 2))) {
        if (!closures) throw new NeedsClosures(ctx, "indirect application");
        const branches = application(structural!.adtByName.get(callable.name)!, ctx);
        const fn = dispatcher(branches.adt);
        callsOut.add(fn);
        const values = supplied.filter((_, n) => given.passed[n] === "value");
        const invoke = (f: IrExpr) => typed({ kind: "Call", fn, args: [f,
          ...values.map((x, n) => lowerExpr(x, env, ctx, mode, callsOut, given.params[n]))] }, branches.step);
        const value = returned && head.$ === "Ref" ? lowerCall(head.k, args.slice(0, arity), env, ctx, mode, callsOut, head.b)
          : lowerExpr(head, env, ctx, mode, callsOut);
        const call = union && choice ? openUnion(value, union, choice, branches.step, ctx, invoke) : invoke(value);
        if (!given.io || tail) return call;
        if (next?.$ !== "Lam" || expected?.kind !== "Adt" || branches.step.kind !== "Adt") {
          throw new Bend2RattleUnsupportedError(
            ctx,
            mode === "law"
              ? "cannot compare IO programs directly in a law (IO actions require a host continuation in Rattle); state the law on pure values or keep it in Bend only"
              : "stored IO call without a continuation; sequence the IO action in a do block or return it directly",
          );
        }
        const rest = restFor("Frames", expected, given.answer);
        const bind = structural!.names.generated(`bind ${rest.adt.shortName}`, `bind.${rest.suffix}`);
        pendingIO.set(bind, { source: structural!.adtByName.get(branches.step.name)!, frame: rest });
        callsOut.add(bind);
        return typed({ kind: "Call", fn: bind, args: [call, lowerRest(rest, next, env, ctx, mode)] }, expected);
      }
      if (type?.kind === "Adt" && given && args.length === given.passed.length + 2) {
        const values = args.filter((_, n) => given.passed[n] === "value");
        const params = given.params.map((t, n) => ({ name: `x${n}`, type: t, value: values[n]! }));
        return lowerRequest({
          action: type.name, label: `Call${type.name}`, params: [{ name: "f", type, value: head }, ...params],
          answer: given.answer,
        }, args.at(-1), env, ctx, mode, callsOut, expected);
      }
      if (head.$ === "Mat" || (structural && head.$ === "Efq")) {
        if (args.length < 1) {
          throw new Bend2RattleUnsupportedError(ctx, "match without scrutinee");
        }
        const scrut = lowerExpr(args[0]!, env, ctx, mode, callsOut);
        return lowerMatch(head, scrut, args.slice(1), env, ctx, mode, callsOut, expected);
      }

      if (head.$ === "Ref") {
        const fnName = head.k;
        // Only a definition of the kernel is still a call below.
        if (head.b && !sigByFullName.has(fnName)) lostMarks.add(fnName);
        if (fnName === "Bool.pick" && args.length === 4) {
          const resultType = parseType(args[0]!, ctx);
          return {
            kind: "If",
            resultType,
            cond: lowerExpr(args[1]!, env, ctx, mode, callsOut, { kind: "Bool" }),
            thenBranch: lowerExpr(args[2]!, env, ctx, mode, callsOut, resultType),
            elseBranch: lowerExpr(args[3]!, env, ctx, mode, callsOut, resultType),
            strict: true,
          };
        }
        if (structural) {
          if (fnName === PROGRAM) return lowerProgram(args[0]!, env, ctx, mode, expected);
          if (fnName === JOIN) return lowerJoin(args, env, ctx, mode, callsOut, expected);
          if (structural.effect(fnName)) {
            const { arity, ...request } = structural.signature(fnName, args, ctx);
            return lowerRequest({ action: fnName, ...request }, args.length === arity + 2 ? args.at(-1) : undefined, env, ctx, mode, callsOut, expected);
          }
          const native = Object.hasOwn(NATIVE_OPERATIONS, fnName) && NATIVE_OPERATIONS[fnName];
          if (native && args.length === native.args.length) {
            return prim(fnName as IrPrimitiveOp, ...args.map((a, n) => lowerExpr(a, env, ctx, mode, callsOut, native.args[n])));
          }
          if (fnName === "Nat.double" && args.length === 1) {
            return prim("Nat.mul", lowerExpr(args[0]!, env, ctx, mode, callsOut, { kind: "Nat" }), { kind: "NatLit", value: 2n });
          }
          if ((fnName === "Nat.cmp" || fnName === "U32.cmp" || fnName === "Nat.divmod") && args.length === 2) {
            const [a, b] = args.map((x) => lowerExpr(x, env, ctx, mode, callsOut, { kind: fnName === "U32.cmp" ? "U32" : "Nat" })) as [IrExpr, IrExpr];
            return fnName === "Nat.divmod" ? lowerDivmod(a, b, ctx) : lowerCompare(fnName === "Nat.cmp" ? "Nat" : "U32", a, b, ctx);
          }
          return lowerCall(fnName, args, env, ctx, mode, callsOut, head.b);
        }
        const unaryPrim: Record<string, IrPrimitiveOp> = {
          "Bool.not": "Bool.not",
          "String.is_empty": "String.is_empty",
        };
        if (Object.hasOwn(unaryPrim, fnName) && args.length === 1) {
          return {
            kind: "Prim",
            op: unaryPrim[fnName]!,
            args: [lowerExpr(args[0]!, env, ctx, mode, callsOut)],
          };
        }
        const binaryPrim: Record<string, IrPrimitiveOp> = {
          "Bool.and": "Bool.and",
          "Bool.or": "Bool.or",
          "Nat.is_eq": "Nat.is_eq",
          "Nat.is_lt": "Nat.is_lt",
          "Nat.is_le": "Nat.is_le",
          "Nat.is_gt": "Nat.is_gt",
          "Nat.is_ge": "Nat.is_ge",
          "Nat.max": "Nat.max",
          "Nat.min": "Nat.min",
          "String.eq": "String.eq",
          "String.starts_with": "String.starts_with",
        };
        if (Object.hasOwn(binaryPrim, fnName) && args.length === 2) {
          return {
            kind: "Prim",
            op: binaryPrim[fnName]!,
            args: [
              lowerExpr(args[0]!, env, ctx, mode, callsOut),
              lowerExpr(args[1]!, env, ctx, mode, callsOut),
            ],
          };
        }
        if (fnName === "Nat.add" && args.length === 2) {
          return {
            kind: "Prim",
            op: "Nat.add",
            args: [
              lowerExpr(args[0]!, env, ctx, mode, callsOut),
              lowerExpr(args[1]!, env, ctx, mode, callsOut),
            ],
          };
        }
        if (fnName === "Nat.sub" && args.length === 2) {
          return {
            kind: "Prim",
            op: "Nat.sub",
            args: [
              lowerExpr(args[0]!, env, ctx, mode, callsOut),
              lowerExpr(args[1]!, env, ctx, mode, callsOut),
            ],
          };
        }
        if (fnName === "Nat.show" && args.length === 1) {
          usesNatShow = true;
          return {
            kind: "Prim",
            op: "Nat.show",
            args: [lowerExpr(args[0]!, env, ctx, mode, callsOut)],
          };
        }
        if (fnName === "String.append" && args.length === 2) {
          usesStringAppend = true;
          return {
            kind: "Prim",
            op: "String.append",
            args: [
              lowerExpr(args[0]!, env, ctx, mode, callsOut),
              lowerExpr(args[1]!, env, ctx, mode, callsOut),
            ],
          };
        }
        const listElem = (typeTerm: LTerm): IrType => {
          const t = parseType(typeTerm, ctx);
          if (t.kind === "Adt" && layout.trees?.owned.has(t.name)) {
            throw new Bend2RattleUnsupportedError(ctx, "List of tree values is unsupported");
          }
          if (!isContainerElementType(t)) {
            throw new Bend2RattleUnsupportedError(ctx, `List element type '${t.kind}' unsupported`);
          }
          return t;
        };
        if (fnName === "List.length" && args.length === 3) {
          return {
            kind: "Prim",
            op: "List.length",
            elem: listElem(args[1]!),
            args: [lowerExpr(args[2]!, env, ctx, mode, callsOut)],
          };
        }
        if (fnName === "List.get" && args.length === 4) {
          const elem = listElem(args[1]!);
          listGetElems.add(elem.kind === "Adt" ? `Adt:${elem.name}` : elem.kind);
          return {
            kind: "Prim",
            op: "List.get",
            elem,
            args: [
              lowerExpr(args[2]!, env, ctx, mode, callsOut),
              lowerExpr(args[3]!, env, ctx, mode, callsOut),
            ],
          };
        }
        if (fnName === "List.head" && args.length === 3) {
          const elem = listElem(args[1]!);
          listGetElems.add(elem.kind === "Adt" ? `Adt:${elem.name}` : elem.kind);
          return {
            kind: "Prim",
            op: "List.head",
            elem,
            args: [lowerExpr(args[2]!, env, ctx, mode, callsOut)],
          };
        }
        if (fnName === "List.append" && args.length === 4) {
          const elem = listElem(args[1]!);
          usesListConstruction = true;
          return {
            kind: "Prim",
            op: "List.append",
            elem,
            args: [
              lowerExpr(args[2]!, env, ctx, mode, callsOut),
              lowerExpr(args[3]!, env, ctx, mode, callsOut),
            ],
          };
        }
        if (fnName === "List.is_empty" && args.length === 3) {
          const elem = listElem(args[1]!);
          return {
            kind: "Prim",
            op: "List.is_empty",
            elem,
            args: [lowerExpr(args[2]!, env, ctx, mode, callsOut)],
          };
        }
        if (fnName === "List.last" && args.length === 3) {
          const elemTy = args[1]!;
          const isStr =
            (elemTy.$ === "Ref" && elemTy.k === "String") ||
            (elemTy.$ === "ADT" && elemTy.k === "String");
          if (!isStr) {
            throw new Bend2RattleUnsupportedError(ctx, "List.last is only supported on String lists");
          }
          usesListLastStr = true;
          return {
            kind: "Prim",
            op: "List.last_str",
            args: [lowerExpr(args[2]!, env, ctx, mode, callsOut)],
          };
        }
        const predicate = stringListContains(fnName, bundle);
        if (predicate && args.length === 2) {
          if (predicate.$ !== "Ref" || predicate.k !== "String.eq") {
            throw new Bend2RattleUnsupportedError(ctx, "List.contains requires String.eq");
          }
          usesListContainsStr = true;
          return {
            kind: "Prim",
            op: "List.contains_str",
            args: [
              lowerExpr(args[0]!, env, ctx, mode, callsOut),
              lowerExpr(args[1]!, env, ctx, mode, callsOut),
            ],
          };
        }

        return lowerCall(fnName, args, env, ctx, mode, callsOut, head.b);
      }

      if (type?.kind === "Adt" && structural?.unionOf(type)) {
        throw new Bend2RattleUnsupportedError(ctx, `cannot call a function inside the value-dependent type ${type.name} as a host callback`);
      }
      throw new NeedsClosures(
        ctx,
        head.$ === "Var"
          ? "calls an abstract function parameter that was not specialized; instantiate the function or law at concrete functions"
          : `calls an indirect function expression ('${head.$}') that cannot be specialized; bind it to a concrete function or defunctionalize it into a datatype`,
      );
    }

    if (term.$ === "Lam") {
      throw new NeedsClosures(ctx, "lambda without a known function type");
    }
    if (term.$ === "Hol") {
      throw new Bend2RattleUnsupportedError(ctx, `hole '?${term.k}' is forbidden`);
    }
    if (term.$ === "Rwt") {
      throw new Bend2RattleUnsupportedError(ctx, "rewrite term in runtime expression is unsupported");
    }
    throw new Bend2RattleUnsupportedError(ctx, `unsupported expression AST node '${term.$}'`);
  };

  const lowerCall = (
    fnName: string, args: readonly LTerm[], env: Map<number, string>, ctx: string, mode: "runtime" | "law",
    callsOut: Set<string>, bang?: boolean,
  ): IrExpr => {
    const sig = sigByFullName.get(fnName);
    if (!sig) {
      throw new Bend2RattleUnsupportedError(ctx, `unsupported function call '${fnName}' (arity ${args.length})`);
    }
    const nTypes = sig.typeParams?.length ?? 0;
    const typeArgs = nTypes ? args.slice(0, nTypes).map((a) => parseType(a, ctx)) : undefined;
    const valueArgs = nTypes ? args.slice(nTypes) : args;
    const tmap = typeMap(sig.typeParams, typeArgs);
    const paramTypes = sig.params.map((p) => instantiateType(p.type, tmap));
    const retType = instantiateType(sig.returnType, tmap);
    const isProof = proofs.get(fnName);
    const live = valueArgs.filter((_, n) => !isProof?.[n]);
    if (live.length !== sig.params.length) {
      throw new Bend2RattleUnsupportedError(
        ctx,
        `partial/over-application of '${sig.shortName}' (${live.length} vs ${sig.params.length} args)`,
      );
    }
    // The index can make a tagged argument empty. Reject that branch in
    // the caller's precondition; there is no Empty value to pass on.
    if (structural && live.some((arg, n) => {
      const type = arg.$ === "Var" && variableTypes.get(arg.i);
      return type && structural.unionOf(type) && isEmpty(paramTypes[n]!);
    })) {
      const value = structural.inhabitant(retType);
      if (value) return { kind: "Impossible", value, resultType: retType };
    }
    callsOut.add(sig.shortName);
    const frame = frames.get(fnName);
    const call = (position = -1, child?: IrExpr) => typed({
      kind: "Call", fn: sig.shortName,
      ...(typeArgs?.length && { typeArgs }),
      args: live.map((a, i) => i === position && child ? child : frame && i === live.length - 1 && a.$ === "Lam"
        ? lowerRest(frame, a, env, ctx, mode)
        : lowerExpr(a, env, ctx, mode, callsOut, paramTypes[i]!)),
      ...(bang && { bang: true }),
    }, retType);
    // Open a tagged child outside the recursive call. Both termination
    // checks can then see the subterm bound by the pattern.
    if (structural && fnName === ctx) {
      for (const [i, arg] of live.entries()) {
        const type = arg.$ === "Var" && variableTypes.get(arg.i);
        const union = type && structural.unionOf(type);
        const held = union && holds(union, paramTypes[i]!);
        if (union && held) {
          const value = lowerExpr(arg, env, ctx, mode, callsOut);
          return openUnion(value, union, held, retType, ctx, (child) => call(i, child));
        }
      }
    }
    return call();
  };

  const applyExtraArgs = (term: LTerm, extraArgs: LTerm[]): LTerm => {
    let cur = term;
    for (const a of extraArgs) {
      cur = { $: "App", f: cur, x: a };
    }
    return cur;
  };

  const lowerMatch = (
    matTerm: LTerm,
    scrut: IrExpr,
    extraArgs: LTerm[],
    env: Map<number, string>,
    ctx: string,
    mode: "runtime" | "law",
    callsOut: Set<string>,
    expected?: IrType,
  ): IrExpr => {
    if (structural) return lowerStructuralMatch(matTerm, scrut, env, ctx, mode, callsOut, expected);
    const { branches, fallback } = flattenMatchChain(matTerm);
    const arms: { pattern: IrPattern; body: IrExpr }[] = [];

    const lowerHandlerWithExtra = (
      handler: LTerm,
      arity: number,
      baseEnv: Map<number, string>,
    ): { binds: string[]; body: IrExpr } => {
      const { binds, body } = peelLambdas(handler, arity);
      if (binds.length !== arity) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `match handler expected ${arity} lambda binders, got ${binds.length}`,
        );
      }
      const armEnv = new Map(baseEnv);
      const bindNames: string[] = [];
      for (const b of binds) {
        const rn = localName(b.name, armEnv);
        armEnv.set(b.i, rn);
        bindNames.push(rn);
      }
      let innerBody = body;
      if (extraArgs.length > 0) {
        const extra = peelLambdas(innerBody, extraArgs.length);
        if (extra.binds.length === extraArgs.length && extraArgs.every((a) => a.$ === "Var")) {
          for (let j = 0; j < extraArgs.length; j++) {
            const v = extraArgs[j] as Extract<LTerm, { $: "Var" }>;
            armEnv.set(extra.binds[j]!.i, env.get(v.i) ?? toSnakeIdent(v.k));
          }
          innerBody = extra.body;
        } else {
          innerBody = applyExtraArgs(innerBody, extraArgs);
        }
      }
      return {
        binds: bindNames,
        body: lowerExpr(innerBody, armEnv, ctx, mode, callsOut, expected),
      };
    };

    for (const br of branches) {
      if (br.ctorKey === "True") {
        const { body } = lowerHandlerWithExtra(br.handler, 0, env);
        arms.push({ pattern: { kind: "Bool", value: true }, body });
      } else if (br.ctorKey === "False") {
        const { body } = lowerHandlerWithExtra(br.handler, 0, env);
        arms.push({ pattern: { kind: "Bool", value: false }, body });
      } else if (br.ctorKey === "None") {
        const { body } = lowerHandlerWithExtra(br.handler, 0, env);
        arms.push({ pattern: { kind: "None" }, body });
      } else if (br.ctorKey === "Some") {
        const { binds, body } = lowerHandlerWithExtra(br.handler, 1, env);
        arms.push({ pattern: { kind: "Some", bind: binds[0]! }, body });
      } else if (br.ctorKey === "Nil") {
        const { body } = lowerHandlerWithExtra(br.handler, 0, env);
        arms.push({ pattern: { kind: "ListNil" }, body });
      } else if (br.ctorKey === "Con") {
        const { binds, body } = lowerHandlerWithExtra(br.handler, 2, env);
        arms.push({ pattern: { kind: "ListCons", head: binds[0]!, tail: binds[1]! }, body });
      } else if (br.ctorKey === "Zero") {
        const { body } = lowerHandlerWithExtra(br.handler, 0, env);
        arms.push({ pattern: { kind: "NatZero" }, body });
      } else if (br.ctorKey === "Succ") {
        const { binds, body } = lowerHandlerWithExtra(br.handler, 1, env);
        arms.push({ pattern: { kind: "NatSucc", bind: binds[0]! }, body });
      } else {
        const u = ctorToAdt.get(br.ctorKey);
        if (!u) {
          throw new Bend2RattleUnsupportedError(ctx, `match on unsupported constructor '${br.ctorKey}'`);
        }
        const { binds, body } = lowerHandlerWithExtra(br.handler, u.ctor.fields.length, env);
        arms.push({
          pattern: { kind: "Ctor", adt: u.adt.shortName, ctor: u.ctor.shortName, binds },
          body,
        });
      }
    }

    if (fallback.$ === "Lam") {
      const armEnv = new Map(env);
      const bindName = localName(fallback.k, armEnv);
      armEnv.set(fallback.i, bindName);
      let innerBody = fallback.f;
      if (extraArgs.length > 0) {
        const extra = peelLambdas(innerBody, extraArgs.length);
        if (extra.binds.length === extraArgs.length && extraArgs.every((a) => a.$ === "Var")) {
          for (let j = 0; j < extraArgs.length; j++) {
            const v = extraArgs[j] as Extract<LTerm, { $: "Var" }>;
            armEnv.set(extra.binds[j]!.i, env.get(v.i) ?? toSnakeIdent(v.k));
          }
          innerBody = extra.body;
        } else {
          innerBody = applyExtraArgs(innerBody, extraArgs);
        }
      }
      arms.push({
        pattern: { kind: "Wildcard", bind: bindName },
        body: lowerExpr(innerBody, armEnv, ctx, mode, callsOut, expected),
      });
    } else if (fallback.$ !== "Efq") {
      throw new Bend2RattleUnsupportedError(ctx, `unsupported match fallback node '${fallback.$}'`);
    }

    return { kind: "Match", scrutinee: scrut, arms };
  };

  const missingPatterns = (type: IrType, covered: readonly string[]): IrPattern[] => {
    if (type.kind === "Bool") return [true, false].filter((v) => !covered.includes(v ? "True" : "False")).map((value) => ({ kind: "Bool", value }));
    if (type.kind === "Nat") {
      return [...(covered.includes("Zero") ? [] : [{ kind: "NatZero" } as const]),
        ...(covered.some((c) => c !== "Zero") ? [] : [{ kind: "NatSucc", bind: "b2r_unused" } as const])];
    }
    if (type.kind !== "Adt") return [];
    return structural!.adtByName.get(type.name)!.ctors.filter((c) => !covered.includes(c.fullName)).map((c) =>
      ({ kind: "Ctor", adt: type.name, ctor: c.shortName, binds: c.fields.map((_, n) => `b2r_unused${n}`) }));
  };

  // The specializer has pushed every extra argument into the branches.
  const lowerStructuralMatch = (
    match: LTerm, value: IrExpr, env: Map<number, string>,
    ctx: string, mode: "runtime" | "law", callsOut: Set<string>, expected: IrType | undefined,
  ): IrExpr => {
    const { branches, fallback } = flattenMatchChain(match);
    const type = typeOf(value, ctx);
    const union = structural!.unionOf(type);
    if (union && (branches.length > 0 || fallback.$ === "Efq")) {
      return openUnion(value, union, structural!.choose(union, match, ctx), expected, ctx, (held) =>
        lowerStructuralMatch(match, held, env, ctx, mode, callsOut, expected));
    }
    if (isEmpty(type) && (branches.length > 0 || fallback.$ === "Efq")) return emptyMatch(value, expected, ctx);
    const branch = (handler: LTerm, fields: readonly (IrType | null)[], build: (binds: string[]) => IrPattern) => {
      const { binds, body } = peelLambdas(handler, fields.length);
      if (binds.length !== fields.length) {
        throw new Bend2RattleUnsupportedError(ctx, `match branch binds ${binds.length} of ${fields.length} fields`);
      }
      const inner = new Map(env);
      const live: string[] = [];
      for (const [n, b] of binds.entries()) {
        const field = fields[n];
        if (!field) continue;
        const name = localName(b.name, inner);
        inner.set(b.i, name);
        variableTypes.set(b.i, field);
        live.push(name);
      }
      return { pattern: build(live), body: lowerExpr(body, inner, ctx, mode, callsOut, expected) };
    };
    if (type.kind === "Char" || type.kind === "U32" || type.kind === "F32") {
      const only = branches[0];
      if (branches.length !== 1 || !only || only.ctorKey !== "Chr") {
        throw new Bend2RattleUnsupportedError(ctx, `match on the bits of a ${type.kind}`);
      }
      const { pattern, body } = branch(only.handler, [{ kind: "U32" }], ([bind]) => ({ kind: "Wildcard", bind: bind! }));
      const name = (pattern as { bind: string }).bind;
      return { kind: "Let", bindings: [{ name, value: typed({ ...value }, { kind: "U32" }) }], body };
    }
    return named(value, ctx, (scrutinee) => {
      const arms = branches.map(({ ctorKey, handler }) => {
        if (type.kind === "Bool") return branch(handler, [], () => ({ kind: "Bool", value: ctorKey === "True" }));
        if (type.kind === "Nat") {
          return ctorKey === "Zero" ? branch(handler, [], () => ({ kind: "NatZero" }))
            : branch(handler, [{ kind: "Nat" }], ([bind]) => ({ kind: "NatSucc", bind: bind! }));
        }
        const { adt, ctor } = structural!.ctor(type, ctorKey, ctx);
        const tmap = type.kind === "Adt" && adt.typeParams?.length && type.typeArgs ? typeMap(adt.typeParams, type.typeArgs) : new Map<string, IrType>();
        let next = 0;
        const fields = ctor.erased.map((gone) => (gone ? null : instantiateType(ctor.fields[next++]!.type, tmap)));
        return branch(handler, fields, (binds) => ({ kind: "Ctor", adt: adt.shortName, ctor: ctor.shortName, binds }));
      });
      if (fallback.$ === "Lam") {
        const inner = new Map(env);
        const bind = localName(fallback.k, inner);
        inner.set(fallback.i, bind);
        variableTypes.set(fallback.i, type);
        const body = lowerExpr(fallback.f, inner, ctx, mode, callsOut, expected);
        // A match with no constructor pattern only names its value.
        if (arms.length === 0) return { kind: "Let", bindings: [{ name: bind, value: scrutinee }], body };
        arms.push({ pattern: { kind: "Wildcard", bind }, body });
      } else if (fallback.$ !== "Efq") {
        throw new Bend2RattleUnsupportedError(ctx, `unsupported match fallback node '${fallback.$}'`);
      } else {
        // An index of the scrutinee's type can rule out some constructors.
        const missing = missingPatterns(type, branches.map((b) => b.ctorKey));
        if (missing.length > 0) {
          const resultType = expected ?? (arms[0] && typeOf(arms[0].body, ctx));
          const value = resultType && structural!.inhabitant(resultType);
          if (!resultType || !value) throw new Bend2RattleUnsupportedError(ctx, "match whose impossible branch has no known type");
          for (const pattern of missing) arms.push({ pattern, body: { kind: "Impossible", value, resultType } });
        }
      }
      return { kind: "Match", scrutinee, arms };
    });
  };

  const lowerStructuralBody = (term: LTerm, fullName: string, params: IrParam[], callsOut: Set<string>, result: IrType, under?: number): IrExpr => {
    const env = new Map<number, string>();
    let body = term;
    let next = 0;
    for (const isProof of proofs.get(fullName) ?? []) {
      if (body.$ !== "Lam") throw new Bend2RattleUnsupportedError(fullName, "missing parameter binder");
      if (!isProof) {
        const param = params[next++]!;
        env.set(body.i, param.rustName);
        variableTypes.set(body.i, param.type);
      }
      body = body.f;
    }
    if (under !== undefined) {
      const param = params[next]!;
      env.set(under, param.rustName);
      variableTypes.set(under, param.type);
    }
    return lowerExpr(body, env, fullName, "runtime", callsOut, result);
  };

  const lowerDefBody = (
    bodyTerm: LTerm,
    params: IrParam[],
    ctx: string,
    callsOut: Set<string>,
    returnType: IrType,
  ): IrExpr => {
    const env = new Map<number, string>();
    let cur = bodyTerm;
    let pIdx = 0;
    while (pIdx < params.length && cur.$ === "Lam") {
      env.set(cur.i, params[pIdx]!.rustName);
      cur = cur.f;
      pIdx++;
    }
    if (pIdx < params.length && cur.$ === "Mat") {
      const scrutParam = params[pIdx]!;
      const remainingParams = params.slice(pIdx + 1);
      const synthVars: LTerm[] = remainingParams.map((p, idx) => {
        const syntheticId = -1000 - idx;
        env.set(syntheticId, p.rustName);
        return { $: "Var", k: p.rustName, i: syntheticId };
      });
      return lowerMatch(
        cur,
        { kind: "Var", name: scrutParam.rustName },
        synthVars,
        env,
        ctx,
        "runtime",
        callsOut,
        returnType,
      );
    }
    if (pIdx !== params.length) {
      throw new Bend2RattleUnsupportedError(
        ctx,
        `expected ${params.length} parameter binders in body, found ${pIdx} before '${cur.$}'`,
      );
    }
    return lowerExpr(cur, env, ctx, "runtime", callsOut, returnType);
  };

  const defs: IrDef[] = [];
  const defByName = new Map<string, IrDef>();

  for (const definition of prepared.definitions) {
    const { name: fullName, body: loweredV, frame } = definition;
    if (closures) prepared.scope(definition);
    const sig = sigByFullName.get(fullName)!;
    const calls = new Set<string>();
    if (structural) variableTypes.clear();
    const body: IrExpr = structural
      ? lowerStructuralBody(loweredV, fullName, sig.params, calls, sig.returnType, frame?.under.i)
      : lowerDefBody(loweredV, sig.params, sig.shortName, calls, sig.returnType);
    const def: IrDef = {
      fullName,
      shortName: sig.shortName,
      rustName: sig.rustName,
      anttName: sig.anttName,
      ...(sig.typeParams?.length && { typeParams: sig.typeParams }),
      params: sig.params,
      returnType: sig.returnType,
      body,
      calls,
      recursive: false,
    };
    if (structural && !def.typeParams?.length) {
      // A call-free, non-strict let chain ending in a scalar literal is
      // constant. Do not generate an overflow precondition for dead arithmetic.
      if (calls.size === 0 && body.kind === "Let") {
        let value: IrExpr = body;
        while (value.kind === "Let" && !value.strict) value = value.body;
        if (value.kind === "NatLit" || value.kind === "U32Lit" || value.kind === "BoolLit" || value.kind === "F32Lit") {
          def.body = value;
        }
      }
      for (const part of proofParts(def, structural.names)) {
        defs.push(part);
        defByName.set(part.shortName, part);
      }
    }
    defs.push(def);
    defByName.set(def.shortName, def);
    joinDefs.add(def.shortName);
  }
  const generated = (shortName: string, params: IrParam[], returnType: IrType, body: IrExpr, calls: Set<string>): IrDef => {
    const def = { fullName: shortName, shortName, ...structural!.names.fn(shortName, shortName), params, returnType, body, calls, recursive: false };
    defs.push(def);
    defByName.set(shortName, def);
    return def;
  };
  const entry = ({ adt, step, arms, calls }: Branches, rest?: Rest) => {
    const name = rest?.resume ?? adt.given!.start!;
    if (!arms.length) throw new Bend2RattleUnsupportedError(name, "IO continuation has no reachable frame");
    const params = [param("next", nextParam, { kind: "Adt", name: adt.shortName })];
    if (rest) params.push(param("answer", answerParam, rest.answer));
    return generated(name, params, step, { kind: "Match", scrutinee: { kind: "Var", name: nextParam }, arms }, calls);
  };
  let continueAction: string | undefined;
  const returns = new Map<Rest, string>();
  const returnCase = (frame: Rest, step: string) => {
    const known = returns.get(frame);
    if (known) return known;
    const types = structural!;
    continueAction ??= types.names.generated("frame return", CONTINUE);
    const ctor = types.claim(`Continue${frame.suffix}`);
    const value = { name: "value", rustName: "value", type: frame.answer };
    types.adtByName.get(step)!.ctors.push({
      fullName: continueAction, shortName: ctor,
      fields: [value, { name: "next", rustName: "next", type: { kind: "Adt", name: frame.adt.shortName } }],
    });
    requests.set(step, [...(requests.get(step) ?? []), { ctor, action: continueAction, answer: frame.answer, resume: frame.resume }]);
    byCtor.set(ctor, { action: continueAction, label: `Continue${typeName(frame.answer)}In`, params: [value], answer: frame.answer });
    returns.set(frame, ctor);
    return ctor;
  };
  const isUnsafe = (def: IrDef): boolean => {
    const tld = book.tlds[prepared.source(def.fullName)];
    return tld?.$ === "Def" && tld.u === true;
  };
  const noDescent = (def: IrDef): string =>
    isUnsafe(def)
      ? "marked @unsafe in Bend; no parameter or lexicographic order decreases in every recursive call, so rewrite it to recurse on a smaller argument without @unsafe"
      : "no parameter or lexicographic order decreases in every recursive call; rewrite the recursion on a strictly shrinking argument";
  const resuming = new Map<string, Rest>();
  if (closures && structural) {
    const outside = new Set<string>();
    const input = (type: IrType): void => {
      if (type.kind !== "Adt" || outside.has(type.name)) return;
      outside.add(type.name);
      const adt = structural.adtByName.get(type.name)!;
      if (adt.given) input(adt.given.answer);
      else for (const c of adt.ctors) for (const f of c.fields) input(f.type);
    };
    for (const def of defs) {
      if (prepared.entries.has(def.fullName)) for (const p of def.params) input(p.type);
      if (def.calls.has(def.shortName) && decreasingParameter(def) === undefined) {
        throw new Bend2RattleUnsupportedError(def.shortName, noDescent(def));
      }
    }
    for (const rs of requests.values()) for (const r of rs) input(r.answer);
    const hosts = new Map<string, IrAdt>();
    const hostRequest = (adt: IrAdt): Request => {
      const action = adt.shortName;
      const { params, answer } = adt.given!;
      return { action, label: `Call${action}`, answer, params: [
        { name: "f", type: { kind: "Adt", name: action } }, ...params.map((type, i) => ({ name: `x${i}`, type })),
      ] };
    };
    const results = new Map(prepared.definitions.map((d) => [structural.names.sourceName(d.name), splitAll(d.type).ret]));
    for (const [name, { adt, arms, calls, step, args }] of applications) {
      const given = adt.given!;
      const type: IrType = { kind: "Adt", name };
      const fn = dispatcher(adt);
      const params = [param("fn", fnParam, type), ...args];
      const result = splitAll(structural.arrows(structural.functionTypes.get(name)!)).ret;
      results.set(fn, result);
      const shown = structural.shown(step);
      if (shown) {
        generated(fn, params, step, shown, new Set());
        continue;
      }
      if (!arms.length && !given.io) {
        hosts.set(fn, adt);
        continue;
      }
      if (outside.has(name) || !arms.length) {
        const ctor = adt.ctors[0]!.shortName;
        const handle: IrExpr = { kind: "Ctor", adt: name, ctor, args: [{ kind: "Var", name: idParam }] };
        const inputs = [handle, ...args.map((p) => ({ kind: "Var", name: p.rustName } as const))];
        let body: IrExpr;
        if (given.io && step.kind === "Adt") {
          body = request(hostRequest(adt), step, (rest) => capture(rest, {
            kind: "Ctor", adt: step.name, ctor: structural.adtByName.get(step.name)!.ctors[0]!.shortName,
            args: [{ kind: "Var", name: answerParam }],
          }, new Map()), () => inputs);
        } else {
          const host = structural.names.generated(`host ${name}`, `host.${name}`);
          hosts.set(host, adt);
          calls.add(host);
          body = { kind: "Call", fn: host, args: inputs };
        }
        arms.unshift({
          pattern: { kind: "Ctor", adt: name, ctor, binds: [idParam] }, body,
        });
      } else {
        adt.ctors.shift();
        adt.handle = false;
      }
      generated(fn, params, step, { kind: "Match", scrutinee: { kind: "Var", name: fnParam }, arms }, calls);
    }

    // A caller with work left lends its stack to a copy of the callee.
    // As for IO, tail calls keep the same stack and returns pop one frame.
    const { waiting, cycles } = waitingCalls(defByName, hosts, new Set([...applications.values()].map((a) => dispatcher(a.adt))));
    for (const rest of rests.values()) {
      if ([...rest.calls].some((fn) => waiting.has(fn))) {
        resuming.set(entry(rest, rest).shortName, rest);
      }
    }
    const originals = new Map(defs.map((d) => [d.shortName, { ...d }]));
    const workers = new Map<string, IrDef>();
    const answers = new Map<string, IrType>();
    for (const def of defs) {
      const name = def.shortName;
      const frame = frames.get(name);
      const original = workers.get(name) ?? originals.get(name);
      const resume = resuming.get(name);
      if (!original || (!resume && !waiting.has(original.shortName))) continue;
      const result = results.get(original.shortName);
      const suspended = resume || (result && structural.program(result))
        || (original.returnType.kind === "Adt" && structural.adtByName.get(original.returnType.name)?.fullName === "IO.OP");
      const step = frame?.step ?? (suspended ? original.returnType : result && structural.step({ $: "App", f: { $: "Ref", k: "IO" }, x: result }, name));
      if (step?.kind !== "Adt") throw new Bend2RattleUnsupportedError(name, "unknown callback step");
      def.returnType = step;
      const stack: IrExpr = { kind: "Var", name: stackParam };
      const finish = (value: IrExpr): IrExpr => suspended ? value : frame ? { kind: "Call", fn: frame.resume, args: [stack, value] }
        : { kind: "Ctor", adt: step.name, ctor: structural.adtByName.get(step.name)!.ctors[0]!.shortName, args: [value] };
      def.body = sequenceCalls({ ...original, params: def.params }, {
        adts: structural.adtByName, waiting, step, typeOf: (e) => typeOf(e, name),
        impossible: () => {
          const value = structural.inhabitant(step);
          if (!value) throw new Bend2RattleUnsupportedError(name, "no witness for an impossible step");
          return { kind: "Impossible", value, resultType: step };
        },
        finish,
        call: (fn, args, env, then, bang) => {
          const save = (rest: Rest): IrExpr => {
            const bind = locals.claim(`b2r_reply${answers.size}`);
            answers.set(bind, rest.answer);
            const value = typed({ kind: "Var", name: bind }, rest.answer);
            const body = (then ?? finish)(value);
            const scope = new Map([...env, ...answers]);
            scope.delete(bind);
            // This is the incoming answer, not the previous resume's argument.
            scope.delete(answerParam);
            return capture(rest, { kind: "Let", bindings: [{ name: bind, value: { kind: "Var", name: answerParam } }], body }, scope);
          };
          const host = hosts.get(fn);
          if (host?.given) {
            if (bang) lostMarks.add(fn);
            return request(hostRequest(host), step, save, () => args);
          }
          // A dispatcher and a function it calls cannot recurse together.
          // The host already has the answer: the function to apply next.
          const enter = (target: string, values: IrExpr[]): IrExpr => {
            if (!cycles.get(fn)?.includes(original.shortName) || original.shortName === fn) return { kind: "Call", fn: target, args: values, ...(bang && { bang }) };
            // The host starts the function instead.
            if (bang) lostMarks.add(fn);
            const [first, ...others] = defByName.get(target)!.params;
            if (first?.type.kind !== "Adt") throw new Bend2RattleUnsupportedError(name, "missing function to resume");
            const answerName = first.type.name;
            continueAction ??= structural.names.generated("frame return", CONTINUE);
            return request({ action: continueAction, label: `Continue${answerName}In`, params: [first], answer: first.type },
              step, (rest) => {
                const scope = new Map(others.map((p) => [p.rustName, p.type]));
                const args = [answerParam, ...scope.keys()].map((name) => ({ kind: "Var", name } as const));
                const state = capture(rest, { kind: "Call", fn: target, args }, scope);
                return { ...state, args: values.slice(1) };
              }, () => [values[0]!]);
          };
          // An IO worker already passes its stack in the call itself.
          if (!then && (!frame || suspended)) return enter(fn, args);
          const callee = originals.get(fn);
          const answer = results.get(fn);
          if (!callee || !answer) throw new Bend2RattleUnsupportedError(name, `unknown callback result of ${fn}`);
          if (structural.program(answer)) throw new Bend2RattleUnsupportedError(name, "nested application of a suspended IO step");
          const rest = restFor("Frames", step, callee.returnType);
          const worker = structural.names.generated(`callback worker ${fn} ${rest.result}`, `${fn}.into.${rest.result}`);
          if (!workers.has(worker)) {
            workers.set(worker, callee);
            frames.set(worker, rest);
            generated(worker, [...callee.params, param("stack", stackParam, { kind: "Adt", name: rest.adt.shortName })], step, callee.body, new Set());
          }
          return enter(worker, [...args, then ? save(rest) : stack]);
        },
      });
      // A callback may add another arm to the very continuation it runs in.
      if (resume && def.body.kind === "Match") {
        resume.arms.splice(0, def.body.arms.length, ...def.body.arms);
        def.body.arms = resume.arms;
      }
    }
    // A stored program owns its steps. Forward each request with the caller's
    // stack, and pop that stack only when the program emits its answer.
    const forwards = [...pendingIO].map(([fn, { source, frame }]) => {
      frames.set(fn, frame);
      const arms: Rest["arms"] = [];
      const stackType: IrType = { kind: "Adt", name: frame.adt.shortName };
      const input = locals.claim("b2r_step");
      generated(fn, [param("step", input, { kind: "Adt", name: source.shortName }), param("stack", stackParam, stackType)],
        frame.step, { kind: "Match", scrutinee: { kind: "Var", name: input }, arms }, new Set());
      return { fn, source, frame, arms, stackType };
    });
    // Closing a cycle below can add a return case. A forwarder must
    // cover that case too, even for a return through a different stack.
    for (const frame of new Set(frames.values())) {
      const step = frame.step;
      if (step.kind === "Adt" && forwards.some((f) => f.source.shortName === step.name)) returnCase(frame, step.name);
    }
    // Forwarding from one result type can add a request to another.
    while (forwards.some(({ arms, source }) => arms.length < source.ctors.length)) {
      for (const { fn, source, frame, arms, stackType } of forwards) {
        const step = frame.step;
        if (step.kind !== "Adt") throw new Bend2RattleUnsupportedError(fn, "missing IO step");
        const target = structural.adtByName.get(step.name)!;
        const stack: IrExpr = { kind: "Var", name: stackParam };
        for (const c of source.ctors.slice(arms.length)) {
          const binds = c.fields.map((f) => locals.claim(f.rustName));
          const args: IrExpr[] = binds.map((name) => ({ kind: "Var", name }));
          let body: IrExpr;
          if (c.fullName === "Emit") {
            body = { kind: "Call", fn: frame.resume, args: [stack, ...args] };
          } else if (c.fullName === "Exit" || c.fullName === "Halt") {
            const ctor = target.ctors.find((t) => t.fullName === c.fullName)!;
            body = { kind: "Ctor", adt: step.name, ctor: ctor.shortName, args };
          } else {
            const action = byCtor.get(c.shortName);
            const next = c.fields.at(-1)?.type;
            const rest = next?.kind === "Adt" && rests.get(next.name);
            if (!action || !rest) throw new Bend2RattleUnsupportedError(fn, "unknown IO continuation");
            const scope = new Map([[stackParam, stackType], [binds.at(-1)!, next]]);
            const resume: IrExpr = { kind: "Call", fn: rest.resume, args: [args.pop()!, { kind: "Var", name: answerParam }] };
            body = request(action, step, (after) => capture(after, { kind: "Call", fn, args: [resume, stack] }, scope), () => args);
          }
          arms.push({ pattern: { kind: "Ctor", adt: source.shortName, ctor: c.shortName, binds }, body });
        }
      }
    }
  }
  for (const rest of rests.values()) if (!resuming.has(rest.resume)) entry(rest, rest);
  for (const start of starts.values()) entry(start);
  if (closures) {
    for (const def of defs) {
      def.calls = new Set();
      mentions(def.body, (e) => {
        if (e.kind === "Call") def.calls.add(e.fn);
        return false;
      });
      for (const fn of def.calls) if (!defByName.has(fn) && !literals?.defines(fn)) throw new Bend2RattleUnsupportedError(def.shortName, `unresolved callback ${fn}`);
    }
  }

  const groups = () => components(defByName.keys(), (name) => [...defByName.get(name)!.calls].filter((c) => defByName.has(c)));
  // Popping a frame can start another descent. Break only those cycles,
  // leaving a pop that just goes on to the frame below as structural recursion.
  if (frames.size && structural) {
    for (const group of groups()) {
      if (group.length === 1) continue;
      for (const frame of new Set(frames.values())) {
        const resume = frame.resume;
        if (!group.includes(resume) || frame.step.kind !== "Adt") continue;
        const step = frame.step.name;
        const ctor = returnCase(frame, step);
        for (const member of group) {
          const def = defByName.get(member)!;
          if (member !== resume && def.calls.has(resume)) deferReturns(def, resume, step, ctor);
        }
      }
    }
  }
  // A join shared across branches before a recursive IO call can form a cycle
  // with its caller. Defer entry to the join through a continue step.
  if (structural && joinDefs.size) {
    for (;;) {
      const cycle = groups().find((group) => group.length > 1 && group.some((n) => joinDefs.has(n)));
      if (!cycle) break;
      const joinName = cycle.find((n) => joinDefs.has(n))!;
      const joinDef = defByName.get(joinName)!;
      if (joinDef.returnType.kind !== "Adt") break;
      const step = joinDef.returnType;
      const [first, ...others] = joinDef.params;
      const valueParam = first ?? { name: "unit", rustName: "unit", type: { kind: "Nat" as const } };
      continueAction ??= structural.names.generated("frame return", CONTINUE);
      const action = { action: continueAction, label: `Continue${typeName(valueParam.type)}In`, params: [valueParam], answer: valueParam.type };
      const scope = new Map(others.map((p) => [p.rustName, p.type]));
      const callArgs: IrExpr[] = first
        ? [answerParam, ...scope.keys()].map((name) => ({ kind: "Var", name }))
        : [];
      const rest = restFor("After", step, valueParam.type);
      const state = capture(rest, { kind: "Call", fn: joinName, args: callArgs }, scope);
      rest.calls.add(joinName);
      const deferred = (args: readonly IrExpr[]): IrExpr =>
        request(action, step, () => ({ ...state, args: first ? args.slice(1) : [] }), () => [first ? args[0]! : { kind: "NatLit", value: 0n }]);
      for (const member of cycle) {
        if (member === joinName) continue;
        const def = defByName.get(member)!;
        if (!def.calls.has(joinName)) continue;
        const rewrite = (e: IrExpr): IrExpr => {
          switch (e.kind) {
            case "Let": return { ...e, body: rewrite(e.body) };
            case "If": return { ...e, thenBranch: rewrite(e.thenBranch), elseBranch: rewrite(e.elseBranch) };
            case "Match": return { ...e, arms: e.arms.map((a) => ({ ...a, body: rewrite(a.body) })) };
            case "Call": return e.fn === joinName ? deferred(e.args) : e;
            default: return e;
          }
        };
        def.body = rewrite(def.body);
        if (mentions(def.body, (e) => e.kind === "Call" && e.fn === joinName)) {
          throw new Bend2RattleUnsupportedError(def.shortName, "IO join called inside another expression");
        }
        def.calls.delete(joinName);
      }
      if (!defByName.has(rest.resume)) entry(rest, rest);
    }
  }
  for (const def of structural?.conversions.values() ?? []) {
    if (seenRust.has(def.rustName) || seenAntt.has(def.anttName)) throw new Bend2RattleUnsupportedError(def.shortName, "conversion name collision");
    seenRust.add(def.rustName);
    seenAntt.add(def.anttName);
    defs.push(def);
    defByName.set(def.shortName, def);
    joinDefs.add(def.shortName);
  }

  // A group of one recurses only if it calls itself.
  let recursiveGroups = groups()
    .filter((group) => group.length > 1 || defByName.get(group[0]!)!.calls.has(group[0]!));
  if ((frames.size || closures) && recursiveGroups.some((group) => group.length > 1)) {
    throw new Bend2RattleUnsupportedError("IO", "mutually recursive calls remain after returning through frames");
  }
  for (const member of recursiveGroups.flat()) {
    const def = defByName.get(member)!;
    if (def.params.length === 0) {
      throw new Bend2RattleUnsupportedError(
        member,
        isUnsafe(def)
          ? "marked @unsafe in Bend; it recurses with no argument that gets smaller on each call, so add a decreasing parameter (such as fuel or a datatype) without @unsafe"
          : "recursive functions must take their structurally decreasing argument first",
      );
    }
    def.recursive = true;
  }

  const predicates: IrPredicate[] = [];
  const predByFullName = new Map<string, IrPredicate>();
  const lowerPredBody = (
    term: LTerm,
    env: Map<number, string>,
    ctx: string,
    callsOut: Set<string>,
    predCalls: Set<string>,
  ): IrProp => {
    if (term.$ === "Ann") return lowerPredBody(term.x, env, ctx, callsOut, predCalls);
    if (term.$ === "Let") {
      const bindings = term;
      return lowerPredBody(freeVariables(bindings.f, (i) => bindings.v[bindings.i.indexOf(i)]), env, ctx, callsOut, predCalls);
    }
    if (term.$ === "App") {
      if (term.f.$ === "Lam") return lowerPredBody(substitute(term.f.f, term.f.i, term.x), env, ctx, callsOut, predCalls);
      const { head, args } = unapply(term);
      if (head.$ === "Mat") {
        if (args.length < 1) throw new Bend2RattleUnsupportedError(ctx, "match without scrutinee");
        const scrut = lowerExpr(args[0]!, env, ctx, "law", callsOut);
        const type = typeOf(scrut, ctx);
        const extra = args.slice(1);
        const { branches, fallback } = flattenMatchChain(head);
        const branch = (handler: LTerm, fields: readonly (IrType | null)[], build: (binds: string[]) => IrPattern) => {
          const { binds, body } = peelLambdas(handler, fields.length);
          const inner = new Map(env);
          const live: string[] = [];
          for (const [n, b] of binds.entries()) {
            const field = fields[n];
            if (!field) continue;
            const name = localName(b.name, inner);
            inner.set(b.i, name);
            variableTypes.set(b.i, field);
            live.push(name);
          }
          return { pattern: build(live), body: lowerPredBody(applyExtraArgs(body, extra), inner, ctx, callsOut, predCalls) };
        };
        const arms = branches.map(({ ctorKey, handler }) => {
          if (type.kind === "Bool") return branch(handler, [], () => ({ kind: "Bool", value: ctorKey === "True" }));
          if (type.kind === "Nat") {
            return ctorKey === "Zero" ? branch(handler, [], () => ({ kind: "NatZero" }))
              : branch(handler, [{ kind: "Nat" }], ([bind]) => ({ kind: "NatSucc", bind: bind! }));
          }
          const { adt, ctor } = structural!.ctor(type, ctorKey, ctx);
          const tmap = type.kind === "Adt" && adt.typeParams?.length && type.typeArgs ? typeMap(adt.typeParams, type.typeArgs) : new Map<string, IrType>();
          let next = 0;
          const fields = ctor.erased.map((gone) => (gone ? null : instantiateType(ctor.fields[next++]!.type, tmap)));
          return branch(handler, fields, (binds) => ({ kind: "Ctor", adt: adt.shortName, ctor: ctor.shortName, binds }));
        });
        if (fallback.$ === "Lam") {
          const inner = new Map(env);
          const bind = localName(fallback.k, inner);
          inner.set(fallback.i, bind);
          variableTypes.set(fallback.i, type);
          arms.push({ pattern: { kind: "Wildcard", bind }, body: lowerPredBody(applyExtraArgs(fallback.f, extra), inner, ctx, callsOut, predCalls) });
        } else if (fallback.$ !== "Efq") {
          throw new Bend2RattleUnsupportedError(ctx, `unsupported predicate match fallback '${fallback.$}'`);
        }
        return { kind: "PredMatch", scrutinee: scrut, arms };
      }
    }
    return lowerProp(term, env, ctx, callsOut, predCalls);
  };
  const lowerPredicate = (fullName: string, ctx: string): IrPredicate => {
    const existing = predByFullName.get(fullName);
    if (existing) return existing;
    const tld = book.tlds[fullName];
    if (tld?.$ !== "Def" || !tld.v || !structural) {
      throw new Bend2RattleUnsupportedError(ctx, `cannot lower predicate '${fullName}'`);
    }
    const shortName = structural.names.sourceName(fullName);
    const local = structural.names.local(fullName);
    const anttName = structural.names.specs.name(JSON.stringify([fullName]), toAnttIdent(local));
    const predType = bend.term_lower(tld.T, 0);
    const { binders } = splitAll(predType);
    const seenParamNames = structural.names.locals([nextParam, answerParam]);
    const params: IrParam[] = binders.map((b, i) => ({
      name: b.name,
      rustName: seenParamNames.claim(b.name === "_" ? `arg${i}` : toSnakeIdent(b.name)),
      quant: b.q,
      type: parseType(b.typeTerm, `${shortName}(${b.name})`),
    }));
    const predCalls = new Set<string>();
    const pred: IrPredicate = {
      fullName,
      shortName,
      anttName,
      params,
      body: { kind: "True" },
      calls: predCalls,
      recursive: false,
    };
    predByFullName.set(fullName, pred);
    const savedVarTypes = new Map(variableTypes);
    const env = new Map<number, string>();
    const paramVars: Extract<LTerm, { $: "Var" }>[] = params.map((p, i) => {
      const id = (levels += 1000) + i;
      env.set(id, p.rustName);
      variableTypes.set(id, p.type);
      return { $: "Var", k: p.rustName, i: id };
    });
    prepared.scope({ name: fullName, type: predType, body: predType });
    const rawBody = prepared.normalize(paramVars.reduce<LTerm>((f, x) => ({ $: "App", f, x }), bend.term_lower(tld.v, 0)));
    const runtimeCalls = new Set<string>();
    try {
      pred.body = lowerPredBody(rawBody, env, shortName, runtimeCalls, predCalls);
    } catch (err) {
      predByFullName.delete(fullName);
      throw err;
    } finally {
      variableTypes.clear();
      for (const [k, v] of savedVarTypes) variableTypes.set(k, v);
    }
    pred.recursive = predCalls.has(shortName);
    predicates.push(pred);
    return pred;
  };
  const sayable = (type: IrType, equation: boolean, ctx: string): void => {
    const missing = bundle.lawsProved ? undefined : structural?.lacks(type, equation);
    if (missing) throw new Bend2RattleUnsupportedError(ctx, `Rattle does not have ${missing}, so the law would say less there; prove it in Bend first`);
  };
  const limitBuilder = structural ? new LawLimitBuilder(bundle, structural) : undefined;
  const nestedDomains: { binder: Extract<IrProp, { kind: "Exists" | "ForAll" }>; limits?: IrLimit[] }[] = [];
  let lawTypeParams: readonly string[] = [];
  const domain = (
    term: LTerm, binder: IrLawBinder, env: Map<number, string>, ctx: string, calls: Set<string>, reusable: boolean,
  ) => {
    const added = limitBuilder?.binderLimits(term, binder.name, binder.type, (idxTerm, local, expectedType) => {
      const merged = new Map(env);
      for (const [lvl, expr] of local) if (expr.kind === "Var") merged.set(lvl, expr.name);
      return lowerExpr(idxTerm, merged, `${ctx} index`, "law", calls, expectedType ?? { kind: "Nat" });
    }, ctx) ?? [];
    const checked = reusable ? limitBuilder?.checkedIndices(added) : undefined;
    const widened = structural?.widens(term, ctx, checked);
    if (widened) {
      throw new Bend2RattleUnsupportedError(ctx,
        `Rattle widens binder ${binder.name} by erasing ${widened}, so a true Bend law could become false there`);
    }
    sayable(binder.type, false, ctx);
    return added;
  };
  const lowerProp = (
    term: LTerm,
    env: Map<number, string>,
    ctx: string,
    callsOut: Set<string>,
    predCalls?: Set<string>,
  ): IrProp => {
    if (term.$ === "Ann") return lowerProp(term.x, env, ctx, callsOut, predCalls);
    if ((term.$ === "ADT" || term.$ === "Ref") && term.k === "Empty") return { kind: "False" };
    if ((term.$ === "ADT" || term.$ === "Ref") && term.k === "Unit") return { kind: "True" };
    if (term.$ === "All") {
      if (differs(term)) {
        const eq = lowerProp(term.A, env, ctx, callsOut, predCalls);
        if (eq.kind !== "Eq") throw new Bend2RattleUnsupportedError(ctx, "expected an equation before negation");
        return { ...eq, differs: true };
      }
      if (structural?.isProposition(term.A) || structural?.isPredicate(term.A)) {
        return {
          kind: "Implies",
          premise: lowerProp(term.A, env, ctx, callsOut, predCalls),
          body: lowerProp(term.B, env, ctx, callsOut, predCalls),
        };
      }
      if (structural && (structural.isProposition(term.B) || structural.isPredicate(term.B) || (term.B.$ === "ADT" && (term.B.k === "Empty" || term.B.k === "Unit")))) {
        const bType = parseType(term.A, `${ctx} binder ${term.k}`);
        const safeName = structural.names.locals([...env.values(), ...lawTypeParams]).claim(toAnttIdent(term.k));
        const inner = new Map(env).set(term.i, safeName);
        variableTypes.set(term.i, bType);
        const binder: IrProp = {
          kind: "ForAll",
          name: safeName,
          type: bType,
          body: lowerProp(term.B, inner, ctx, callsOut, predCalls),
        };
        nestedDomains.push({ binder, limits: domain(term.A, binder, env, `${ctx} binder ${term.k}`, callsOut, term.q.$ === "Many") });
        return binder;
      }
    }
    if (term.$ === "Eql") {
      const eqType = structural ? structural.resolve(term.T, ctx) : parseIrType(term.T, `${ctx} eq type`, kernelNamespace, knownAdts);
      sayable(eqType, true, ctx);
      const lhs = lowerExpr(term.a, env, ctx, "law", callsOut, eqType);
      const rhs = lowerExpr(term.b, env, ctx, "law", callsOut, eqType);
      return { kind: "Eq", lhs, rhs, eqType };
    }
    if (term.$ === "App") {
      const { head, args } = unapply(term);
      if (head.$ === "Ref" && head.k === "Or" && args.length === 2) {
        return {
          kind: "Or",
          left: lowerProp(args[0]!, env, ctx, callsOut, predCalls),
          right: lowerProp(args[1]!, env, ctx, callsOut, predCalls),
        };
      }
      if (head.$ === "Ref" && head.k === "Pair" && args.length === 2) {
        return {
          kind: "And",
          left: lowerProp(args[0]!, env, ctx, callsOut, predCalls),
          right: lowerProp(args[1]!, env, ctx, callsOut, predCalls),
        };
      }
      if (structural && head.$ === "Ref" && structural.isPredicateDef(head.k)) {
        const pred = lowerPredicate(head.k, ctx);
        if (args.length !== pred.params.length) {
          throw new Bend2RattleUnsupportedError(ctx, `predicate '${pred.shortName}' arity mismatch (${args.length} vs ${pred.params.length})`);
        }
        predCalls?.add(pred.shortName);
        const loweredArgs = args.map((a, i) => lowerExpr(a, env, ctx, "law", callsOut, pred.params[i]!.type));
        return { kind: "PredCall", name: pred.shortName, args: loweredArgs };
      }
    }
    if (term.$ === "ADT" && term.k === "Sigma") {
      const [left, right] = term.x.slice(-2);
      if (left && right?.$ === "Lam") {
        if (!usesBinder(right.f, right.i) && (structural?.isProposition(left) || structural?.isPredicate(left))) {
          return {
            kind: "And",
            left: lowerProp(left, env, ctx, callsOut, predCalls),
            right: lowerProp(right.f, env, ctx, callsOut, predCalls),
          };
        }
        if (!structural?.isProposition(left) && !structural?.isPredicate(left)) {
          const wType = parseType(left, `${ctx} witness ${right.k}`);
          const safeName = structural?.names.locals([...env.values(), ...lawTypeParams]).claim(toAnttIdent(right.k)) ?? toAnttIdent(right.k);
          const inner = new Map(env).set(right.i, safeName);
          variableTypes.set(right.i, wType);
          const binder: IrProp = {
            kind: "Exists",
            name: safeName,
            type: wType,
            body: lowerProp(right.f, inner, ctx, callsOut, predCalls),
          };
          nestedDomains.push({ binder, limits: domain(left, binder, env, `${ctx} witness ${right.k}`, callsOut, false) });
          return binder;
        }
      }
    }
    throw new Bend2RattleUnsupportedError(ctx, `unsupported law proposition shape '${term.$}'`);
  };

  const laws: IrLaw[] = [];
  if (effectiveLawNs !== null) {
    const clauses = lawNames();
    const functions = lawNames();
    for (const { name, type, typeParams } of lawTypes) {
      const shortName = stripPrefix(name, effectiveLawNs);
      const lowerOne = (): IrLaw => {
        lawTypeParams = typeParams;
        if (structural) prepared.scope({ name, type, body: type, ...(typeParams.length && { typeParams }) });
        const loweredT = prepared.normalize(type);
        const env = new Map<number, string>();
        const binders: IrLawBinder[] = [];
        const limits: IrLimit[] = [];
        const hypotheses: IrProp[] = [];
        const callsOut = new Set<string>();

        let cur = loweredT;
        while (cur.$ === "All" && !differs(cur)) {
          const head = cur.A.$ === "App" ? unapply(cur.A).head : undefined;
          // A family choosing only Unit or Empty still constrains its index.
          // A linear or erased value cannot supply the extra index check.
          const proposition = structural?.isProposition(cur.A);
          const predicate = structural?.isPredicate(cur.A);
          if (structural && predicate && !proposition && cur.q.$ !== "Many") {
            const widened = structural.widens(cur.A, `law ${shortName} binder ${cur.k}`);
            if (widened) throw new Bend2RattleUnsupportedError(`law ${shortName}`,
              `Rattle widens binder ${cur.k} by erasing ${widened}, so a true Bend law could become false there`);
          }
          if (cur.A.$ === "Eql" || differs(cur.A) || (head?.$ === "Ref" && head.k === "Or") ||
              proposition || predicate) {
            try {
              hypotheses.push(lowerProp(cur.A, env, `law ${shortName} hyp ${cur.k}`, callsOut));
            } catch (e) {
              if (e instanceof Bend2RattleUnsupportedError && e.message.includes("unsupported law proposition shape")) {
                throw new Bend2RattleUnsupportedError(`law ${shortName}`, `cannot state condition ${cur.k === "_" ? "(anonymous)" : cur.k} in Rattle; rewrite it using equations, Or, &, exs, for-all, or a safe value-indexed predicate, or keep this law in Bend only`);
              }
              throw e;
            }
          } else {
            const context = `law ${shortName} binder ${cur.k}`;
            let bType: IrType;
            try {
              bType = parseType(cur.A, context);
            } catch (error) {
              if (error instanceof Bend2RattleUnsupportedError) {
                const tv = /\bno target type for '([A-Za-z_]\w*)\^-\d+'/.exec(error.message);
                if (tv) {
                  throw new Bend2RattleUnsupportedError(
                    context,
                    `polymorphic type '${tv[1]}' cannot be used in a law; state the law for concrete types instead (such as Nat or Bool)`,
                  );
                }
              }
              throw error;
            }
            const taken = [...env.values(), ...typeParams];
            const safeName = (structural?.names.locals(taken) ?? new Names(taken)).claim(toAnttIdent(cur.k));
            const binder = { name: safeName, type: bType };
            limits.push(...domain(cur.A, binder, env, context, callsOut, cur.q.$ === "Many"));
            binders.push(binder);
            env.set(cur.i, safeName);
            variableTypes.set(cur.i, bType);
          }
          cur = cur.B;
        }
        const conclusion = lowerProp(cur, env, `law ${shortName} conclusion`, callsOut);
        if (structural && [...callsOut].some((fn) => !defByName.has(fn) && !literals?.defines(fn))) {
          throw new Bend2RattleUnsupportedError(`law ${shortName}`, "it calls a function of a type that no function of the kernel takes; add a concrete helper in the kernel or use concrete types and instantiate the law at concrete functions");
        }
        return {
          fullName: name,
          shortName,
          ...(structural && {
            clauseName: clauses.claim(toAnttIdent(shortName)),
            rustName: functions.claim(toSnakeIdent(shortName)),
          }),
          ...(typeParams.length > 0 && { typeParams }),
          binders,
          ...(limits.length > 0 && { limits }),
          hypotheses,
          conclusion,
        };
      };
      if (lawsNamespace === null && options.inlineLaws) {
        const before = nestedDomains.length;
        try {
          laws.push(lowerOne());
        } catch (err) {
          if (!(err instanceof Bend2RattleUnsupportedError)) throw err;
          nestedDomains.length = before;
        }
      } else if (structural) {
        const before = nestedDomains.length;
        const predCount = predicates.length;
        const savedPredKeys = new Set(predByFullName.keys());
        const savedAdtKeys = new Set(structural.adtByName.keys());
        try {
          laws.push(lowerOne());
        } catch (err) {
          if (isSkippableCustomPropError(err)) {
            nestedDomains.length = before;
            predicates.length = predCount;
            for (const key of [...predByFullName.keys()]) {
              if (!savedPredKeys.has(key)) predByFullName.delete(key);
            }
            for (const key of [...structural.adtByName.keys()]) {
              if (!savedAdtKeys.has(key)) structural.adtByName.delete(key);
            }
            firstSkippedLawError ??= err;
            skippedLaws.push({ name: shortName, reason: err.message });
          } else {
            throw err;
          }
        }
      } else {
        laws.push(lowerOne());
      }
    }
    if (lawsNamespace !== null && laws.length === 0 && firstSkippedLawError !== undefined) {
      throw firstSkippedLawError;
    }
  }

  if (structural) {
    if (literals) {
      const names = structural.names.locals([
        ...defs.flatMap((d) => d.params.map((p) => p.rustName)),
        ...laws.flatMap((l) => l.binders.map((b) => b.name)),
      ]);
      const helpers = literals.definitions(names);
      defs.unshift(...helpers);
      for (const d of helpers) defByName.set(d.shortName, d);
    }
    layout = layoutAdts(structural.adtByName, "mutual", structural.names.specs);
    // Only a recursive layout imports Box. Keep the source spelling otherwise.
    if (layout.trees && structural.adtByName.has("Box")) return lowerModule(bundle, options, relays, true, closures);
    for (const [name, adt] of structural.adtByName) adtByName.set(name, adt);
    for (const adt of layout.adts) {
      if (layout.trees && adt.ctors.every((c) => c.fields.some((f) => childField(adt, f, layout.trees)))) {
        adt.any = structural.inhabitant({ kind: "Adt", name: adt.shortName })!;
        adt.anyName = structural.names.specs.claim(`b2r_any_${adt.shortName}`);
      }
    }
    let splitAny = false;
    for (let idx = 0; idx < defs.length; idx++) {
      const def = defs[idx]!;
      if (!def.recursive || def.decreasing !== undefined) continue;
      const order = decreasingParameter(def);
      const name = prepared.source(def.fullName);
      const settled = relays.has(name) || !prepared.folds(name);
      if (order !== undefined && (settled || (typeof order === "number" && takesApart(def, order)))) {
        def.decreasing = order;
        continue;
      }
      if (settled) {
        const split = splitWrappedRecursion(def, adtByName, layout.trees, (ctor, params, body) => {
          const workerName = structural.names.generated(`case ${def.shortName} ${ctor}`, `${def.shortName}.case.${ctor}`);
          return {
            fullName: workerName,
            shortName: workerName,
            ...structural.names.fn(workerName, workerName),
            ...(def.typeParams?.length && { typeParams: def.typeParams }),
            params,
            returnType: def.returnType,
            body,
            calls: new Set(),
            recursive: false,
          };
        });
        if (split) {
          splitAny = true;
          for (const worker of split.workers) {
            defs.splice(++idx, 0, worker);
            defByName.set(worker.shortName, worker);
          }
          continue;
        }
        throw new Bend2RattleUnsupportedError(def.shortName, noDescent(def));
      }
      // This function has others folded into it, but it only hands on what one
      // of them takes apart. That one has to stand for the recursion, so that
      // the definitions open one argument at a time. Start again.
      return lowerModule(bundle, options, new Set([...relays, name]), boxed, closures);
    }
    if (splitAny) {
      recursiveGroups = groups()
        .filter((group) => group.length > 1 || defByName.get(group[0]!)!.calls.has(group[0]!));
    }
  }
  const moreUncalled = prepared.uncalled();
  uncalled.push(...moreUncalled.map((name) => stripPrefix(name, kernelNamespace)));
  uncalledFull.push(...moreUncalled);
  if (structural && defs.length === 0 && uncalled.length > 0) {
    const hints = uncalledFull.slice(0, 3).map((fullName) => {
      const short = stripPrefix(fullName, kernelNamespace);
      const tld = book.tlds[fullName];
      if (tld?.$ !== "Def") return `${short}(...)`;
      const { binders } = splitAll(bend.term_lower(tld.T, 0));
      const args = binders.map((b, i) => {
        const tmpl = i < tld.x ? "~" : "";
        if (b.typeTerm.$ === "Qnt") return `${tmpl}&2`;
        if (b.typeTerm.$ === "Typ") return `${tmpl}Nat`;
        if (structural.isFunction(b.typeTerm)) return `${tmpl}<${b.name}: ${bend.term_show(b.typeTerm)}>`;
        return `${tmpl}${b.name}`;
      });
      return `${short}(${args.join(", ")})`;
    });
    const more = uncalledFull.length > 3 ? ", ..." : "";
    throw new Bend2RattleUnsupportedError(
      uncalled.join(", "),
      `generic, and nothing uses it at a type; call it from a concrete function or specialize its types. You can add a concrete wrapper calling it (for example ${hints.join(", ")}${more})`,
    );
  }
  const lost = [...prepared.lostMarks(), ...lostMarks].map((name) => {
    const source = prepared.source(name);
    return structural?.names.sourceName(source) ?? stripPrefix(source, kernelNamespace);
  });
  const limitResult = structural && limitBuilder
    ? limitBuilder.finalize([...laws, ...nestedDomains], structural.names.specs, [
        ...defs.map((d) => d.anttName),
        ...defs.flatMap((d) => d.params.map((p) => p.rustName)),
        ...laws.flatMap((l) => l.binders.map((b) => b.name)),
        ...laws.flatMap((l) => l.typeParams ?? []),
        ...nestedDomains.map(({ binder }) => binder.name),
      ])
    : undefined;
  // A witness must satisfy its domain. A universal only assumes it. Neither
  // check can be hoisted past the binder that introduces the checked value.
  for (const { binder, limits } of nestedDomains) {
    if (limits) binder.body = limits.reduceRight<IrProp>((body, limit) => binder.kind === "Exists"
      ? { kind: "And", left: limit, right: body }
      : { kind: "Implies", premise: limit, body }, binder.body);
  }
  const ir: IrModule = {
    adts: layout.adts,
    ...(lost.length > 0 && { lostMarks: [...new Set(lost)].sort() }),
    ...(structural && uncalled.length > 0 && { uncalled }),
    ...(layout.trees && { trees: layout.trees }),
    ...(structural && {
      structural: true, renamed: structural.names.renamed, anttNames: new Set(defs.map((d) => d.anttName)),
      support: structural.names.support(defs.flatMap((d) => d.params.map((p) => p.rustName))),
    }),
    ...(limitResult && limitResult.defs.length > 0 && { limitDefs: limitResult.defs, limitDefByName: limitResult.byName }),
    ...(continueAction && { continueAction }),
    ...(requests.size > 0 && { programs: [...requests].map(([step, r]) => ({ step, requests: r })) }),
    adtByName,
    ctorToAdt,
    defs: dependencyOrder(defs),
    defByName,
    erasedTypeDefs,
    specialized: prepared.finish(),
    ...(predicates.length > 0 && { predicates: dependencyOrder(predicates) }),
    laws,
    ...(skippedLaws.length > 0 && { skippedLaws }),
    stringLiterals,
    usesListLastStr,
    usesListContainsStr,
    listGetElems,
    recursiveGroups,
    ownedMode:
      usesStringAppend ||
      usesNatShow ||
      usesListConstruction ||
      defs.some((d) => d.returnType.kind === "List"),
  };
  if (!structural && ir.ownedMode && (ir.usesListLastStr || ir.usesListContainsStr)) {
    throw new Bend2RattleUnsupportedError(
      ir.usesListLastStr ? "List.last" : "List.contains",
      "String list helpers cannot be combined with owned String or List operations in default mode; pass --structural",
    );
  }
  const baseCtx: CheckContext = ir.laws.length > 0
    ? { $: "VerifiedOrLaws" }
    : structural
      ? { $: "StructuralNoLaws" }
      : { $: "NonStructural" };
  for (const d of ir.defs) {
    const origin = prepared.source(d.fullName);
    const baseTld = bundle.baseNames.has(origin) ? bundle.book.tlds[origin] : undefined;
    if (baseTld?.$ === "Def" && baseTld.u) {
      const refusal = refuseBaseUnsafeReason(origin, checkBaseUnsafe(origin, true, baseCtx), ir.laws.length > 0);
      if (refusal) throw new Bend2RattleUnsupportedError(refusal.subject, refusal.reason);
    }
  }
  if (ir.trees && !structural) checkTreeRecursion(ir, ir.trees);
  if (structural) hoistGuardedOperands(ir, structural);
  return structural ? shareArrays(ir, structural, prepared) : ir;
}
