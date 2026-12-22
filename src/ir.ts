import type { BendADT, BendDef, LTerm, LoadedBendBundle, Quant } from "./loader.ts";
import { JOIN, PROGRAM, prepareDefinitions } from "./specialize.ts";
import { fieldNames, lawNames, Names, qualifyPrefix, stripPrefix, StructuralNames, toAnttIdent, toSnakeIdent } from "./names.ts";
export { qualifyPrefix, stripPrefix, toAnttIdent, toSnakeIdent };
import { components } from "./graph.ts";
import { mentions } from "./preconditions.ts";
import { childField, decreasingParameter, layoutAdts, checkTreeRecursion, takesApart, type TreeLayout } from "./recursive.ts";
import { dependencyOrder, templateArguments } from "./templates.ts";
import { decodeStringLit, decodeU32Lit } from "./string-literals.ts";
import { isStatic, NATIVE_OPERATIONS, StructuralTypes, type StructuralCtor } from "./structural.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";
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
  | { kind: "Adt"; name: string };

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
  };
}

const sameType = (a: IrType, b: IrType): boolean =>
  a.kind === b.kind && (a.kind !== "Adt" || (b.kind === "Adt" && a.name === b.name));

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
  | { kind: "Ctor"; adt: string; ctor: string; args: IrExpr[] }
  | { kind: "Prim"; op: IrPrimitiveOp; args: IrExpr[]; elem?: IrType }
  /** For a lexicographic call, the original patterns through the first smaller argument. */
  | { kind: "Call"; fn: string; args: IrExpr[]; patternArgs?: readonly string[] }
  | { kind: "If"; resultType: IrType; cond: IrExpr; thenBranch: IrExpr; elseBranch: IrExpr }
  | { kind: "Let"; bindings: { name: string; value: IrExpr; type?: IrType }[]; body: IrExpr }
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
  params: IrParam[];
  returnType: IrType;
  body: IrExpr;
  calls: Set<string>;
  /** True when this definition belongs to a (possibly mutual) recursion group. */
  recursive: boolean;
  /** One decreasing parameter (the first if absent), or the parameters in order. */
  decreasing?: number | "lexicographic";
}

export type IrProp =
  | { kind: "Eq"; lhs: IrExpr; rhs: IrExpr; eqType: IrType }
  | { kind: "Or"; left: IrProp; right: IrProp };

export interface IrLawBinder {
  name: string;
  type: IrType;
}

export interface IrLaw {
  fullName: string;
  shortName: string;
  clauseName?: string;
  rustName?: string;
  binders: IrLawBinder[];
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
  readonly support?: ReturnType<StructuralNames["support"]>;
  readonly renamed?: ReadonlyMap<string, string>;
  readonly programs?: readonly IrProgram[];
  readonly continueAction?: string;
  readonly trees?: TreeLayout;
  /** Every datatype is a target datatype, and subtraction stops at zero. */
  readonly structural?: boolean;
  adts: IrAdt[];
  adtByName: Map<string, IrAdt>;
  ctorToAdt: Map<string, { adt: IrAdt; ctor: IrAdtCtor }>;
  defs: IrDef[];
  defByName: Map<string, IrDef>;
  erasedTypeDefs: string[];
  specialized: readonly string[];
  /** Generic definitions that nothing uses at a type, so that there is none to translate them for. */
  uncalled?: readonly string[];
  laws: IrLaw[];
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
  options: { readonly recursive?: boolean; readonly structural?: boolean } = {},
  relays: ReadonlySet<string> = new Set(),
  boxed = false,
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
    const ctors: IrAdtCtor[] = [];
    for (const c of raw.c) {
      const loweredC = bend.term_lower(c.T, 0);
      const { binders } = splitAll(loweredC);
      const fields: IrAdtField[] = [];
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
        fields.push({ name: b.name, rustName: toSnakeIdent(b.name), type: ft });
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
  const erasedTypeDefs: string[] = [];
  const uncalled: string[] = [];
  const erasedTypeFullNames = new Set<string>();

  for (const name of orderedNames) {
    if (!isKernelSymbol(name)) continue;
    const tld = book.tlds[name];
    if (!tld || tld.$ !== "Def") continue;
    if (tld.x > 0) {
      // Only the instances of a template are definitions.
      if (!book.tmps[name]) uncalled.push(stripPrefix(name, kernelNamespace));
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
    // A type or a proof is nothing at run time, so no code there can use it.
    if (isTypeReturn(loweredT) || (structural && (isStatic(loweredT) || structural.isProof(splitAll(loweredT).ret)))) {
      erasedTypeDefs.push(stripPrefix(name, kernelNamespace));
      erasedTypeFullNames.add(name);
      continue;
    }
    rawDefs.push([name, tld]);
  }

  const prepared = prepareDefinitions(bundle, rawDefs, structural, relays);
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
    { shortName: string; rustName: string; anttName: string; params: IrParam[]; returnType: IrType }
  >();
  /** Positions of proofs and other erased arguments, which structural mode drops. */
  const proofs = new Map<string, readonly boolean[]>();
  // Allocate all callees before their parameters, including forward calls.
  const targets = new Map(prepared.definitions.map(({ name }) => {
    const local = stripPrefix(name, kernelNamespace);
    return [name, structural?.names.fn(name, local) ?? { rustName: toSnakeIdent(local), anttName: toAnttIdent(local) }];
  }));
  // Captured variables and the inputs of a resume function share a scope.
  const controls = structural?.names.locals() ?? new Names();
  const nextParam = controls.claim("b2r_next");
  const answerParam = controls.claim("b2r_answer");
  for (const { name: fullName, type: loweredT, frame } of prepared.definitions) {
    const shortName = structural?.names.sourceName(fullName) ?? stripPrefix(fullName, kernelNamespace);
    const { binders: source, ret } = splitAll(loweredT);
    const isProof = source.map((b) => structural !== undefined && (b.q === "None" || isStatic(b.typeTerm) || structural.isProof(b.typeTerm)));
    if (structural) proofs.set(fullName, isProof);
    const binders = source.filter((_, n) => !isProof[n]);
    const params: IrParam[] = [];
    const seenParamNames = structural?.names.locals([nextParam, answerParam]) ?? new Names();
    for (const b of binders) {
      if (b.q === "None") {
        throw new Bend2RattleUnsupportedError(
          shortName,
          `erased/type parameter '${b.name}' in runtime kernel function is unsupported`,
        );
      }
      const pType = parseType(b.typeTerm, `${shortName}(${b.name})`);
      const rustParam = seenParamNames.claim(b.name === "_" ? `arg${params.length}` : toSnakeIdent(b.name));
      params.push({ name: b.name, rustName: rustParam, quant: b.q, type: pType });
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
  const registerStringLit = (val: string): void => {
    if (stringLiterals.has(val)) return;
    const slug = val
      .replace(/[^A-Za-z0-9]+/g, "_")
      .replace(/^_+|_+$/g, "")
      .toLowerCase();
    const base = slug ? `lit_${slug}` : "lit_empty";
    let candidate = base;
    let idx = 2;
    const used = new Set(stringLiterals.values());
    while (used.has(candidate)) {
      candidate = `${base}_${idx++}`;
    }
    stringLiterals.set(val, candidate);
  };

  let usesListLastStr = false;
  let usesListContainsStr = false;
  let usesStringAppend = false;
  let usesNatShow = false;
  let usesListConstruction = false;
  const listGetElems = new Set<string>();

  // Keep lexical identities distinct after snake-case conversion. In particular,
  // shadowing a child must never give a different value its descent evidence.
  const localName = (name: string, env: ReadonlyMap<number, string>): string => {
    const base = toSnakeIdent(name);
    if (structural) return structural.names.locals([...env.values(), nextParam, answerParam]).claim(base, "_", 1);
    if (!layout.trees && !structural) return base;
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
      case "Ctor": return { kind: "Adt", name: expr.adt };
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
  const convert = (value: IrExpr, expected: IrType | undefined, ctx: string): IrExpr => {
    const actual = expected && structural && inferType(value);
    if (!actual || !expected || sameType(actual, expected)) return value;
    const [into, from] = [structural!.unionOf(expected), structural!.unionOf(actual)];
    const put = holds(into, actual);
    if (into && put) return { kind: "Ctor", adt: into.shortName, ctor: put.shortName, args: [value] };
    const held = holds(from, expected);
    if (from && held) return openUnion(value, from, held, expected, ctx, (v) => v);
    const name = (t: IrType) => t.kind === "Adt" ? t.name : t.kind;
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

  // An IO program stops at each request. What is left to do becomes a value
  // that holds the variables it needs, and a function that goes on from there.
  const lowerRest = (
    rest: Rest, next: Extract<LTerm, { $: "Lam" }>, env: Map<number, string>, ctx: string, mode: "runtime" | "law",
  ): IrExpr => {
    const name = rest.adt.shortName;
    const inner = new Map(env);
    const bind = localName(next.k, inner);
    inner.set(next.i, bind);
    variableTypes.set(next.i, rest.answer);
    const body = lowerExpr(next.f, inner, ctx, mode, rest.calls, rest.step);
    // Names are unique along a path, so a name in the body is that variable.
    const used = variableNames(body);
    const captured = [...env].filter(([, n]) => used.has(n)).map(([i, n]) => ({ name: n, type: variableTypes.get(i)! }));
    const state = structural!.claim(`${name}${rest.arms.length}`);
    rest.adt.ctors.push({ fullName: state, shortName: state, fields: captured.map((c) => ({ name: c.name, rustName: c.name, type: c.type })) });
    rest.arms.push({
      pattern: { kind: "Ctor", adt: name, ctor: state, binds: captured.map((c) => c.name) },
      body: { kind: "Let", bindings: [{ name: bind, value: { kind: "Var", name: answerParam } }], body },
    });
    return { kind: "Ctor", adt: name, ctor: state, args: captured.map((c) => typed({ kind: "Var", name: c.name }, c.type)) };
  };
  const actions = new Map<string, string>();
  const requests = new Map<string, { ctor: string; action: string; answer: IrType; resume: string }[]>();
  interface Request {
    readonly action: string;
    readonly label: string;
    readonly params: readonly { readonly name: string; readonly type: IrType; readonly value: LTerm }[];
    readonly answer: IrType;
  }
  const lowerRequest = (
    { action, label, params, answer }: Request, next: LTerm | undefined,
    env: Map<number, string>, ctx: string, mode: "runtime" | "law", callsOut: Set<string>, step: IrType | undefined,
  ): IrExpr => {
    if (next?.$ !== "Lam" || step?.kind !== "Adt") {
      throw new Bend2RattleUnsupportedError(ctx, `${action} without a known continuation`);
    }
    const stepAdt = structural!.adtByName.get(step.name)!;
    const rest = restFor("After", step, answer);
    const name = rest.adt.shortName;
    const state = lowerRest(rest, next, env, ctx, mode);
    const key = JSON.stringify([step.name, action, label, name, params.map((p) => p.type)]);
    let ctor = actions.get(key);
    if (!ctor) {
      ctor = structural!.claim(`${label}${rest.result}`);
      actions.set(key, ctor);
      const fields = fieldNames();
      stepAdt.ctors.push({
        fullName: action, shortName: ctor,
        fields: [...params.map((p) => ({ name: p.name, rustName: fields.claim(toSnakeIdent(p.name)), type: p.type })),
          { name: "next", rustName: fields.claim("next"), type: { kind: "Adt", name } }],
      });
      const known = requests.get(step.name) ?? [];
      requests.set(step.name, [...known, { ctor, action, answer, resume: rest.resume }]);
    }
    return {
      kind: "Ctor", adt: step.name, ctor,
      args: [...params.map((p) => lowerExpr(p.value, env, ctx, mode, callsOut, p.type)), state],
    };
  };

  // An IO program as a value: the host's own, or one of these, which holds the
  // variables that it needs. A function starts it.
  const starts = new Map<string, { readonly adt: IrAdt; readonly step: IrType; readonly arms: { pattern: IrPattern; body: IrExpr }[]; readonly calls: Set<string> }>();
  const lowerProgram = (
    program: LTerm, env: Map<number, string>, ctx: string, mode: "runtime" | "law", expected: IrType | undefined,
  ): IrExpr => {
    const adt = expected?.kind === "Adt" ? structural!.adtByName.get(expected.name) : undefined;
    if (!adt?.given?.program) throw new Bend2RattleUnsupportedError(ctx, "IO program of unknown type");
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
    const used = variableNames(body);
    const captured = [...env].filter(([, n]) => used.has(n)).map(([i, n]) => ({ name: n, type: variableTypes.get(i)! }));
    const ctor = structural!.claim(`${adt.shortName}${adt.ctors.length}`);
    adt.ctors.push({ fullName: ctor, shortName: ctor, fields: captured.map((c) => ({ name: c.name, rustName: c.name, type: c.type })) });
    start.arms.push({ pattern: { kind: "Ctor", adt: adt.shortName, ctor, binds: captured.map((c) => c.name) }, body });
    return { kind: "Ctor", adt: adt.shortName, ctor, args: captured.map((c) => typed({ kind: "Var", name: c.name }, c.type)) };
  };

  // What several branches of an IO program go on with is a function of its own.
  // It takes the variables that it needs, and the answer if it uses that.
  const joins = new Map<number, { readonly fn: string; readonly captured: readonly IrExpr[]; readonly answer: IrType | undefined; readonly step: IrType }>();
  const lowerJoin = (
    [type, rest, branches]: readonly LTerm[], env: Map<number, string>, ctx: string, mode: "runtime" | "law", callsOut: Set<string>, step: IrType | undefined,
  ): IrExpr => {
    if (!type || rest?.$ !== "Lam" || branches?.$ !== "Lam" || !step) throw new Bend2RattleUnsupportedError(ctx, "branches without a known continuation");
    const fullName = structural!.names.generated(`join ${ctx} ${rest.i}`, `${ctx}.then`);
    // A variable can have the name already.
    const inScope = new Set(env.values());
    let target = structural!.names.fn(fullName, stripPrefix(fullName, kernelNamespace));
    for (let n = 2; inScope.has(target.rustName) || inScope.has(target.anttName); n++) {
      target = structural!.names.fn(`${fullName} beside a variable ${n}`, stripPrefix(fullName, kernelNamespace));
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
    if (adt.empty) {
      const n = ctor.fields.findIndex((f) => isEmpty(f.type));
      return emptyMatch(lowerExpr(live[n]!, env, ctx, mode, callsOut, ctor.fields[n]!.type), type, ctx);
    }
    const packed = structural!.packed.get(ctor)?.(term.x);
    const args = live.map((x, n) => {
      const target = ctor.fields[n]!.type;
      const source = packed?.[n] ?? target;
      const value = lowerExpr(x, env, ctx, mode, callsOut, source);
      return packed ? structural!.hide(value, source, target, callsOut, ctx) : value;
    });
    return { kind: "Ctor", adt: adt.shortName, ctor: ctor.shortName, args };
  };

  const lowerExpr = (
    term: LTerm, env: Map<number, string>, ctx: string, mode: "runtime" | "law", callsOut: Set<string>, expected?: IrType,
  ): IrExpr => structural?.shown(expected) ?? convert(lowerTerm(term, env, ctx, mode, callsOut, expected), expected, ctx);

  const lowerTerm = (
    term: LTerm,
    env: Map<number, string>,
    ctx: string,
    mode: "runtime" | "law",
    callsOut: Set<string>,
    expected?: IrType,
  ): IrExpr => {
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
      return { kind: "Let", bindings, body };
    }

    if (term.$ === "Ref") {
      if (erasedTypeFullNames.has(term.k)) {
        throw new Bend2RattleUnsupportedError(ctx, `erased type-level def '${term.k}' used in value position`);
      }
      const sig = sigByFullName.get(term.k);
      if (sig) {
        if (sig.params.length !== 0) {
          if (expected?.kind === "Adt" && structural?.adtByName.get(expected.name)?.given) {
            throw new Bend2RattleUnsupportedError(ctx, `kernel function '${sig.shortName}' has no host callback handle`);
          }
          throw new Bend2RattleUnsupportedError(
            ctx,
            `unapplied function reference '${sig.shortName}' (higher-order usage unsupported)`,
          );
        }
        callsOut.add(sig.shortName);
        return typed({ kind: "Call", fn: sig.shortName, args: [] }, sig.returnType);
      }
      throw new Bend2RattleUnsupportedError(ctx, `unsupported bare reference '${term.k}'`);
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
      const type = head.$ === "Var" ? variableTypes.get(head.i) : undefined;
      const frame = frames.get(ctx);
      if (frame && type?.kind === "Adt" && type.name === frame.adt.shortName && args.length === 1) {
        const fn = frame.resume;
        callsOut.add(fn);
        return typed({ kind: "Call", fn, args: [
          lowerExpr(head, env, ctx, mode, callsOut, type), lowerExpr(args[0]!, env, ctx, mode, callsOut, frame.answer),
        ] }, frame.step);
      }
      const given = type?.kind === "Adt" ? structural?.adtByName.get(type.name)?.given : undefined;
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
        if (fnName === "Bool.pick" && args.length === 4) {
          const resultType = parseType(args[0]!, ctx);
          return {
            kind: "If",
            resultType,
            cond: lowerExpr(args[1]!, env, ctx, mode, callsOut, { kind: "Bool" }),
            thenBranch: lowerExpr(args[2]!, env, ctx, mode, callsOut, resultType),
            elseBranch: lowerExpr(args[3]!, env, ctx, mode, callsOut, resultType),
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
          if ((fnName === "Nat.cmp" || fnName === "U32.cmp" || fnName === "Nat.divmod") && args.length === 2) {
            const [a, b] = args.map((x) => lowerExpr(x, env, ctx, mode, callsOut, { kind: fnName === "U32.cmp" ? "U32" : "Nat" })) as [IrExpr, IrExpr];
            return fnName === "Nat.divmod" ? lowerDivmod(a, b, ctx) : lowerCompare(fnName === "Nat.cmp" ? "Nat" : "U32", a, b, ctx);
          }
          return lowerCall(fnName, args, env, ctx, mode, callsOut);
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

        return lowerCall(fnName, args, env, ctx, mode, callsOut);
      }

      if (type?.kind === "Adt" && structural?.unionOf(type)) {
        throw new Bend2RattleUnsupportedError(ctx, `cannot call a function inside the value-dependent type ${type.name} as a host callback`);
      }
      throw new Bend2RattleUnsupportedError(ctx, `higher-order/indirect call head '${head.$}' is unsupported`);
    }

    if (term.$ === "Lam") {
      throw new Bend2RattleUnsupportedError(ctx, "first-class lambda/closure value is unsupported");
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
    callsOut: Set<string>,
  ): IrExpr => {
    const sig = sigByFullName.get(fnName);
    if (!sig) {
      throw new Bend2RattleUnsupportedError(ctx, `unsupported function call '${fnName}' (arity ${args.length})`);
    }
    const isProof = proofs.get(fnName);
    const live = args.filter((_, n) => !isProof?.[n]);
    if (live.length !== sig.params.length) {
      throw new Bend2RattleUnsupportedError(
        ctx,
        `partial/over-application of '${sig.shortName}' (${live.length} vs ${sig.params.length} args)`,
      );
    }
    callsOut.add(sig.shortName);
    const frame = frames.get(fnName);
    const call = (position = -1, child?: IrExpr) => typed({
      kind: "Call", fn: sig.shortName,
      args: live.map((a, i) => i === position && child ? child : frame && i === live.length - 1 && a.$ === "Lam"
        ? lowerRest(frame, a, env, ctx, mode)
        : lowerExpr(a, env, ctx, mode, callsOut, sig.params[i]!.type)),
    }, sig.returnType);
    // Open a tagged child outside the recursive call. Both termination
    // checks can then see the subterm bound by the pattern.
    if (structural && fnName === ctx) {
      for (const [i, arg] of live.entries()) {
        const type = arg.$ === "Var" && variableTypes.get(arg.i);
        const union = type && structural.unionOf(type);
        const held = union && holds(union, sig.params[i]!.type);
        if (union && held) {
          const value = lowerExpr(arg, env, ctx, mode, callsOut);
          return openUnion(value, union, held, sig.returnType, ctx, (child) => call(i, child));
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
        let next = 0;
        const fields = ctor.erased.map((gone) => (gone ? null : ctor.fields[next++]!.type));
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

  for (const { name: fullName, body: loweredV, frame } of prepared.definitions) {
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
      params: sig.params,
      returnType: sig.returnType,
      body,
      calls,
      recursive: false,
    };
    defs.push(def);
    defByName.set(def.shortName, def);
  }
  const entries = [
    ...[...rests.values()].map((rest) => ({ ...rest, shortName: rest.resume })),
    ...[...starts.values()].map((start) => ({ ...start, shortName: start.adt.given!.start!, answer: undefined })),
  ];
  for (const { adt, step, answer, arms, calls, shortName } of entries) {
    if (!arms.length) throw new Bend2RattleUnsupportedError(shortName, "IO continuation has no reachable frame");
    const param = (name: string, rustName: string, type: IrType): IrParam => ({ name, rustName, quant: "Many", type });
    const def: IrDef = {
      fullName: shortName, shortName, ...structural!.names.fn(shortName, shortName),
      params: [param("next", nextParam, { kind: "Adt", name: adt.shortName }), ...(answer ? [param("answer", answerParam, answer)] : [])],
      returnType: step,
      body: { kind: "Match", scrutinee: { kind: "Var", name: nextParam }, arms }, calls, recursive: false,
    };
    defs.push(def);
    defByName.set(shortName, def);
  }

  const groups = () => components(defByName.keys(), (name) => [...defByName.get(name)!.calls].filter((c) => defByName.has(c)));
  // Popping a frame can start another descent. Break only those cycles,
  // leaving a pop that just goes on to the frame below as structural recursion.
  let continueAction: string | undefined;
  if (frames.size && structural) {
    for (const group of groups()) {
      if (group.length === 1) continue;
      for (const frame of new Set(frames.values())) {
        const name = frame.adt.shortName;
        const resume = frame.resume;
        if (!group.includes(resume) || frame.step.kind !== "Adt") continue;
        const step = frame.step.name;
        continueAction ??= structural.names.generated("frame return", CONTINUE);
        const ctor = structural.claim(`Continue${frame.suffix}`);
        structural.adtByName.get(step)!.ctors.push({
          fullName: continueAction, shortName: ctor, fields: [
            { name: "value", rustName: "value", type: frame.answer },
            { name: "next", rustName: "next", type: { kind: "Adt", name } },
          ],
        });
        requests.set(step, [...(requests.get(step) ?? []), { ctor, action: continueAction, answer: frame.answer, resume }]);
        for (const member of group) {
          const def = defByName.get(member)!;
          if (member !== resume && def.calls.has(resume)) deferReturns(def, resume, step, ctor);
        }
      }
    }
  }
  for (const def of structural?.conversions.values() ?? []) {
    if (seenRust.has(def.rustName) || seenAntt.has(def.anttName)) throw new Bend2RattleUnsupportedError(def.shortName, "conversion name collision");
    seenRust.add(def.rustName);
    seenAntt.add(def.anttName);
    defs.push(def);
    defByName.set(def.shortName, def);
  }

  // A group of one recurses only if it calls itself.
  const recursiveGroups = groups()
    .filter((group) => group.length > 1 || defByName.get(group[0]!)!.calls.has(group[0]!));
  if (frames.size && recursiveGroups.some((group) => group.length > 1)) {
    throw new Bend2RattleUnsupportedError("IO", "mutually recursive calls remain after returning through frames");
  }
  for (const member of recursiveGroups.flat()) {
    const def = defByName.get(member)!;
    if (def.params.length === 0) {
      throw new Bend2RattleUnsupportedError(member, "recursive functions must take their structurally decreasing argument first");
    }
    def.recursive = true;
  }

  const lowerProp = (
    term: LTerm,
    env: Map<number, string>,
    ctx: string,
    callsOut: Set<string>,
  ): IrProp => {
    if (term.$ === "Ann") return lowerProp(term.x, env, ctx, callsOut);
    if (term.$ === "Eql") {
      const eqType = structural ? structural.resolve(term.T, ctx) : parseIrType(term.T, `${ctx} eq type`, kernelNamespace, knownAdts);
      const lhs = lowerExpr(term.a, env, ctx, "law", callsOut, eqType);
      const rhs = lowerExpr(term.b, env, ctx, "law", callsOut, eqType);
      return { kind: "Eq", lhs, rhs, eqType };
    }
    if (term.$ === "App") {
      const { head, args } = unapply(term);
      if (head.$ === "Ref" && head.k === "Or" && args.length === 2) {
        return {
          kind: "Or",
          left: lowerProp(args[0]!, env, ctx, callsOut),
          right: lowerProp(args[1]!, env, ctx, callsOut),
        };
      }
    }
    throw new Bend2RattleUnsupportedError(ctx, `unsupported law proposition shape '${term.$}'`);
  };

  const laws: IrLaw[] = [];
  if (lawsNamespace !== null) {
    const clauses = lawNames();
    const functions = lawNames();
    for (const name of orderedNames) {
      if (!isLawSymbol(name)) continue;
      const tld = book.tlds[name];
      if (!tld || tld.$ !== "Def") continue;
      const shortName = stripPrefix(name, lawsNamespace);
      const loweredT = prepared.normalize(bend.term_lower(tld.T, 0));
      const env = new Map<number, string>();
      const binders: IrLawBinder[] = [];
      const hypotheses: IrProp[] = [];
      const callsOut = new Set<string>();

      let cur = loweredT;
      while (cur.$ === "All") {
        if (
          cur.A.$ === "Eql" ||
          (cur.A.$ === "App" &&
            unapply(cur.A).head.$ === "Ref" &&
            (unapply(cur.A).head as { k: string }).k === "Or")
        ) {
          hypotheses.push(lowerProp(cur.A, env, `law ${shortName} hyp ${cur.k}`, callsOut));
        } else {
          const bType = parseType(cur.A, `law ${shortName} binder ${cur.k}`);
          const safeName = structural?.names.locals(env.values()).claim(toAnttIdent(cur.k)) ?? toAnttIdent(cur.k);
          binders.push({ name: safeName, type: bType });
          env.set(cur.i, safeName);
          variableTypes.set(cur.i, bType);
        }
        cur = cur.B;
      }
      const conclusion = lowerProp(cur, env, `law ${shortName} conclusion`, callsOut);
      laws.push({
        fullName: name,
        shortName,
        ...(structural && {
          clauseName: clauses.claim(toAnttIdent(shortName)),
          rustName: functions.claim(toSnakeIdent(shortName)),
        }),
        binders,
        hypotheses,
        conclusion,
      });
    }
  }

  if (structural) {
    layout = layoutAdts(structural.adtByName, "mutual", structural.names.specs);
    // Only a recursive layout imports Box. Keep the source spelling otherwise.
    if (layout.trees && structural.adtByName.has("Box")) return extractIrModule(bundle, options, relays, true);
    for (const [name, adt] of structural.adtByName) adtByName.set(name, adt);
    for (const adt of layout.adts) {
      if (layout.trees && adt.ctors.every((c) => c.fields.some((f) => childField(adt, f, layout.trees)))) {
        adt.any = structural.inhabitant({ kind: "Adt", name: adt.shortName })!;
        adt.anyName = structural.names.specs.claim(`b2r_any_${adt.shortName}`);
      }
    }
    for (const def of defs) {
      if (!def.recursive) continue;
      const order = decreasingParameter(def);
      const name = prepared.source(def.fullName);
      const settled = relays.has(name) || !prepared.folds(name);
      if (order !== undefined && (settled || (typeof order === "number" && takesApart(def, order)))) {
        def.decreasing = order;
        continue;
      }
      if (settled) throw new Bend2RattleUnsupportedError(def.shortName, "no parameter or lexicographic order decreases in every recursive call");
      // This function has others folded into it, but it only hands on what one
      // of them takes apart. That one has to stand for the recursion, so that
      // the definitions open one argument at a time. Start again.
      return extractIrModule(bundle, options, new Set([...relays, name]), boxed);
    }
  }
  uncalled.push(...prepared.uncalled().map((name) => stripPrefix(name, kernelNamespace)));
  if (structural && defs.length === 0 && uncalled.length > 0) {
    throw new Bend2RattleUnsupportedError(uncalled.join(", "), "generic, and nothing uses it at a type");
  }
  const ir: IrModule = {
    adts: layout.adts,
    ...(structural && uncalled.length > 0 && { uncalled }),
    ...(layout.trees && { trees: layout.trees }),
    ...(structural && {
      structural: true, renamed: structural.names.renamed,
      support: structural.names.support(defs.flatMap((d) => d.params.map((p) => p.rustName))),
    }),
    ...(continueAction && { continueAction }),
    ...(requests.size > 0 && { programs: [...requests].map(([step, r]) => ({ step, requests: r })) }),
    adtByName,
    ctorToAdt,
    defs: dependencyOrder(defs),
    defByName,
    erasedTypeDefs,
    specialized: prepared.finish(),
    laws,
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
  if (ir.trees && !structural) checkTreeRecursion(ir, ir.trees);
  return ir;
}
