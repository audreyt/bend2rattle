import type { BendADT, BendDef, LTerm, LoadedBendBundle, Quant } from "./loader.ts";
import { prepareDefinitions } from "./specialize.ts";
import { layoutAdts, checkTreeRecursion, type TreeLayout } from "./recursive.ts";
import { dependencyOrder, isInstance } from "./templates.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";
export { Bend2RattleUnsupportedError };

export const MAX_SAFE_NAT = 9007199254740991n;

export type IrType =
  | { kind: "Bool" }
  | { kind: "Nat" }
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
}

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
  | "Nat.show"
  | "String.eq"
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
  | { kind: "StrLit"; value: string }
  | { kind: "NoneLit"; inner: IrType }
  | { kind: "SomeLit"; value: IrExpr }
  | { kind: "ListLit"; items: IrExpr[] }
  | { kind: "ListNil"; elem: IrType }
  | { kind: "ListCons"; elem: IrType; head: IrExpr; tail: IrExpr }
  | { kind: "Ctor"; adt: string; ctor: string; args: IrExpr[] }
  | { kind: "Prim"; op: IrPrimitiveOp; args: IrExpr[]; elem?: IrType }
  | { kind: "Call"; fn: string; args: IrExpr[] }
  | { kind: "If"; resultType: IrType; cond: IrExpr; thenBranch: IrExpr; elseBranch: IrExpr }
  | { kind: "Let"; bindings: { name: string; value: IrExpr }[]; body: IrExpr }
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
  binders: IrLawBinder[];
  hypotheses: IrProp[];
  conclusion: IrProp;
}

export interface IrModule {
  readonly trees?: TreeLayout;
  adts: IrAdt[];
  adtByName: Map<string, IrAdt>;
  ctorToAdt: Map<string, { adt: IrAdt; ctor: IrAdtCtor }>;
  defs: IrDef[];
  defByName: Map<string, IrDef>;
  erasedTypeDefs: string[];
  specialized: readonly string[];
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

export function qualifyPrefix(ns: string): string {
  return ns === "" ? "" : `${ns}.`;
}

export function stripPrefix(fullName: string, ns: string): string {
  const prefix = qualifyPrefix(ns);
  if (prefix && fullName.startsWith(prefix)) return fullName.slice(prefix.length);
  return fullName;
}

const RUST_RESERVED = new Set([
  "type",
  "match",
  "in",
  "fn",
  "let",
  "ref",
  "mod",
  "pub",
  "use",
  "loop",
  "move",
  "self",
  "Self",
  "super",
  "crate",
  "impl",
  "trait",
  "where",
  "for",
  "if",
  "else",
  "while",
  "return",
  "struct",
  "enum",
  "const",
  "static",
  "mut",
  "as",
  "async",
  "await",
  "dyn",
  "true",
  "false",
  "result",
  "specs",
  "types",
  "contracts",
  "tt",
  "the",
  "max",
  "min",
  "length",
  "take",
  "drop",
  "cond",
  "not",
  "eqb",
  "leb",
  "ltb",
]);

export function toSnakeIdent(name: string): string {
  const replaced = name
    .replaceAll(".", "_")
    .replace(/([a-z0-9])([A-Z])/g, "$1_$2")
    .replace(/[^A-Za-z0-9_]/g, "_")
    .toLowerCase();
  const base = /^\d/.test(replaced) ? `n_${replaced}` : replaced;
  return RUST_RESERVED.has(base) ? `b_${base}` : base;
}

const ANTT_RESERVED = new Set([
  "data",
  "record",
  "where",
  "mod",
  "pub",
  "from",
  "use",
  "as",
  "abbrev",
  "let",
  "in",
  "elim",
  "true",
  "false",
  "not",
  "cond",
  "max",
  "min",
  "length",
  "take",
  "drop",
  "eqb",
  "leb",
  "ltb",
  "Bool",
  "List",
  "Option",
  "None",
  "Some",
  "Result",
  "Ok",
  "Err",
  "Unit",
  "Type",
  "tt",
  "result",
  "specs",
  "types",
  "contracts",
]);

export function toAnttIdent(name: string): string {
  const replaced = name.replaceAll(".", "_").replace(/[^A-Za-z0-9_]/g, "_");
  const base = /^\d/.test(replaced) ? `n_${replaced}` : replaced;
  return ANTT_RESERVED.has(base) ? `k_${base}` : base;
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
    return null;
  }
}

function decodeU32Lit(term: LTerm): number | null {
  if (term.$ !== "Ctr" || term.k !== "U32" || term.x.length !== 1) return null;
  let cur = term.x[0]!;
  let bits = 0;
  let shift = 0;
  while (true) {
    if (cur.$ === "Ctr" && cur.k === "WNil" && cur.x.length === 0) return bits >>> 0;
    if (cur.$ === "Ctr" && cur.k === "WCon" && cur.x.length === 2) {
      const bit = cur.x[0]!;
      if (bit.$ === "Ctr" && bit.k === "True") bits |= 1 << shift;
      else if (!(bit.$ === "Ctr" && bit.k === "False")) return null;
      shift++;
      cur = cur.x[1]!;
      continue;
    }
    return null;
  }
}

function decodeCharLit(term: LTerm): string | null {
  if (term.$ !== "Ctr" || term.k !== "Chr" || term.x.length !== 1) return null;
  const cp = decodeU32Lit(term.x[0]!);
  if (cp === null) return null;
  return String.fromCodePoint(cp);
}

function decodeStringLit(term: LTerm): string | null {
  const chars: string[] = [];
  let cur = term;
  while (true) {
    if (cur.$ === "Ctr" && cur.k === "SNil" && cur.x.length === 0) return chars.join("");
    if (cur.$ === "Ctr" && cur.k === "SCon" && cur.x.length === 2) {
      const ch = decodeCharLit(cur.x[0]!);
      if (ch === null) return null;
      chars.push(ch);
      cur = cur.x[1]!;
      continue;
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

function isStringListContainsTemplate(name: string, bundle: LoadedBendBundle): boolean {
  if (!name.startsWith("List.contains~")) return false;
  const tld = bundle.book.tlds[name];
  if (!tld || tld.$ !== "Def" || !tld.v) return false;
  const loweredT = bundle.bend.term_lower(tld.T, 0);
  const { binders, ret } = splitAll(loweredT);
  if (binders.length !== 4) return false;
  if (ret.$ !== "ADT" && ret.$ !== "Ref") return false;
  if (ret.k !== "Bool") return false;
  const xsType = binders[2]!.typeTerm;
  const xType = binders[3]!.typeTerm;
  const isListStr =
    xsType.$ === "ADT" &&
    xsType.k === "List" &&
    xsType.x.length === 2 &&
    ((xsType.x[1]!.$ === "Ref" && xsType.x[1]!.k === "String") ||
      (xsType.x[1]!.$ === "ADT" && xsType.x[1]!.k === "String"));
  const isStr =
    (xType.$ === "Ref" && xType.k === "String") || (xType.$ === "ADT" && xType.k === "String");
  return isListStr && isStr;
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

export function extractIrModule(
  bundle: LoadedBendBundle,
  options: { readonly recursive?: boolean } = {},
): IrModule {
  const { book, bend, baseNames, kernelNamespace, lawsNamespace } = bundle;
  const kPrefix = qualifyPrefix(kernelNamespace);
  const lPrefix = lawsNamespace !== null ? qualifyPrefix(lawsNamespace) : null;

  const isKernelSymbol = (name: string): boolean => {
    if (baseNames.has(name)) return false;
    if (lPrefix !== null && lPrefix !== "" && name.startsWith(lPrefix)) return false;
    if (kPrefix === "") return true;
    return name.startsWith(kPrefix);
  };

  const isLawSymbol = (name: string): boolean => {
    if (baseNames.has(name) || lPrefix === null) return false;
    if (lPrefix === "") return !isKernelSymbol(name);
    return name.startsWith(lPrefix);
  };

  const orderedNames = [...new Set(book.order)];

  const rawAdts: [string, BendADT][] = [];
  const knownAdts = new Set<string>();
  for (const name of orderedNames) {
    if (!isKernelSymbol(name)) continue;
    const tld = book.tlds[name];
    if (tld && tld.$ === "ADT") {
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

  const layout = layoutAdts(adtByName, options.recursive === true);
  const parseType = (term: LTerm, ctx: string): IrType => {
    const t = parseIrType(term, ctx, kernelNamespace, knownAdts);
    if ((t.kind === "List" || t.kind === "Maybe") && t.inner.kind === "Adt" &&
        layout.trees?.owned.has(t.inner.name)) {
      throw new Bend2RattleUnsupportedError(ctx, `${t.kind} of tree values is unsupported`);
    }
    return t;
  };

  const rawDefs: [string, BendDef][] = [];
  const erasedTypeDefs: string[] = [];
  const erasedTypeFullNames = new Set<string>();

  for (const name of orderedNames) {
    if (!isKernelSymbol(name)) continue;
    if (isInstance(name) || name.startsWith("List.contains~")) continue;
    const tld = book.tlds[name];
    if (!tld || tld.$ !== "Def") continue;
    if (tld.u) {
      throw new Bend2RattleUnsupportedError(name, "@unsafe definition is forbidden");
    }
    if (!tld.b && tld.i !== undefined) {
      throw new Bend2RattleUnsupportedError(name, "foreign imported definition is forbidden");
    }
    if (tld.v === null) {
      throw new Bend2RattleUnsupportedError(name, "kernel definition has no body");
    }
    const loweredT = bend.term_lower(tld.T, 0);
    if (isTypeReturn(loweredT)) {
      erasedTypeDefs.push(stripPrefix(name, kernelNamespace));
      erasedTypeFullNames.add(name);
      continue;
    }
    rawDefs.push([name, tld]);
  }

  const prepared = prepareDefinitions(bundle, rawDefs);
  const sigByFullName = new Map<
    string,
    { shortName: string; rustName: string; anttName: string; params: IrParam[]; returnType: IrType }
  >();
  for (const { name: fullName, type: loweredT } of prepared.definitions) {
    const shortName = stripPrefix(fullName, kernelNamespace);
    const { binders, ret } = splitAll(loweredT);
    const params: IrParam[] = [];
    const seenParamNames = new Set<string>();
    for (const b of binders) {
      if (b.q === "None") {
        throw new Bend2RattleUnsupportedError(
          shortName,
          `erased/type parameter '${b.name}' in runtime kernel function is unsupported`,
        );
      }
      const pType = parseType(b.typeTerm, `${shortName}(${b.name})`);
      let rustParam = b.name === "_" ? `arg${params.length}` : toSnakeIdent(b.name);
      if (seenParamNames.has(rustParam)) {
        let idx = 2;
        while (seenParamNames.has(`${rustParam}_${idx}`)) idx++;
        rustParam = `${rustParam}_${idx}`;
      }
      seenParamNames.add(rustParam);
      params.push({ name: b.name, rustName: rustParam, quant: b.q, type: pType });
    }
    const returnType = parseType(ret, `${shortName} return`);
    sigByFullName.set(fullName, {
      shortName,
      rustName: toSnakeIdent(shortName),
      anttName: toAnttIdent(shortName),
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
    if (!layout.trees) return base;
    const taken = new Set([...env.values(), ...seenRust, ...seenAntt]);
    let result = base;
    let suffix = 0;
    while (result === "_" || taken.has(result)) result = `${base}_${++suffix}`;
    return result;
  };

  const lowerExpr = (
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
    if (term.$ === "Var") {
      const bound = env.get(term.i);
      if (bound !== undefined) return { kind: "Var", name: bound };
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
              lowerExpr(term.x[0]!, env, ctx, mode, callsOut),
              { kind: "NatLit", value: 1n },
            ],
          };
        }
        throw new Bend2RattleUnsupportedError(ctx, "non-literal Succ{...} expression is unsupported");
      }
      if (term.k === "SNil" || term.k === "SCon") {
        const strVal = decodeStringLit(term);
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
      const bindings: { name: string; value: IrExpr }[] = [];
      for (let j = 0; j < term.k.length; j++) {
        const val = lowerExpr(term.v[j]!, nextEnv, ctx, mode, callsOut);
        const nm = localName(term.k[j]!, nextEnv);
        bindings.push({ name: nm, value: val });
        nextEnv.set(term.i[j]!, nm);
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
          throw new Bend2RattleUnsupportedError(
            ctx,
            `unapplied function reference '${sig.shortName}' (higher-order usage unsupported)`,
          );
        }
        callsOut.add(sig.shortName);
        return { kind: "Call", fn: sig.shortName, args: [] };
      }
      throw new Bend2RattleUnsupportedError(ctx, `unsupported bare reference '${term.k}'`);
    }

    if (term.$ === "App") {
      const { head, args } = unapply(term);
      if (head.$ === "Mat") {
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
            cond: lowerExpr(args[1]!, env, ctx, mode, callsOut),
            thenBranch: lowerExpr(args[2]!, env, ctx, mode, callsOut, resultType),
            elseBranch: lowerExpr(args[3]!, env, ctx, mode, callsOut, resultType),
          };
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
        if (isStringListContainsTemplate(fnName, bundle) && args.length === 4) {
          const predicate = args[1];
          if (predicate?.$ !== "Ref" || predicate.k !== "String.eq") {
            throw new Bend2RattleUnsupportedError(ctx, "List.contains requires String.eq");
          }
          usesListContainsStr = true;
          return {
            kind: "Prim",
            op: "List.contains_str",
            args: [
              lowerExpr(args[2]!, env, ctx, mode, callsOut),
              lowerExpr(args[3]!, env, ctx, mode, callsOut),
            ],
          };
        }

        const sig = sigByFullName.get(fnName);
        if (sig) {
          if (args.length !== sig.params.length) {
            throw new Bend2RattleUnsupportedError(
              ctx,
              `partial/over-application of '${sig.shortName}' (${args.length} vs ${sig.params.length} args)`,
            );
          }
          callsOut.add(sig.shortName);
          return {
            kind: "Call",
            fn: sig.shortName,
            args: args.map((a, i) => lowerExpr(a, env, ctx, mode, callsOut, sig.params[i]!.type)),
          };
        }
        throw new Bend2RattleUnsupportedError(
          ctx,
          `unsupported function call '${fnName}' (arity ${args.length})`,
        );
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

  for (const { name: fullName, body: loweredV } of prepared.definitions) {
    const sig = sigByFullName.get(fullName)!;
    const calls = new Set<string>();
    const body = lowerDefBody(loweredV, sig.params, sig.shortName, calls, sig.returnType);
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

  // Strongly connected components (Tarjan) of the first-order call graph.
  // Any component with a self-loop or more than one member is a recursion group.
  let tarjanIndex = 0;
  const indexByName = new Map<string, number>();
  const lowLink = new Map<string, number>();
  const onStack = new Set<string>();
  const stack: string[] = [];
  const recursiveGroups: string[][] = [];
  const strongConnect = (name: string): void => {
    indexByName.set(name, tarjanIndex);
    lowLink.set(name, tarjanIndex);
    tarjanIndex++;
    stack.push(name);
    onStack.add(name);
    const def = defByName.get(name);
    for (const callee of def?.calls ?? []) {
      if (!defByName.has(callee)) continue;
      if (!indexByName.has(callee)) {
        strongConnect(callee);
        lowLink.set(name, Math.min(lowLink.get(name)!, lowLink.get(callee)!));
      } else if (onStack.has(callee)) {
        lowLink.set(name, Math.min(lowLink.get(name)!, indexByName.get(callee)!));
      }
    }
    if (lowLink.get(name) === indexByName.get(name)) {
      const group: string[] = [];
      while (true) {
        const member = stack.pop()!;
        onStack.delete(member);
        group.push(member);
        if (member === name) break;
      }
      const isRecursive =
        group.length > 1 || (group.length === 1 && defByName.get(group[0]!)!.calls.has(group[0]!));
      if (isRecursive) {
        for (const member of group) {
          const d = defByName.get(member)!;
          if (d.params.length === 0) {
            throw new Bend2RattleUnsupportedError(
              member,
              "recursive functions must take their structurally decreasing argument first",
            );
          }
          d.recursive = true;
        }
        recursiveGroups.push(group);
      }
    }
  };
  for (const d of defs) {
    if (!indexByName.has(d.shortName)) strongConnect(d.shortName);
  }

  const lowerProp = (
    term: LTerm,
    env: Map<number, string>,
    ctx: string,
    callsOut: Set<string>,
  ): IrProp => {
    if (term.$ === "Ann") return lowerProp(term.x, env, ctx, callsOut);
    if (term.$ === "Eql") {
      const eqType = parseIrType(term.T, `${ctx} eq type`, kernelNamespace, knownAdts);
      const lhs = lowerExpr(term.a, env, ctx, "law", callsOut);
      const rhs = lowerExpr(term.b, env, ctx, "law", callsOut);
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
          const safeName = toAnttIdent(cur.k);
          binders.push({ name: safeName, type: bType });
          env.set(cur.i, safeName);
        }
        cur = cur.B;
      }
      const conclusion = lowerProp(cur, env, `law ${shortName} conclusion`, callsOut);
      laws.push({
        fullName: name,
        shortName,
        binders,
        hypotheses,
        conclusion,
      });
    }
  }

  const ir: IrModule = {
    adts: layout.adts,
    ...(layout.trees && { trees: layout.trees }),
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
  if (ir.trees) checkTreeRecursion(ir, ir.trees);
  return ir;
}
