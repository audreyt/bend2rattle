#!/usr/bin/env bun
/**
 * Independent optional cross-check for generated Lean 4.37.1 modules (`B2R.lean`).
 *
 * Design principles:
 * - Zero shared emitter code: imports nothing from `src/`. Reads Bend sources
 *   only through the pinned Bend 2.0.41 compiler in `checker/book.ts`.
 * - Fail-closed Lean integrity gate: verifies source hygiene, fresh Lean 4.37.1
 *   elaboration (isolated `LEAN_PATH`, explicit timeouts), module imports,
 *   absence of axioms/opaques/sorry/unsafe/partial/native_decide/extern/
 *   implemented_by across all constants in `B2R`.
 * - Dual semantic cross-check over a finite, nontrivial domain of valid inputs:
 *   1. Function evaluation: compares Bend (`term_wnf`) vs Lean kernel reduction
 *      (`Meta.reduce`) on boundary-rich inputs for every audited function.
 *   2. Law-statement + perturbation probe: checks binder structure, ground
 *      hypothesis truth tables, ground conclusion values, and surface-level
 *      asymmetric function-perturbation probes on both Bend and Lean to catch
 *      correlated mistranslations of both functions and laws (as well as
 *      tautology laws, added/dropped hypotheses, and ignored arguments).
 *
 * Scope & honesty boundary:
 * - Supports structured pure `Nat`, `Bool`, non-dependent `Pair`, monomorphic
 *   non-recursive ADTs, pure functions over them, and first-order equations /
 *   inequalities / propositional combinations with hypotheses.
 * - Explicitly refuses out-of-scope inputs (IO, floats, U32/Char/String/List/
 *   Array/Word, higher-order/polymorphic/recursive/dependent/erased-field types,
 *   existential/nested quantifiers, `@unsafe`, foreign defs, remote packages).
 * - Finite-domain evaluation is a falsification / cross-check probe, NOT a
 *   formal proof of universal Bend-to-Lean equivalence, machine-code behavior,
 *   or Mathlib compatibility.
 */

import { existsSync, lstatSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { compiler, Source, TOO_LARGE, type Book, type Decl, type Engine, type Term } from "./book.ts";
import { file, sha256 } from "./pins.ts";
import { reject } from "./source.ts";

export const LEAN_AUDIT_CONTRACT_VERSION = "bend2rattle-lean-audit-v1" as const;

export const AUDIT_DISCLAIMER =
  "Finite-domain semantic cross-check plus Lean kernel elaboration and axiom audit. " +
  "This check can falsify mistranslated functions, mistranslated laws, tautologies, " +
  "spurious/missing hypotheses, and disallowed axioms; it is NOT a formal proof of " +
  "universal Bend-to-Lean equivalence, machine-code behavior, or Mathlib compatibility.";

export const DEFAULT_MAX_CASES_PER_FUNCTION = 64;
export const DEFAULT_MAX_CASES_PER_LAW = 48;
export const DEFAULT_PERTURBATION_CASES = 12;
export const DEFAULT_LEAN_TIMEOUT_MS = 30_000;
const BEND_STEP_BUDGET = 500_000;
const BEND_DEPTH_LIMIT = 128;
const LEAN_DECODE_FUEL = 4_096;
const LEAN_PROP_FUEL = 256;
const LEAN_SENTINEL = "__B2R_LEAN_AUDIT_JSON__ ";

export class UnsupportedAuditInputError extends Error {
  constructor(readonly context: string, readonly detail: string) {
    super(`[lean_audit unsupported] ${context}: ${detail}`);
    this.name = "UnsupportedAuditInputError";
  }
}

export interface LeanAuditContract {
  /** Lean namespace containing emitted declarations. Defaults to `"B2R"`. */
  readonly namespace?: string;
  /** Expected Lean version prefix (defaults to `"4.37.1"`). */
  readonly expectedLeanVersion?: string;
  /** Optional Bend function short name -> Lean name relative to namespace. */
  readonly functionNames?: Readonly<Record<string, string>>;
  /** Optional Bend law short name -> Lean theorem name relative to namespace. */
  readonly lawNames?: Readonly<Record<string, string>>;
  /** Optional Bend ADT short name -> Lean inductive/structure name relative to namespace. */
  readonly typeNames?: Readonly<Record<string, string>>;
  /**
   * Optional Bend constructor key (`"TypeName.CtorName"` or `"CtorName"`) ->
   * Lean constructor short name (final name segment).
   * Multi-constructor ADTs are NEVER matched positionally.
   */
  readonly constructorNames?: Readonly<Record<string, string>>;
  /**
   * Whether Lean's standard `Classical.choice` axiom is permitted alongside
   * `propext` and `Quot.sound` (defaults to `true`, since Lean tactics such as
   * `omega` depend on it). `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
   * and all custom/module axioms are always forbidden.
   */
  readonly allowClassicalChoice?: boolean;
}

export interface LeanAuditOptions {
  readonly kernelPath: string;
  readonly lawsPath?: string;
  /** Path to `B2R.lean` or a directory containing `B2R.lean`. */
  readonly leanPath: string;
  readonly contract?: LeanAuditContract;
  readonly maxCasesPerFunction?: number;
  readonly maxCasesPerLaw?: number;
  readonly timeoutMs?: number;
  readonly leanBin?: string;
  /** Optional pre-initialized pinned Bend engine to avoid reloading base.bend across calls. */
  readonly engine?: Engine;
}

export type AuditValue =
  | { readonly kind: "Nat"; readonly value: string }
  | { readonly kind: "Bool"; readonly value: boolean }
  | { readonly kind: "Pair"; readonly fst: AuditValue; readonly snd: AuditValue }
  | { readonly kind: "Adt"; readonly typeName: string; readonly ctorName: string; readonly args: readonly AuditValue[] };

export interface LeanAuditFailure {
  readonly kind:
    | "hygiene"
    | "lean_version"
    | "lean_elaboration"
    | "lean_timeout"
    | "integrity"
    | "schema"
    | "function_mismatch"
    | "law_counterexample"
    | "law_mismatch"
    | "perturbation_mismatch"
    | "probe_error";
  readonly target: string;
  readonly detail: string;
}

export interface IntegrityAuditResult {
  readonly hygieneFindings: readonly string[];
  readonly imports: readonly string[];
  readonly constantCount: number;
  readonly axiomsByDecl: Readonly<Record<string, readonly string[]>>;
  readonly findings: readonly string[];
}

export interface FunctionAuditResult {
  readonly bendName: string;
  readonly leanName: string;
  readonly origin: "kernel" | "laws";
  readonly casesTested: number;
  readonly passed: boolean;
  readonly mismatches: readonly string[];
}

export interface LawAuditResult {
  readonly bendName: string;
  readonly leanName: string;
  readonly valueBinders: number;
  readonly bendHypotheses: number;
  readonly leanHypotheses: number;
  readonly referencedFunctions: readonly string[];
  readonly casesTested: number;
  readonly hypothesisTrueCount: number;
  readonly hypothesisFalseCount: number;
  readonly perturbationChecks: number;
  readonly perturbationDistinguished: number;
  readonly passed: boolean;
  readonly mismatches: readonly string[];
}

export interface LeanAuditReport {
  readonly ok: boolean;
  readonly contractVersion: typeof LEAN_AUDIT_CONTRACT_VERSION;
  readonly disclaimer: string;
  readonly leanVersion: string;
  readonly b2rPath: string;
  readonly b2rSha256: string;
  readonly kernelPath: string;
  readonly kernelSha256: string;
  readonly lawsPath: string | null;
  readonly lawsSha256: string | null;
  readonly integrity: IntegrityAuditResult;
  readonly functions: readonly FunctionAuditResult[];
  readonly laws: readonly LawAuditResult[];
  readonly failures: readonly LeanAuditFailure[];
  readonly limits: readonly string[];
}

// ---------------------------------------------------------------------------
// Internal Bend & Lean schema types (no imports from src/)
// ---------------------------------------------------------------------------

type BendValueType =
  | { readonly kind: "Nat" }
  | { readonly kind: "Bool" }
  | { readonly kind: "Pair"; readonly fst: BendValueType; readonly snd: BendValueType }
  | {
      readonly kind: "Adt";
      readonly bendKey: string;
      readonly shortName: string;
      readonly ctors: readonly BendCtorSpec[];
    };

interface BendCtorSpec {
  readonly bendKey: string;
  readonly shortName: string;
  readonly fields: readonly { readonly name: string; readonly type: BendValueType }[];
}

interface BendFnSpec {
  readonly bendKey: string;
  readonly shortName: string;
  readonly origin: "kernel" | "laws";
  readonly params: readonly { readonly name: string; readonly type: BendValueType }[];
  readonly returnType: BendValueType;
}

type BendPropShape =
  | { readonly kind: "Eq"; readonly eqType: BendValueType }
  | { readonly kind: "Neq"; readonly eqType: BendValueType }
  | { readonly kind: "And"; readonly left: BendPropShape; readonly right: BendPropShape }
  | { readonly kind: "Or"; readonly left: BendPropShape; readonly right: BendPropShape }
  | { readonly kind: "Implies"; readonly premise: BendPropShape; readonly body: BendPropShape }
  | { readonly kind: "True" }
  | { readonly kind: "False" };

interface BendLawSpec {
  readonly bendKey: string;
  readonly shortName: string;
  readonly binders: readonly { readonly name: string; readonly type: BendValueType }[];
  readonly hypothesisCount: number;
  readonly conclusionShape: BendPropShape;
  readonly referencedFunctions: readonly string[];
}

interface BendInventory {
  readonly adts: readonly Extract<BendValueType, { readonly kind: "Adt" }>[];
  readonly functions: readonly BendFnSpec[];
  readonly laws: readonly BendLawSpec[];
}

interface LeanTypeExpr {
  readonly head: string;
  readonly args: readonly LeanTypeExpr[];
}

interface LeanCtorInfo {
  readonly fullName: string;
  readonly shortName: string;
  readonly fieldTypes: readonly LeanTypeExpr[];
}

interface LeanInductInfo {
  readonly fullName: string;
  readonly numParams: number;
  readonly ctors: readonly LeanCtorInfo[];
}

interface LeanFnInspect {
  readonly found: boolean;
  readonly kind: string;
  readonly safe: boolean;
  readonly params: readonly LeanTypeExpr[];
  readonly returnType?: LeanTypeExpr;
}

interface LeanLawInspect {
  readonly found: boolean;
  readonly kind: string;
  readonly isProp: boolean;
  readonly valueBinderTypes: readonly LeanTypeExpr[];
  readonly hypothesisCount: number;
  readonly propDependsOnHyp: boolean;
  readonly referencedConsts: readonly string[];
}

interface LeanInspectOutput {
  readonly imports: readonly string[];
  readonly constantCount: number;
  readonly integrityFindings: readonly string[];
  readonly axiomsByDecl: Readonly<Record<string, readonly string[]>>;
  readonly functions: Readonly<Record<string, LeanFnInspect>>;
  readonly laws: Readonly<Record<string, LeanLawInspect>>;
  readonly inductives: Readonly<Record<string, LeanInductInfo>>;
}

interface ResolvedTypeBinding {
  readonly key: string;
  readonly bendType: BendValueType;
  readonly leanTypeExpr: string;
  /** For Pair: single ctor full name (`Prod.mk` or custom struct ctor). */
  readonly pairCtor?: string;
  /** For Pair with Prod: type arguments `[fstLeanType, sndLeanType]`. */
  readonly pairTypeArgs?: readonly [string, string];
  /** For Adt: sorted-by-bend-shortName ctor bindings. */
  readonly adtCtors?: readonly {
    readonly bendShortName: string;
    readonly leanFullName: string;
    readonly fieldKeys: readonly string[];
  }[];
  /** For Adt: Lean full ctor name -> Bend short name. */
  readonly leanToBendCtor?: ReadonlyMap<string, string>;
}

interface ResolvedBindings {
  readonly namespace: string;
  readonly fnLeanNames: ReadonlyMap<string, string>;
  readonly lawLeanNames: ReadonlyMap<string, string>;
  readonly typesByKey: ReadonlyMap<string, ResolvedTypeBinding>;
  readonly fnParamTypeKeys: ReadonlyMap<string, readonly string[]>;
  readonly fnReturnTypeKey: ReadonlyMap<string, string>;
  readonly lawBinderTypeKeys: ReadonlyMap<string, readonly string[]>;
}

interface EvalPropResult {
  readonly holds: boolean;
  readonly propKind: string;
  readonly lhs?: AuditValue;
  readonly rhs?: AuditValue;
}

interface LawCaseEval {
  readonly hypHolds: boolean;
  readonly concl: EvalPropResult;
}

// ---------------------------------------------------------------------------
// Strict runtime guards (zero unsafe casts)
// ---------------------------------------------------------------------------

function isRecord(v: unknown): v is Record<string, unknown> {
  return typeof v === "object" && v !== null && !Array.isArray(v);
}

function getString(obj: Record<string, unknown>, key: string, ctx: string): string {
  const v = obj[key];
  if (typeof v !== "string") throw new TypeError(`Expected string for ${ctx}.${key}`);
  return v;
}

function getBool(obj: Record<string, unknown>, key: string, ctx: string): boolean {
  const v = obj[key];
  if (typeof v !== "boolean") throw new TypeError(`Expected boolean for ${ctx}.${key}`);
  return v;
}

function getNumber(obj: Record<string, unknown>, key: string, ctx: string): number {
  const v = obj[key];
  if (typeof v !== "number" || !Number.isFinite(v)) throw new TypeError(`Expected finite number for ${ctx}.${key}`);
  return v;
}

function getArray(obj: Record<string, unknown>, key: string, ctx: string): unknown[] {
  const v = obj[key];
  if (!Array.isArray(v)) throw new TypeError(`Expected array for ${ctx}.${key}`);
  return v;
}

function getRecord(obj: Record<string, unknown>, key: string, ctx: string): Record<string, unknown> {
  const v = obj[key];
  if (!isRecord(v)) throw new TypeError(`Expected object for ${ctx}.${key}`);
  return v;
}

function isLeanIdentifier(name: string): boolean {
  return /^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$/.test(name);
}

// ---------------------------------------------------------------------------
// Canonical value comparison, encoding, and universal probe arithmetic
// ---------------------------------------------------------------------------

export function auditValuesEqual(a: AuditValue, b: AuditValue): boolean {
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case "Nat":
      return b.kind === "Nat" && a.value === b.value;
    case "Bool":
      return b.kind === "Bool" && a.value === b.value;
    case "Pair":
      return b.kind === "Pair" && auditValuesEqual(a.fst, b.fst) && auditValuesEqual(a.snd, b.snd);
    case "Adt":
      return (
        b.kind === "Adt" &&
        a.ctorName === b.ctorName &&
        a.args.length === b.args.length &&
        a.args.every((x, i) => auditValuesEqual(x, b.args[i]!))
      );
  }
}

export function formatAuditValue(v: AuditValue): string {
  switch (v.kind) {
    case "Nat":
      return v.value;
    case "Bool":
      return v.value ? "true" : "false";
    case "Pair":
      return `(${formatAuditValue(v.fst)}, ${formatAuditValue(v.snd)})`;
    case "Adt":
      return v.args.length === 0
        ? v.ctorName
        : `${v.ctorName}(${v.args.map(formatAuditValue).join(", ")})`;
  }
}

function sortedAdtCtors(type: Extract<BendValueType, { readonly kind: "Adt" }>): readonly BendCtorSpec[] {
  return [...type.ctors].sort((a, b) => (a.shortName < b.shortName ? -1 : a.shortName > b.shortName ? 1 : 0));
}

/**
 * Deterministic canonical Nat encoding of any supported value.
 * Identical formula is emitted into `Probe.lean` so Bend and Lean compute
 * exact matching probe values for every perturbed function call.
 */
function encodeAuditValue(v: AuditValue, type: BendValueType): bigint {
  switch (type.kind) {
    case "Nat":
      if (v.kind !== "Nat") throw new TypeError("encodeAuditValue Nat mismatch");
      return BigInt(v.value);
    case "Bool":
      if (v.kind !== "Bool") throw new TypeError("encodeAuditValue Bool mismatch");
      return v.value ? 1n : 0n;
    case "Pair":
      if (v.kind !== "Pair") throw new TypeError("encodeAuditValue Pair mismatch");
      return encodeAuditValue(v.fst, type.fst) * 11n + encodeAuditValue(v.snd, type.snd) * 17n + 5n;
    case "Adt": {
      if (v.kind !== "Adt") throw new TypeError("encodeAuditValue Adt mismatch");
      const sorted = sortedAdtCtors(type);
      const idx = sorted.findIndex((c) => c.shortName === v.ctorName);
      if (idx < 0) throw new TypeError(`Unknown constructor ${v.ctorName} for ${type.shortName}`);
      const ctor = sorted[idx]!;
      let acc = BigInt(idx + 1);
      for (let r = 0; r < ctor.fields.length; r++) {
        acc += (encodeAuditValue(v.args[r]!, ctor.fields[r]!.type) + 1n) * BigInt(6 * r + 7);
      }
      return acc;
    }
  }
}

/**
 * Asymmetric Nat hash of an argument code vector and seed (`0` or `1`).
 * Guarantees opposite parity when swapping args `(0, 1)` of distinct codes,
 * and flips parity/mod-m constructor selection between seeds `0` and `1`
 * for all `m` in `2..12` (since 13 is prime).
 */
function probeArgHash(codes: readonly bigint[], seed: bigint): bigint {
  let base = 1n + seed * 13n;
  for (let j = 0; j < codes.length; j++) {
    base += (codes[j]! + 1n) * BigInt(4 * j + 3);
  }
  const orderBit = codes.length >= 2 && codes[0]! < codes[1]! ? 1n : 0n;
  const orderBit2 = codes.length >= 3 && codes[1]! < codes[2]! ? 2n : 0n;
  return base + orderBit + orderBit2;
}

function fromProbeNat(h: bigint, type: BendValueType): AuditValue {
  switch (type.kind) {
    case "Nat":
      return { kind: "Nat", value: (h + 1n).toString() };
    case "Bool":
      return { kind: "Bool", value: h % 2n === 1n };
    case "Pair":
      return {
        kind: "Pair",
        fst: fromProbeNat(h, type.fst),
        snd: fromProbeNat(h * 3n + 2n, type.snd),
      };
    case "Adt": {
      const sorted = sortedAdtCtors(type);
      const idx = Number(h % BigInt(sorted.length));
      const ctor = sorted[idx]!;
      const args = ctor.fields.map((f, r) => fromProbeNat(h * 5n + BigInt(r + 1), f.type));
      return { kind: "Adt", typeName: type.shortName, ctorName: ctor.shortName, args };
    }
  }
}

function computeProbeValue(fn: BendFnSpec, args: readonly AuditValue[], seed: bigint): AuditValue {
  const codes = args.map((arg, i) => encodeAuditValue(arg, fn.params[i]!.type));
  const h = probeArgHash(codes, seed);
  return fromProbeNat(h, fn.returnType);
}

// ---------------------------------------------------------------------------
// Section A: Independent Bend source loading, validation, and evaluation
// ---------------------------------------------------------------------------

function assertLocalBendImportsOnly(path: string, seen: Set<string>): void {
  const real = realpathSync(path);
  if (seen.has(real)) return;
  seen.add(real);
  const text = file(real).toString("utf8");
  for (const raw of text.split("\n")) {
    const line = raw.trim();
    if (!line || line.startsWith("#")) continue;
    if (!/^import\b/.test(line)) break;
    if (/^import\s+Base\s*(?:#.*)?$/.test(line)) continue;
    const match = /^import\s+(\.{1,2}\/\S+\.bend)\s+as\s+[A-Za-z_]\w*\s*(?:#.*)?$/.exec(line);
    if (!match) {
      throw new UnsupportedAuditInputError(
        path,
        `disallowed or nonlocal Bend import '${line}' (only 'import Base' and local relative .bend imports are audited)`,
      );
    }
    const target = resolve(dirname(real), match[1]!);
    if (!existsSync(target)) {
      throw new Error(`Imported Bend file not found: ${match[1]}`);
    }
    assertLocalBendImportsOnly(target, seen);
  }
}

async function loadBendSource(engine: Engine, kernelPath: string, lawsPath?: string): Promise<Source> {
  const absKernel = resolve(kernelPath);
  const absLaws = lawsPath ? resolve(lawsPath) : undefined;
  const importSeen = new Set<string>();
  assertLocalBendImportsOnly(absKernel, importSeen);
  if (absLaws) assertLocalBendImportsOnly(absLaws, importSeen);

  const scratch = realpathSync(mkdtempSync(join(tmpdir(), "b2r-lean-audit-bend-")));
  const prevBendLib = process.env.BEND_LIB;
  let overrideBendLib = false;
  if (prevBendLib === undefined) {
    // In sandboxed environments where ~/.bend/lib cannot be stat'd, point Bend's
    // package store at a non-existent temp path (remote packages are already
    // rejected above).
    try {
      lstatSync(join(homedir(), ".bend", "lib"));
    } catch (err) {
      if (isRecord(err) && err.code === "EPERM") {
        process.env.BEND_LIB = join(scratch, "no-packages");
        overrideBendLib = true;
      }
    }
  }
  try {
    const src = new Source(engine, absKernel, absLaws);
    await src.load(join(scratch, "Back.bend"));
    // Reject @unsafe and foreign definitions anywhere outside Base.
    for (const [key, decl] of Object.entries(src.book.tlds)) {
      if (decl.$ !== "Def" || key in engine.base.tlds) continue;
      if (decl.u) {
        throw new UnsupportedAuditInputError(key, "@unsafe Bend definitions are forbidden in lean_audit");
      }
      if (decl.i !== undefined) {
        throw new UnsupportedAuditInputError(key, "foreign imported Bend definitions are forbidden in lean_audit");
      }
      const allowedOpenLaw = key.startsWith("L:") && decl.l === true;
      if (decl.v === null && !allowedOpenLaw) {
        throw new UnsupportedAuditInputError(key, "definition has no body (open hole or unfinished definition)");
      }
    }
    return src;
  } finally {
    if (overrideBendLib) {
      delete process.env.BEND_LIB;
    }
    rmSync(scratch, { recursive: true, force: true });
  }
}

function stripBendNs(key: string): string {
  const idx = key.indexOf(":");
  return idx >= 0 ? key.slice(idx + 1) : key;
}

function callHoasUnary(fn: unknown, arg: unknown, ctx: string): unknown {
  if (typeof fn !== "function") {
    throw new UnsupportedAuditInputError(ctx, "expected Bend HOAS binder function");
  }
  return Reflect.apply(fn, undefined, [arg]);
}

function termHasVar(term: Term, targetLevel: number): boolean {
  switch (term.$) {
    case "Var":
      return term.i === targetLevel;
    case "All":
      return termHasVar(term.A, targetLevel) || termHasVar(term.B, targetLevel);
    case "App":
      return termHasVar(term.f, targetLevel) || termHasVar(term.x, targetLevel);
    case "Lam":
      return termHasVar(term.f, targetLevel);
    case "Let":
      return term.v.some((v) => termHasVar(v, targetLevel)) || termHasVar(term.f, targetLevel);
    case "Ctr":
    case "ADT":
      return term.x.some((x) => termHasVar(x, targetLevel));
    case "Typ":
      return termHasVar(term.g, targetLevel);
    case "Min":
      return termHasVar(term.a, targetLevel) || termHasVar(term.b, targetLevel);
    case "Mat":
      return termHasVar(term.h, targetLevel) || termHasVar(term.m, targetLevel);
    case "Eql":
      return termHasVar(term.a, targetLevel) || termHasVar(term.b, targetLevel) || termHasVar(term.T, targetLevel);
    case "Ann":
      return termHasVar(term.x, targetLevel) || termHasVar(term.T, targetLevel);
    case "Rwt":
      return termHasVar(term.e, targetLevel) || termHasVar(term.p, targetLevel) || termHasVar(term.f, targetLevel);
    default:
      return false;
  }
}

function collectTermRefs(term: Term, out: Set<string>): void {
  switch (term.$) {
    case "Ref":
      out.add(term.k);
      return;
    case "All":
      collectTermRefs(term.A, out);
      collectTermRefs(term.B, out);
      return;
    case "App":
      collectTermRefs(term.f, out);
      collectTermRefs(term.x, out);
      return;
    case "Lam":
      collectTermRefs(term.f, out);
      return;
    case "Let":
      for (const v of term.v) collectTermRefs(v, out);
      collectTermRefs(term.f, out);
      return;
    case "Ctr":
    case "ADT":
      for (const x of term.x) collectTermRefs(x, out);
      return;
    case "Typ":
      collectTermRefs(term.g, out);
      return;
    case "Min":
      collectTermRefs(term.a, out);
      collectTermRefs(term.b, out);
      return;
    case "Mat":
      collectTermRefs(term.h, out);
      collectTermRefs(term.m, out);
      return;
    case "Eql":
      collectTermRefs(term.a, out);
      collectTermRefs(term.b, out);
      collectTermRefs(term.T, out);
      return;
    case "Ann":
      collectTermRefs(term.x, out);
      collectTermRefs(term.T, out);
      return;
    case "Rwt":
      collectTermRefs(term.e, out);
      collectTermRefs(term.p, out);
      collectTermRefs(term.f, out);
      return;
    default:
      return;
  }
}

function isTypeReturningDef(source: Source, decl: Extract<Decl, { $: "Def" }>): boolean {
  let cur = source.bend.term_lower(decl.T, 0);
  while (cur.$ === "All") cur = cur.B;
  return cur.$ === "Typ";
}

function isBendNegatedEq(source: Source, raw: unknown, depth: number): { readonly eqTerm: unknown } | null {
  const w = source.bend.term_wnf(source.book, raw);
  if (!isRecord(w) || w.$ !== "All") return null;
  const dom = source.bend.term_wnf(source.book, w.A);
  if (!isRecord(dom) || dom.$ !== "Eql") return null;
  const body = source.bend.term_wnf(
    source.book,
    callHoasUnary(w.B, { $: "Var", k: "_", i: depth }, "negated equality"),
  );
  if (isRecord(body) && body.$ === "ADT" && body.k === "Empty") {
    return { eqTerm: dom };
  }
  return null;
}

function isBendProposition(source: Source, raw: unknown, depth: number): boolean {
  const w = source.bend.term_wnf(source.book, raw);
  if (!isRecord(w) || typeof w.$ !== "string") return false;
  if (w.$ === "Eql") return true;
  if (w.$ === "ADT" && (w.k === "Empty" || w.k === "Unit")) return true;
  if (isBendNegatedEq(source, w, depth) !== null) return true;
  if (w.$ === "ADT" && w.k === "Either" && Array.isArray(w.x) && w.x.length >= 2) {
    const left = w.x[w.x.length - 2];
    const right = w.x[w.x.length - 1];
    return isBendProposition(source, left, depth) && isBendProposition(source, right, depth);
  }
  if (w.$ === "ADT" && w.k === "Sigma" && Array.isArray(w.x) && w.x.length >= 4) {
    const a = w.x[w.x.length - 2];
    const bLam = source.bend.term_force(w.x[w.x.length - 1]);
    if (isRecord(bLam) && bLam.$ === "Lam") {
      const bBody = callHoasUnary(bLam.f, { $: "Var", k: "_", i: depth }, "Sigma proposition");
      return isBendProposition(source, a, depth) && isBendProposition(source, bBody, depth + 1);
    }
    return false;
  }
  if (w.$ === "All") {
    const body = callHoasUnary(w.B, { $: "Var", k: "_", i: depth }, "Implies proposition");
    return isBendProposition(source, w.A, depth) && isBendProposition(source, body, depth + 1);
  }
  return false;
}

function parseBendValueType(
  source: Source,
  raw: unknown,
  ctx: string,
  depth: number,
  adtCache: Map<string, Extract<BendValueType, { readonly kind: "Adt" }>>,
  activeAdts: Set<string>,
): BendValueType {
  const w = source.bend.term_wnf(source.book, raw);
  if (!isRecord(w) || typeof w.$ !== "string") {
    throw new UnsupportedAuditInputError(ctx, "invalid Bend type node");
  }
  if (w.$ === "Ann") {
    return parseBendValueType(source, w.x, ctx, depth, adtCache, activeAdts);
  }
  if (w.$ === "All") {
    throw new UnsupportedAuditInputError(ctx, "higher-order function types are outside the lean_audit subset");
  }
  if (w.$ === "Eql") {
    throw new UnsupportedAuditInputError(ctx, "equality proof types are not pure value types");
  }
  if (w.$ !== "ADT" || typeof w.k !== "string" || !Array.isArray(w.x)) {
    throw new UnsupportedAuditInputError(ctx, `unsupported Bend type form '${w.$}'`);
  }
  if (w.k === "Nat" && w.x.length === 0) return { kind: "Nat" };
  if (w.k === "Bool" && w.x.length === 0) return { kind: "Bool" };
  if (w.k === "Sigma") {
    if (w.x.length !== 4) {
      throw new UnsupportedAuditInputError(ctx, `unexpected Sigma arity (${w.x.length})`);
    }
    const fstRaw = w.x[2];
    const sndLam = source.bend.term_force(w.x[3]);
    if (!isRecord(sndLam) || sndLam.$ !== "Lam") {
      throw new UnsupportedAuditInputError(ctx, "malformed Sigma second component");
    }
    const sndVar = { $: "Var", k: "_", i: depth };
    const sndRaw = callHoasUnary(sndLam.f, sndVar, `${ctx}.snd`);
    const sndLowered = source.bend.term_lower(sndRaw, depth + 1);
    if (termHasVar(sndLowered, depth)) {
      throw new UnsupportedAuditInputError(ctx, "dependent Sigma pairs are outside the lean_audit subset");
    }
    if (isBendProposition(source, fstRaw, depth) || isBendProposition(source, sndRaw, depth + 1)) {
      throw new UnsupportedAuditInputError(ctx, "proof-carrying pairs are outside the lean_audit pure value subset");
    }
    const fst = parseBendValueType(source, fstRaw, `${ctx}.fst`, depth, adtCache, activeAdts);
    const snd = parseBendValueType(source, sndRaw, `${ctx}.snd`, depth + 1, adtCache, activeAdts);
    return { kind: "Pair", fst, snd };
  }
  if (!w.k.startsWith("K:") && !w.k.startsWith("L:")) {
    throw new UnsupportedAuditInputError(
      ctx,
      `Bend built-in or external type '${w.k}' is outside the lean_audit pure subset (supported: Nat, Bool, Pair, monomorphic non-recursive user ADTs)`,
    );
  }
  if (w.x.length !== 0) {
    throw new UnsupportedAuditInputError(ctx, `parameterized user ADT '${w.k}' is unsupported`);
  }
  const cached = adtCache.get(w.k);
  if (cached) return cached;
  if (activeAdts.has(w.k)) {
    throw new UnsupportedAuditInputError(ctx, `recursive ADT '${w.k}' is outside the non-recursive lean_audit subset`);
  }
  const decl = source.book.tlds[w.k];
  if (!decl || decl.$ !== "ADT") {
    throw new UnsupportedAuditInputError(ctx, `expected user ADT declaration for '${w.k}'`);
  }
  if (decl.n !== 0) {
    throw new UnsupportedAuditInputError(ctx, `polymorphic/indexed ADT '${w.k}' (arity ${decl.n}) is unsupported`);
  }
  if (decl.c.length === 0) {
    throw new UnsupportedAuditInputError(ctx, `empty zero-constructor ADT '${w.k}' is unsupported`);
  }

  activeAdts.add(w.k);
  try {
    const ctors: BendCtorSpec[] = [];
    for (const c of decl.c) {
      const fields: { readonly name: string; readonly type: BendValueType }[] = [];
      let cur: unknown = c.T;
      let fDepth = 0;
      while (true) {
        const fw = source.bend.term_wnf(source.book, cur);
        if (!isRecord(fw) || fw.$ !== "All") break;
        const quant = isRecord(fw.q) && typeof fw.q.$ === "string" ? fw.q.$ : "";
        const fieldName = typeof fw.k === "string" ? fw.k : `field${fDepth}`;
        if (quant === "None") {
          throw new UnsupportedAuditInputError(
            `${w.k}.${c.k}.${fieldName}`,
            "erased/proof fields in user ADTs are outside the lean_audit subset",
          );
        }
        if (isBendProposition(source, fw.A, fDepth)) {
          throw new UnsupportedAuditInputError(
            `${w.k}.${c.k}.${fieldName}`,
            "proposition/proof fields in user ADTs are outside the lean_audit subset",
          );
        }
        const fType = parseBendValueType(
          source,
          fw.A,
          `${w.k}.${c.k}.${fieldName}`,
          fDepth,
          adtCache,
          activeAdts,
        );
        fields.push({ name: fieldName, type: fType });
        cur = callHoasUnary(fw.B, { $: "Var", k: fieldName, i: fDepth }, `${w.k}.${c.k}`);
        fDepth++;
      }
      ctors.push({ bendKey: c.k, shortName: stripBendNs(c.k), fields });
    }
    const spec: Extract<BendValueType, { readonly kind: "Adt" }> = {
      kind: "Adt",
      bendKey: w.k,
      shortName: stripBendNs(w.k),
      ctors,
    };
    adtCache.set(w.k, spec);
    return spec;
  } finally {
    activeAdts.delete(w.k);
  }
}

function parseBendPropShape(
  source: Source,
  raw: unknown,
  ctx: string,
  depth: number,
  adtCache: Map<string, Extract<BendValueType, { readonly kind: "Adt" }>>,
  activeAdts: Set<string>,
  refsOut: Set<string>,
): BendPropShape {
  const w = source.bend.term_wnf(source.book, raw);
  if (!isRecord(w) || typeof w.$ !== "string") {
    throw new UnsupportedAuditInputError(ctx, "invalid Bend proposition node");
  }
  if (w.$ === "ADT" && w.k === "Unit") return { kind: "True" };
  if (w.$ === "ADT" && w.k === "Empty") return { kind: "False" };
  if (w.$ === "Eql") {
    const eqType = parseBendValueType(source, w.T, `${ctx} eq type`, depth, adtCache, activeAdts);
    collectTermRefs(source.bend.term_lower(w.a, depth), refsOut);
    collectTermRefs(source.bend.term_lower(w.b, depth), refsOut);
    return { kind: "Eq", eqType };
  }
  const neg = isBendNegatedEq(source, w, depth);
  if (neg !== null && isRecord(neg.eqTerm)) {
    const eqType = parseBendValueType(source, neg.eqTerm.T, `${ctx} neq type`, depth, adtCache, activeAdts);
    collectTermRefs(source.bend.term_lower(neg.eqTerm.a, depth), refsOut);
    collectTermRefs(source.bend.term_lower(neg.eqTerm.b, depth), refsOut);
    return { kind: "Neq", eqType };
  }
  if (w.$ === "ADT" && w.k === "Either" && Array.isArray(w.x) && w.x.length >= 2) {
    const left = parseBendPropShape(source, w.x[w.x.length - 2], `${ctx}.left`, depth, adtCache, activeAdts, refsOut);
    const right = parseBendPropShape(source, w.x[w.x.length - 1], `${ctx}.right`, depth, adtCache, activeAdts, refsOut);
    return { kind: "Or", left, right };
  }
  if (w.$ === "ADT" && w.k === "Sigma" && Array.isArray(w.x) && w.x.length >= 4) {
    const a = w.x[w.x.length - 2];
    const bLam = source.bend.term_force(w.x[w.x.length - 1]);
    if (!isRecord(bLam) || bLam.$ !== "Lam") {
      throw new UnsupportedAuditInputError(ctx, "malformed Sigma proposition");
    }
    const bBody = callHoasUnary(bLam.f, { $: "Var", k: "_", i: depth }, `${ctx}.right`);
    if (!isBendProposition(source, a, depth)) {
      throw new UnsupportedAuditInputError(ctx, "existential witnesses in laws are outside the lean_audit subset");
    }
    const left = parseBendPropShape(source, a, `${ctx}.left`, depth, adtCache, activeAdts, refsOut);
    const right = parseBendPropShape(source, bBody, `${ctx}.right`, depth + 1, adtCache, activeAdts, refsOut);
    return { kind: "And", left, right };
  }
  if (w.$ === "All") {
    if (!isBendProposition(source, w.A, depth)) {
      throw new UnsupportedAuditInputError(ctx, "nested value quantifiers inside law propositions are unsupported");
    }
    const premise = parseBendPropShape(source, w.A, `${ctx}.premise`, depth, adtCache, activeAdts, refsOut);
    const bodyRaw = callHoasUnary(w.B, { $: "Var", k: "_", i: depth }, `${ctx}.body`);
    const body = parseBendPropShape(source, bodyRaw, `${ctx}.body`, depth + 1, adtCache, activeAdts, refsOut);
    return { kind: "Implies", premise, body };
  }
  throw new UnsupportedAuditInputError(ctx, `unsupported Bend proposition shape '${w.$}'`);
}

function extractBendInventory(source: Source): BendInventory {
  const adtCache = new Map<string, Extract<BendValueType, { readonly kind: "Adt" }>>();
  const activeAdts = new Set<string>();
  const kernelFns: BendFnSpec[] = [];
  const lawHelperCandidates = new Map<string, Extract<Decl, { $: "Def" }>>();
  const lawDecls: [string, Extract<Decl, { $: "Def" }>][] = [];

  for (const key of source.book.order) {
    if (!key.startsWith("K:") && !key.startsWith("L:")) continue;
    const decl = source.book.tlds[key];
    if (!decl) continue;
    if (decl.$ === "ADT") {
      // Validate kernel ADTs upfront (law-only ADTs are validated if referenced by
      // audited functions or laws; unused law-only helpers shouldn't hide broken
      // laws, while used ones like Booking are strictly rejected when reached).
      if (key.startsWith("K:")) {
        parseBendValueType(source, { $: "ADT", k: key, x: [] }, key, 0, adtCache, activeAdts);
      }
      continue;
    }
    if (decl.x > 0) {
      throw new UnsupportedAuditInputError(key, "generic/template definitions are outside the lean_audit subset");
    }
    if (decl.l === true) {
      lawDecls.push([key, decl]);
      continue;
    }
    if (isTypeReturningDef(source, decl)) continue;
    if (key.startsWith("L:")) {
      lawHelperCandidates.set(key, decl);
      continue;
    }
    kernelFns.push(extractBendFn(source, key, "kernel", decl, adtCache, activeAdts));
  }

  if (kernelFns.length === 0) {
    throw new UnsupportedAuditInputError("kernel", "no auditable pure functions found in kernel.bend");
  }

  const allFnKeys = new Set<string>([
    ...kernelFns.map((f) => f.bendKey),
    ...lawHelperCandidates.keys(),
  ]);
  const usedLawHelpers = new Set<string>();
  const laws: BendLawSpec[] = [];

  for (const [key, decl] of lawDecls) {
    const shortName = stripBendNs(key);
    const binders: { readonly name: string; readonly type: BendValueType }[] = [];
    let hypothesisCount = 0;
    const refs = new Set<string>();
    let cur: unknown = decl.T;
    let depth = 0;
    let seenHyp = false;

    while (true) {
      const w = source.bend.term_wnf(source.book, cur);
      if (!isRecord(w) || w.$ !== "All") break;
      if (isBendNegatedEq(source, w, depth) !== null) break;
      const binderName = typeof w.k === "string" ? w.k : `x${depth}`;
      if (isBendProposition(source, w.A, depth)) {
        seenHyp = true;
        hypothesisCount++;
        parseBendPropShape(
          source,
          w.A,
          `law ${shortName} hyp ${binderName}`,
          depth,
          adtCache,
          activeAdts,
          refs,
        );
      } else {
        if (seenHyp) {
          throw new UnsupportedAuditInputError(
            `law ${shortName}`,
            `value binder '${binderName}' appears after a hypothesis binder`,
          );
        }
        const quant = isRecord(w.q) && typeof w.q.$ === "string" ? w.q.$ : "";
        if (quant === "None") {
          throw new UnsupportedAuditInputError(
            `law ${shortName} binder ${binderName}`,
            "erased/polymorphic law binders are outside the lean_audit subset",
          );
        }
        const bType = parseBendValueType(
          source,
          w.A,
          `law ${shortName} binder ${binderName}`,
          depth,
          adtCache,
          activeAdts,
        );
        binders.push({ name: binderName, type: bType });
      }
      cur = callHoasUnary(w.B, { $: "Var", k: binderName, i: depth }, `law ${shortName}`);
      depth++;
    }

    const conclusionShape = parseBendPropShape(
      source,
      cur,
      `law ${shortName} conclusion`,
      depth,
      adtCache,
      activeAdts,
      refs,
    );

    const referencedFunctions = [...refs].filter((r) => allFnKeys.has(r)).sort();
    for (const r of referencedFunctions) {
      if (lawHelperCandidates.has(r)) usedLawHelpers.add(r);
    }

    laws.push({
      bendKey: key,
      shortName,
      binders,
      hypothesisCount,
      conclusionShape,
      referencedFunctions,
    });
  }

  // Extract any LAWS.bend helper functions actually referenced by audited laws
  // (plus transitive helper dependencies in LAWS.bend).
  const helperQueue = [...usedLawHelpers];
  const lawFns: BendFnSpec[] = [];
  const extractedHelpers = new Set<string>();
  while (helperQueue.length > 0) {
    const key = helperQueue.shift()!;
    if (extractedHelpers.has(key)) continue;
    extractedHelpers.add(key);
    const decl = lawHelperCandidates.get(key);
    if (!decl) continue;
    lawFns.push(extractBendFn(source, key, "laws", decl, adtCache, activeAdts));
    if (decl.v !== null) {
      const bodyRefs = new Set<string>();
      collectTermRefs(source.bend.term_lower(decl.v, 0), bodyRefs);
      for (const r of bodyRefs) {
        if (lawHelperCandidates.has(r) && !extractedHelpers.has(r)) helperQueue.push(r);
      }
    }
  }

  return {
    adts: [...adtCache.values()],
    functions: [...kernelFns, ...lawFns],
    laws,
  };
}

function extractBendFn(
  source: Source,
  key: string,
  origin: "kernel" | "laws",
  decl: Extract<Decl, { $: "Def" }>,
  adtCache: Map<string, Extract<BendValueType, { readonly kind: "Adt" }>>,
  activeAdts: Set<string>,
): BendFnSpec {
  const shortName = stripBendNs(key);
  const params: { readonly name: string; readonly type: BendValueType }[] = [];
  let cur: unknown = decl.T;
  let depth = 0;
  while (true) {
    const w = source.bend.term_wnf(source.book, cur);
    if (!isRecord(w) || w.$ !== "All") break;
    const quant = isRecord(w.q) && typeof w.q.$ === "string" ? w.q.$ : "";
    const pName = typeof w.k === "string" ? w.k : `arg${depth}`;
    if (quant === "None") {
      throw new UnsupportedAuditInputError(
        `${key}(${pName})`,
        "erased/polymorphic parameters are outside the lean_audit subset",
      );
    }
    if (isBendProposition(source, w.A, depth)) {
      throw new UnsupportedAuditInputError(
        `${key}(${pName})`,
        "proof parameters in runtime functions are outside the lean_audit subset",
      );
    }
    const pType = parseBendValueType(source, w.A, `${key}(${pName})`, depth, adtCache, activeAdts);
    params.push({ name: pName, type: pType });
    cur = callHoasUnary(w.B, { $: "Var", k: pName, i: depth }, key);
    depth++;
  }
  const returnType = parseBendValueType(source, cur, `${key} return`, depth, adtCache, activeAdts);
  return { bendKey: key, shortName, origin, params, returnType };
}

// ---------------------------------------------------------------------------
// Bend value conversion & bounded pure evaluation (including HOAS perturbation)
// ---------------------------------------------------------------------------

function toBendTerm(v: AuditValue, type: BendValueType): unknown {
  switch (type.kind) {
    case "Nat": {
      if (v.kind !== "Nat") throw new TypeError("toBendTerm Nat mismatch");
      const n = BigInt(v.value);
      if (n < 0n || n > 10_000n) throw new RangeError(`Nat value out of audit evaluation bound: ${n}`);
      let cur: unknown = { $: "Ctr", k: "Zero", x: [] };
      for (let i = 0n; i < n; i++) {
        cur = { $: "Ctr", k: "Succ", x: [cur] };
      }
      return cur;
    }
    case "Bool":
      if (v.kind !== "Bool") throw new TypeError("toBendTerm Bool mismatch");
      return { $: "Ctr", k: v.value ? "True" : "False", x: [] };
    case "Pair":
      if (v.kind !== "Pair") throw new TypeError("toBendTerm Pair mismatch");
      return { $: "Ctr", k: "Tuple", x: [toBendTerm(v.fst, type.fst), toBendTerm(v.snd, type.snd)] };
    case "Adt": {
      if (v.kind !== "Adt") throw new TypeError("toBendTerm Adt mismatch");
      const ctor = type.ctors.find((c) => c.shortName === v.ctorName);
      if (!ctor) throw new TypeError(`Unknown Bend ctor ${v.ctorName} for ${type.shortName}`);
      return {
        $: "Ctr",
        k: ctor.bendKey,
        x: ctor.fields.map((f, i) => toBendTerm(v.args[i]!, f.type)),
      };
    }
  }
}

interface EvalBudget {
  steps: number;
}

function evalBendValue(
  book: Book,
  source: Source,
  term: unknown,
  type: BendValueType,
  budget: EvalBudget,
  depth = 0,
): AuditValue {
  if (depth > BEND_DEPTH_LIMIT) throw new Error("Bend evaluation depth limit exceeded");
  if (++budget.steps > BEND_STEP_BUDGET) throw new Error("Bend evaluation step budget exceeded");

  let w: unknown;
  try {
    w = source.bend.term_wnf(book, term);
  } catch (err) {
    if (err instanceof RangeError) throw new Error(TOO_LARGE, { cause: err });
    throw err;
  }
  if (!isRecord(w) || typeof w.$ !== "string") {
    throw new Error("Bend evaluator returned non-term node");
  }
  if (w.$ === "Ann") {
    return evalBendValue(book, source, w.x, type, budget, depth + 1);
  }

  switch (type.kind) {
    case "Nat": {
      let acc = 0n;
      let cur: unknown = w;
      while (true) {
        if (++budget.steps > BEND_STEP_BUDGET) throw new Error("Bend Nat step budget exceeded");
        const nw = cur === w ? cur : source.bend.term_wnf(book, cur);
        if (!isRecord(nw) || typeof nw.$ !== "string") {
          throw new Error("Non-canonical Nat term from Bend");
        }
        if (nw.$ === "Ann") {
          cur = nw.x;
          continue;
        }
        if (nw.$ === "Lit" && nw.k === "Nat" && typeof nw.v === "number" && Number.isInteger(nw.v) && nw.v >= 0) {
          return { kind: "Nat", value: (acc + BigInt(nw.v)).toString() };
        }
        if (nw.$ === "Ctr" && nw.k === "Zero" && Array.isArray(nw.x) && nw.x.length === 0) {
          return { kind: "Nat", value: acc.toString() };
        }
        if (nw.$ === "Ctr" && nw.k === "Succ" && Array.isArray(nw.x) && nw.x.length === 1) {
          acc += 1n;
          cur = nw.x[0];
          continue;
        }
        throw new Error(`Expected canonical Nat from Bend, got '${nw.$}' (${String(nw.k ?? "")})`);
      }
    }
    case "Bool": {
      if (w.$ === "Ctr" && w.k === "True" && Array.isArray(w.x) && w.x.length === 0) {
        return { kind: "Bool", value: true };
      }
      if (w.$ === "Ctr" && w.k === "False" && Array.isArray(w.x) && w.x.length === 0) {
        return { kind: "Bool", value: false };
      }
      throw new Error(`Expected canonical Bool from Bend, got '${w.$}' (${String(w.k ?? "")})`);
    }
    case "Pair": {
      if (w.$ === "Ctr" && w.k === "Tuple" && Array.isArray(w.x) && w.x.length === 2) {
        return {
          kind: "Pair",
          fst: evalBendValue(book, source, w.x[0], type.fst, budget, depth + 1),
          snd: evalBendValue(book, source, w.x[1], type.snd, budget, depth + 1),
        };
      }
      throw new Error(`Expected canonical Pair Tuple from Bend, got '${w.$}' (${String(w.k ?? "")})`);
    }
    case "Adt": {
      if (w.$ !== "Ctr" || typeof w.k !== "string" || !Array.isArray(w.x)) {
        throw new Error(`Expected canonical ${type.shortName} constructor from Bend, got '${w.$}'`);
      }
      const wx = w.x;
      const ctor = type.ctors.find((c) => c.bendKey === w.k);
      if (!ctor || wx.length !== ctor.fields.length) {
        throw new Error(`Unexpected constructor '${w.k}' for Bend ADT ${type.shortName}`);
      }
      const args = ctor.fields.map((f, i) => evalBendValue(book, source, wx[i], f.type, budget, depth + 1));
      return { kind: "Adt", typeName: type.shortName, ctorName: ctor.shortName, args };
    }
  }
}

function evalBendFunction(
  source: Source,
  fn: BendFnSpec,
  args: readonly AuditValue[],
): AuditValue {
  let term: unknown = { $: "Ref", k: fn.bendKey };
  for (let i = 0; i < fn.params.length; i++) {
    term = { $: "App", f: term, x: toBendTerm(args[i]!, fn.params[i]!.type) };
  }
  return evalBendValue(source.book, source, term, fn.returnType, { steps: 0 });
}

/**
 * Replaces ONLY surface occurrences of `Ref(targetKey)` inside a Bend HOAS
 * term with `Ref(replacementKey)`, leaving `book.tlds[targetKey]` untouched
 * so internal calls inside other functions retain their original semantics —
 * matching Lean's `Expr.replace` on an elaborated theorem type.
 */
function replaceRefHoas(
  node: unknown,
  targetKey: string,
  replacementKey: string,
  seen: WeakMap<object, unknown> = new WeakMap(),
): unknown {
  if (typeof node !== "object" || node === null) return node;
  if (Array.isArray(node)) {
    return node.map((item) => replaceRefHoas(item, targetKey, replacementKey, seen));
  }
  const cached = seen.get(node);
  if (cached !== undefined) return cached;
  if (!isRecord(node) || typeof node.$ !== "string") return node;
  if (node.$ === "Ref" && node.k === targetKey) {
    return { ...node, k: replacementKey };
  }
  const out: Record<string, unknown> = {};
  seen.set(node, out);
  for (const [k, v] of Object.entries(node)) {
    if (k === "s") {
      out[k] = v;
    } else if (typeof v === "function") {
      out[k] = (...args: unknown[]) =>
        replaceRefHoas(Reflect.apply(v, undefined, args), targetKey, replacementKey, seen);
    } else {
      out[k] = replaceRefHoas(v, targetKey, replacementKey, seen);
    }
  }
  return out;
}

const PROBE_REF_KEY = "__b2r_audit_probe__";

function makeBendProbeBook(
  source: Source,
  fn: BendFnSpec,
  seed: bigint,
  budget: EvalBudget,
): Book {
  const probeBook: Book = {
    ...source.book,
    tlds: { ...source.book.tlds },
  };
  const buildLam = (idx: number, acc: AuditValue[]): unknown => {
    if (idx === fn.params.length) {
      const result = computeProbeValue(fn, acc, seed);
      return toBendTerm(result, fn.returnType);
    }
    const param = fn.params[idx]!;
    return {
      $: "Lam",
      k: param.name,
      f: (rawArg: unknown) => {
        const val = evalBendValue(probeBook, source, rawArg, param.type, budget);
        return buildLam(idx + 1, [...acc, val]);
      },
    };
  };
  const orig = source.book.tlds[fn.bendKey];
  if (!orig || orig.$ !== "Def") throw new Error(`Missing Bend def ${fn.bendKey} for probe`);
  probeBook.tlds[PROBE_REF_KEY] = {
    ...orig,
    v: buildLam(0, []),
  };
  return probeBook;
}

function evalBendProp(
  evalBook: Book,
  source: Source,
  rawProp: unknown,
  shape: BendPropShape,
  perturbation: { readonly targetKey: string } | undefined,
  budget: EvalBudget,
): EvalPropResult {
  // Unfold transparent Type aliases (e.g. Real(slot)) in the original book first.
  const w = source.bend.term_wnf(source.book, rawProp);
  if (!isRecord(w) || typeof w.$ !== "string") {
    throw new Error("Invalid Bend proposition term during evaluation");
  }
  const rewrite = (t: unknown): unknown =>
    perturbation ? replaceRefHoas(t, perturbation.targetKey, PROBE_REF_KEY) : t;

  switch (shape.kind) {
    case "True":
      return { holds: true, propKind: "True" };
    case "False":
      return { holds: false, propKind: "False" };
    case "Eq": {
      if (w.$ !== "Eql") throw new Error(`Expected Eql node, got ${w.$}`);
      const lhs = evalBendValue(evalBook, source, rewrite(w.a), shape.eqType, budget);
      const rhs = evalBendValue(evalBook, source, rewrite(w.b), shape.eqType, budget);
      return { holds: auditValuesEqual(lhs, rhs), propKind: "Eq", lhs, rhs };
    }
    case "Neq": {
      const neg = isBendNegatedEq(source, w, 0);
      if (!neg || !isRecord(neg.eqTerm)) throw new Error(`Expected negated Eql node, got ${w.$}`);
      const lhs = evalBendValue(evalBook, source, rewrite(neg.eqTerm.a), shape.eqType, budget);
      const rhs = evalBendValue(evalBook, source, rewrite(neg.eqTerm.b), shape.eqType, budget);
      return { holds: !auditValuesEqual(lhs, rhs), propKind: "Neq", lhs, rhs };
    }
    case "And": {
      if (w.$ !== "ADT" || w.k !== "Sigma" || !Array.isArray(w.x) || w.x.length < 4) {
        throw new Error(`Expected Sigma conjunction, got ${w.$}`);
      }
      const bLam = source.bend.term_force(w.x[w.x.length - 1]);
      if (!isRecord(bLam) || bLam.$ !== "Lam") throw new Error("Malformed Sigma conjunction");
      const l = evalBendProp(evalBook, source, w.x[w.x.length - 2], shape.left, perturbation, budget);
      const r = evalBendProp(
        evalBook,
        source,
        callHoasUnary(bLam.f, { $: "Var", k: "_", i: 0 }, "And.right"),
        shape.right,
        perturbation,
        budget,
      );
      return { holds: l.holds && r.holds, propKind: "And" };
    }
    case "Or": {
      if (w.$ !== "ADT" || w.k !== "Either" || !Array.isArray(w.x) || w.x.length < 2) {
        throw new Error(`Expected Either disjunction, got ${w.$}`);
      }
      const l = evalBendProp(evalBook, source, w.x[w.x.length - 2], shape.left, perturbation, budget);
      const r = evalBendProp(evalBook, source, w.x[w.x.length - 1], shape.right, perturbation, budget);
      return { holds: l.holds || r.holds, propKind: "Or" };
    }
    case "Implies": {
      if (w.$ !== "All") throw new Error(`Expected All implication, got ${w.$}`);
      const p = evalBendProp(evalBook, source, w.A, shape.premise, perturbation, budget);
      const b = evalBendProp(
        evalBook,
        source,
        callHoasUnary(w.B, { $: "Var", k: "_", i: 0 }, "Implies.body"),
        shape.body,
        perturbation,
        budget,
      );
      return { holds: !p.holds || b.holds, propKind: "Implies" };
    }
  }
}

function evalBendLawCase(
  source: Source,
  law: BendLawSpec,
  values: readonly AuditValue[],
  perturbation?: { readonly fn: BendFnSpec; readonly seed: bigint },
): LawCaseEval {
  const decl = source.book.tlds[law.bendKey];
  if (!decl || decl.$ !== "Def") throw new Error(`Missing Bend law ${law.bendKey}`);
  const budget: EvalBudget = { steps: 0 };
  const evalBook = perturbation ? makeBendProbeBook(source, perturbation.fn, perturbation.seed, budget) : source.book;
  const pertSpec = perturbation ? { targetKey: perturbation.fn.bendKey } : undefined;

  // Instantiate all value binders with concrete Bend terms, then inspect hypotheses.
  let cur: unknown = decl.T;
  const adtCache = new Map<string, Extract<BendValueType, { readonly kind: "Adt" }>>();
  const activeAdts = new Set<string>();
  const dummyRefs = new Set<string>();

  for (let i = 0; i < law.binders.length; i++) {
    const w = source.bend.term_wnf(source.book, cur);
    if (!isRecord(w) || w.$ !== "All") throw new Error(`Law ${law.shortName} binder ${i} missing`);
    cur = callHoasUnary(w.B, toBendTerm(values[i]!, law.binders[i]!.type), law.shortName);
  }

  let hypHolds = true;
  for (let h = 0; h < law.hypothesisCount; h++) {
    const w = source.bend.term_wnf(source.book, cur);
    if (!isRecord(w) || w.$ !== "All") throw new Error(`Law ${law.shortName} hyp ${h} missing`);
    const hypShape = parseBendPropShape(source, w.A, `${law.shortName} hyp ${h}`, 0, adtCache, activeAdts, dummyRefs);
    const hypRes = evalBendProp(evalBook, source, w.A, hypShape, pertSpec, budget);
    if (!hypRes.holds) hypHolds = false;
    cur = callHoasUnary(w.B, { $: "Var", k: "_", i: h }, law.shortName);
  }

  const concl = evalBendProp(evalBook, source, cur, law.conclusionShape, pertSpec, budget);
  return { hypHolds, concl };
}

// ---------------------------------------------------------------------------
// Section B: Independent finite-domain input generator
// ---------------------------------------------------------------------------

const BASE_NATS: readonly bigint[] = [0n, 1n, 2n, 3n, 5n, 8n, 13n];

function samplesForType(type: BendValueType, maxPerType = 12): AuditValue[] {
  switch (type.kind) {
    case "Nat":
      return BASE_NATS.slice(0, maxPerType).map((n) => ({ kind: "Nat", value: n.toString() }));
    case "Bool":
      return [
        { kind: "Bool", value: false },
        { kind: "Bool", value: true },
      ];
    case "Pair": {
      // Explicitly seed asymmetric, boundary, equal, and zero pairs for Nat × Nat.
      if (type.fst.kind === "Nat" && type.snd.kind === "Nat") {
        const pairs: readonly (readonly [bigint, bigint])[] = [
          [0n, 0n],
          [0n, 3n],
          [3n, 0n],
          [1n, 2n],
          [2n, 1n],
          [3n, 3n],
          [2n, 5n],
          [5n, 2n],
          [7n, 13n],
          [13n, 7n],
        ];
        return pairs.slice(0, maxPerType).map(([a, b]) => ({
          kind: "Pair",
          fst: { kind: "Nat", value: a.toString() },
          snd: { kind: "Nat", value: b.toString() },
        }));
      }
      const lefts = samplesForType(type.fst, 6);
      const rights = samplesForType(type.snd, 6);
      const out: AuditValue[] = [];
      for (let i = 0; i < lefts.length && out.length < maxPerType; i++) {
        for (let j = 0; j < rights.length && out.length < maxPerType; j++) {
          out.push({ kind: "Pair", fst: lefts[i]!, snd: rights[(j + i) % rights.length]! });
        }
      }
      return out;
    }
    case "Adt": {
      const sorted = sortedAdtCtors(type);
      const out: AuditValue[] = [];
      for (const ctor of sorted) {
        if (ctor.fields.length === 0) {
          out.push({ kind: "Adt", typeName: type.shortName, ctorName: ctor.shortName, args: [] });
          continue;
        }
        if (ctor.fields.length === 2 && ctor.fields[0]!.type.kind === "Nat" && ctor.fields[1]!.type.kind === "Nat") {
          const pairs: readonly (readonly [bigint, bigint])[] = [
            [0n, 0n],
            [0n, 2n],
            [2n, 0n],
            [1n, 3n],
            [3n, 3n],
            [3n, 5n],
            [5n, 2n],
            [2n, 7n],
            [7n, 4n],
            [4n, 9n],
          ];
          for (const [a, b] of pairs) {
            if (out.length >= maxPerType) break;
            out.push({
              kind: "Adt",
              typeName: type.shortName,
              ctorName: ctor.shortName,
              args: [
                { kind: "Nat", value: a.toString() },
                { kind: "Nat", value: b.toString() },
              ],
            });
          }
          continue;
        }
        const fieldSamples = ctor.fields.map((f) => samplesForType(f.type, 5));
        const rows = cartesianSample(fieldSamples, Math.max(2, Math.floor(maxPerType / sorted.length)));
        for (const args of rows) {
          out.push({ kind: "Adt", typeName: type.shortName, ctorName: ctor.shortName, args });
        }
      }
      return out.slice(0, maxPerType);
    }
  }
}

function cartesianSample(pools: readonly (readonly AuditValue[])[], limit: number): AuditValue[][] {
  if (pools.length === 0) return [[]];
  let total = 1;
  for (const p of pools) {
    if (p.length === 0) return [];
    total = Math.min(Number.MAX_SAFE_INTEGER, total * p.length);
  }
  if (total <= limit) {
    const out: AuditValue[][] = [];
    for (let idx = 0; idx < total; idx++) {
      let rem = idx;
      const row: AuditValue[] = [];
      for (let j = pools.length - 1; j >= 0; j--) {
        const p = pools[j]!;
        row[j] = p[rem % p.length]!;
        rem = Math.floor(rem / p.length);
      }
      out.push(row);
    }
    return out;
  }
  const out: AuditValue[][] = [];
  const seen = new Set<string>();
  // Stratified strided selection across the full Cartesian product.
  for (let i = 0; i < limit * 3 && out.length < limit; i++) {
    let rem = Math.floor((i * total) / limit) + ((i * 7) % 11);
    const row: AuditValue[] = [];
    for (let j = 0; j < pools.length; j++) {
      const p = pools[j]!;
      row.push(p[rem % p.length]!);
      rem = Math.floor(rem / p.length);
    }
    const key = JSON.stringify(row);
    if (!seen.has(key)) {
      seen.add(key);
      out.push(row);
    }
  }
  return out;
}

function tupleKey(row: readonly AuditValue[]): string {
  return JSON.stringify(row);
}

/**
 * Generates deterministic, boundary-rich input tuples for a parameter list.
 * Explicitly seeds relational Nat boundaries (`a=0`, `a=b`, `a=b-1`, `a=b+1`,
 * `a>b` with `b>0`, asymmetric `a<b`, zero-underflow) so off-by-one `<`/`<=`
 * bugs, removed balance checks, argument swaps, and no-op stubs are always hit.
 */
function generateInputTuples(params: readonly { readonly type: BendValueType }[], maxCases: number): AuditValue[][] {
  if (params.length === 0) return [[]];
  const limit = Math.max(1, maxCases);
  const out: AuditValue[][] = [];
  const seen = new Set<string>();
  const add = (row: AuditValue[]) => {
    if (out.length >= limit) return;
    const key = tupleKey(row);
    if (!seen.has(key)) {
      seen.add(key);
      out.push(row);
    }
  };

  // Dedicated relational seeds for 2-Nat and 3-Nat signatures (e.g. transfer, enough).
  const allNat = params.every((p) => p.type.kind === "Nat");
  if (allNat && params.length === 3) {
    const seeds: readonly (readonly [bigint, bigint, bigint])[] = [
      [0n, 0n, 0n],
      [0n, 5n, 2n],
      [1n, 0n, 4n],
      [2n, 5n, 1n], // amount < payer, asymmetric
      [5n, 5n, 1n], // amount == payer (exact boundary: catches < vs <=)
      [4n, 5n, 1n], // amount == payer - 1
      [6n, 5n, 1n], // amount == payer + 1 (just over balance)
      [5n, 3n, 1n], // amount > payer > 0, payee > 0 (catches removed balance check!)
      [2n, 7n, 1n], // payer - amount != amount, payer != payee
      [7n, 2n, 3n], // amount > payer, asymmetric
      [7n, 13n, 4n], // larger asymmetric under balance
      [13n, 7n, 4n], // larger asymmetric over balance
      [3n, 8n, 0n], // zero payee
      [8n, 0n, 3n], // zero payer, nonzero amount
      [1n, 1n, 2n],
      [2n, 1n, 2n],
    ];
    for (const [a, b, c] of seeds) {
      add([
        { kind: "Nat", value: a.toString() },
        { kind: "Nat", value: b.toString() },
        { kind: "Nat", value: c.toString() },
      ]);
    }
  } else if (allNat && params.length === 2) {
    const seeds: readonly (readonly [bigint, bigint])[] = [
      [0n, 0n],
      [0n, 1n],
      [1n, 0n],
      [1n, 1n],
      [2n, 3n],
      [3n, 2n],
      [3n, 3n],
      [4n, 5n],
      [5n, 4n],
      [2n, 7n],
      [7n, 2n],
      [7n, 13n],
      [13n, 7n],
    ];
    for (const [a, b] of seeds) {
      add([
        { kind: "Nat", value: a.toString() },
        { kind: "Nat", value: b.toString() },
      ]);
    }
  }

  const pools = params.map((p) => samplesForType(p.type, params.length === 1 ? Math.min(limit, 16) : 10));
  for (const row of cartesianSample(pools, limit)) {
    add(row);
  }
  return out;
}

// ---------------------------------------------------------------------------
// Section C: Lean 4.37.1 source hygiene screen & bounded subprocess runner
// ---------------------------------------------------------------------------

function stripLeanCommentsAndStrings(src: string): string {
  const out: string[] = [];
  let i = 0;
  let blockDepth = 0;
  while (i < src.length) {
    const ch = src[i]!;
    const next = src[i + 1];
    if (blockDepth > 0) {
      if (ch === "/" && next === "-") {
        blockDepth++;
        out.push("  ");
        i += 2;
      } else if (ch === "-" && next === "/") {
        blockDepth--;
        out.push("  ");
        i += 2;
      } else {
        out.push(ch === "\n" ? "\n" : " ");
        i++;
      }
      continue;
    }
    if (ch === "/" && next === "-") {
      blockDepth = 1;
      out.push("  ");
      i += 2;
      continue;
    }
    if (ch === "-" && next === "-") {
      while (i < src.length && src[i] !== "\n") {
        out.push(" ");
        i++;
      }
      continue;
    }
    if (ch === '"') {
      out.push(" ");
      i++;
      while (i < src.length) {
        const c = src[i]!;
        if (c === "\\") {
          out.push("  ");
          i += 2;
          continue;
        }
        out.push(c === "\n" ? "\n" : " ");
        i++;
        if (c === '"') break;
      }
      continue;
    }
    out.push(ch);
    i++;
  }
  return out.join("");
}

const FORBIDDEN_CODE_PATTERNS: readonly { readonly label: string; readonly re: RegExp }[] = [
  { label: "sorry", re: /\bsorry\b/ },
  { label: "sorryAx", re: /\bsorryAx\b/ },
  { label: "admit", re: /\badmit\b/ },
  { label: "axiom", re: /\baxiom\b/ },
  { label: "opaque", re: /\bopaque\b/ },
  { label: "unsafe", re: /\bunsafe\b/ },
  { label: "partial", re: /\bpartial\b/ },
  { label: "native_decide", re: /\bnative_decide\b/ },
  { label: "ofReduceBool/trustCompiler", re: /\b(?:ofReduceBool|trustCompiler)\b/ },
  { label: "implemented_by", re: /\bimplemented_by\b/ },
  { label: "extern", re: /\bextern\b/ },
  { label: "csimp", re: /\bcsimp\b/ },
  { label: "macro", re: /\b(?:macro|macro_rules)\b/ },
  { label: "elab", re: /\b(?:elab|elab_rules|command_elab|term_elab)\b/ },
  { label: "syntax/notation", re: /\b(?:syntax|declare_syntax_cat|notation|infix|infixl|infixr|prefix|postfix)\b/ },
  { label: "initialize", re: /\b(?:initialize|builtin_initialize)\b/ },
  { label: "run_cmd/run_meta", re: /\b(?:run_cmd|run_meta)\b/ },
  { label: "#eval/#guard", re: /#(?:eval|guard|reduce|check_failure)\b/ },
  { label: "noncomputable", re: /\bnoncomputable\b/ },
  { label: "open Lean", re: /\bopen\s+Lean\b/ },
];

const ALLOWED_SET_OPTION = /^(?:autoImplicit|relaxedAutoImplicit|linter\.[A-Za-z0-9_.]+)$/;

export function checkLeanSourceHygiene(source: string, namespace = "B2R"): string[] {
  const findings: string[] = [];
  if (!source.trim()) {
    findings.push("B2R.lean is empty");
    return findings;
  }
  const stripped = stripLeanCommentsAndStrings(source);

  // Check imports: only `import Std` (or `import Std.*`) permitted.
  const importMatches = [...stripped.matchAll(/^\s*import\s+([^\s]+)(.*)$/gm)];
  if (importMatches.length === 0) {
    findings.push("missing 'import Std' header");
  }
  for (const m of importMatches) {
    const mod = m[1] ?? "";
    const trailing = (m[2] ?? "").trim();
    if (trailing !== "" || !(mod === "Std" || /^Std\.[A-Za-z0-9_.]+$/.test(mod))) {
      findings.push(`disallowed Lean import '${(m[0] ?? "").trim()}' (only 'import Std' is allowed)`);
    }
  }

  // Require target namespace declaration.
  const nsRe = new RegExp(`^\\s*namespace\\s+${namespace.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}\\b`, "m");
  if (!nsRe.test(stripped)) {
    findings.push(`missing 'namespace ${namespace}' declaration`);
  }

  // Forbid dangerous escape hatches, proof holes, and metaprogramming commands.
  for (const { label, re } of FORBIDDEN_CODE_PATTERNS) {
    if (re.test(stripped)) {
      findings.push(`forbidden Lean construct in B2R.lean: ${label}`);
    }
  }

  // Restrict set_option strictly to harmless elaboration/linter options.
  for (const m of stripped.matchAll(/\bset_option\s+([A-Za-z0-9_.]+)/g)) {
    const opt = m[1] ?? "";
    if (!ALLOWED_SET_OPTION.test(opt)) {
      findings.push(`disallowed set_option '${opt}' in B2R.lean`);
    }
  }

  return findings;
}

interface LeanRunResult {
  readonly exitCode: number;
  readonly stdout: string;
  readonly stderr: string;
  readonly timedOut: boolean;
  readonly durationMs: number;
}

async function runLean(
  leanBin: string,
  args: readonly string[],
  leanPath: string | undefined,
  timeoutMs: number,
): Promise<LeanRunResult> {
  const env: Record<string, string> = {};
  for (const [k, v] of Object.entries(process.env)) {
    if (v !== undefined && k !== "LEAN_PATH") env[k] = v;
  }
  if (leanPath !== undefined) env.LEAN_PATH = leanPath;

  const start = performance.now();
  const spawnLean = () =>
    Bun.spawn([leanBin, ...args], {
      env,
      stdin: "ignore",
      stdout: "pipe",
      stderr: "pipe",
    });
  let child: ReturnType<typeof spawnLean>;
  try {
    child = spawnLean();
  } catch (err) {
    return {
      exitCode: 127,
      stdout: "",
      stderr: err instanceof Error ? err.message : String(err),
      timedOut: false,
      durationMs: Math.round(performance.now() - start),
    };
  }

  let timedOut = false;
  const timer = setTimeout(() => {
    timedOut = true;
    try {
      child.kill("SIGTERM");
    } catch {
      // ignore if already exited
    }
    setTimeout(() => {
      try {
        child.kill("SIGKILL");
      } catch {
        // ignore if already exited
      }
    }, 1000).unref();
  }, timeoutMs);

  try {
    const [stdout, stderr, exitCode] = await Promise.all([
      new Response(child.stdout).text(),
      new Response(child.stderr).text(),
      child.exited,
    ]);
    return {
      exitCode: timedOut ? 124 : exitCode,
      stdout,
      stderr,
      timedOut,
      durationMs: Math.round(performance.now() - start),
    };
  } finally {
    clearTimeout(timer);
  }
}

// ---------------------------------------------------------------------------
// Section D: Pass 1 (`Inspect.lean`) generation and schema verification
// ---------------------------------------------------------------------------

function leanNameLiteral(name: string): string {
  if (!isLeanIdentifier(name)) throw new TypeError(`Invalid Lean identifier: ${name}`);
  return `\`${name}`;
}

function buildInspectLean(
  namespace: string,
  expectedFnNames: readonly string[],
  expectedLawNames: readonly string[],
  allowClassicalChoice: boolean,
): string {
  const allowedAxioms = allowClassicalChoice
    ? "[`propext, `Classical.choice, `Quot.sound]"
    : "[`propext, `Quot.sound]";
  const fnList = expectedFnNames.map(leanNameLiteral).join(", ");
  const lawList = expectedLawNames.map(leanNameLiteral).join(", ");

  return `import Lean
import B2R

namespace B2RAuditInspect
open Lean Meta

def allowedAxioms : List Name := ${allowedAxioms}
def targetNs : String := ${JSON.stringify(namespace)}

def isAllowedImport (m : Name) : Bool :=
  let s := m.toString
  s == "Init" || s.startsWith "Init." || s == "Std" || s.startsWith "Std."

def isInductCtorIdx (env : Environment) (c : Name) : Bool :=
  match c with
  | .str parent "ctorIdx" =>
    match env.find? parent with
    | some (.inductInfo _) => true
    | _ => false
  | _ => false

def isInductCtorIdxImpl (env : Environment) (c : Name) : Bool :=
  match c with
  | .str (.str parent "ctorIdx") "_impl" =>
    c.isInternalDetail &&
    match env.find? parent with
    | some (.inductInfo _) => true
    | _ => false
  | _ => false

def isSafeDefUnsafeRec (env : Environment) (c : Name) : Bool :=
  match c with
  | .str parent "_unsafe_rec" =>
    c.isInternalDetail &&
    match env.find? parent with
    | some (.defnInfo pv) => pv.safety == .safe
    | _ => false
  | _ => false

def isUnderTargetNs (c : Name) : Bool :=
  let s := c.toString
  s.startsWith (targetNs ++ ".") ||
  s.startsWith ("_private.B2R." ++ targetNs ++ ".") ||
  s.startsWith "_private.B2R."

def isPropReturningDef (env : Environment) (n : Name) : MetaM Bool := do
  match env.find? n with
  | some (.defnInfo val) =>
    if val.safety != .safe then return false
    forallTelescope val.type fun _ body => return body.isProp
  | _ => return false

def unfoldB2RProps : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel + 1, e => do
    let e := e.headBeta
    match e with
    | .forallE n d b bi =>
      let d' ← unfoldB2RProps fuel d
      withLocalDecl n bi d' fun fvar => do
        let b' ← unfoldB2RProps fuel (b.instantiate1 fvar)
        mkForallFVars #[fvar] b'
    | .letE n t v b _ =>
      unfoldB2RProps fuel (b.instantiate1 v)
    | _ => do
      let env ← getEnv
      let fn := e.getAppFn
      if let .const c _ := fn then
        if isUnderTargetNs c && (← isPropReturningDef env c) then
          if let some unfolded ← unfoldDefinition? e then
            return ← unfoldB2RProps fuel unfolded
      if e.isApp then
        let args := e.getAppArgs
        let args' ← args.mapM (unfoldB2RProps fuel)
        return mkAppN fn args'
      return e

def typeToJson : Nat → Expr → MetaM Json
  | 0, e => return Json.mkObj [("head", Json.str s!"<depth:{e}>"), ("args", Json.arr #[])]
  | fuel + 1, e => do
    let e ← whnfD e
    let fn := e.getAppFn
    let args := e.getAppArgs
    let headStr := match fn with
      | .const c _ => c.toString
      | _ => s!"<nonconst:{fn}>"
    let mut argJsons : Array Json := #[]
    for a in args do
      argJsons := argJsons.push (← typeToJson fuel a)
    return Json.mkObj [("head", Json.str headStr), ("args", Json.arr argJsons)]

def collectConstNames (e : Expr) : List Name :=
  let rec go : Expr → List Name → List Name
    | .const n _, acc => if acc.contains n then acc else n :: acc
    | .app f a, acc => go a (go f acc)
    | .lam _ t b _, acc => go b (go t acc)
    | .forallE _ t b _, acc => go b (go t acc)
    | .letE _ t v b _, acc => go b (go v (go t acc))
    | .mdata _ b, acc => go b acc
    | .proj _ _ b, acc => go b acc
    | _, acc => acc
  go e []

def inspectInductive (env : Environment) (indName : Name) : MetaM (Option Json) := do
  match env.find? indName with
  | some (.inductInfo iv) =>
    let mut ctorJsons : Array Json := #[]
    for cn in iv.ctors do
      if let some (.ctorInfo cv) := env.find? cn then
        let fieldTypes ← forallTelescope cv.type fun xs _ => do
          let mut fs : Array Json := #[]
          for i in [cv.numParams : xs.size] do
            let x := xs[i]!
            let xt ← inferType x
            fs := fs.push (← typeToJson 32 xt)
          return fs
        let shortName := match cn with
          | .str _ s => s
          | _ => cn.toString
        ctorJsons := ctorJsons.push (Json.mkObj [
          ("fullName", Json.str cn.toString),
          ("shortName", Json.str shortName),
          ("fieldTypes", Json.arr fieldTypes)
        ])
    return some (Json.mkObj [
      ("fullName", Json.str indName.toString),
      ("numParams", Json.num iv.numParams),
      ("ctors", Json.arr ctorJsons)
    ])
  | _ => return none

def collectTypeHeads : Nat → Expr → MetaM (List Name)
  | 0, _ => return []
  | fuel + 1, e => do
    let e ← whnfD e
    let fn := e.getAppFn
    let args := e.getAppArgs
    let mut acc : List Name := []
    if let .const c _ := fn then
      acc := [c]
    for a in args do
      for h in (← collectTypeHeads fuel a) do
        if !acc.contains h then acc := h :: acc
    return acc

#eval show MetaM Unit from do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? \`B2R | throwError "module B2R not found in environment"
  let modData := env.header.moduleData[modIdx]!
  let imports := modData.imports.toList.map (·.module)
  let mut findings : Array String := #[]
  for imp in imports do
    if !isAllowedImport imp then
      findings := findings.push s!"disallowed module import in B2R: {imp}"

  let mut axiomsEntries : List (String × Json) := []
  for c in modData.constNames do
    if let some info := env.find? c then
      if !c.isInternalDetail && !isUnderTargetNs c then
        findings := findings.push s!"constant outside namespace {targetNs}: {c}"
      match info with
      | .axiomInfo _ =>
        findings := findings.push s!"disallowed axiom declared in B2R: {c}"
      | .opaqueInfo _ =>
        findings := findings.push s!"disallowed opaque/partial declaration in B2R: {c}"
      | .quotInfo _ =>
        findings := findings.push s!"disallowed quotient declaration in B2R: {c}"
      | .defnInfo v =>
        if v.safety != .safe && !isInductCtorIdxImpl env c && !isSafeDefUnsafeRec env c then
          findings := findings.push s!"disallowed non-safe definition ({repr v.safety}) in B2R: {c}"
      | .inductInfo v =>
        if v.isUnsafe then
          findings := findings.push s!"disallowed unsafe inductive in B2R: {c}"
      | .ctorInfo v =>
        if v.isUnsafe then
          findings := findings.push s!"disallowed unsafe constructor in B2R: {c}"
      | .recInfo v =>
        if v.isUnsafe then
          findings := findings.push s!"disallowed unsafe recursor in B2R: {c}"
      | .thmInfo _ => pure ()

      if let some implName := Compiler.getImplementedBy? env c then
        let expectedImpl := Name.str c "_impl"
        if !(isInductCtorIdx env c && implName == expectedImpl) then
          findings := findings.push s!"disallowed @[implemented_by {implName}] on {c}"
      if (Lean.getExternAttrData? env c).isSome then
        findings := findings.push s!"disallowed @[extern] attribute on {c}"

      let axs ← Lean.collectAxioms c
      let axList := axs.toList
      if !axList.isEmpty && !c.isInternalDetail then
        axiomsEntries := (c.toString, Json.arr (axList.map (fun a => Json.str a.toString)).toArray) :: axiomsEntries
      for ax in axList do
        if !allowedAxioms.contains ax then
          findings := findings.push s!"disallowed transitive axiom '{ax}' used by {c}"

  let mut reachableTypes : List Name := [\`Prod]
  let addTypeHead (h : Name) (acc : List Name) : List Name :=
    if acc.contains h then acc else h :: acc

  let mut fnEntries : List (String × Json) := []
  for fnName in ([${fnList}] : List Name) do
    match env.find? fnName with
    | none =>
      fnEntries := (fnName.toString, Json.mkObj [
        ("found", Json.bool false), ("kind", Json.str "missing"),
        ("safe", Json.bool false), ("params", Json.arr #[])
      ]) :: fnEntries
    | some info =>
      let (kindStr, safeFlag) := match info with
        | .defnInfo v => ("defn", v.safety == .safe)
        | .thmInfo _ => ("thm", false)
        | .axiomInfo _ => ("axiom", false)
        | .opaqueInfo _ => ("opaque", false)
        | .inductInfo _ => ("induct", false)
        | .ctorInfo _ => ("ctor", false)
        | .recInfo _ => ("rec", false)
        | .quotInfo _ => ("quot", false)
      let (paramJsons, retJson, heads) ← forallTelescope info.type fun xs body => do
        let mut ps : Array Json := #[]
        let mut hs : List Name := []
        for x in xs do
          let xt ← inferType x
          ps := ps.push (← typeToJson 32 xt)
          for h in (← collectTypeHeads 32 xt) do hs := addTypeHead h hs
        let rj ← typeToJson 32 body
        for h in (← collectTypeHeads 32 body) do hs := addTypeHead h hs
        return (ps, rj, hs)
      for h in heads do reachableTypes := addTypeHead h reachableTypes
      fnEntries := (fnName.toString, Json.mkObj [
        ("found", Json.bool true), ("kind", Json.str kindStr),
        ("safe", Json.bool safeFlag), ("params", Json.arr paramJsons),
        ("returnType", retJson)
      ]) :: fnEntries

  let mut lawEntries : List (String × Json) := []
  for lawName in ([${lawList}] : List Name) do
    match env.find? lawName with
    | none =>
      lawEntries := (lawName.toString, Json.mkObj [
        ("found", Json.bool false), ("kind", Json.str "missing"),
        ("isProp", Json.bool false), ("valueBinderTypes", Json.arr #[]),
        ("hypothesisCount", Json.num 0), ("propDependsOnHyp", Json.bool false),
        ("referencedConsts", Json.arr #[])
      ]) :: lawEntries
    | some info =>
      let kindStr := match info with
        | .thmInfo _ => "thm"
        | .defnInfo v => if v.safety == .safe then "defn" else "unsafe_defn"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | _ => "other"
      let isP ← isProp info.type
      let unfolded ← unfoldB2RProps 64 info.type
      let refs := collectConstNames unfolded
      let (valTypes, hypCount, depOnHyp, heads) ← forallTelescope unfolded fun xs body => do
        let mut vts : Array Json := #[]
        let mut hypFVars : Array FVarId := #[]
        let mut hs : List Name := []
        for x in xs do
          let xt ← inferType x
          if (← isProp xt) then
            hypFVars := hypFVars.push x.fvarId!
          else
            vts := vts.push (← typeToJson 32 xt)
            for h in (← collectTypeHeads 32 xt) do hs := addTypeHead h hs
        let mut dep := false
        for hf in hypFVars do
          if body.containsFVar hf then dep := true
        return (vts, hypFVars.size, dep, hs)
      for h in heads do reachableTypes := addTypeHead h reachableTypes
      lawEntries := (lawName.toString, Json.mkObj [
        ("found", Json.bool true), ("kind", Json.str kindStr),
        ("isProp", Json.bool isP), ("valueBinderTypes", Json.arr valTypes),
        ("hypothesisCount", Json.num hypCount), ("propDependsOnHyp", Json.bool depOnHyp),
        ("referencedConsts", Json.arr (refs.map (fun r => Json.str r.toString)).toArray)
      ]) :: lawEntries

  -- Transitively discover any inductive types appearing in constructor fields.
  let mut visitedInds : List Name := []
  let mut indEntries : List (String × Json) := []
  let mut queue := reachableTypes
  for _ in [0 : 64] do
    match queue with
    | [] => break
    | head :: rest =>
      queue := rest
      if visitedInds.contains head then continue
      visitedInds := head :: visitedInds
      if let some ij ← inspectInductive env head then
        indEntries := (head.toString, ij) :: indEntries
        if let some (.inductInfo iv) := env.find? head then
          for cn in iv.ctors do
            if let some (.ctorInfo cv) := env.find? cn then
              let fieldHeads ← forallTelescope cv.type fun xs _ => do
                let mut hs : List Name := []
                for i in [cv.numParams : xs.size] do
                  for h in (← collectTypeHeads 32 (← inferType xs[i]!)) do
                    hs := addTypeHead h hs
                return hs
              for fh in fieldHeads do
                if !visitedInds.contains fh && !queue.contains fh then
                  queue := fh :: queue

  let out := Json.mkObj [
    ("imports", Json.arr (imports.map (fun m => Json.str m.toString)).toArray),
    ("constantCount", Json.num modData.constNames.size),
    ("integrityFindings", Json.arr (findings.map Json.str)),
    ("axiomsByDecl", Json.mkObj axiomsEntries),
    ("functions", Json.mkObj fnEntries),
    ("laws", Json.mkObj lawEntries),
    ("inductives", Json.mkObj indEntries)
  ]
  IO.println ("${LEAN_SENTINEL}" ++ out.compress)

end B2RAuditInspect
`;
}

function parseLeanTypeExpr(raw: unknown, ctx: string): LeanTypeExpr {
  if (!isRecord(raw)) throw new TypeError(`Invalid LeanTypeExpr at ${ctx}`);
  return {
    head: getString(raw, "head", ctx),
    args: getArray(raw, "args", ctx).map((a, i) => parseLeanTypeExpr(a, `${ctx}.args[${i}]`)),
  };
}

function parseInspectOutput(stdout: string): LeanInspectOutput {
  const line = stdout
    .split("\n")
    .find((l) => l.startsWith(LEAN_SENTINEL));
  if (!line) {
    throw new Error("Inspect.lean did not emit structured audit output");
  }
  const parsed: unknown = JSON.parse(line.slice(LEAN_SENTINEL.length));
  if (!isRecord(parsed)) throw new TypeError("Inspect output root must be a JSON object");

  const imports = getArray(parsed, "imports", "inspect").map((x, i) => {
    if (typeof x !== "string") throw new TypeError(`inspect.imports[${i}] must be string`);
    return x;
  });
  const constantCount = getNumber(parsed, "constantCount", "inspect");
  const integrityFindings = getArray(parsed, "integrityFindings", "inspect").map((x, i) => {
    if (typeof x !== "string") throw new TypeError(`inspect.integrityFindings[${i}] must be string`);
    return x;
  });

  const axiomsRaw = getRecord(parsed, "axiomsByDecl", "inspect");
  const axiomsByDecl: Record<string, readonly string[]> = {};
  for (const [k, v] of Object.entries(axiomsRaw)) {
    if (!Array.isArray(v) || !v.every((a): a is string => typeof a === "string")) {
      throw new TypeError(`inspect.axiomsByDecl.${k} must be string[]`);
    }
    axiomsByDecl[k] = v;
  }

  const fnsRaw = getRecord(parsed, "functions", "inspect");
  const functions: Record<string, LeanFnInspect> = {};
  for (const [k, v] of Object.entries(fnsRaw)) {
    if (!isRecord(v)) throw new TypeError(`inspect.functions.${k} must be object`);
    functions[k] = {
      found: getBool(v, "found", `functions.${k}`),
      kind: getString(v, "kind", `functions.${k}`),
      safe: getBool(v, "safe", `functions.${k}`),
      params: getArray(v, "params", `functions.${k}`).map((p, i) =>
        parseLeanTypeExpr(p, `functions.${k}.params[${i}]`),
      ),
      returnType: v.returnType !== undefined ? parseLeanTypeExpr(v.returnType, `functions.${k}.returnType`) : undefined,
    };
  }

  const lawsRaw = getRecord(parsed, "laws", "inspect");
  const laws: Record<string, LeanLawInspect> = {};
  for (const [k, v] of Object.entries(lawsRaw)) {
    if (!isRecord(v)) throw new TypeError(`inspect.laws.${k} must be object`);
    laws[k] = {
      found: getBool(v, "found", `laws.${k}`),
      kind: getString(v, "kind", `laws.${k}`),
      isProp: getBool(v, "isProp", `laws.${k}`),
      valueBinderTypes: getArray(v, "valueBinderTypes", `laws.${k}`).map((t, i) =>
        parseLeanTypeExpr(t, `laws.${k}.valueBinderTypes[${i}]`),
      ),
      hypothesisCount: getNumber(v, "hypothesisCount", `laws.${k}`),
      propDependsOnHyp: getBool(v, "propDependsOnHyp", `laws.${k}`),
      referencedConsts: getArray(v, "referencedConsts", `laws.${k}`).map((c, i) => {
        if (typeof c !== "string") throw new TypeError(`laws.${k}.referencedConsts[${i}] must be string`);
        return c;
      }),
    };
  }

  const indsRaw = getRecord(parsed, "inductives", "inspect");
  const inductives: Record<string, LeanInductInfo> = {};
  for (const [k, v] of Object.entries(indsRaw)) {
    if (!isRecord(v)) throw new TypeError(`inspect.inductives.${k} must be object`);
    const ctors = getArray(v, "ctors", `inductives.${k}`).map((c, ci) => {
      if (!isRecord(c)) throw new TypeError(`inductives.${k}.ctors[${ci}] must be object`);
      return {
        fullName: getString(c, "fullName", `inductives.${k}.ctors[${ci}]`),
        shortName: getString(c, "shortName", `inductives.${k}.ctors[${ci}]`),
        fieldTypes: getArray(c, "fieldTypes", `inductives.${k}.ctors[${ci}]`).map((ft, fi) =>
          parseLeanTypeExpr(ft, `inductives.${k}.ctors[${ci}].fieldTypes[${fi}]`),
        ),
      };
    });
    inductives[k] = {
      fullName: getString(v, "fullName", `inductives.${k}`),
      numParams: getNumber(v, "numParams", `inductives.${k}`),
      ctors,
    };
  }

  return { imports, constantCount, integrityFindings, axiomsByDecl, functions, laws, inductives };
}

function bendTypeKey(t: BendValueType): string {
  switch (t.kind) {
    case "Nat":
      return "Nat";
    case "Bool":
      return "Bool";
    case "Pair":
      return `Pair(${bendTypeKey(t.fst)},${bendTypeKey(t.snd)})`;
    case "Adt":
      return `Adt:${t.bendKey}`;
  }
}

function leanTypeExprToSyntax(t: LeanTypeExpr): string {
  if (t.args.length === 0) return t.head;
  const rendered = t.args.map((a) => {
    const s = leanTypeExprToSyntax(a);
    return a.args.length > 0 ? `(${s})` : s;
  });
  return `${t.head} ${rendered.join(" ")}`;
}

function resolveSchemaBindings(
  inventory: BendInventory,
  inspect: LeanInspectOutput,
  contract: LeanAuditContract,
  fnLeanNames: ReadonlyMap<string, string>,
  lawLeanNames: ReadonlyMap<string, string>,
  failures: LeanAuditFailure[],
): ResolvedBindings | null {
  const namespace = contract.namespace ?? "B2R";
  const typesByKey = new Map<string, ResolvedTypeBinding>([
    ["Nat", { key: "Nat", bendType: { kind: "Nat" }, leanTypeExpr: "Nat" }],
    ["Bool", { key: "Bool", bendType: { kind: "Bool" }, leanTypeExpr: "Bool" }],
  ]);
  const fnParamTypeKeys = new Map<string, readonly string[]>();
  const fnReturnTypeKey = new Map<string, string>();
  const lawBinderTypeKeys = new Map<string, readonly string[]>();

  const bindType = (bendType: BendValueType, leanType: LeanTypeExpr, ctx: string): string | null => {
    const key = bendTypeKey(bendType);
    const existing = typesByKey.get(key);
    const leanSyntax = leanTypeExprToSyntax(leanType);

    if (bendType.kind === "Nat") {
      if (leanType.head !== "Nat" || leanType.args.length !== 0) {
        failures.push({ kind: "schema", target: ctx, detail: `expected Lean Nat, got ${leanSyntax}` });
        return null;
      }
      if (!existing) typesByKey.set(key, { key, bendType, leanTypeExpr: "Nat" });
      return key;
    }
    if (bendType.kind === "Bool") {
      if (leanType.head !== "Bool" || leanType.args.length !== 0) {
        failures.push({ kind: "schema", target: ctx, detail: `expected Lean Bool, got ${leanSyntax}` });
        return null;
      }
      if (!existing) typesByKey.set(key, { key, bendType, leanTypeExpr: "Bool" });
      return key;
    }
    if (bendType.kind === "Pair") {
      // Accept EITHER Lean's built-in `Prod A B` OR a 1-constructor 2-field
      // inductive/structure in `namespace` (e.g. `B2R.PairNatNat`).
      if (leanType.head === "Prod" && leanType.args.length === 2) {
        const fk = bindType(bendType.fst, leanType.args[0]!, `${ctx}.fst`);
        const sk = bindType(bendType.snd, leanType.args[1]!, `${ctx}.snd`);
        if (!fk || !sk) return null;
        const fstSyntax = typesByKey.get(fk)!.leanTypeExpr;
        const sndSyntax = typesByKey.get(sk)!.leanTypeExpr;
        const binding: ResolvedTypeBinding = {
          key,
          bendType,
          leanTypeExpr: `Prod (${fstSyntax}) (${sndSyntax})`,
          pairCtor: "Prod.mk",
          pairTypeArgs: [fstSyntax, sndSyntax],
        };
        if (existing && existing.leanTypeExpr !== binding.leanTypeExpr) {
          failures.push({
            kind: "schema",
            target: ctx,
            detail: `inconsistent Lean Pair representation: ${existing.leanTypeExpr} vs ${binding.leanTypeExpr}`,
          });
          return null;
        }
        typesByKey.set(key, binding);
        return key;
      }
      const ind = inspect.inductives[leanType.head];
      if (
        !ind ||
        !leanType.head.startsWith(`${namespace}.`) ||
        leanType.args.length !== 0 ||
        ind.numParams !== 0 ||
        ind.ctors.length !== 1 ||
        ind.ctors[0]!.fieldTypes.length !== 2
      ) {
        failures.push({
          kind: "schema",
          target: ctx,
          detail: `expected Lean Prod or 1-ctor 2-field ${namespace} pair type, got ${leanSyntax}`,
        });
        return null;
      }
      const ctor = ind.ctors[0]!;
      const fk = bindType(bendType.fst, ctor.fieldTypes[0]!, `${ctx}.fst`);
      const sk = bindType(bendType.snd, ctor.fieldTypes[1]!, `${ctx}.snd`);
      if (!fk || !sk) return null;
      const binding: ResolvedTypeBinding = {
        key,
        bendType,
        leanTypeExpr: leanType.head,
        pairCtor: ctor.fullName,
      };
      if (existing && existing.leanTypeExpr !== binding.leanTypeExpr) {
        failures.push({
          kind: "schema",
          target: ctx,
          detail: `inconsistent Lean Pair representation: ${existing.leanTypeExpr} vs ${binding.leanTypeExpr}`,
        });
        return null;
      }
      typesByKey.set(key, binding);
      return key;
    }

    // Monomorphic user ADT.
    const expectedTypeShort = contract.typeNames?.[bendType.shortName] ?? bendType.shortName;
    const expectedFull = `${namespace}.${expectedTypeShort}`;
    if (leanType.head !== expectedFull || leanType.args.length !== 0) {
      failures.push({
        kind: "schema",
        target: ctx,
        detail: `expected Lean ADT ${expectedFull} for Bend ${bendType.shortName}, got ${leanSyntax}`,
      });
      return null;
    }
    const ind = inspect.inductives[expectedFull];
    if (!ind || ind.numParams !== 0) {
      failures.push({
        kind: "schema",
        target: ctx,
        detail: `Lean type ${expectedFull} is missing or not a monomorphic inductive/structure`,
      });
      return null;
    }
    if (ind.ctors.length !== bendType.ctors.length) {
      failures.push({
        kind: "schema",
        target: ctx,
        detail: `ADT ${expectedFull} constructor count mismatch: Bend has ${bendType.ctors.length}, Lean has ${ind.ctors.length}`,
      });
      return null;
    }
    if (existing) return key;

    const sortedBendCtors = sortedAdtCtors(bendType);
    const usedLeanCtors = new Set<string>();
    const adtCtors: { readonly bendShortName: string; readonly leanFullName: string; readonly fieldKeys: readonly string[] }[] = [];
    const leanToBendCtor = new Map<string, string>();

    for (const bc of sortedBendCtors) {
      const override =
        contract.constructorNames?.[`${bendType.shortName}.${bc.shortName}`] ??
        contract.constructorNames?.[bc.shortName];
      const candidates = override
        ? [override]
        : sortedBendCtors.length === 1
          ? [bc.shortName, "mk", `Mk${bc.shortName}`]
          : [bc.shortName, `Mk${bc.shortName}`];
      const matched = ind.ctors.find((lc) => candidates.includes(lc.shortName));
      if (!matched || usedLeanCtors.has(matched.fullName)) {
        failures.push({
          kind: "schema",
          target: `${ctx}.${bc.shortName}`,
          detail:
            `cannot bijectively match Bend constructor ${bendType.shortName}.${bc.shortName} ` +
            `(candidates: ${candidates.join(", ")}) to Lean constructors [${ind.ctors.map((c) => c.shortName).join(", ")}]`,
        });
        return null;
      }
      if (matched.fieldTypes.length !== bc.fields.length) {
        failures.push({
          kind: "schema",
          target: `${ctx}.${bc.shortName}`,
          detail: `constructor ${matched.fullName} field count mismatch: Bend has ${bc.fields.length}, Lean has ${matched.fieldTypes.length}`,
        });
        return null;
      }
      usedLeanCtors.add(matched.fullName);
      const fieldKeys: string[] = [];
      for (let i = 0; i < bc.fields.length; i++) {
        const fk = bindType(bc.fields[i]!.type, matched.fieldTypes[i]!, `${ctx}.${bc.shortName}.${bc.fields[i]!.name}`);
        if (!fk) return null;
        fieldKeys.push(fk);
      }
      adtCtors.push({ bendShortName: bc.shortName, leanFullName: matched.fullName, fieldKeys });
      leanToBendCtor.set(matched.fullName, bc.shortName);
    }

    typesByKey.set(key, {
      key,
      bendType,
      leanTypeExpr: expectedFull,
      adtCtors,
      leanToBendCtor,
    });
    return key;
  };

  for (const fn of inventory.functions) {
    const leanName = fnLeanNames.get(fn.bendKey)!;
    const info = inspect.functions[leanName];
    if (!info || !info.found) {
      failures.push({ kind: "schema", target: fn.shortName, detail: `missing Lean definition ${leanName}` });
      continue;
    }
    if (info.kind !== "defn" || !info.safe) {
      failures.push({
        kind: "schema",
        target: fn.shortName,
        detail: `${leanName} must be a safe def/abbrev, found kind=${info.kind} safe=${info.safe}`,
      });
      continue;
    }
    if (info.params.length !== fn.params.length) {
      failures.push({
        kind: "schema",
        target: fn.shortName,
        detail: `${leanName} arity mismatch: Bend takes ${fn.params.length}, Lean takes ${info.params.length}`,
      });
      continue;
    }
    if (!info.returnType) {
      failures.push({ kind: "schema", target: fn.shortName, detail: `${leanName} missing return type` });
      continue;
    }
    const pKeys: string[] = [];
    let ok = true;
    for (let i = 0; i < fn.params.length; i++) {
      const pk = bindType(fn.params[i]!.type, info.params[i]!, `${leanName}.param[${i}]`);
      if (!pk) {
        ok = false;
        break;
      }
      pKeys.push(pk);
    }
    const rKey = ok ? bindType(fn.returnType, info.returnType, `${leanName}.return`) : null;
    if (ok && rKey) {
      fnParamTypeKeys.set(fn.bendKey, pKeys);
      fnReturnTypeKey.set(fn.bendKey, rKey);
    }
  }

  for (const law of inventory.laws) {
    const leanName = lawLeanNames.get(law.bendKey)!;
    const info = inspect.laws[leanName];
    if (!info || !info.found) {
      failures.push({ kind: "schema", target: law.shortName, detail: `missing Lean theorem ${leanName}` });
      continue;
    }
    if ((info.kind !== "thm" && info.kind !== "defn") || !info.isProp) {
      failures.push({
        kind: "schema",
        target: law.shortName,
        detail: `${leanName} must be a proved theorem (or safe Prop def), found kind=${info.kind} isProp=${info.isProp}`,
      });
      continue;
    }
    if (info.propDependsOnHyp) {
      failures.push({
        kind: "schema",
        target: law.shortName,
        detail: `${leanName} conclusion depends computationally on a hypothesis proof variable`,
      });
      continue;
    }
    if (info.valueBinderTypes.length !== law.binders.length) {
      failures.push({
        kind: "schema",
        target: law.shortName,
        detail: `${leanName} value binder count mismatch: Bend has ${law.binders.length}, Lean has ${info.valueBinderTypes.length}`,
      });
      continue;
    }
    // Check that every Bend function referenced in the law is also referenced in
    // the Prop-unfolded Lean theorem statement.
    for (const refKey of law.referencedFunctions) {
      const refLean = fnLeanNames.get(refKey);
      if (refLean && !info.referencedConsts.includes(refLean)) {
        failures.push({
          kind: "law_mismatch",
          target: law.shortName,
          detail:
            `${leanName} does not reference ${refLean} (required by Bend law ${law.shortName}); ` +
            `this catches tautologies or rewritten laws that bypass the target function`,
        });
      }
    }

    const bKeys: string[] = [];
    let ok = true;
    for (let i = 0; i < law.binders.length; i++) {
      const bk = bindType(law.binders[i]!.type, info.valueBinderTypes[i]!, `${leanName}.binder[${i}]`);
      if (!bk) {
        ok = false;
        break;
      }
      bKeys.push(bk);
    }
    if (ok) {
      lawBinderTypeKeys.set(law.bendKey, bKeys);
    }
  }

  if (failures.length > 0) return null;
  return { namespace, fnLeanNames, lawLeanNames, typesByKey, fnParamTypeKeys, fnReturnTypeKey, lawBinderTypeKeys };
}

// ---------------------------------------------------------------------------
// Section E: Pass 2 (`Probe.lean`) generation and Lean result verification
// ---------------------------------------------------------------------------

function safeHelperSuffix(key: string): string {
  return key.replace(/[^A-Za-z0-9]/g, "_");
}

function renderPureTypeExpr(typeKey: string, bindings: ResolvedBindings): string {
  const tb = bindings.typesByKey.get(typeKey)!;
  if (tb.bendType.kind === "Nat") return "(mkConst `Nat)";
  if (tb.bendType.kind === "Bool") return "(mkConst `Bool)";
  if (tb.bendType.kind === "Pair" && tb.pairCtor === "Prod.mk") {
    const fk = bendTypeKey(tb.bendType.fst);
    const sk = bendTypeKey(tb.bendType.snd);
    return `(mkApp2 (mkConst \`Prod [Level.zero, Level.zero]) ${renderPureTypeExpr(fk, bindings)} ${renderPureTypeExpr(sk, bindings)})`;
  }
  return `(mkConst ${leanNameLiteral(tb.leanTypeExpr)})`;
}

function renderPureValueExpr(v: AuditValue, typeKey: string, bindings: ResolvedBindings): string {
  const tb = bindings.typesByKey.get(typeKey)!;
  switch (tb.bendType.kind) {
    case "Nat":
      if (v.kind !== "Nat") throw new TypeError("Nat value mismatch");
      return `(mkNatLit ${v.value})`;
    case "Bool":
      if (v.kind !== "Bool") throw new TypeError("Bool value mismatch");
      return v.value ? "(mkConst `Bool.true)" : "(mkConst `Bool.false)";
    case "Pair": {
      if (v.kind !== "Pair") throw new TypeError("Pair value mismatch");
      const fk = bendTypeKey(tb.bendType.fst);
      const sk = bendTypeKey(tb.bendType.snd);
      const fExpr = renderPureValueExpr(v.fst, fk, bindings);
      const sExpr = renderPureValueExpr(v.snd, sk, bindings);
      if (tb.pairCtor === "Prod.mk") {
        return `(mkApp4 (mkConst \`Prod.mk [Level.zero, Level.zero]) ${renderPureTypeExpr(fk, bindings)} ${renderPureTypeExpr(sk, bindings)} ${fExpr} ${sExpr})`;
      }
      return `(mkApp2 (mkConst ${leanNameLiteral(tb.pairCtor!)}) ${fExpr} ${sExpr})`;
    }
    case "Adt": {
      if (v.kind !== "Adt") throw new TypeError("Adt value mismatch");
      const ctor = tb.adtCtors!.find((c) => c.bendShortName === v.ctorName);
      if (!ctor) throw new TypeError(`Missing Lean ctor binding for ${v.ctorName}`);
      if (ctor.fieldKeys.length === 0) return `(mkConst ${leanNameLiteral(ctor.leanFullName)})`;
      const args = ctor.fieldKeys.map((fk, i) => renderPureValueExpr(v.args[i]!, fk, bindings));
      return `(mkAppN (mkConst ${leanNameLiteral(ctor.leanFullName)}) #[${args.join(", ")}])`;
    }
  }
}

interface ProbePlan {
  readonly fnCases: readonly { readonly fn: BendFnSpec; readonly inputs: readonly (readonly AuditValue[])[] }[];
  readonly lawCases: readonly {
    readonly law: BendLawSpec;
    readonly inputs: readonly (readonly AuditValue[])[];
    readonly pertInputs: readonly (readonly AuditValue[])[];
  }[];
}

function buildProbeLean(
  inventory: BendInventory,
  bindings: ResolvedBindings,
  plan: ProbePlan,
): string {
  const lines: string[] = [];
  lines.push("import Lean");
  lines.push("import B2R");
  lines.push("set_option maxHeartbeats 400000");
  lines.push("");
  lines.push("namespace B2RAuditProbe");
  lines.push("open Lean Meta");
  lines.push("");
  lines.push(`def targetNs : String := ${JSON.stringify(bindings.namespace)}`);
  lines.push("");

  // Order types bottom-up by dependency (Nat, Bool, then Pairs/ADTs whose children come first).
  const orderedTypes: ResolvedTypeBinding[] = [];
  const emittedTypes = new Set<string>();
  const visitType = (key: string) => {
    if (emittedTypes.has(key)) return;
    const tb = bindings.typesByKey.get(key);
    if (!tb) return;
    if (tb.bendType.kind === "Pair") {
      visitType(bendTypeKey(tb.bendType.fst));
      visitType(bendTypeKey(tb.bendType.snd));
    } else if (tb.bendType.kind === "Adt") {
      for (const c of tb.adtCtors ?? []) {
        for (const fk of c.fieldKeys) visitType(fk);
      }
    }
    emittedTypes.add(key);
    orderedTypes.push(tb);
  };
  for (const key of bindings.typesByKey.keys()) visitType(key);

  // Emit total encode_<T> and fromProbe_<T> functions matching TypeScript's exact formula.
  for (const tb of orderedTypes) {
    const suf = safeHelperSuffix(tb.key);
    const ty = tb.leanTypeExpr;
    if (tb.bendType.kind === "Nat") {
      lines.push(`def enc_${suf} (v : Nat) : Nat := v`);
      lines.push(`def probeVal_${suf} (h : Nat) : Nat := h + 1`);
    } else if (tb.bendType.kind === "Bool") {
      lines.push(`def enc_${suf} (v : Bool) : Nat := if v then 1 else 0`);
      lines.push(`def probeVal_${suf} (h : Nat) : Bool := (h % 2) == 1`);
    } else if (tb.bendType.kind === "Pair") {
      const fSuf = safeHelperSuffix(bendTypeKey(tb.bendType.fst));
      const sSuf = safeHelperSuffix(bendTypeKey(tb.bendType.snd));
      lines.push(
        `def enc_${suf} (v : ${ty}) : Nat := match v with | ${tb.pairCtor!} a b => enc_${fSuf} a * 11 + enc_${sSuf} b * 17 + 5`,
      );
      lines.push(
        `def probeVal_${suf} (h : Nat) : ${ty} := ${tb.pairCtor!} (probeVal_${fSuf} h) (probeVal_${sSuf} (h * 3 + 2))`,
      );
    } else if (tb.bendType.kind === "Adt") {
      const ctors = tb.adtCtors!;
      const encArms = ctors.map((c, idx) => {
        const binders = c.fieldKeys.map((_, r) => `f${r}`).join(" ");
        const pat = binders ? `${c.leanFullName} ${binders}` : c.leanFullName;
        let rhs = `${idx + 1}`;
        for (let r = 0; r < c.fieldKeys.length; r++) {
          const fSuf = safeHelperSuffix(c.fieldKeys[r]!);
          rhs += ` + (enc_${fSuf} f${r} + 1) * ${6 * r + 7}`;
        }
        return `  | ${pat} => ${rhs}`;
      });
      lines.push(`def enc_${suf} (v : ${ty}) : Nat :=`);
      lines.push(`  match v with`);
      lines.push(...encArms);

      const probeArms = ctors.map((c, idx) => {
        const args = c.fieldKeys.map((fk, r) => `(probeVal_${safeHelperSuffix(fk)} (h * 5 + ${r + 1}))`);
        const rhs = args.length > 0 ? `${c.leanFullName} ${args.join(" ")}` : c.leanFullName;
        const pat = idx === ctors.length - 1 ? "_" : `${idx}`;
        return `  | ${pat} => ${rhs}`;
      });
      lines.push(`def probeVal_${suf} (h : Nat) : ${ty} :=`);
      lines.push(`  match h % ${ctors.length} with`);
      lines.push(...probeArms);
    }
    lines.push("");
  }

  // Emit total probe_<fn>_s<seed> functions for every function referenced by any law.
  const referencedFnKeys = new Set<string>();
  for (const law of inventory.laws) {
    for (const r of law.referencedFunctions) referencedFnKeys.add(r);
  }
  const fnByKey = new Map(inventory.functions.map((f) => [f.bendKey, f]));
  const probeDefNames = new Map<string, string>();

  for (const fnKey of referencedFnKeys) {
    const fn = fnByKey.get(fnKey);
    if (!fn) continue;
    const paramKeys = bindings.fnParamTypeKeys.get(fnKey)!;
    const retKey = bindings.fnReturnTypeKey.get(fnKey)!;
    const retTy = bindings.typesByKey.get(retKey)!.leanTypeExpr;
    const retSuf = safeHelperSuffix(retKey);
    const paramDecls = paramKeys.map((pk, i) => `(x${i} : ${bindings.typesByKey.get(pk)!.leanTypeExpr})`).join(" ");
    const codeDefs = paramKeys.map((pk, i) => `  let c${i} : Nat := enc_${safeHelperSuffix(pk)} x${i}`);

    for (const seed of [0, 1]) {
      const defShort = `probeFn_${safeHelperSuffix(fnKey)}_s${seed}`;
      probeDefNames.set(`${fnKey}:${seed}`, `B2RAuditProbe.${defShort}`);
      lines.push(`def ${defShort} ${paramDecls} : ${retTy} :=`);
      lines.push(...codeDefs);
      let baseExpr = `1 + ${seed} * 13`;
      for (let j = 0; j < paramKeys.length; j++) {
        baseExpr += ` + (c${j} + 1) * ${4 * j + 3}`;
      }
      lines.push(`  let base : Nat := ${baseExpr}`);
      const ob1 = paramKeys.length >= 2 ? "if c0 < c1 then 1 else 0" : "0";
      const ob2 = paramKeys.length >= 3 ? "if c1 < c2 then 2 else 0" : "0";
      lines.push(`  let h : Nat := base + (${ob1}) + (${ob2})`);
      lines.push(`  probeVal_${retSuf} h`);
      lines.push("");
    }
  }

  // Emit MetaM canonical value decoder, Prop unfolding, and ground Prop evaluator (all fueled/total!).
  lines.push(`def decodeNat : Nat → Expr → MetaM Nat
  | 0, e => do throwError s!"Nat decode fuel exhausted: {← ppExpr e}"
  | fuel + 1, e => do
    let e ← whnf e
    match e with
    | .lit (.natVal n) => return n
    | .const \`Nat.zero _ => return 0
    | .app (.const \`Nat.succ _) x => return (← decodeNat fuel x) + 1
    | _ => throwError s!"non-canonical Nat: {← ppExpr e}"

def decodeBool (e : Expr) : MetaM Bool := do
  let e ← whnf e
  match e with
  | .const \`Bool.true _ => return true
  | .const \`Bool.false _ => return false
  | _ => throwError s!"non-canonical Bool: {← ppExpr e}"
`);

  // Emit decodeVal_<type> for every bound type (total/fueled).
  for (const tb of orderedTypes) {
    const suf = safeHelperSuffix(tb.key);
    if (tb.bendType.kind === "Nat") {
      lines.push(`def decodeVal_${suf} (e : Expr) : MetaM Json := do
  let r ← Meta.reduce e (explicitOnly := false) (skipProofs := false) (skipTypes := false)
  let n ← decodeNat ${LEAN_DECODE_FUEL} r
  return Json.mkObj [("kind", Json.str "Nat"), ("value", Json.str (toString n))]
`);
    } else if (tb.bendType.kind === "Bool") {
      lines.push(`def decodeVal_${suf} (e : Expr) : MetaM Json := do
  let r ← Meta.reduce e (explicitOnly := false) (skipProofs := false) (skipTypes := false)
  let b ← decodeBool r
  return Json.mkObj [("kind", Json.str "Bool"), ("value", Json.bool b)]
`);
    } else if (tb.bendType.kind === "Pair") {
      const fSuf = safeHelperSuffix(bendTypeKey(tb.bendType.fst));
      const sSuf = safeHelperSuffix(bendTypeKey(tb.bendType.snd));
      const ctorLit = leanNameLiteral(tb.pairCtor!);
      const expectedArgs = tb.pairCtor === "Prod.mk" ? 4 : 2;
      const fstIdx = tb.pairCtor === "Prod.mk" ? 2 : 0;
      const sndIdx = tb.pairCtor === "Prod.mk" ? 3 : 1;
      lines.push(`def decodeVal_${suf} (e : Expr) : MetaM Json := do
  let r ← Meta.reduce e (explicitOnly := false) (skipProofs := false) (skipTypes := false)
  let r ← whnf r
  let fn := r.getAppFn
  let args := r.getAppArgs
  if fn.isConstOf ${ctorLit} && args.size == ${expectedArgs} then
    let fstJ ← decodeVal_${fSuf} args[${fstIdx}]!
    let sndJ ← decodeVal_${sSuf} args[${sndIdx}]!
    return Json.mkObj [("kind", Json.str "Pair"), ("fst", fstJ), ("snd", sndJ)]
  else
    throwError s!"non-canonical Pair (${tb.leanTypeExpr}): {← ppExpr r}"
`);
    } else if (tb.bendType.kind === "Adt") {
      const adtShortName = tb.bendType.shortName;
      const ctors = tb.adtCtors!;
      const cases = ctors.map((c) => {
        const decs = c.fieldKeys.map((fk, r) => `    let a${r} ← decodeVal_${safeHelperSuffix(fk)} args[${r}]!`);
        const arr = c.fieldKeys.map((_, r) => `a${r}`).join(", ");
        return [
          `  if fn.isConstOf ${leanNameLiteral(c.leanFullName)} && args.size == ${c.fieldKeys.length} then`,
          ...decs,
          `    return Json.mkObj [("kind", Json.str "Adt"), ("typeName", Json.str ${JSON.stringify(adtShortName)}), ("ctorName", Json.str ${JSON.stringify(c.bendShortName)}), ("args", Json.arr #[${arr}])]`,
        ].join("\n");
      });
      lines.push(`def decodeVal_${suf} (e : Expr) : MetaM Json := do
  let r ← Meta.reduce e (explicitOnly := false) (skipProofs := false) (skipTypes := false)
  let r ← whnf r
  let fn := r.getAppFn
  let args := r.getAppArgs
${cases.join("\n")}
  throwError s!"non-canonical ADT (${tb.leanTypeExpr}): {← ppExpr r}"
`);
    }
  }

  // Generic dynamic decoder keyed by elaborated Lean value type (for `Eq α a b` inside laws).
  lines.push(`def decodeByLeanType (ty : Expr) (e : Expr) : MetaM Json := do
  let ty ← whnfD ty
  let fn := ty.getAppFn
  let args := ty.getAppArgs`);
  for (const tb of orderedTypes) {
    const suf = safeHelperSuffix(tb.key);
    if (tb.bendType.kind === "Nat") {
      lines.push(`  if fn.isConstOf \`Nat && args.size == 0 then return ← decodeVal_${suf} e`);
    } else if (tb.bendType.kind === "Bool") {
      lines.push(`  if fn.isConstOf \`Bool && args.size == 0 then return ← decodeVal_${suf} e`);
    } else if (tb.bendType.kind === "Pair" && tb.pairCtor === "Prod.mk") {
      lines.push(`  if fn.isConstOf \`Prod && args.size == 2 then`);
      lines.push(`    if (← isDefEq ty (← Meta.mkAppM \`Prod #[← elabTermType_${safeHelperSuffix(bendTypeKey(tb.bendType.fst))}, ← elabTermType_${safeHelperSuffix(bendTypeKey(tb.bendType.snd))}])) then`);
      lines.push(`      return ← decodeVal_${suf} e`);
    } else {
      lines.push(`  if fn.isConstOf ${leanNameLiteral(tb.leanTypeExpr)} && args.size == 0 then return ← decodeVal_${suf} e`);
    }
  }
  lines.push(`  throwError s!"unsupported value type in Eq: {← ppExpr ty}"`);
  lines.push("");

  // Note: emit `elabTermType_<suf>` BEFORE `decodeByLeanType`! Let's actually place type Expr builders first.
  const typeExprDefs: string[] = [];
  for (const tb of orderedTypes) {
    const suf = safeHelperSuffix(tb.key);
    if (tb.bendType.kind === "Nat") {
      typeExprDefs.push(`def elabTermType_${suf} : MetaM Expr := return mkConst \`Nat`);
    } else if (tb.bendType.kind === "Bool") {
      typeExprDefs.push(`def elabTermType_${suf} : MetaM Expr := return mkConst \`Bool`);
    } else if (tb.bendType.kind === "Pair" && tb.pairCtor === "Prod.mk") {
      const fSuf = safeHelperSuffix(bendTypeKey(tb.bendType.fst));
      const sSuf = safeHelperSuffix(bendTypeKey(tb.bendType.snd));
      typeExprDefs.push(
        `def elabTermType_${suf} : MetaM Expr := do mkAppM \`Prod #[← elabTermType_${fSuf}, ← elabTermType_${sSuf}]`,
      );
    } else {
      typeExprDefs.push(`def elabTermType_${suf} : MetaM Expr := return mkConst ${leanNameLiteral(tb.leanTypeExpr)}`);
    }
  }
  // Splice typeExprDefs right before decodeByLeanType.
  const decIdx = lines.findIndex((l) => l.startsWith("def decodeByLeanType"));
  lines.splice(decIdx, 0, ...typeExprDefs, "");

  // Prop-unfolding and ground Prop evaluator.
  lines.push(`def isUnderTargetNs (c : Name) : Bool :=
  let s := c.toString
  s.startsWith (targetNs ++ ".") || s.startsWith "_private.B2R."

def isPropReturningDef (env : Environment) (n : Name) : MetaM Bool := do
  match env.find? n with
  | some (.defnInfo val) =>
    if val.safety != .safe then return false
    forallTelescope val.type fun _ body => return body.isProp
  | _ => return false

def unfoldB2RProps : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel + 1, e => do
    let e := e.headBeta
    match e with
    | .forallE n d b bi =>
      let d' ← unfoldB2RProps fuel d
      withLocalDecl n bi d' fun fvar => do
        let b' ← unfoldB2RProps fuel (b.instantiate1 fvar)
        mkForallFVars #[fvar] b'
    | .letE _ _ v b _ =>
      unfoldB2RProps fuel (b.instantiate1 v)
    | _ => do
      let env ← getEnv
      let fn := e.getAppFn
      if let .const c _ := fn then
        if isUnderTargetNs c && (← isPropReturningDef env c) then
          if let some unfolded ← unfoldDefinition? e then
            return ← unfoldB2RProps fuel unfolded
      if e.isApp then
        let args ← e.getAppArgs.mapM (unfoldB2RProps fuel)
        return mkAppN fn args
      return e

def evalGroundNat (e : Expr) : MetaM Nat := do
  let r ← Meta.reduce e (explicitOnly := false) (skipProofs := false) (skipTypes := false)
  decodeNat ${LEAN_DECODE_FUEL} r

def evalGroundProp : Nat → Expr → MetaM Json
  | 0, e => do throwError s!"Prop eval fuel exhausted: {← ppExpr e}"
  | fuel + 1, e => do
    let e := e.headBeta
    if let .letE _ _ v b _ := e then
      return ← evalGroundProp fuel (b.instantiate1 v)
    -- Handle Ne / Not(Eq) before whnfD unfolds Not into arrow!
    if e.isAppOfArity \`Ne 3 then
      let args := e.getAppArgs
      let lj ← decodeByLeanType args[0]! args[1]!
      let rj ← decodeByLeanType args[0]! args[2]!
      let eq := lj.compress == rj.compress
      return Json.mkObj [("holds", Json.bool (!eq)), ("propKind", Json.str "Neq"), ("lhs", lj), ("rhs", rj)]
    if e.isAppOfArity \`Not 1 then
      let inner := e.appArg!.headBeta
      if inner.isAppOfArity \`Eq 3 then
        let args := inner.getAppArgs
        let lj ← decodeByLeanType args[0]! args[1]!
        let rj ← decodeByLeanType args[0]! args[2]!
        let eq := lj.compress == rj.compress
        return Json.mkObj [("holds", Json.bool (!eq)), ("propKind", Json.str "Neq"), ("lhs", lj), ("rhs", rj)]
      let sub ← evalGroundProp fuel inner
      let h := match sub.getObjValAs? Bool "holds" with | .ok b => b | .error _ => false
      return Json.mkObj [("holds", Json.bool (!h)), ("propKind", Json.str "Not")]
    if e.isAppOfArity \`Eq 3 then
      let args := e.getAppArgs
      let lj ← decodeByLeanType args[0]! args[1]!
      let rj ← decodeByLeanType args[0]! args[2]!
      let eq := lj.compress == rj.compress
      return Json.mkObj [("holds", Json.bool eq), ("propKind", Json.str "Eq"), ("lhs", lj), ("rhs", rj)]
    if e.isAppOfArity \`LE.le 4 then
      let args := e.getAppArgs
      if (← isDefEq args[0]! (mkConst \`Nat)) then
        let a ← evalGroundNat args[2]!
        let b ← evalGroundNat args[3]!
        return Json.mkObj [("holds", Json.bool (decide (a ≤ b))), ("propKind", Json.str "Cmp")]
    if e.isAppOfArity \`Nat.le 2 then
      let args := e.getAppArgs
      let a ← evalGroundNat args[0]!
      let b ← evalGroundNat args[1]!
      return Json.mkObj [("holds", Json.bool (decide (a ≤ b))), ("propKind", Json.str "Cmp")]
    if e.isAppOfArity \`LT.lt 4 then
      let args := e.getAppArgs
      if (← isDefEq args[0]! (mkConst \`Nat)) then
        let a ← evalGroundNat args[2]!
        let b ← evalGroundNat args[3]!
        return Json.mkObj [("holds", Json.bool (decide (a < b))), ("propKind", Json.str "Cmp")]
    if e.isAppOfArity \`Nat.lt 2 then
      let args := e.getAppArgs
      let a ← evalGroundNat args[0]!
      let b ← evalGroundNat args[1]!
      return Json.mkObj [("holds", Json.bool (decide (a < b))), ("propKind", Json.str "Cmp")]
    if e.isAppOfArity \`GE.ge 4 then
      let args := e.getAppArgs
      if (← isDefEq args[0]! (mkConst \`Nat)) then
        let a ← evalGroundNat args[2]!
        let b ← evalGroundNat args[3]!
        return Json.mkObj [("holds", Json.bool (decide (a ≥ b))), ("propKind", Json.str "Cmp")]
    if e.isAppOfArity \`GT.gt 4 then
      let args := e.getAppArgs
      if (← isDefEq args[0]! (mkConst \`Nat)) then
        let a ← evalGroundNat args[2]!
        let b ← evalGroundNat args[3]!
        return Json.mkObj [("holds", Json.bool (decide (a > b))), ("propKind", Json.str "Cmp")]
    if e.isAppOfArity \`And 2 then
      let l ← evalGroundProp fuel e.appFn!.appArg!
      let r ← evalGroundProp fuel e.appArg!
      let lh := match l.getObjValAs? Bool "holds" with | .ok b => b | .error _ => false
      let rh := match r.getObjValAs? Bool "holds" with | .ok b => b | .error _ => false
      return Json.mkObj [("holds", Json.bool (lh && rh)), ("propKind", Json.str "And")]
    if e.isAppOfArity \`Or 2 then
      let l ← evalGroundProp fuel e.appFn!.appArg!
      let r ← evalGroundProp fuel e.appArg!
      let lh := match l.getObjValAs? Bool "holds" with | .ok b => b | .error _ => false
      let rh := match r.getObjValAs? Bool "holds" with | .ok b => b | .error _ => false
      return Json.mkObj [("holds", Json.bool (lh || rh)), ("propKind", Json.str "Or")]
    if e.isAppOfArity \`Iff 2 then
      let l ← evalGroundProp fuel e.appFn!.appArg!
      let r ← evalGroundProp fuel e.appArg!
      let lh := match l.getObjValAs? Bool "holds" with | .ok b => b | .error _ => false
      let rh := match r.getObjValAs? Bool "holds" with | .ok b => b | .error _ => false
      return Json.mkObj [("holds", Json.bool (lh == rh)), ("propKind", Json.str "Iff")]
    if e.isConstOf \`True then
      return Json.mkObj [("holds", Json.bool true), ("propKind", Json.str "True")]
    if e.isConstOf \`False then
      return Json.mkObj [("holds", Json.bool false), ("propKind", Json.str "False")]
    if let .forallE _ d b _ := e then
      if !b.hasLooseBVars && (← isProp d) && (← isProp b) then
        if b.isConstOf \`False && d.headBeta.isAppOfArity \`Eq 3 then
          let args := d.headBeta.getAppArgs
          let lj ← decodeByLeanType args[0]! args[1]!
          let rj ← decodeByLeanType args[0]! args[2]!
          let eq := lj.compress == rj.compress
          return Json.mkObj [("holds", Json.bool (!eq)), ("propKind", Json.str "Neq"), ("lhs", lj), ("rhs", rj)]
        let p ← evalGroundProp fuel d
        let q ← evalGroundProp fuel b
        let ph := match p.getObjValAs? Bool "holds" with | .ok x => x | .error _ => false
        let qh := match q.getObjValAs? Bool "holds" with | .ok x => x | .error _ => false
        return Json.mkObj [("holds", Json.bool (!ph || qh)), ("propKind", Json.str "Implies")]
    let e' ← whnfD e
    if e' != e then
      return ← evalGroundProp fuel e'
    throwError s!"unsupported ground Prop in Lean law: {← ppExpr e}"

def evalLawInstance (thmName : Name) (replaceTarget : Option (Name × Name)) (valExprs : Array Expr) : MetaM Json := do
  let env ← getEnv
  let some info := env.find? thmName | throwError s!"missing theorem {thmName}"
  let unfolded ← unfoldB2RProps 64 info.type
  let instTy := match replaceTarget with
    | none => unfolded
    | some (origFn, probeFn) =>
      unfolded.replace fun e =>
        if e.isConstOf origFn then some (mkConst probeFn) else none
  forallTelescope instTy fun xs body => do
    let mut valVars : Array Expr := #[]
    let mut hyps : Array Expr := #[]
    for x in xs do
      let xt ← inferType x
      if (← isProp xt) then hyps := hyps.push xt else valVars := valVars.push x
    if valVars.size != valExprs.size then
      throwError s!"binder arity mismatch on {thmName}: expected {valExprs.size}, got {valVars.size}"
    let subst := fun (e : Expr) => e.replaceFVars valVars valExprs
    let mut hypHolds := true
    for h in hyps do
      let hj ← evalGroundProp ${LEAN_PROP_FUEL} (subst h)
      let ok := match hj.getObjValAs? Bool "holds" with | .ok b => b | .error _ => false
      if !ok then hypHolds := false
    let concl ← evalGroundProp ${LEAN_PROP_FUEL} (subst body)
    return Json.mkObj [("hypHolds", Json.bool hypHolds), ("concl", concl)]
`);

  // Emit flat pure Array definitions for each function/law case table (avoids deep do-block nesting).
  for (let fi = 0; fi < plan.fnCases.length; fi++) {
    const { fn, inputs } = plan.fnCases[fi]!;
    const pKeys = bindings.fnParamTypeKeys.get(fn.bendKey)!;
    const rows = inputs.map((row, idx) => {
      const argExprs = row.map((v, i) => renderPureValueExpr(v, pKeys[i]!, bindings));
      return `  (${idx}, #[${argExprs.join(", ")}])`;
    });
    lines.push(`def fnInputs_${fi} : Array (Nat × Array Expr) := #[`);
    lines.push(rows.join(",\n"));
    lines.push("]");
    lines.push("");
  }

  for (let li = 0; li < plan.lawCases.length; li++) {
    const { law, inputs, pertInputs } = plan.lawCases[li]!;
    const bKeys = bindings.lawBinderTypeKeys.get(law.bendKey)!;
    const realRows = inputs.map((row, idx) => {
      const valExprs = row.map((v, i) => renderPureValueExpr(v, bKeys[i]!, bindings));
      return `  (${idx}, #[${valExprs.join(", ")}])`;
    });
    lines.push(`def lawInputs_${li} : Array (Nat × Array Expr) := #[`);
    lines.push(realRows.join(",\n"));
    lines.push("]");
    lines.push("");

    const pertRows = pertInputs.map((row, idx) => {
      const valExprs = row.map((v, i) => renderPureValueExpr(v, bKeys[i]!, bindings));
      return `  (${idx}, #[${valExprs.join(", ")}])`;
    });
    lines.push(`def lawPertInputs_${li} : Array (Nat × Array Expr) := #[`);
    lines.push(pertRows.join(",\n"));
    lines.push("]");
    lines.push("");
  }

  // Emit flat loop driver in #eval.
  lines.push("#eval show MetaM Unit from do");
  lines.push("  let mut fnResults : Array Json := #[]");
  for (let fi = 0; fi < plan.fnCases.length; fi++) {
    const { fn } = plan.fnCases[fi]!;
    const leanFn = bindings.fnLeanNames.get(fn.bendKey)!;
    const rSuf = safeHelperSuffix(bindings.fnReturnTypeKey.get(fn.bendKey)!);
    lines.push(`  for (idx, args) in fnInputs_${fi} do`);
    lines.push(`    let call := mkAppN (mkConst ${leanNameLiteral(leanFn)}) args`);
    lines.push(`    let val ← decodeVal_${rSuf} call`);
    lines.push(
      `    fnResults := fnResults.push (Json.mkObj [("fn", Json.str ${JSON.stringify(fn.bendKey)}), ("idx", Json.num idx), ("val", val)])`,
    );
  }

  lines.push("  let mut lawResults : Array Json := #[]");
  for (let li = 0; li < plan.lawCases.length; li++) {
    const { law } = plan.lawCases[li]!;
    const leanLaw = bindings.lawLeanNames.get(law.bendKey)!;
    lines.push(`  for (idx, vals) in lawInputs_${li} do`);
    lines.push(`    let res ← evalLawInstance ${leanNameLiteral(leanLaw)} none vals`);
    lines.push(
      `    lawResults := lawResults.push (Json.mkObj [("law", Json.str ${JSON.stringify(law.bendKey)}), ("mode", Json.str "real"), ("idx", Json.num idx), ("res", res)])`,
    );
    for (const refKey of law.referencedFunctions) {
      const origLean = bindings.fnLeanNames.get(refKey);
      if (!origLean) continue;
      for (const seed of [0, 1]) {
        const probeLean = probeDefNames.get(`${refKey}:${seed}`);
        if (!probeLean) continue;
        lines.push(`  for (idx, vals) in lawPertInputs_${li} do`);
        lines.push(
          `    let res ← evalLawInstance ${leanNameLiteral(leanLaw)} (some (${leanNameLiteral(origLean)}, ${leanNameLiteral(probeLean)})) vals`,
        );
        lines.push(
          `    lawResults := lawResults.push (Json.mkObj [("law", Json.str ${JSON.stringify(law.bendKey)}), ("mode", Json.str ${JSON.stringify(`pert:${refKey}:${seed}`)}), ("idx", Json.num idx), ("res", res)])`,
        );
      }
    }
  }

  lines.push(`  let out := Json.mkObj [("fnResults", Json.arr fnResults), ("lawResults", Json.arr lawResults)]`);
  lines.push(`  IO.println ("${LEAN_SENTINEL}" ++ out.compress)`);
  lines.push("");
  lines.push("end B2RAuditProbe");
  lines.push("");
  return lines.join("\n");
}

function parseAuditValueJson(raw: unknown, ctx: string): AuditValue {
  if (!isRecord(raw)) throw new TypeError(`Expected AuditValue object at ${ctx}`);
  const kind = getString(raw, "kind", ctx);
  switch (kind) {
    case "Nat":
      return { kind: "Nat", value: getString(raw, "value", ctx) };
    case "Bool":
      return { kind: "Bool", value: getBool(raw, "value", ctx) };
    case "Pair":
      return {
        kind: "Pair",
        fst: parseAuditValueJson(raw.fst, `${ctx}.fst`),
        snd: parseAuditValueJson(raw.snd, `${ctx}.snd`),
      };
    case "Adt":
      return {
        kind: "Adt",
        typeName: getString(raw, "typeName", ctx),
        ctorName: getString(raw, "ctorName", ctx),
        args: getArray(raw, "args", ctx).map((a, i) => parseAuditValueJson(a, `${ctx}.args[${i}]`)),
      };
    default:
      throw new TypeError(`Unknown AuditValue kind '${kind}' at ${ctx}`);
  }
}

function parseEvalPropResult(raw: unknown, ctx: string): EvalPropResult {
  if (!isRecord(raw)) throw new TypeError(`Expected EvalPropResult at ${ctx}`);
  return {
    holds: getBool(raw, "holds", ctx),
    propKind: getString(raw, "propKind", ctx),
    lhs: raw.lhs !== undefined ? parseAuditValueJson(raw.lhs, `${ctx}.lhs`) : undefined,
    rhs: raw.rhs !== undefined ? parseAuditValueJson(raw.rhs, `${ctx}.rhs`) : undefined,
  };
}

interface ParsedProbeOutput {
  readonly fnResults: ReadonlyMap<string, AuditValue>;
  readonly lawResults: ReadonlyMap<string, LawCaseEval>;
}

function parseProbeOutput(stdout: string): ParsedProbeOutput {
  const line = stdout
    .split("\n")
    .find((l) => l.startsWith(LEAN_SENTINEL));
  if (!line) throw new Error("Probe.lean did not emit structured probe output");
  const parsed: unknown = JSON.parse(line.slice(LEAN_SENTINEL.length));
  if (!isRecord(parsed)) throw new TypeError("Probe output root must be JSON object");

  const fnResults = new Map<string, AuditValue>();
  for (const item of getArray(parsed, "fnResults", "probe")) {
    if (!isRecord(item)) throw new TypeError("fnResult item must be object");
    const fn = getString(item, "fn", "fnResult");
    const idx = getNumber(item, "idx", "fnResult");
    fnResults.set(`${fn}#${idx}`, parseAuditValueJson(item.val, `fnResult.${fn}#${idx}`));
  }

  const lawResults = new Map<string, LawCaseEval>();
  for (const item of getArray(parsed, "lawResults", "probe")) {
    if (!isRecord(item)) throw new TypeError("lawResult item must be object");
    const law = getString(item, "law", "lawResult");
    const mode = getString(item, "mode", "lawResult");
    const idx = getNumber(item, "idx", "lawResult");
    const res = getRecord(item, "res", "lawResult");
    lawResults.set(`${law}#${mode}#${idx}`, {
      hypHolds: getBool(res, "hypHolds", `lawResult.${law}`),
      concl: parseEvalPropResult(res.concl, `lawResult.${law}.concl`),
    });
  }

  return { fnResults, lawResults };
}

function unorderedSidesMatch(a1: AuditValue, a2: AuditValue, b1: AuditValue, b2: AuditValue): boolean {
  return (
    (auditValuesEqual(a1, b1) && auditValuesEqual(a2, b2)) ||
    (auditValuesEqual(a1, b2) && auditValuesEqual(a2, b1))
  );
}

function compareLawCase(
  bend: LawCaseEval,
  lean: LawCaseEval,
  conclusionShape: BendPropShape,
  contextLabel: string,
): string | null {
  if (bend.hypHolds !== lean.hypHolds) {
    return `${contextLabel}: hypothesis truth mismatch (Bend=${bend.hypHolds}, Lean=${lean.hypHolds})`;
  }
  if (bend.concl.holds !== lean.concl.holds) {
    return `${contextLabel}: conclusion truth mismatch (Bend=${bend.concl.holds}, Lean=${lean.concl.holds})`;
  }

  // On non-Bool Eq/Neq conclusions, require Lean to actually state an Eq/Neq
  // with matching evaluated side values (prevents `True` or `0 = 0` cheats).
  if (conclusionShape.kind === "Eq" && conclusionShape.eqType.kind !== "Bool") {
    if (lean.concl.propKind !== "Eq" || !lean.concl.lhs || !lean.concl.rhs) {
      return `${contextLabel}: Bend conclusion is Eq over ${conclusionShape.eqType.kind}, but Lean conclusion has kind '${lean.concl.propKind}'`;
    }
    if (bend.concl.lhs && bend.concl.rhs && !unorderedSidesMatch(bend.concl.lhs, bend.concl.rhs, lean.concl.lhs, lean.concl.rhs)) {
      return (
        `${contextLabel}: equation side values disagree ` +
        `(Bend={${formatAuditValue(bend.concl.lhs)}, ${formatAuditValue(bend.concl.rhs)}}, ` +
        `Lean={${formatAuditValue(lean.concl.lhs)}, ${formatAuditValue(lean.concl.rhs)}})`
      );
    }
  } else if (conclusionShape.kind === "Neq" && conclusionShape.eqType.kind !== "Bool") {
    if (lean.concl.propKind !== "Neq" || !lean.concl.lhs || !lean.concl.rhs) {
      return `${contextLabel}: Bend conclusion is Neq over ${conclusionShape.eqType.kind}, but Lean conclusion has kind '${lean.concl.propKind}'`;
    }
    if (bend.concl.lhs && bend.concl.rhs && !unorderedSidesMatch(bend.concl.lhs, bend.concl.rhs, lean.concl.lhs, lean.concl.rhs)) {
      return (
        `${contextLabel}: disequation side values disagree ` +
        `(Bend={${formatAuditValue(bend.concl.lhs)}, ${formatAuditValue(bend.concl.rhs)}}, ` +
        `Lean={${formatAuditValue(lean.concl.lhs)}, ${formatAuditValue(lean.concl.rhs)}})`
      );
    }
  } else if (
    (conclusionShape.kind === "Eq" || conclusionShape.kind === "Neq") &&
    conclusionShape.eqType.kind === "Bool" &&
    lean.concl.lhs &&
    lean.concl.rhs &&
    bend.concl.lhs &&
    bend.concl.rhs &&
    lean.concl.propKind === conclusionShape.kind
  ) {
    if (!unorderedSidesMatch(bend.concl.lhs, bend.concl.rhs, lean.concl.lhs, lean.concl.rhs)) {
      return (
        `${contextLabel}: Bool equation sides disagree ` +
        `(Bend={${formatAuditValue(bend.concl.lhs)}, ${formatAuditValue(bend.concl.rhs)}}, ` +
        `Lean={${formatAuditValue(lean.concl.lhs)}, ${formatAuditValue(lean.concl.rhs)}})`
      );
    }
  }

  return null;
}

// ---------------------------------------------------------------------------
// Main audit entry point
// ---------------------------------------------------------------------------

function resolveLeanFile(leanPath: string): string {
  const abs = resolve(leanPath);
  if (!existsSync(abs)) {
    throw new Error(`Lean path not found: ${abs}`);
  }
  const st = lstatSync(abs);
  if (st.isDirectory()) {
    const candidate = join(abs, "B2R.lean");
    if (!existsSync(candidate)) throw new Error(`Expected B2R.lean inside directory ${abs}`);
    if (!lstatSync(candidate).isFile()) {
      throw new Error(`Expected a regular Lean file (not symlink/special file): ${candidate}`);
    }
    return candidate;
  }
  if (!st.isFile()) {
    throw new Error(`Expected a regular Lean file (not symlink/special file): ${abs}`);
  }
  return abs;
}

export async function auditLeanModule(options: LeanAuditOptions): Promise<LeanAuditReport> {
  const contract: LeanAuditContract = options.contract ?? {};
  const namespace = contract.namespace ?? "B2R";
  if (!isLeanIdentifier(namespace)) {
    throw new TypeError(`Invalid Lean namespace in contract: ${namespace}`);
  }
  const expectedLeanVersion = contract.expectedLeanVersion ?? "4.37.1";
  const allowClassicalChoice = contract.allowClassicalChoice ?? true;
  const maxCasesPerFunction = options.maxCasesPerFunction ?? DEFAULT_MAX_CASES_PER_FUNCTION;
  const maxCasesPerLaw = options.maxCasesPerLaw ?? DEFAULT_MAX_CASES_PER_LAW;
  const timeoutMs = options.timeoutMs ?? DEFAULT_LEAN_TIMEOUT_MS;
  const leanBin = options.leanBin ?? "lean";

  if (!Number.isInteger(maxCasesPerFunction) || maxCasesPerFunction < 1) {
    throw new RangeError("maxCasesPerFunction must be a positive integer");
  }
  if (!Number.isInteger(maxCasesPerLaw) || maxCasesPerLaw < 1) {
    throw new RangeError("maxCasesPerLaw must be a positive integer");
  }
  if (!Number.isInteger(timeoutMs) || timeoutMs < 500) {
    throw new RangeError("timeoutMs must be an integer >= 500");
  }

  const absKernel = resolve(options.kernelPath);
  const absLaws = options.lawsPath ? resolve(options.lawsPath) : null;
  const b2rPath = resolveLeanFile(options.leanPath);

  const kernelBytes = file(absKernel);
  const lawsBytes = absLaws ? file(absLaws) : null;
  const b2rBytes = file(b2rPath);
  const b2rSource = b2rBytes.toString("utf8");
  if (!Buffer.from(b2rSource, "utf8").equals(b2rBytes)) {
    throw new Error(`B2R.lean is not valid UTF-8: ${b2rPath}`);
  }

  const limits: string[] = [
    `Finite-domain evaluation capped at maxCasesPerFunction=${maxCasesPerFunction}, maxCasesPerLaw=${maxCasesPerLaw}, perturbationCases=${DEFAULT_PERTURBATION_CASES}.`,
    "Finite tests cannot prove universal equivalence over infinite Nat domains; an unexercised large-input backdoor can evade finite sampling.",
    "Pure working surface only: Nat, Bool, non-dependent Pair, monomorphic non-recursive user ADTs, and first-order equations/inequalities/hypotheses.",
    "Explicitly excluded: IO, F32, U32, Char, String, List, Array, Word, higher-order/polymorphic/recursive/dependent/erased-field types, existential quantifiers, @unsafe, foreign imports.",
    "No claim of compiled machine code, Rust/Rattle equivalence, or Mathlib compatibility.",
  ];

  // Step 0: Independent Bend source loading & pure inventory extraction (may throw UnsupportedAuditInputError).
  const engine = options.engine ?? (await compiler());
  const source = await loadBendSource(engine, absKernel, absLaws ?? undefined);
  const inventory = extractBendInventory(source);

  const failures: LeanAuditFailure[] = [];
  const integrity: {
    hygieneFindings: string[];
    imports: string[];
    constantCount: number;
    axiomsByDecl: Record<string, readonly string[]>;
    findings: string[];
  } = {
    hygieneFindings: [],
    imports: [],
    constantCount: 0,
    axiomsByDecl: {},
    findings: [],
  };

  let leanVersion = "unknown";

  const makeReport = (
    fnResults: readonly FunctionAuditResult[],
    lawResults: readonly LawAuditResult[],
  ): LeanAuditReport => ({
    ok: failures.length === 0,
    contractVersion: LEAN_AUDIT_CONTRACT_VERSION,
    disclaimer: AUDIT_DISCLAIMER,
    leanVersion,
    b2rPath,
    b2rSha256: sha256(b2rBytes),
    kernelPath: absKernel,
    kernelSha256: sha256(kernelBytes),
    lawsPath: absLaws,
    lawsSha256: lawsBytes ? sha256(lawsBytes) : null,
    integrity,
    functions: fnResults,
    laws: lawResults,
    failures,
    limits,
  });

  // Step 1a: Source-level hygiene screen before invoking Lean.
  integrity.hygieneFindings = checkLeanSourceHygiene(b2rSource, namespace);
  for (const h of integrity.hygieneFindings) {
    failures.push({ kind: "hygiene", target: b2rPath, detail: h });
  }

  // Step 1b: Verify local Lean binary version.
  const verRun = await runLean(leanBin, ["--version"], undefined, Math.min(timeoutMs, 10_000));
  if (verRun.timedOut) {
    failures.push({ kind: "lean_timeout", target: leanBin, detail: `lean --version timed out after ${timeoutMs}ms` });
    return makeReport([], []);
  }
  if (verRun.exitCode !== 0) {
    failures.push({
      kind: "lean_version",
      target: leanBin,
      detail: `lean --version failed (exit ${verRun.exitCode}): ${(verRun.stderr || verRun.stdout).trim()}`,
    });
    return makeReport([], []);
  }
  leanVersion = verRun.stdout.trim();
  if (expectedLeanVersion && !leanVersion.includes(expectedLeanVersion)) {
    failures.push({
      kind: "lean_version",
      target: leanBin,
      detail: `expected Lean version containing '${expectedLeanVersion}', got '${leanVersion}'`,
    });
    return makeReport([], []);
  }

  // Do not execute B2R.lean if source hygiene flagged dangerous metaprogramming/escape hatches.
  if (integrity.hygieneFindings.length > 0) {
    return makeReport([], []);
  }

  const workDir = realpathSync(mkdtempSync(join(tmpdir(), "b2r-lean-audit-")));
  try {
    // Step 1c: Fresh isolated elaboration of B2R.lean -> B2R.olean.
    const stagedB2R = join(workDir, "B2R.lean");
    const stagedOlean = join(workDir, "B2R.olean");
    writeFileSync(stagedB2R, b2rBytes);

    const compileRun = await runLean(
      leanBin,
      ["-R", workDir, "-o", stagedOlean, stagedB2R],
      workDir,
      timeoutMs,
    );
    if (compileRun.timedOut) {
      failures.push({ kind: "lean_timeout", target: "B2R.lean", detail: `Lean elaboration timed out after ${timeoutMs}ms` });
      return makeReport([], []);
    }
    const compileDiag = `${compileRun.stdout}\n${compileRun.stderr}`.trim();
    if (compileRun.exitCode !== 0) {
      failures.push({
        kind: "lean_elaboration",
        target: "B2R.lean",
        detail: `Lean elaboration failed (exit ${compileRun.exitCode}): ${compileDiag}`,
      });
      return makeReport([], []);
    }
    if (/\bsorry\b/i.test(compileDiag)) {
      failures.push({
        kind: "integrity",
        target: "B2R.lean",
        detail: `Lean emitted sorry warning during elaboration: ${compileDiag}`,
      });
    }

    // Resolve expected Lean declaration names via Integration Contract.
    const fnLeanNames = new Map<string, string>();
    for (const fn of inventory.functions) {
      const custom = contract.functionNames?.[fn.shortName] ?? contract.functionNames?.[fn.bendKey];
      const leanName = custom
        ? custom.includes(".")
          ? custom
          : `${namespace}.${custom}`
        : `${namespace}.${fn.shortName}`;
      fnLeanNames.set(fn.bendKey, leanName);
    }
    const lawLeanNames = new Map<string, string>();
    for (const law of inventory.laws) {
      const custom = contract.lawNames?.[law.shortName] ?? contract.lawNames?.[law.bendKey];
      const leanName = custom
        ? custom.includes(".")
          ? custom
          : `${namespace}.${custom}`
        : `${namespace}.${law.shortName}`;
      lawLeanNames.set(law.bendKey, leanName);
    }

    // Step 2: Pass 1 (`Inspect.lean`) — Kernel integrity + schema discovery.
    const inspectPath = join(workDir, "Inspect.lean");
    writeFileSync(
      inspectPath,
      buildInspectLean(
        namespace,
        [...fnLeanNames.values()],
        [...lawLeanNames.values()],
        allowClassicalChoice,
      ),
    );
    const inspectRun = await runLean(leanBin, ["-R", workDir, inspectPath], workDir, timeoutMs);
    if (inspectRun.timedOut) {
      failures.push({ kind: "lean_timeout", target: "Inspect.lean", detail: `Inspect.lean timed out after ${timeoutMs}ms` });
      return makeReport([], []);
    }
    if (inspectRun.exitCode !== 0) {
      failures.push({
        kind: "probe_error",
        target: "Inspect.lean",
        detail: `Inspect.lean failed (exit ${inspectRun.exitCode}): ${(inspectRun.stderr || inspectRun.stdout).trim()}`,
      });
      return makeReport([], []);
    }

    const inspectOut = parseInspectOutput(inspectRun.stdout);
    integrity.imports = [...inspectOut.imports];
    integrity.constantCount = inspectOut.constantCount;
    integrity.axiomsByDecl = { ...inspectOut.axiomsByDecl };
    integrity.findings = [...inspectOut.integrityFindings];
    for (const f of inspectOut.integrityFindings) {
      failures.push({ kind: "integrity", target: "B2R", detail: f });
    }

    const bindings = resolveSchemaBindings(
      inventory,
      inspectOut,
      contract,
      fnLeanNames,
      lawLeanNames,
      failures,
    );
    if (!bindings) {
      return makeReport([], []);
    }

    // Step 3: Build finite-domain test plan and compute Bend reference answers.
    const fnByKey = new Map(inventory.functions.map((f) => [f.bendKey, f]));
    const fnPlan = inventory.functions.map((fn) => ({
      fn,
      inputs: generateInputTuples(fn.params, maxCasesPerFunction),
    }));

    const bendFnAnswers = new Map<string, AuditValue>();
    for (const { fn, inputs } of fnPlan) {
      for (let idx = 0; idx < inputs.length; idx++) {
        bendFnAnswers.set(`${fn.bendKey}#${idx}`, evalBendFunction(source, fn, inputs[idx]!));
      }
    }

    const lawPlan = inventory.laws.map((law) => {
      const inputs = generateInputTuples(law.binders, maxCasesPerLaw);
      // Select up to DEFAULT_PERTURBATION_CASES nontrivial inputs for perturbation probes.
      const pertInputs = inputs.slice(0, Math.min(inputs.length, DEFAULT_PERTURBATION_CASES));
      return { law, inputs, pertInputs };
    });

    const bendLawAnswers = new Map<string, LawCaseEval>();
    for (const { law, inputs, pertInputs } of lawPlan) {
      for (let idx = 0; idx < inputs.length; idx++) {
        bendLawAnswers.set(`${law.bendKey}#real#${idx}`, evalBendLawCase(source, law, inputs[idx]!));
      }
      for (const refKey of law.referencedFunctions) {
        const refFn = fnByKey.get(refKey);
        if (!refFn) continue;
        for (const seed of [0n, 1n]) {
          for (let idx = 0; idx < pertInputs.length; idx++) {
            bendLawAnswers.set(
              `${law.bendKey}#pert:${refKey}:${seed}#${idx}`,
              evalBendLawCase(source, law, pertInputs[idx]!, { fn: refFn, seed }),
            );
          }
        }
      }
    }

    // Step 4: Pass 2 (`Probe.lean`) — Actual Lean kernel evaluation + perturbations.
    const probePath = join(workDir, "Probe.lean");
    writeFileSync(probePath, buildProbeLean(inventory, bindings, { fnCases: fnPlan, lawCases: lawPlan }));
    const probeRun = await runLean(leanBin, ["-R", workDir, probePath], workDir, timeoutMs);
    if (probeRun.timedOut) {
      failures.push({ kind: "lean_timeout", target: "Probe.lean", detail: `Probe.lean timed out after ${timeoutMs}ms` });
      return makeReport([], []);
    }
    if (probeRun.exitCode !== 0) {
      failures.push({
        kind: "probe_error",
        target: "Probe.lean",
        detail: `Probe.lean failed (exit ${probeRun.exitCode}): ${(probeRun.stderr || probeRun.stdout).trim()}`,
      });
      return makeReport([], []);
    }

    const leanOut = parseProbeOutput(probeRun.stdout);

    // Step 5: Strict comparison of every function case and every law case.
    const fnReports: FunctionAuditResult[] = [];
    for (const { fn, inputs } of fnPlan) {
      const leanName = bindings.fnLeanNames.get(fn.bendKey)!;
      const mismatches: string[] = [];
      for (let idx = 0; idx < inputs.length; idx++) {
        const key = `${fn.bendKey}#${idx}`;
        const bendVal = bendFnAnswers.get(key)!;
        const leanVal = leanOut.fnResults.get(key);
        const argsStr = `(${inputs[idx]!.map(formatAuditValue).join(", ")})`;
        if (!leanVal) {
          const msg = `case ${idx} ${fn.shortName}${argsStr}: missing Lean result`;
          mismatches.push(msg);
          failures.push({ kind: "probe_error", target: fn.shortName, detail: msg });
        } else if (!auditValuesEqual(bendVal, leanVal)) {
          const msg = `case ${idx} ${fn.shortName}${argsStr}: Bend=${formatAuditValue(bendVal)}, Lean=${formatAuditValue(leanVal)}`;
          mismatches.push(msg);
          failures.push({ kind: "function_mismatch", target: fn.shortName, detail: msg });
        }
      }
      fnReports.push({
        bendName: fn.shortName,
        leanName,
        origin: fn.origin,
        casesTested: inputs.length,
        passed: mismatches.length === 0,
        mismatches,
      });
    }

    const lawReports: LawAuditResult[] = [];
    for (const { law, inputs, pertInputs } of lawPlan) {
      const leanName = bindings.lawLeanNames.get(law.bendKey)!;
      const leanInfo = inspectOut.laws[leanName]!;
      const mismatches: string[] = [];
      let hypTrue = 0;
      let hypFalse = 0;
      let pertChecks = 0;
      let pertDistinguished = 0;

      for (let idx = 0; idx < inputs.length; idx++) {
        const key = `${law.bendKey}#real#${idx}`;
        const bendRes = bendLawAnswers.get(key)!;
        const leanRes = leanOut.lawResults.get(key);
        const argsStr = `(${inputs[idx]!.map(formatAuditValue).join(", ")})`;

        if (bendRes.hypHolds) hypTrue++;
        else hypFalse++;

        if (bendRes.hypHolds && !bendRes.concl.holds) {
          const msg =
            `case ${idx} ${law.shortName}${argsStr}: Bend source counterexample ` +
            `(hypotheses hold, conclusion is false` +
            (bendRes.concl.lhs && bendRes.concl.rhs
              ? `: ${formatAuditValue(bendRes.concl.lhs)} vs ${formatAuditValue(bendRes.concl.rhs)}`
              : "") +
            ")";
          mismatches.push(msg);
          failures.push({ kind: "law_counterexample", target: law.shortName, detail: msg });
        }

        if (!leanRes) {
          const msg = `case ${idx} ${law.shortName}${argsStr}: missing Lean evaluation result`;
          mismatches.push(msg);
          failures.push({ kind: "probe_error", target: law.shortName, detail: msg });
          continue;
        }
        const diff = compareLawCase(bendRes, leanRes, law.conclusionShape, `case ${idx} ${law.shortName}${argsStr}`);
        if (diff) {
          mismatches.push(diff);
          failures.push({ kind: "law_mismatch", target: law.shortName, detail: diff });
        }
      }

      for (const refKey of law.referencedFunctions) {
        const refFn = fnByKey.get(refKey);
        if (!refFn) continue;
        for (const seed of [0, 1]) {
          for (let idx = 0; idx < pertInputs.length; idx++) {
            pertChecks++;
            const mode = `pert:${refKey}:${seed}`;
            const key = `${law.bendKey}#${mode}#${idx}`;
            const bendReal = bendLawAnswers.get(`${law.bendKey}#real#${idx}`)!;
            const bendPert = bendLawAnswers.get(key)!;
            const leanPert = leanOut.lawResults.get(key);
            const argsStr = `(${pertInputs[idx]!.map(formatAuditValue).join(", ")})`;

            if (
              bendPert.hypHolds !== bendReal.hypHolds ||
              bendPert.concl.holds !== bendReal.concl.holds ||
              (bendPert.concl.lhs && bendReal.concl.lhs && !auditValuesEqual(bendPert.concl.lhs, bendReal.concl.lhs)) ||
              (bendPert.concl.rhs && bendReal.concl.rhs && !auditValuesEqual(bendPert.concl.rhs, bendReal.concl.rhs))
            ) {
              pertDistinguished++;
            }

            if (!leanPert) {
              const msg = `perturbation ${refFn.shortName}#s${seed} case ${idx} ${law.shortName}${argsStr}: missing Lean result`;
              mismatches.push(msg);
              failures.push({ kind: "probe_error", target: law.shortName, detail: msg });
              continue;
            }
            const diff = compareLawCase(
              bendPert,
              leanPert,
              law.conclusionShape,
              `perturbation ${refFn.shortName}#s${seed} case ${idx} ${law.shortName}${argsStr}`,
            );
            if (diff) {
              mismatches.push(diff);
              failures.push({ kind: "perturbation_mismatch", target: law.shortName, detail: diff });
            }
          }
        }
      }

      lawReports.push({
        bendName: law.shortName,
        leanName,
        valueBinders: law.binders.length,
        bendHypotheses: law.hypothesisCount,
        leanHypotheses: leanInfo.hypothesisCount,
        referencedFunctions: law.referencedFunctions.map(stripBendNs),
        casesTested: inputs.length,
        hypothesisTrueCount: hypTrue,
        hypothesisFalseCount: hypFalse,
        perturbationChecks: pertChecks,
        perturbationDistinguished: pertDistinguished,
        passed: mismatches.length === 0,
        mismatches,
      });
    }

    return makeReport(fnReports, lawReports);
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
}

export function formatAuditReport(report: LeanAuditReport): string {
  const lines: string[] = [];
  lines.push(`LEAN_AUDIT ${report.ok ? "PASS" : "FAIL"} contract=${report.contractVersion}`);
  lines.push(`Lean: ${report.leanVersion}`);
  lines.push(`B2R: ${report.b2rPath} sha256=${report.b2rSha256}`);
  lines.push(`Kernel: ${report.kernelPath} sha256=${report.kernelSha256}`);
  if (report.lawsPath) {
    lines.push(`Laws: ${report.lawsPath} sha256=${report.lawsSha256}`);
  }
  lines.push(
    `Integrity: imports=[${report.integrity.imports.join(", ")}] constants=${report.integrity.constantCount} ` +
      `hygieneFindings=${report.integrity.hygieneFindings.length} kernelFindings=${report.integrity.findings.length}`,
  );
  for (const fn of report.functions) {
    lines.push(
      `FUNCTION ${fn.passed ? "OK" : "FAIL"} ${fn.bendName} -> ${fn.leanName} ` +
        `origin=${fn.origin} cases=${fn.casesTested} mismatches=${fn.mismatches.length}`,
    );
  }
  for (const law of report.laws) {
    lines.push(
      `LAW ${law.passed ? "OK" : "FAIL"} ${law.bendName} -> ${law.leanName} ` +
        `binders=${law.valueBinders} cases=${law.casesTested} ` +
        `hypTrue=${law.hypothesisTrueCount} hypFalse=${law.hypothesisFalseCount} ` +
        `perturbations=${law.perturbationChecks} (distinguished=${law.perturbationDistinguished}) ` +
        `mismatches=${law.mismatches.length}`,
    );
  }
  for (const f of report.failures) {
    lines.push(`FAILURE [${f.kind}] ${f.target}: ${f.detail}`);
  }
  lines.push(`NOTE: ${report.disclaimer}`);
  return lines.join("\n");
}

// ---------------------------------------------------------------------------
// Standalone CLI entry point
// ---------------------------------------------------------------------------

interface CliParsed {
  readonly kernel: string;
  readonly laws?: string;
  readonly lean: string;
  readonly contractPath?: string;
  readonly maxCases?: number;
  readonly timeoutMs?: number;
  readonly leanBin?: string;
  readonly json: boolean;
}

function parseCli(argv: readonly string[]): CliParsed {
  const usage =
    "usage: bun checker/lean_audit.ts --kernel FILE.bend [--laws FILE.bend] --lean FILE_OR_DIR " +
    "[--contract FILE.json] [--max-cases N] [--timeout-ms MS] [--lean-bin PATH] [--json]";
  const values = new Map<string, string>();
  let json = false;
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (!arg) continue;
    if (arg === "--json") {
      if (json) reject(`repeated option: ${arg}`);
      json = true;
      continue;
    }
    if (!["--kernel", "--laws", "--lean", "--contract", "--max-cases", "--timeout-ms", "--lean-bin"].includes(arg)) {
      reject(`unexpected option '${arg}'. ${usage}`);
    }
    if (values.has(arg)) reject(`repeated option: ${arg}`);
    const val = argv[++i];
    if (!val || val.startsWith("--")) reject(`missing value for ${arg}. ${usage}`);
    values.set(arg, val);
  }
  const kernel = values.get("--kernel") ?? reject(usage);
  const lean = values.get("--lean") ?? reject(usage);
  const parsePosInt = (key: string): number | undefined => {
    const raw = values.get(key);
    if (raw === undefined) return undefined;
    if (!/^[1-9]\d*$/.test(raw)) reject(`expected positive integer for ${key}, got '${raw}'`);
    return Number(raw);
  };
  return {
    kernel,
    laws: values.get("--laws"),
    lean,
    contractPath: values.get("--contract"),
    maxCases: parsePosInt("--max-cases"),
    timeoutMs: parsePosInt("--timeout-ms"),
    leanBin: values.get("--lean-bin"),
    json,
  };
}

function parseContractFile(path: string): LeanAuditContract {
  const raw: unknown = JSON.parse(readFileSync(resolve(path), "utf8"));
  if (!isRecord(raw)) reject(`contract file must be a JSON object: ${path}`);
  const readStringMap = (key: string): Record<string, string> | undefined => {
    const v = raw[key];
    if (v === undefined) return undefined;
    if (!isRecord(v)) reject(`contract.${key} must be an object`);
    const out: Record<string, string> = {};
    for (const [k, val] of Object.entries(v)) {
      if (typeof val !== "string") reject(`contract.${key}.${k} must be a string`);
      out[k] = val;
    }
    return out;
  };
  const namespace = raw.namespace === undefined ? undefined : getString(raw, "namespace", "contract");
  const expectedLeanVersion =
    raw.expectedLeanVersion === undefined ? undefined : getString(raw, "expectedLeanVersion", "contract");
  const allowClassicalChoice =
    raw.allowClassicalChoice === undefined ? undefined : getBool(raw, "allowClassicalChoice", "contract");
  return {
    namespace,
    expectedLeanVersion,
    functionNames: readStringMap("functionNames"),
    lawNames: readStringMap("lawNames"),
    typeNames: readStringMap("typeNames"),
    constructorNames: readStringMap("constructorNames"),
    allowClassicalChoice,
  };
}

if (import.meta.main) {
  let cli: CliParsed;
  try {
    cli = parseCli(process.argv.slice(2));
  } catch (err) {
    console.error(err instanceof Error ? err.message : String(err));
    process.exit(2);
  }
  try {
    const contract = cli.contractPath ? parseContractFile(cli.contractPath) : undefined;
    const report = await auditLeanModule({
      kernelPath: cli.kernel,
      lawsPath: cli.laws,
      leanPath: cli.lean,
      contract,
      maxCasesPerFunction: cli.maxCases,
      maxCasesPerLaw: cli.maxCases,
      timeoutMs: cli.timeoutMs,
      leanBin: cli.leanBin,
    });
    console.log(cli.json ? JSON.stringify(report, null, 2) : formatAuditReport(report));
    process.exitCode = report.ok ? 0 : 1;
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err);
    console.error(cli.json ? JSON.stringify({ ok: false, error: msg }) : msg);
    process.exitCode = 1;
  }
}
