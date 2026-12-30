import { adtsInType, Bend2RattleUnsupportedError, MAX_SAFE_NAT, stripPrefix, toSnakeIdent, typeVarsInType, wideStep } from "./ir.ts";
import { components } from "./graph.ts";
import { appendLoop } from "./wasm_append.ts";
import type {
  IrAdt,
  IrDef,
  IrExpr,
  IrLaw,
  IrModule,
  IrPattern,
  IrPredicate,
  IrProp,
  IrType,
} from "./ir.ts";
import {
  exprEquals,
  paramModelRef,
  planLaws,
  returnModelRef,
} from "./laws.ts";
import { printLawsModule, type LawStatement } from "./laws_module.ts";
import { callCount, mentions, preconditions } from "./preconditions.ts";
import { NATIVE_OPERATIONS } from "./structural.ts";
import { Names } from "./names.ts";
import { floatBits, floatOperation, F32_KERNEL_IMPORTS, F32_SPEC_IMPORTS, f32Literal, usesF32 } from "./f32.ts";
import { inductionBinder, type DirectLawAttachment, type LawPlanningResult, type WitnessLawPlan } from "./laws.ts";
import { emitBaseProofLemmas } from "./laws_base.ts";
import { BIT_LEMMA_IMPORT, domainLemmas } from "./laws_domain.ts";
import { failsOnSmallValues } from "./laws_sample.ts";
import {
  selectAccumulatorGeneralization,
  selectGuardedWrapper,
  selectLockstepInduction,
  selectSingleArmMatchHelper,
  selectStateGeneralization,
  selectStructFieldInduction,
  splitListEqualityLaw,
} from "./laws_induction.ts";
import { buildCallGraphIndex, calledDefs, predicateNames, selectOpenedDefs, someExpression, type CallGraphIndex, type LawTerm } from "./laws_unfold.ts";
import type { LoadedBendBundle } from "./loader.ts";
import { childBindings, childField, sizeEquations } from "./recursive.ts";
import { copiedArray, treeClones } from "./recursive_ownership.ts";
import { quoteString, utf8ByteList } from "./string-literals.ts";
import type { FlatArrays } from "./wasm_arrays.ts";

export interface EmitOptions {
  crateName: string;
  wireSource?: string;
  /** Text of LAWS.bend: state all laws in src/laws.rt, with its comments. */
  lawsSource?: string;
}

export interface GeneratedFile {
  relPath: string;
  content: string;
}

export interface Bend2RattleManifest {
  format: "bend2rattle-manifest-v1";
  crate_name: string;
  compiler: {
    version: string;
    revision: string;
    lock_sha256: string;
  };
  inputs: Record<string, string>;
  bend_proof_verified: boolean;
  assumptions: {
    nat_representation: "u64";
    nat_safe_upper_bound: string;
    string_representation: "utf8_bytes_list_nat";
    list_representation: "borrowed_slice" | "borrowed_slice_owned_vec_results";
    owned_mode: boolean;
    total_functions_stack_caveat: string;
  };
  adts: { name: string; kind: "enum" | "struct"; constructors: string[]; bend_name?: string; bend_constructors?: string[] }[];
  runtime_defs: {
    bend_name: string;
    rust_name: string;
    antt_name: string;
    attached_laws: string[];
  }[];
  erased_type_defs: string[];
  specialized_defs: readonly string[];
  uncalled_generic_defs?: readonly string[];
  runtime_primitives_used: string[];
  foreign_effects?: Record<string, string>;
  laws: {
    name: string;
    placement: "direct_ensures" | "executable_witness" | "pure_lemma_witness" | "laws_module";
    rattle_fn: string;
    clause_name?: string;
  }[];
  skipped_laws?: { name: string; reason: string }[];
}

export interface EmitOutput {
  files: GeneratedFile[];
  manifest: Bend2RattleManifest;
}

function anttTypeAtom(t: IrType, prefixSpecs: boolean): string {
  const s = anttType(t, prefixSpecs);
  return s.includes(" ") ? `(${s})` : s;
}

function anttType(t: IrType, prefixSpecs: boolean): string {
  const sp = prefixSpecs ? "specs." : "";
  switch (t.kind) {
    case "Bool":
      return "Bool";
    case "Nat":
    case "U32":
    case "Char":
      return "ℕ";
    case "F32":
      return "b2r_float.Float";
    case "String":
      return "List ℕ";
    case "Maybe":
      return `Option (${anttType(t.inner, prefixSpecs)})`;
    case "List":
      return `List (${anttType(t.inner, prefixSpecs)})`;
    case "TypeVar":
      return t.name;
    case "Adt":
      return t.typeArgs?.length
        ? `${sp}${t.name} ${t.typeArgs.map((a) => anttTypeAtom(a, prefixSpecs)).join(" ")}`
        : `${sp}${t.name}`;
  }
}

/** Rust type for a parameter (always borrowed for String/List). */
function rustParamType(t: IrType, owned: boolean, borrowedLifetime: string | null = null): string {
  const lt = borrowedLifetime ? `'${borrowedLifetime} ` : "";
  switch (t.kind) {
    case "Bool":
      return "bool";
    case "Nat":
      return "u64";
    case "U32":
    case "Char":
      return "u32";
    case "F32":
      return "MaybeNan<f32>";
    case "String":
      return `&${lt}str`;
    case "Maybe":
      if (t.inner.kind === "String") return owned ? "Option<String>" : `Option<&${lt}str>`;
      return `Option<${rustValueType(t.inner, owned)}>`;
    case "List":
      if (t.inner.kind === "String" && !owned) return `&${lt}[&${lt}str]`;
      return `&[${rustValueType(t.inner, owned)}]`;
    case "TypeVar":
      return t.name;
    case "Adt":
      return t.typeArgs?.length
        ? `${t.name}<${t.typeArgs.map((a) => rustValueType(a, owned)).join(", ")}>`
        : t.name;
  }
}

/** Rust type for an owned value (return position, ADT field, vector element). */
function rustValueType(t: IrType, owned: boolean): string {
  switch (t.kind) {
    case "Bool":
      return "bool";
    case "Nat":
      return "u64";
    case "U32":
    case "Char":
      return "u32";
    case "F32":
      return "MaybeNan<f32>";
    case "String":
      return owned ? "String" : "&'static str";
    case "Maybe":
      if (t.inner.kind === "String") return owned ? "Option<String>" : "Option<&'static str>";
      return `Option<${rustValueType(t.inner, owned)}>`;
    case "List":
      if (t.inner.kind === "String" && !owned) return "Vec<&'static str>";
      return `Vec<${rustValueType(t.inner, owned)}>`;
    case "TypeVar":
      return t.name;
    case "Adt":
      return t.typeArgs?.length
        ? `${t.name}<${t.typeArgs.map((a) => rustValueType(a, owned)).join(", ")}>`
        : t.name;
  }
}

/** Rust type for a function result. */
function rustReturnType(t: IrType, owned: boolean, borrowedLifetime: string | null): string {
  if (borrowedLifetime) {
    const lt = `'${borrowedLifetime} `;
    switch (t.kind) {
      case "String":
        return `&${lt}str`;
      case "Maybe":
        if (t.inner.kind === "String") return `Option<&${lt}str>`;
        break;
      case "List":
        if (t.inner.kind === "String") return `&${lt}[&${lt}str]`;
        break;
      default:
        break;
    }
  }
  return rustValueType(t, owned);
}

function hasBorrowedType(t: IrType): boolean {
  return t.kind === "String" || ((t.kind === "Maybe" || t.kind === "List") && t.inner.kind === "String");
}

// A let and the scrutinee of an elim supply no expected type. In
// particular 0 and 1 could also be the endpoints of the interval.
function needsNat(e: IrExpr): boolean {
  switch (e.kind) {
    case "NatLit":
    case "U32Lit": return true;
    case "Let": return needsNat(e.body);
    case "Match": return e.arms.some((a) => needsNat(a.body));
    case "If": return needsNat(e.thenBranch) || needsNat(e.elseBranch);
    case "Prim": {
      const result = NATIVE_OPERATIONS[e.op]?.result.kind;
      return result === "Nat" || result === "U32" || result === "Char" || e.op === "Nat.div" || e.op === "Nat.mod";
    }
    default: return false;
  }
}

function emitAnttExpr(
  expr: IrExpr,
  ir: IrModule,
  env: Map<string, string>,
  inClause: boolean,
  replaceTarget?: { call: Extract<IrExpr, { kind: "Call" }>; replacement: string },
): string {
  if (replaceTarget && exprEquals(expr, replaceTarget.call)) {
    return replaceTarget.replacement;
  }
  const sp = inClause ? "specs." : "";
  switch (expr.kind) {
    case "Var":
      return env.get(expr.name) ?? expr.name;
    case "BoolLit":
      return expr.value ? "true" : "false";
    case "NatLit":
    case "U32Lit":
      return expr.value.toString();
    case "F32Lit":
      return f32Literal.spec(expr.bits);
    case "Impossible":
      return emitAnttExpr(expr.value, ir, env, inClause, replaceTarget);
    case "StrLit": {
      if (expr.value === "") return "[]";
      const litName = ir.stringLiterals.get(expr.value);
      return litName ? `${sp}${litName}` : utf8ByteList(expr.value);
    }
    case "NoneLit":
      return "None";
    case "SomeLit":
      return `(Some (${emitAnttExpr(expr.value, ir, env, inClause, replaceTarget)}))`;
    case "ListLit": {
      if (expr.items.length === 0) return "[]";
      return `[ ${expr.items.map((x) => emitAnttExpr(x, ir, env, inClause, replaceTarget)).join(", ")} ]`;
    }
    case "ListNil":
      return "[]";
    case "ListCons": {
      const h = emitAnttExpr(expr.head, ir, env, inClause, replaceTarget);
      const t = emitAnttExpr(expr.tail, ir, env, inClause, replaceTarget);
      return `((${h}) ∷ (${t}))`;
    }
    case "Ctor": {
      if (expr.args.length === 0) return `${sp}${expr.ctor}`;
      const args = expr.args.map((a) => `(${emitAnttExpr(a, ir, env, inClause, replaceTarget)})`).join(" ");
      return `(${sp}${expr.ctor} ${args})`;
    }
    case "Prim": {
      const a = expr.args.map((x) => emitAnttExpr(x, ir, env, inClause, replaceTarget));
      const f32 = floatOperation(expr.op, ir);
      if (f32) return f32.spec(...a);
      switch (expr.op) {
        case "Bool.and":
          return `((${a[0]}) && (${a[1]}))`;
        case "Bool.or":
          return `((${a[0]}) || (${a[1]}))`;
        case "Bool.not":
          return `(not (${a[0]}))`;
        case "Nat.is_eq":
          return `(eqb (${a[0]}) (${a[1]}))`;
        case "Nat.is_lt":
          return `(ltb (${a[0]}) (${a[1]}))`;
        case "Nat.is_le":
          return `(leb (${a[0]}) (${a[1]}))`;
        case "Nat.is_gt":
          return `(ltb (${a[1]}) (${a[0]}))`;
        case "Nat.is_ge":
          return `(leb (${a[1]}) (${a[0]}))`;
        case "Nat.max":
          return `(max (${a[0]}) (${a[1]}))`;
        case "Nat.min":
          return `(min (${a[0]}) (${a[1]}))`;
        case "Nat.add":
          return `((${a[0]}) + (${a[1]}))`;
        case "Nat.sub":
          return `((${a[0]}) - (${a[1]}))`;
        case "Nat.mul":
          return `((${a[0]}) * (${a[1]}))`;
        case "Nat.div":
          return `((${a[0]}) / (${a[1]}))`;
        case "Nat.mod":
          return `((${a[0]}) % (${a[1]}))`;
        // The library states its machine operations in the same form.
        case "U32.add":
          return `(((${a[0]}) + (${a[1]})) % 4294967296)`;
        case "U32.sub":
          return `(((${a[0]}) + 4294967296 - (${a[1]})) % 4294967296)`;
        case "U32.mul":
          return `(((${a[0]}) * (${a[1]})) % 4294967296)`;
        case "U32.div":
          return `(cond (eqb (${a[1]}) 0) 0 ((${a[0]}) / (${a[1]})))`;
        case "U32.mod":
          return `(cond (eqb (${a[1]}) 0) (${a[0]}) ((${a[0]}) % (${a[1]})))`;
        case "U32.and":
          return `(bit_and (${a[0]}) (${a[1]}))`;
        case "U32.or":
          return `(bit_or (${a[0]}) (${a[1]}))`;
        case "U32.xor":
          return `(bit_xor (${a[0]}) (${a[1]}))`;
        case "U32.not":
          return `(4294967295 - (${a[0]}))`;
        case "U32.inc":
          return `(((${a[0]}) + 1) % 4294967296)`;
        case "U32.shl":
          return `(((${a[0]}) * 2) % 4294967296)`;
        case "U32.shr":
          return `((${a[0]}) / 2)`;
        case "U32.shln":
          return `(cond (ltb (${a[1]}) 32) (((${a[0]}) * 2 ^ (${a[1]})) % 4294967296) 0)`;
        case "U32.shrn":
          return `(cond (ltb (${a[1]}) 32) ((${a[0]}) / 2 ^ (${a[1]})) 0)`;
        case "U32.is_eq":
          return `(eqb (${a[0]}) (${a[1]}))`;
        case "U32.is_lt":
          return `(ltb (${a[0]}) (${a[1]}))`;
        case "U32.is_le":
          return `(leb (${a[0]}) (${a[1]}))`;
        case "U32.is_gt":
          return `(ltb (${a[1]}) (${a[0]}))`;
        case "U32.is_ge":
          return `(leb (${a[1]}) (${a[0]}))`;
        case "U32.to_nat":
          return `(${a[0]})`;
        case "U32.from_nat":
          return `((${a[0]}) % 4294967296)`;
        case "Nat.show":
          return `(of_natural (${a[0]}))`;
        case "String.eq":
          return `(${sp}str_eq (${a[0]}) (${a[1]}))`;
        case "String.starts_with":
          return `(${sp}str-starts-with (${a[0]}) (${a[1]}))`;
        case "String.is_empty":
          return `(${sp}str_is_empty (${a[0]}))`;
        case "String.append":
          return `((${a[0]}) ++ (${a[1]}))`;
        case "List.last_str":
          return `(${sp}list_last_str (${a[0]}))`;
        case "List.contains_str":
          return `(${sp}list_contains_str (${a[0]}) (${a[1]}))`;
        case "List.length":
          return `(length (${a[0]}))`;
        case "List.get":
          return `(get_elem? (${a[0]}) (${a[1]}))`;
        case "List.head":
          return `(get_elem? (${a[0]}) 0)`;
        case "List.append":
          return `((${a[0]}) ++ (${a[1]}))`;
        case "List.is_empty":
          return `(eqb (length (${a[0]})) 0)`;
        default:
          throw new Error(`Unexpected primitive in AnTT emitter: ${expr.op}`);
      }
    }
    case "Call": {
      const def = ir.defByName.get(expr.fn) ?? ir.limitDefByName?.get(expr.fn);
      if (!def) throw new Error(`Unknown def in AnTT emitter: ${expr.fn}`);
      const typeArgs = expr.typeArgs?.map((t) => anttTypeAtom(t, inClause)) ?? [];
      const valArgs = expr.args.map((x, i) => {
        const name = expr.patternArgs?.[i];
        const pattern = name === undefined ? undefined : env.get(name);
        return `(${pattern ?? emitAnttExpr(x, ir, env, inClause, replaceTarget)})`;
      });
      const allArgs = [...typeArgs, ...valArgs];
      const at = "inProofs" in def ? "" : sp; // see ProofDef
      if (allArgs.length === 0) return `${at}${def.anttName}`;
      return `(${at}${def.anttName} ${allArgs.join(" ")})`;
    }
    case "If": {
      if (expr.literal) {
        const print = (x: IrExpr) => emitAnttExpr(x, ir, env, inClause, replaceTarget);
        const { rows, fallback } = literalChain(expr);
        // `cond` is strict in Rattle's core evaluator; when any branch contains a `match`,
        // emit a lazy Bool `elim` so an untaken branch does not force an unsplit scrutinee.
        if (ir.structural && (containsMatch(fallback) || rows.some((r) => containsMatch(r.thenBranch)))) {
          return rows.reduceRight((rest, { cond, thenBranch }) => {
            const args = equalityArgs(cond);
            const test = args ? `(eqb ${args.map(print).join(" ")})` : print(cond);
            return `(elim ${test} [ true \u21a6 (${print(thenBranch)}) | false \u21a6 (${rest}) ])`;
          }, print(fallback));
        }
        return rows.map(({ cond, thenBranch }) => {
          const args = equalityArgs(cond);
          const test = args ? `(eqb ${args.map(print).join(" ")})` : print(cond);
          return `(cond ${test} (${print(thenBranch)})`;
        }).join("\n  ") +
          `\n  (${print(fallback)})${")".repeat(rows.length)}`;
      }
      const c = emitAnttExpr(expr.cond, ir, env, inClause, replaceTarget);
      const t = emitAnttExpr(expr.thenBranch, ir, env, inClause, replaceTarget);
      const e = emitAnttExpr(expr.elseBranch, ir, env, inClause, replaceTarget);
      return `(cond (${c}) (${t}) (${e}))`;
    }
    case "Let": {
      const nextEnv = new Map(env);
      let activeReplace = replaceTarget;
      let out = "";
      for (const b of expr.bindings) {
        const val = emitAnttExpr(b.value, ir, nextEnv, inClause, activeReplace);
        if (ir.structural && b.value.kind === "Var") {
          nextEnv.set(b.name, val);
          continue;
        }
        const emittedName = avoidAnttCapture(b.name, nextEnv, new Set([b.name]), ir, inClause);
        const annotation = b.type ? ` : ${anttType(b.type, inClause)}` : ir.structural && needsNat(b.value) ? " : \u2115" : "";
        out += `let ${emittedName}${annotation} = ${val} in `;
        nextEnv.set(b.name, emittedName);
        if (activeReplace && callMentionsVar(activeReplace.call, b.name)) activeReplace = undefined;
      }
      const body = emitAnttExpr(expr.body, ir, nextEnv, inClause, activeReplace);
      return out ? `(${out}${body})` : body;
    }
    case "Match": {
      const scrut = emitAnttExpr(expr.scrutinee, ir, env, inClause, replaceTarget);
      const matched = expr.scrutinee.kind === "Var" && /^\w+$/.test(scrut) ? scrut : undefined;
      const expandedArms = expandMatchArmsForAntt(expr.arms, matched, ir, env, inClause, replaceTarget);
      if (ir.structural && needsNat(expr.scrutinee)) {
        const n = patternNames(ir, env).claim("number");
        return `(let ${n} : \u2115 = ${scrut} in (elim ${n} [ ${expandedArms.join(" | ")} ]))`;
      }
      return `(elim (${scrut}) [ ${expandedArms.join(" | ")} ])`;
    }
  }
}

function envFreeIdents(env: ReadonlyMap<string, string>, exclude: ReadonlySet<string> = new Set()): Set<string> {
  const out = new Set<string>();
  for (const [k, v] of env) {
    if (exclude.has(k)) continue;
    for (const id of v.match(/[A-Za-z_]\w*/g) ?? []) out.add(id);
  }
  return out;
}

function containsMatch(e: IrExpr): boolean {
  switch (e.kind) {
    case "Match": return true;
    case "If": return containsMatch(e.cond) || containsMatch(e.thenBranch) || containsMatch(e.elseBranch);
    case "Let": return e.bindings.some((b) => containsMatch(b.value)) || containsMatch(e.body);
    case "SomeLit": return containsMatch(e.value);
    case "ListCons": return containsMatch(e.head) || containsMatch(e.tail);
    case "ListLit": return e.items.some(containsMatch);
    case "Ctor":
    case "Prim":
    case "Call": return e.args.some(containsMatch);
    default: return false;
  }
}

function callMentionsVar(e: IrExpr, name: string): boolean {
  switch (e.kind) {
    case "Var": return e.name === name;
    case "SomeLit": return callMentionsVar(e.value, name);
    case "ListCons": return callMentionsVar(e.head, name) || callMentionsVar(e.tail, name);
    case "ListLit": return e.items.some((x) => callMentionsVar(x, name));
    case "Ctor":
    case "Prim":
    case "Call": return e.args.some((x) => callMentionsVar(x, name));
    case "If": return callMentionsVar(e.cond, name) || callMentionsVar(e.thenBranch, name) || callMentionsVar(e.elseBranch, name);
    case "Let": return e.bindings.some((b) => callMentionsVar(b.value, name)) || callMentionsVar(e.body, name);
    case "Match": return callMentionsVar(e.scrutinee, name) || e.arms.some((a) => callMentionsVar(a.body, name));
    default: return false;
  }
}

function avoidAnttCapture(
  name: string,
  env: ReadonlyMap<string, string>,
  exclude: ReadonlySet<string>,
  ir: IrModule,
  inClause: boolean,
  extra: ReadonlySet<string> = new Set(),
): string {
  if (!inClause) return name;
  const free = envFreeIdents(env, exclude);
  if (!free.has(name) && !extra.has(name) && name !== "result" && name !== "specs") return name;
  return new Names([
    ...free,
    ...env.keys(),
    ...extra,
    "result",
    "specs",
  ], ir.anttNames ? [ir.anttNames] : []).claim(name);
}

// A wildcard expands into patterns whose fields must not capture the body.
function patternNames(ir: IrModule, env: ReadonlyMap<string, string>, inClause = false): Names {
  if (!inClause) return ir.anttNames ? new Names(env.keys(), [ir.anttNames]) : new Names();
  const reserved = [...env.keys(), ...envFreeIdents(env), "result", "specs"];
  return ir.anttNames ? new Names(reserved, [ir.anttNames]) : new Names(reserved);
}

// AnTT does not let a case mention the variable that is matched. There it is
// the pattern, also in all that was written with it before.
const inCase = (text: string, matched: string, pattern: string) =>
  text.replace(new RegExp(`(?<![\\w.])${matched}(?!\\w)`, "g"), () => pattern);

function caseEnv(
  env: ReadonlyMap<string, string>,
  matched: string | undefined,
  value: string,
  binds: readonly (string | readonly [string, string])[],
  whole?: string,
): Map<string, string> {
  const inner = new Map([...env].map(([k, v]) => [k, matched ? inCase(v, matched, value) : v]));
  for (const b of binds) {
    if (typeof b === "string") inner.set(b, b);
    else inner.set(b[0], b[1]);
  }
  if (whole) inner.set(whole, value);
  return inner;
}

function expandMatchArmsForAntt(
  arms: { pattern: IrPattern; body: IrExpr }[],
  matched: string | undefined,
  ir: IrModule,
  env: Map<string, string>,
  inClause: boolean,
  replaceTarget?: { call: Extract<IrExpr, { kind: "Call" }>; replacement: string },
): string[] {
  const sp = inClause ? "specs." : "";
  const explicit: { pattern: IrPattern; body: IrExpr }[] = [];
  let wildcard: { bind?: string; body: IrExpr } | null = null;
  for (const arm of arms) {
    if (arm.pattern.kind === "Wildcard") {
      wildcard = { bind: arm.pattern.bind, body: arm.body };
    } else {
      explicit.push(arm);
    }
  }

  const out: string[] = [];
  const firstPat = explicit[0]?.pattern;
  if (!firstPat) {
    throw new Error("Match with only wildcard arm is not supported in AnTT elim");
  }
  const renameBinds = (origs: readonly string[]): (readonly [string, string])[] => {
    const exclude = new Set(origs);
    const taken = new Set<string>();
    return origs.map((orig) => {
      const fresh = avoidAnttCapture(orig, env, exclude, ir, inClause, taken);
      taken.add(fresh);
      return [orig, fresh] as const;
    });
  };
  const add = (pattern: string, binds: readonly (string | readonly [string, string])[], body: IrExpr, whole?: string): void => {
    const value = binds.length ? `(${pattern})` : pattern;
    const origBinds = binds.map((b) => (typeof b === "string" ? b : b[0]));
    const armReplace = replaceTarget && (origBinds.some((b) => callMentionsVar(replaceTarget.call, b)) ||
      (whole !== undefined && callMentionsVar(replaceTarget.call, whole))) ? undefined : replaceTarget;
    out.push(`${pattern} ↦ ${emitAnttExpr(body, ir, caseEnv(env, matched, value, binds, whole), inClause, armReplace)}`);
  };
  const rest = (pattern: string, binds: readonly string[]): void => {
    if (wildcard) add(pattern, binds, wildcard.body, wildcard.bind);
  };

  if (firstPat.kind === "Bool") {
    const covered = new Set<boolean>();
    for (const arm of explicit) {
      const p = arm.pattern as Extract<IrPattern, { kind: "Bool" }>;
      covered.add(p.value);
      add(String(p.value), [], arm.body);
    }
    for (const value of [true, false]) if (!covered.has(value)) rest(String(value), []);
    return out;
  }

  if (firstPat.kind === "None" || firstPat.kind === "Some") {
    for (const { pattern, body } of explicit) {
      if (pattern.kind === "None") add("None", [], body);
      else if (pattern.kind === "Some") {
        const pairs = renameBinds([pattern.bind]);
        add(`Some ${pairs[0]![1]}`, pairs, body);
      }
    }
    if (!explicit.some((a) => a.pattern.kind === "None")) rest("None", []);
    if (!explicit.some((a) => a.pattern.kind === "Some")) {
      const v = patternNames(ir, env, inClause).claim("opt_v");
      rest(`Some ${v}`, [v]);
    }
    return out;
  }

  if (firstPat.kind === "ListNil" || firstPat.kind === "ListCons") {
    for (const { pattern, body } of explicit) {
      if (pattern.kind === "ListNil") add("[]", [], body);
      else if (pattern.kind === "ListCons") {
        const pairs = renameBinds([pattern.head, pattern.tail]);
        add(`${pairs[0]![1]} ∷ ${pairs[1]![1]}`, pairs, body);
      }
    }
    if (!explicit.some((a) => a.pattern.kind === "ListNil")) rest("[]", []);
    if (!explicit.some((a) => a.pattern.kind === "ListCons")) {
      const names = patternNames(ir, env, inClause);
      const h = names.claim("list_h");
      const t = names.claim("list_t");
      rest(`${h} ∷ ${t}`, [h, t]);
    }
    return out;
  }

  if (firstPat.kind === "NatZero" || firstPat.kind === "NatSucc") {
    for (const { pattern, body } of explicit) {
      if (pattern.kind === "NatZero") add("zero", [], body);
      else if (pattern.kind === "NatSucc") {
        const pairs = renameBinds([pattern.bind]);
        add(`suc ${pairs[0]![1]}`, pairs, body);
      }
    }
    if (!explicit.some((a) => a.pattern.kind === "NatZero")) rest("zero", []);
    if (!explicit.some((a) => a.pattern.kind === "NatSucc")) {
      const p = patternNames(ir, env, inClause).claim("nat_p");
      rest(`suc ${p}`, [p]);
    }
    return out;
  }

  if (firstPat.kind === "Ctor") {
    const adt = ir.adtByName.get(firstPat.adt);
    if (!adt) throw new Error(`Unknown ADT in AnTT match: ${firstPat.adt}`);
    const covered = new Set<string>();
    for (const arm of explicit) {
      const p = arm.pattern as Extract<IrPattern, { kind: "Ctor" }>;
      covered.add(p.ctor);
      const pairs = renameBinds(p.binds);
      add([sp + p.ctor, ...pairs.map((x) => x[1])].join(" "), pairs, arm.body);
    }
    for (const ctor of adt.ctors) {
      if (covered.has(ctor.shortName)) continue;
      const names = patternNames(ir, env, inClause);
      const binds = ctor.fields.map((f, idx) => names.claim(`${f.rustName}_${idx}`));
      rest([sp + ctor.shortName, ...binds].join(" "), binds);
    }
    return out;
  }

  throw new Error(`Unsupported pattern in AnTT match: ${firstPat.kind}`);
}

function emitAnttProp(
  prop: IrProp,
  ir: IrModule,
  env: Map<string, string>,
  replaceTarget?: { call: Extract<IrExpr, { kind: "Call" }>; replacement: string },
  inClause = true,
): string {
  if (prop.kind === "False") return "⊥";
  if (prop.kind === "True") return "Unit";
  if (prop.kind === "PredCall") {
    const pred = ir.predicates?.find((p) => p.shortName === prop.name);
    const sp = inClause ? "specs." : "";
    const pName = `${sp}${pred?.anttName ?? prop.name}`;
    if (prop.args.length === 0) return pName;
    const args = prop.args.map((a) => `(${emitAnttExpr(a, ir, env, inClause, replaceTarget)})`).join(" ");
    return `(${pName} ${args})`;
  }
  if (prop.kind === "PredMatch") {
    const scrut = emitAnttExpr(prop.scrutinee, ir, env, inClause, replaceTarget);
    const arms = coveringArms(prop.arms, ir, env).map(({ pattern, binds, body, whole }) => {
      const inner = new Map(env);
      for (const b of binds) inner.set(b, b);
      if (whole) inner.set(whole, pattern);
      const head = pattern.startsWith("(") ? pattern.slice(1, -1) : pattern;
      return `${head} \u21a6 ${emitAnttProp(body, ir, inner, replaceTarget, inClause)}`;
    });
    return `(elim ${scrut} [ ${arms.join(" | ")} ])`;
  }
  if (prop.kind === "Eq") {
    const l = emitAnttExpr(prop.lhs, ir, env, inClause, replaceTarget);
    const r = emitAnttExpr(prop.rhs, ir, env, inClause, replaceTarget);
    return `(${l} ${prop.differs ? "≢" : "≡"} ${r})`;
  }
  if (prop.kind === "Or" || prop.kind === "And") {
    const l = emitAnttProp(prop.left, ir, env, replaceTarget, inClause);
    const r = emitAnttProp(prop.right, ir, env, replaceTarget, inClause);
    return `(${l} ${prop.kind === "Or" ? "⊎" : "×"} ${r})`;
  }
  if (prop.kind === "Implies") {
    const l = emitAnttProp(prop.premise, ir, env, replaceTarget, inClause);
    const r = emitAnttProp(prop.body, ir, env, replaceTarget, inClause);
    return `(${l} → ${r})`;
  }
  const inner = new Map(env).set(prop.name, prop.name);
  const sep = prop.kind === "Exists" ? "×" : "→";
  return `((${prop.name} : ${anttType(prop.type, inClause)}) ${sep} ${emitAnttProp(prop.body, ir, inner, replaceTarget, inClause)})`;
}

function collectUsedPrims(ir: IrModule): Set<string> {
  const used = new Set<string>();
  const visit = (e: IrExpr): void => {
    switch (e.kind) {
      case "Prim":
        used.add(e.op);
        e.args.forEach(visit);
        return;
      case "SomeLit":
        visit(e.value);
        return;
      case "ListCons":
        visit(e.head);
        visit(e.tail);
        return;
      case "ListLit":
        e.items.forEach(visit);
        return;
      case "Ctor":
      case "Call":
        e.args.forEach(visit);
        return;
      case "If":
        visit(e.cond);
        visit(e.thenBranch);
        visit(e.elseBranch);
        return;
      case "Let":
        e.bindings.forEach((b) => visit(b.value));
        visit(e.body);
        return;
      case "Match":
        visit(e.scrutinee);
        e.arms.forEach((a) => visit(a.body));
        return;
      default:
        return;
    }
  };
  for (const d of ir.defs) visit(d.body);
  for (const d of ir.limitDefs ?? []) visit(d.body);
  const visitProp = (p: IrProp): void => {
    if (p.kind === "False" || p.kind === "True") return;
    if (p.kind === "Eq") {
      visit(p.lhs);
      visit(p.rhs);
    } else if (p.kind === "PredCall") {
      p.args.forEach(visit);
    } else if (p.kind === "PredMatch") {
      visit(p.scrutinee);
      p.arms.forEach((a) => visitProp(a.body));
    } else if (p.kind === "Exists" || p.kind === "ForAll") {
      visitProp(p.body);
    } else if (p.kind === "Implies") {
      visitProp(p.premise);
      visitProp(p.body);
    } else {
      visitProp(p.left);
      visitProp(p.right);
    }
  };
  for (const pred of ir.predicates ?? []) visitProp(pred.body);
  for (const law of ir.laws) {
    law.limits?.forEach(visitProp);
    law.hypotheses.forEach(visitProp);
    visitProp(law.conclusion);
  }
  return used;
}

function anttClausePattern(pat: IrPattern): { text: string; binds: string[] } {
  switch (pat.kind) {
    case "Wildcard":
      return { text: pat.bind ?? "_", binds: pat.bind ? [pat.bind] : [] };
    case "Bool":
      return { text: pat.value ? "true" : "false", binds: [] };
    case "None":
      return { text: "None", binds: [] };
    case "Some":
      return { text: `(Some ${pat.bind})`, binds: [pat.bind] };
    case "ListNil":
      return { text: "[]", binds: [] };
    case "ListCons":
      return { text: `(${pat.head} ∷ ${pat.tail})`, binds: [pat.head, pat.tail] };
    case "NatZero":
      return { text: "zero", binds: [] };
    case "NatSucc":
      return { text: `(suc ${pat.bind})`, binds: [pat.bind] };
    case "Ctor": {
      const text =
        pat.binds.length === 0 ? pat.ctor : `(${pat.ctor} ${pat.binds.join(" ")})`;
      return { text, binds: [...pat.binds] };
    }
  }
}

function hasNatMatch(ir: IrModule): boolean {
  const visit = (e: IrExpr): boolean => {
    switch (e.kind) {
      case "Match":
        return (
          e.arms.some((a) => a.pattern.kind === "NatZero" || a.pattern.kind === "NatSucc") ||
          visit(e.scrutinee) ||
          e.arms.some((a) => visit(a.body))
        );
      case "SomeLit":
        return visit(e.value);
      case "ListCons":
        return visit(e.head) || visit(e.tail);
      case "ListLit":
        return e.items.some(visit);
      case "Ctor":
      case "Call":
      case "Prim":
        return e.args.some(visit);
      case "If":
        return visit(e.cond) || visit(e.thenBranch) || visit(e.elseBranch);
      case "Let":
        return e.bindings.some((b) => visit(b.value)) || visit(e.body);
      default:
        return false;
    }
  };
  const visitProp = (p: IrProp): boolean => {
    if (p.kind === "PredMatch") {
      return p.arms.some((a) => a.pattern.kind === "NatZero" || a.pattern.kind === "NatSucc") ||
        visit(p.scrutinee) || p.arms.some((a) => visitProp(a.body));
    }
    if (p.kind === "Eq") return visit(p.lhs) || visit(p.rhs);
    if (p.kind === "PredCall") return p.args.some(visit);
    if (p.kind === "Exists" || p.kind === "ForAll") return visitProp(p.body);
    if (p.kind === "Implies") return visitProp(p.premise) || visitProp(p.body);
    if (p.kind === "Or" || p.kind === "And") return visitProp(p.left) || visitProp(p.right);
    return false;
  };
  return ir.defs.some((d) => visit(d.body)) || !!ir.limitDefs?.some((d) => visit(d.body)) ||
    !!ir.predicates?.some((p) => visitProp(p.body));
}

/** The types in order, with those that contain each other in one group. */
function typeGroups(ir: IrModule): IrAdt[][] {
  const seen = new Set<string>();
  return ir.adts.flatMap((adt) => {
    if (seen.has(adt.shortName)) return [];
    const group = ir.trees?.cycles.get(adt.shortName) ?? [adt.shortName];
    for (const name of group) seen.add(name);
    return [group.map((name) => ir.adtByName.get(name)!)];
  });
}

/** Declarations that mention each other have to stand in one block, which then has the mark. */
function together(mark: string, declarations: readonly (readonly string[])[]): string[] {
  const [only, ...others] = declarations;
  const before = mark && `${mark} `;
  if (only && others.length === 0) return [`${before}${only[0]}`, ...only.slice(1), ""];
  return [`${before}mutual`, ...declarations.flatMap((d) => [...d.map((line) => `  ${line}`), ""])];
}

// A recursive call can feed another call. Give the tactic one step of
// both the definition and its condition, without naming Rust branches.
function specPlan(ir: IrModule) {
  const conditions = ir.structural ? preconditions(ir) : new Map<string, IrDef>();
  // Keep recursion on constants closed. A single equation suffices to
  // find the callee's condition in the caller's premise. Symbolic calls
  // can need several reductions, e.g. a match on the bits of a word.
  const fits = [...conditions.values()];
  const ground = fits.some((d) => !d.params.length || mentions(d.body, (e) =>
    e.kind === "Call" && !mentions(e.args, (x) => x.kind === "Var")));
  const open = ground ? new Set<IrDef>() : calledDefs(fits.map((c) => c.body), ir);
  const steps = new Set([...ir.defs, ...fits].filter((d) => d.decreasing === "lexicographic"));
  const closed = new Set(ir.defs.filter((d) => ir.structural && !open.has(d)));
  if (ground) for (const d of fits) {
    if (!d.recursive) continue;
    steps.add(d);
    closed.add(d);
  }
  return { conditions, steps, closed };
}

type SpecPlan = ReturnType<typeof specPlan>;

/** What the text of a definition or a law can mention. */
function specImports(ir: IrModule): string[] {
  const lines: string[] = [];
  lines.push(
    "from RattleGenerated.Prelude use Bool, List, None, Option, Some, cond, eqb, false, leb, ltb, max, min, not, true, ℕ, [], ◌&&◌, ◌+◌, ◌∷◌, ◌||◌",
  );
  lines.push("from Rattle.core.specs.Traits.Cmp use text_eq");
  if (usesF32(ir)) lines.push(...F32_SPEC_IMPORTS);
  if (ir.usesListLastStr || ir.usesListContainsStr) {
    lines.push("from RattleOwnership.References use RefValue");
  }
  const usedPrims = collectUsedPrims(ir);
  if (usedPrims.has("String.starts_with")) {
    lines.push("from Rattle.core.specs.Sequences.Search use starts_with as bytes-starts-with");
  }
  const used = (...ops: string[]) => ops.some((op) => usedPrims.has(op));
  if (used("Nat.sub", "U32.sub", "U32.not")) lines.push("from Prim.Native.Nat use ◌-◌");
  const operators = [
    ...(used("Nat.mul", "U32.mul", "U32.shl", "U32.shln") ? ["◌*◌"] : []),
    ...(used("Nat.div", "U32.div", "U32.shr", "U32.shrn") ? ["◌/◌"] : []),
    ...(used("Nat.mod", "U32.add", "U32.sub", "U32.mul", "U32.mod", "U32.inc", "U32.shl", "U32.shln", "U32.from_nat") ? ["◌%◌"] : []),
    ...(used("U32.shln", "U32.shrn") ? ["◌^◌"] : []),
    ...(used("U32.and") ? ["bit_and"] : []), ...(used("U32.or") ? ["bit_or"] : []), ...(used("U32.xor") ? ["bit_xor"] : []),
  ];
  if (operators.length > 0) lines.push(`from RattleGenerated.Prelude use ${operators.join(", ")}`);
  if (usedPrims.has("Nat.show")) {
    lines.push("from Rattle.core.specs.Numbers.Decimal use of_natural");
  }
  if (usedPrims.has("String.append") || usedPrims.has("List.append")) {
    lines.push("from std.List use ◌++◌");
  }
  if (
    usedPrims.has("List.length") ||
    usedPrims.has("List.get") ||
    usedPrims.has("List.head") ||
    usedPrims.has("List.is_empty")
  ) {
    lines.push("from native.List use get_elem?, length");
  }
  if (hasNatMatch(ir) || ir.defs.some((d) => d.recursive && d.decreasing !== "lexicographic" && d.params[d.decreasing ?? 0]?.type.kind === "Nat")) {
    lines.push("from Prim.Native.Nat use zero, suc");
  }
  return lines;
}

function emitSpecsLibAntt(ir: IrModule, { conditions, steps, closed }: SpecPlan): string {
  const lines = specImports(ir);
  const usedPrims = collectUsedPrims(ir);
  if (steps.size) lines.push("from std.Path use refl, \u25cc\u2261\u25cc");
  if (ir.predicates?.length) {
    const ops = [...(steps.size ? [] : ["\u25cc\u2261\u25cc"]), "\u25cc\u2262\u25cc", "\u25cc\u228e\u25cc"];
    lines.push(`from RattleGenerated.Prelude use ${ops.join(", ")}`);
  }
  lines.push("");
  const eq = ir.support?.eq ?? "str_eq";
  const empty = ir.support?.empty ?? "str_is_empty";
  lines.push(`abbrev pub ${eq} : List ℕ → List ℕ → Bool`);
  lines.push(`${eq} a b = text_eq a b`);
  lines.push("");
  lines.push(`abbrev pub ${empty} : List ℕ → Bool`);
  lines.push(`${empty} [] = true`);
  lines.push(`${empty} (_ ∷ _) = false`);
  lines.push("");
  if (usedPrims.has("F32.bits")) lines.push(floatBits(ir.support!.bits).spec);

  if (usedPrims.has("String.starts_with")) {
    lines.push("abbrev pub str-starts-with : List ℕ → List ℕ → Bool");
    lines.push("str-starts-with s p = bytes-starts-with eqb s p");
    lines.push("");
  }

  const usesType = (pred: (t: IrType) => boolean) =>
    ir.defs.some((d) => pred(d.returnType) || d.params.some((p) => pred(p.type))) ||
    ir.laws.some((l) => l.binders.some((b) => pred(b.type)));
  const needsDerefStrs = !ir.ownedMode && (
    ir.usesListLastStr || ir.usesListContainsStr || ir.listGetElems.has("String") ||
    usesType((t) => t.kind === "List" && t.inner.kind === "String")
  );
  const needsOptStrNow = !ir.ownedMode && (
    ir.usesListLastStr || ir.usesListContainsStr || ir.listGetElems.has("String") ||
    usesType((t) => t.kind === "Maybe" && t.inner.kind === "String")
  );
  if (needsDerefStrs) {
    lines.push("abbrev pub deref_strs : List (RefValue (List ℕ)) → List (List ℕ)");
    lines.push("deref_strs [] = []");
    lines.push("deref_strs (x ∷ xs) = x.now ∷ deref_strs xs");
    lines.push("");
  }
  if (needsOptStrNow) {
    lines.push("abbrev pub opt_str_now : Option (RefValue (List ℕ)) → Option (List ℕ)");
    lines.push("opt_str_now None = None");
    lines.push("opt_str_now (Some x) = Some x.now");
    lines.push("");
  }
  if (ir.usesListLastStr) {
    lines.push("abbrev pub list_last_str : List (List ℕ) → Option (List ℕ)");
    lines.push("list_last_str [] = None");
    lines.push("list_last_str (x ∷ []) = Some x");
    lines.push("list_last_str (_ ∷ (y ∷ ys)) = list_last_str (y ∷ ys)");
    lines.push("");
  }
  if (ir.usesListContainsStr) {
    lines.push("abbrev pub list_contains_str : List (List ℕ) → List ℕ → Bool");
    lines.push("list_contains_str [] _ = false");
    lines.push("list_contains_str (h ∷ t) x = str_eq h x || list_contains_str t x");
    lines.push("");
  }

  for (const [val, ident] of ir.stringLiterals.entries()) {
    if (val === "") continue;
    lines.push(`abbrev pub ${ident} : List ℕ`);
    lines.push(`${ident} = ${utf8ByteList(val)}`);
  }
  if (ir.stringLiterals.size > 0) lines.push("");

  const groups = typeGroups(ir);
  for (const group of groups) {
    lines.push(...together("", group.map((adt) => {
      const tps = adt.typeParams ?? [];
      const tpDecl = tps.length ? ` ${tps.map((p) => `(${p} : Type 0)`).join(" ")}` : "";
      const selfApp = tps.length ? `${adt.shortName} ${tps.join(" ")}` : adt.shortName;
      return [`pub data ${adt.shortName}${tpDecl} : Type 0 where`, ...adt.ctors.map((ctor) =>
        `  ${ctor.shortName} : ${[...ctor.fields.map((f) => anttType(f.type, false)), selfApp].join(" → ")}`)];
    })));
  }

  for (const group of groups) {
    if (ir.trees?.sizes.has(group[0]!.shortName)) lines.push(...together("abbrev", group.map((adt) => sizeEquations(adt, ir.trees!))));
  }

  for (const { shortName, any, anyName } of ir.adts) {
    if (any) lines.push(`abbrev pub ${anyName} : ${shortName}`, `${anyName} = ${emitAnttExpr(any, ir, new Map(), false)}`, "");
  }

  if (ir.limitDefs?.length) {
    const limitScope = { ...ir, defByName: new Map([...ir.defByName, ...(ir.limitDefByName ?? [])]) };
    const limitGroups = components(ir.limitDefs.map((d) => d.shortName), (n) =>
      [...(ir.limitDefByName?.get(n)?.calls ?? [])].filter((c) => ir.limitDefByName?.has(c)));
    for (const group of limitGroups) {
      lines.push(...together("abbrev", group.map((name) => {
        const def = ir.limitDefByName!.get(name)!;
        const tps = def.typeParams ?? [];
        const paramTys = [...tps.map((p) => `(${p} : Type 0)`), ...def.params.map((p) => anttType(p.type, false))];
        const retTy = anttType(def.returnType, false);
        const sig = paramTys.length === 0 ? retTy : `${paramTys.join(" → ")} → ${retTy}`;
        const { clauses } = recursiveClauses(def, limitScope);
        const lhs = [def.anttName, ...tps].join(" ");
        return [`pub ${def.anttName} : ${sig}`, ...clauses.map(({ patterns, body }) => `${lhs} ${patterns} = ${body}`)];
      })));
    }
  }

  const mutualGroupOf = new Map<string, readonly IrDef[]>();
  for (const group of ir.recursiveGroups) {
    if (group.length <= 1) continue;
    const members = group.map((n) => ir.defByName.get(n)!);
    for (const m of members) mutualGroupOf.set(m.shortName, members);
  }
  const callsFor = (d: IrDef) => {
    const members = mutualGroupOf.get(d.shortName);
    return callCount(d, members ? new Set(members.map((m) => m.shortName)) : new Set([d.shortName]));
  };
  // The conditions and call counts exist only in the specs.
  const definitions = ir.defs.flatMap((d) => [d, conditions.get(d.shortName) ?? [], steps.has(d) ? callsFor(d) : []].flat());
  const scope = { ...ir, defByName: new Map(definitions.map((d) => [d.shortName, d])) };
  const emitSingleDef = (def: IrDef, groupNames: ReadonlySet<string>, withMark: boolean, unfoldable = closed.has(def)) => {
    const out: string[] = [];
    const tps = def.typeParams ?? [];
    const tpSig = tps.map((p) => `(${p} : Type 0)`);
    const tpPrefix = tps.length ? `${tps.join(" ")} ` : "";
    const paramTys = def.params.map((p) => anttType(p.type, false));
    const retTy = anttType(def.returnType, false);
    const allSig = [...tpSig, ...paramTys];
    const sig = allSig.length === 0 ? retTy : `${allSig.join(" → ")} → ${retTy}`;
    const prefix = withMark ? `${unfoldable ? "unfoldable" : "abbrev"} ` : "";
    out.push(`${prefix}pub ${def.anttName} : ${sig}`);
    const env = new Map<string, string>();
    for (const p of def.params) env.set(p.rustName, p.rustName);
    let stepLines: string[] = [];
    if (def.recursive && ir.structural) {
      const { clauses, expansion } = recursiveClauses(def, scope, groupNames);
      for (const { patterns, body } of clauses) out.push(`${def.anttName} ${tpPrefix}${patterns} = ${body}`);
      if (steps.has(def)) {
        const binders = [...tpSig, ...def.params.map((p, i) => `(${p.rustName} : ${paramTys[i]})`)].join(" ");
        const args = def.params.map((p) => p.rustName).join(" ");
        const step = `${def.anttName}-step`;
        stepLines = [
          `pub ${step} : ${binders} \u2192 ${def.anttName} ${tpPrefix}${args} \u2261 ${expansion}`,
          ...(unfoldable ? [`unfolding ${def.anttName}`] : []),
          ...clauses.map(({ patterns }) => `${step} ${tpPrefix}${patterns} = refl`),
        ];
      }
    } else if (def.recursive) {
      const first = def.params[0]!;
      if (
        def.body.kind !== "Match" ||
        def.body.scrutinee.kind !== "Var" ||
        def.body.scrutinee.name !== first.rustName
      ) {
        throw new Bend2RattleUnsupportedError(
          def.shortName,
          "recursive definitions must be a top-level match on their first parameter in the boot subset",
        );
      }
      const restParams = def.params.slice(1).map((p) => p.rustName);
      for (const arm of def.body.arms) {
        const pat = anttClausePattern(arm.pattern);
        const armEnv = new Map(env);
        if (ir.trees && first.type.kind === "Adt") armEnv.set(first.rustName, pat.text);
        for (const b of pat.binds) armEnv.set(b, b);
        const lhs = [def.anttName, ...tps, pat.text, ...restParams].join(" ");
        out.push(`${lhs} = ${emitAnttExpr(arm.body, ir, armEnv, false)}`);
      }
    } else {
      const bodyStr = emitAnttExpr(def.body, scope, env, false);
      const lhsParts = [def.anttName, ...tps, ...def.params.map((p) => p.rustName)];
      out.push(`${lhsParts.join(" ")} = ${bodyStr}`);
    }
    return { out, stepLines };
  };

  const emittedDefs = new Set<string>();
  const lastOfGroup = new Map<string, string>();
  for (const def of ir.defs) {
    const members = mutualGroupOf.get(def.shortName);
    if (members) lastOfGroup.set(members[0]!.shortName, def.shortName);
  }
  for (const def of ir.defs) {
    if (emittedDefs.has(def.shortName)) continue;
    const members = mutualGroupOf.get(def.shortName);
    if (members) {
      if (lastOfGroup.get(members[0]!.shortName) !== def.shortName) continue;
      for (const m of members) emittedDefs.add(m.shortName);
      const groupNames = new Set(members.map((m) => m.shortName));
      const mark = members.every((m) => closed.has(m)) ? "unfoldable" : "abbrev";
      const parts = members.map((m) => emitSingleDef(m, groupNames, false, mark === "unfoldable"));
      lines.push(...together(mark, parts.map((p) => p.out)));
      for (const p of parts) if (p.stepLines.length) lines.push(...p.stepLines, "");
      const fitsMembers = members.flatMap((m) => conditions.get(m.shortName) ?? []);
      if (fitsMembers.length > 0) {
        const fitsNames = new Set(fitsMembers.map((f) => f.shortName));
        const fitsMark = fitsMembers.every((f) => closed.has(f)) ? "unfoldable" : "abbrev";
        const fitsParts = fitsMembers.map((f) => emitSingleDef(f, fitsNames, false, fitsMark === "unfoldable"));
        lines.push(...together(fitsMark, fitsParts.map((p) => p.out)));
        for (const p of fitsParts) if (p.stepLines.length) lines.push(...p.stepLines, "");
      }
      const stepMembers = members.filter((m) => steps.has(m)).map(callsFor);
      if (stepMembers.length > 0) {
        const stepNames = new Set(stepMembers.map((s) => s.shortName));
        const stepParts = stepMembers.map((s) => emitSingleDef(s, stepNames, false, false));
        lines.push(...together("abbrev", stepParts.map((p) => p.out)));
      }
      continue;
    }
    emittedDefs.add(def.shortName);
    for (const item of [def, conditions.get(def.shortName) ?? [], steps.has(def) ? callCount(def) : []].flat()) {
      const { out, stepLines } = emitSingleDef(item, new Set([item.shortName]), true);
      lines.push(...out);
      if (stepLines.length) lines.push("", ...stepLines);
      lines.push("");
    }
  }

  for (const pred of ir.predicates ?? []) {
    const paramTys = pred.params.map((p) => anttType(p.type, false));
    lines.push(`unfoldable pub ${pred.anttName} : ${[...paramTys, "Type 0"].join(" → ")}`);
    for (const { patterns, body } of predicateClauses(pred, scope)) {
      lines.push(`${pred.anttName} ${patterns} = ${body}`);
    }
    lines.push("");
  }

  return `${lines.join("\n").trimEnd()}\n`;
}

function predicateClauses(pred: IrPredicate, ir: IrModule): { patterns: string; body: string }[] {
  const clauses: { patterns: string; body: string }[] = [];
  const parts = new Set(pred.params.map((p) => p.rustName));
  const visit = (body: IrProp, patterns: readonly string[], env: ReadonlyMap<string, string>, open: ReadonlySet<string>): void => {
    if (body.kind === "PredMatch" && body.scrutinee.kind === "Var" && open.has(body.scrutinee.name)) {
      const target = body.scrutinee.name;
      for (const { pattern, binds, body: arm, whole } of coveringArms(body.arms, ir, env)) {
        const inner = caseEnv(env, target, pattern, binds, whole);
        visit(arm, patterns.map((text) => inCase(text, target, pattern)), inner,
          new Set([...open, ...binds].filter((x) => x !== target)));
      }
      return;
    }
    clauses.push({ patterns: patterns.join(" "), body: emitAnttProp(body, ir, new Map(env), undefined, false) });
  };
  visit(pred.body, pred.params.map((p) => p.rustName), new Map([...parts].map((p) => [p, p])), parts);
  return clauses;
}

// AnTT accepts recursion only through the patterns on the left of a clause.
// Turn each match on a parameter, or on a part of one, into clauses, and
// carry the lets above it to the right-hand sides.
function recursiveClauses(def: IrDef, ir: IrModule, groupNames: ReadonlySet<string> = new Set([def.shortName])) {
  const clauses: { patterns: string; body: string }[] = [];
  const parts = new Set(def.params.map((p) => p.rustName));
  const visit = (
    body: IrExpr, patterns: readonly string[], env: ReadonlyMap<string, string>, open: ReadonlySet<string>,
    lets: readonly { readonly name: string; readonly value: IrExpr }[],
  ): string => {
    if (body.kind === "Let") {
      const inner = new Map(env);
      for (const b of body.bindings) inner.set(b.name, b.name);
      return visit(body.body, patterns, inner, open, [...lets, ...body.bindings]);
    }
    const direct = body.kind === "Match" && body.scrutinee.kind === "Var" && open.has(body.scrutinee.name);
    const right: IrExpr = direct || lets.length === 0 ? body : { kind: "Let", bindings: [...lets], body };
    // A match that sits in an argument has to move to the left as well, if a
    // recursive call depends on it.
    const split = direct ? body : recursiveMatch(right, open, groupNames);
    if (split?.kind !== "Match" || split.scrutinee.kind !== "Var") {
      const result = emitAnttExpr(right, ir, new Map(env), false);
      clauses.push({ patterns: patterns.join(" "), body: result });
      return result;
    }
    const target = split.scrutinee.name;
    const arms = coveringArms(split.arms, ir, env).map(({ pattern, binds, body: arm, whole }) => {
      const inner = caseEnv(env, target, pattern, binds, whole);
      const result = visit(replaceNode(right, split, arm), patterns.map((text) => inCase(text, target, pattern)), inner,
        new Set([...open, ...binds].filter((x) => x !== target)), direct ? lets : []);
      const head = pattern.startsWith("(") ? pattern.slice(1, -1) : pattern;
      return `${head} \u21a6 ${result}`;
    });
    return `(elim ${target} [ ${arms.join(" | ")} ])`;
  };
  const expansion = visit(def.body, def.params.map((p) => p.rustName), new Map([...parts].map((p) => [p, p])), parts, []);
  return { clauses, expansion };
}

/** The first match on an open variable whose arms call the function again. */
function recursiveMatch(node: unknown, open: ReadonlySet<string>, names: ReadonlySet<string>): IrExpr | undefined {
  if (typeof node !== "object" || node === null) return;
  const expr = node as IrExpr;
  if (expr.kind === "Match" && expr.scrutinee.kind === "Var" && open.has(expr.scrutinee.name) && callsAny(expr.arms, names)) return expr;
  for (const child of Object.values(node)) {
    const found = recursiveMatch(child, open, names);
    if (found) return found;
  }
}

function callsAny(node: unknown, names: ReadonlySet<string>): boolean {
  if (typeof node !== "object" || node === null) return false;
  const expr = node as IrExpr;
  return (expr.kind === "Call" && names.has(expr.fn)) || Object.values(node).some((child) => callsAny(child, names));
}

function replaceNode<T>(node: T, from: IrExpr, to: IrExpr): T {
  if ((node as unknown) === from) return to as T;
  if (Array.isArray(node)) return node.map((child) => replaceNode(child, from, to)) as T;
  if (typeof node !== "object" || node === null) return node;
  return Object.fromEntries(Object.entries(node).map(([k, v]) => [k, replaceNode(v, from, to)])) as T;
}

interface CoveringArm<T = IrExpr> {
  readonly pattern: string;
  readonly binds: readonly string[];
  readonly body: T;
  /** The name of the whole value, if a wildcard gave it one. */
  readonly whole?: string;
}

/** The arms of a match with every wildcard written out per constructor. */
function coveringArms<T>(arms: readonly { pattern: IrPattern; body: T }[], ir: IrModule, env: ReadonlyMap<string, string>): CoveringArm<T>[] {
  const first = arms.find((a) => a.pattern.kind !== "Wildcard")!.pattern;
  const rest = patternNames(ir, env).claim("rest_n");
  const all: { readonly key: string; readonly pattern: string; readonly binds: readonly string[] }[] =
    first.kind === "Bool" ? [{ key: "true", pattern: "true", binds: [] }, { key: "false", pattern: "false", binds: [] }]
    : first.kind === "NatZero" || first.kind === "NatSucc"
      ? [{ key: "zero", pattern: "zero", binds: [] }, { key: "suc", pattern: `(suc ${rest})`, binds: [rest] }]
    : first.kind === "Ctor" ? ir.adtByName.get(first.adt)!.ctors.map((c) => {
        const names = patternNames(ir, env);
        const binds = c.fields.map((_, n) => names.claim(`rest_${n}`));
        return { key: c.shortName, pattern: binds.length ? `(${c.shortName} ${binds.join(" ")})` : c.shortName, binds };
      })
    : [];
  const key = (p: IrPattern) => p.kind === "Bool" ? String(p.value) : p.kind === "NatZero" ? "zero" : p.kind === "NatSucc" ? "suc"
    : p.kind === "Ctor" ? p.ctor : "";
  const wildcard = arms.find((a) => a.pattern.kind === "Wildcard");
  return all.flatMap((c): CoveringArm<T>[] => {
    const arm = arms.find((a) => a.pattern.kind !== "Wildcard" && key(a.pattern) === c.key);
    if (arm) {
      const { text, binds } = anttClausePattern(arm.pattern);
      return [{ pattern: text, binds, body: arm.body }];
    }
    if (!wildcard) return [];
    const whole = wildcard.pattern.kind === "Wildcard" ? wildcard.pattern.bind : undefined;
    return [{ pattern: c.pattern, binds: c.binds, body: wildcard.body, ...(whole && { whole }) }];
  });
}

/** Whether any path gives a result. A match on an empty type has none, and then there is nothing to show. */
function canReturn(e: IrExpr, ir: IrModule): boolean {
  const all = (parts: readonly IrExpr[]) => parts.every((x) => canReturn(x, ir));
  switch (e.kind) {
    case "Impossible": return false;
    case "Match":
      if (e.arms[0]?.pattern.kind === "Ctor" && ir.adtByName.get(e.arms[0].pattern.adt)!.empty) return false;
      return canReturn(e.scrutinee, ir) && e.arms.some((a) => canReturn(a.body, ir));
    case "If": return canReturn(e.cond, ir) && (canReturn(e.thenBranch, ir) || canReturn(e.elseBranch, ir));
    case "Let": return all(e.bindings.map((b) => b.value)) && canReturn(e.body, ir);
    case "Ctor":
    case "Call":
    case "Prim": return all(e.args);
    default: return true;
  }
}

const clauseName = (law: IrLaw) => law.clauseName ?? law.shortName;
const moduleName = (law: IrLaw) => law.rustName ?? toSnakeIdent(law.shortName);

// Rust's match evidence is a right-nested sum. A wide sum can exceed
// grind's depth limit. Each arm already records the constructor, calls
// and result on that path, so give the tactic just that record.
function branchProof(def: IrDef): string | undefined {
  const e = def.body;
  if (e.kind !== "Match" || e.scrutinee.kind !== "Var") return;
  const target = e.scrutinee.name;
  if (!def.params.some((p) => p.rustName === target)) return;
  if (e.arms.length === 2 && e.arms[0]?.pattern.kind === "NatZero" && wideStep(def) &&
      def.params.some((p) => p.type.kind === "F32")) {
    return `\n  elim known.if-${target}-eq0.branch [ inl way \u21a6 grind only (way) | inr way \u21a6 grind only (way) steps 12800000 ]`;
  }
  if (e.arms.length < 8 ||
      !e.arms.every((a) => a.pattern.kind === "Ctor" && a.body.kind !== "Impossible")) return;
  const lines = [];
  for (let i = 0; i < e.arms.length - 1; i++) {
    const branch = i === 0 ? `known.match-${target}.branch` : `rest${i}`;
    const next = i === e.arms.length - 2 ? "way \u21a6 grind only (way)" : `rest${i + 1} \u21a6`;
    lines.push(`  elim ${branch} [ inl way \u21a6 grind only (way) | inr ${next}`);
  }
  return `\n${lines.join("\n")}${" ]".repeat(lines.length)}`;
}

/**
 * AnTT's bare_constructor_near compares folded spellings at most two edits
 * apart (including swaps). Three missing characters rule out a near match.
 * Fall back to length, never a search through user-controlled prefixes.
 */
function patternVarAllocator(ir: IrModule, fresh: Names): () => string {
  // Generated identifiers are ASCII. Internal underscores are joints,
  // leading and trailing ones are significant. Builtins like true, false
  // and zero are too short or lack at least three letters of "b2rarg".
  let padding = 0;
  for (const adt of ir.adts) {
    for (const ctor of adt.ctors) {
      const folded = ctor.shortName.toLowerCase().replace(/(?<!^)_(?!$)/g, "");
      let missing = "b2rarg";
      for (const ch of folded) missing = missing.replace(ch, "");
      if (missing.length <= 2) padding = Math.max(padding, folded.length + 3 - 7);
    }
  }
  const prefix = "b2r_arg" + "v".repeat(padding);
  let index = 0;
  return () => fresh.claim(`${prefix}${index++}`);
}

function inductionRows(
  type: IrType,
  ir: IrModule,
  nextPat: () => string,
): { readonly pattern: string; readonly smaller: readonly string[] }[] {
  if (type.kind === "Adt") {
    return ir.adtByName.get(type.name)!.ctors.map((ctor) => {
      const fields = ctor.fields.map((f) => ({ name: nextPat(), type: f.type }));
      return {
        pattern: fields.length ? `(specs.${ctor.shortName} ${fields.map((f) => f.name).join(" ")})` : `specs.${ctor.shortName}`,
        smaller: fields.filter((f) => f.type.kind === "Adt" && f.type.name === type.name).map((f) => f.name),
      };
    });
  }
  if (type.kind === "Nat") {
    const less = nextPat();
    return [{ pattern: "zero", smaller: [] }, { pattern: `(suc ${less})`, smaller: [less] }];
  }
  return [{ pattern: nextPat(), smaller: [] }];
}

/**
 * `f x` says all that `f x y` says. An instance can spare grind a search, but it also brings
 * terms that the goal need not have, and grind splits on those until it reaches its limit.
 */
const withoutInstances = (hints: readonly string[]) => hints.filter((h) => !hints.some((general) => h.startsWith(`${general} `)));

/**
 * Emit a single AnTT lemma declaration (`name : ...`, `unfolding ...`, equations) and return
 * the emitted lines together with the reordered binder list so callers know its exact argument order.
 * `late` names lemmas for one more attempt, made only after all others have failed.
 */
function emitLemmaDecl(
  declName: string,
  law: IrLaw,
  ir: IrModule,
  opened: readonly IrDef[],
  closed: ReadonlySet<IrDef>,
  above: readonly string[],
  baseHints: readonly string[],
  baseNames: ReadonlySet<string>,
  limit: string,
  helperPrefix?: string,
  late: readonly string[] = [],
): { readonly lines: readonly string[]; readonly binders: readonly IrLaw["binders"][number][] } {
  const tps = law.typeParams ?? [];
  const tpBinders = tps.map((p) => `(${p} : Type 0)`);
  const name = [declName, ...tps].join(" ");
  const env = new Map(law.binders.map((b) => [b.name, b.name]));
  const fresh = patternNames(ir, env);
  for (const tp of tps) fresh.claim(tp);
  const nextPat = patternVarAllocator(ir, fresh);
  const openedSet = new Set(opened);
  const activeDefs = ir.defs.filter((d) => !closed.has(d) || openedSet.has(d));
  const activeIr = activeDefs.length < ir.defs.length
    ? { ...ir, defs: activeDefs, defByName: new Map(activeDefs.map((d) => [d.shortName, d])) }
    : ir;
  const lockstep = selectLockstepInduction(law, activeIr, baseNames);
  const on = lockstep ? undefined : inductionBinder(law, activeIr) ?? lengthLimitSplitBinder(law, activeIr);
  const structInd = lockstep || on ? undefined : selectStructFieldInduction(law, activeIr);
  const eq = law.conclusion.kind === "Eq" ? law.conclusion : undefined;
  const accFound = on && eq ? selectAccumulatorGeneralization(law, on, ir) : undefined;
  const accGen = eq && accFound && canHoldFor(accFound.accTypes, law, ir, (names) => ({
    hypotheses: law.hypotheses, conclusion: { ...eq, ...accFound.buildEq(names) },
  })) ? accFound : undefined;
  const stateFound = on && !accGen ? selectStateGeneralization(law, on, ir, baseNames) : undefined;
  const stateGen = stateFound && canHoldFor(stateFound.paramTypes, law, ir, stateFound.buildProps) ? stateFound : undefined;
  const lead = on ?? structInd?.binder;
  const binders = lockstep
    ? [lockstep[0], lockstep[1], ...law.binders.filter((b) => b !== lockstep[0] && b !== lockstep[1])]
    : lead
      ? [lead, ...law.binders.filter((b) => b !== lead)]
      : law.binders;
  const given = law.hypotheses.map(() => fresh.claim("given"));
  // Give grind a closed instance of universal hypotheses. Keep the full
  // hypothesis in scope and leave every instance for AnTT to typecheck.
  const instances = law.hypotheses.flatMap((p, i) => {
    if (p.kind !== "ForAll") return [];
    if (p.type.kind === "Nat") return [`${given[i]} 0`];
    if (p.type.kind === "Bool") return [`${given[i]} true`, `${given[i]} false`];
    return [];
  });
  const grind = (known: readonly string[]) => `grind (${["default_tactic", ...instances, ...known].join(", ")})${limit}`;
  const extras = [...baseHints, ...above];
  // More facts can keep grind from a proof that it finds with fewer. So each attempt comes
  // after those that name less, and what only some laws need comes last.
  const prove = (known: readonly string[], more: readonly string[] = [], prop: IrProp = law.conclusion): string => {
    if (prop.kind === "And") return `(${prove(known, more, prop.left)}, ${prove(known, more, prop.right)})`;
    const attempts = [baseHints.length > 0 && above.length > 0 ? [...known, ...baseHints] : known];
    if (extras.length > 0) attempts.push([...known, ...extras]);
    if (more.length > 0) attempts.push([...known, ...more, ...extras]);
    if (late.length > 0) attempts.push([...withoutInstances([...known, ...more]), ...extras, ...late]);
    return attempts.length === 1 ? grind(attempts[0]!) : `first_of (${attempts.map(grind).join(", ")})`;
  };

  const sigLine = `${declName} : ${[...tpBinders, ...binders.map((b) => `(${b.name} : ${anttType(b.type, true)})`), ...[...law.hypotheses, law.conclusion].map((p) => emitAnttProp(p, ir, env))].join(" → ")}`;
  const unfold = [...opened.map((d) => d.anttName), ...predicateNames(law, ir)];
  const unfoldLines = unfold.length ? [`unfolding ${unfold.map((n) => `specs.${n}`).join(" ")}`] : [];
  const restBinders = binders.slice(lockstep ? 2 : lead ? 1 : 0);
  const restPats = restBinders.map(() => nextPat());
  const restNames = restPats.join(" ");
  let bodyLines: string[];

  if (on && stateGen && helperPrefix) {
    // Emit the generalized inductive proof as a private top-level helper so a too-strong
    // generalization can never refute the parent law itself.
    const sgenDecl = `${helperPrefix}sgen`;
    const sgenName = [sgenDecl, ...tps].join(" ");
    const genNames = stateGen.paramTypes.map((_, i) => fresh.claim(`gen_${i}`));
    const goEnv = new Map(env);
    for (const g of genNames) goEnv.set(g, g);
    const { hypotheses: genHyps, conclusion: genConcl } = stateGen.buildProps(genNames);
    const onPat = nextPat();
    const callEnv = new Map<string, string>([[on.name, onPat]]);
    restBinders.forEach((b, i) => callEnv.set(b.name, restPats[i]!));
    const initArgs = stateGen.inits.map((init) => emitAnttExpr(init, ir, callEnv, true));
    const sgenSig = `${sgenDecl} : ${[
      ...tpBinders,
      `(${on.name} : ${anttType(on.type, true)})`,
      ...restBinders.map((b) => `(${b.name} : ${anttType(b.type, true)})`),
      ...genNames.map((g, i) => `(${g} : ${anttType(stateGen.paramTypes[i]!, true)})`),
      ...[...genHyps, genConcl].map((p) => emitAnttProp(p, ir, goEnv)),
    ].join(" → ")}`;
    const hypsMentionOn = someExpression(genHyps, (e) => e.kind === "Var" && e.name === on.name);
    const sgenRestPats = restBinders.map(() => nextPat());
    const sgenRestNames = sgenRestPats.join(" ");
    const genPats = stateGen.paramTypes.map(() => nextPat());
    const rows = inductionRows(on.type, ir, nextPat);
    const sgenIh = (x: string): string[] => {
      const out = [`${sgenName} ${x}`];
      if (restBinders.length > 0) out.push([sgenName, x, sgenRestNames].join(" "));
      if (stateGen.allInvariant && !hypsMentionOn) {
        const full = [sgenName, x, sgenRestNames, ...genPats, ...given].filter(Boolean).join(" ");
        if (!out.includes(full)) out.push(full);
      }
      return out;
    };
    const sgenLines = [
      sgenSig,
      ...unfoldLines,
      ...rows.map(({ pattern, smaller }) =>
        `${[sgenName, pattern, sgenRestNames, ...genPats, ...given].filter(Boolean).join(" ")} = ${prove(smaller.flatMap(sgenIh))}`),
      "",
    ];
    const wrapUnf = [...new Set(stateGen.unwrapped.filter((d) => closed.has(d)))];
    const wrapUnfoldLines = wrapUnf.length > 0 ? [`unfolding ${wrapUnf.map((d) => `specs.${d.anttName}`).join(" ")}`] : [];
    const callLine = `${[name, onPat, restNames, ...given].filter(Boolean).join(" ")} = ${[sgenName, onPat, restNames, ...initArgs, ...given].filter(Boolean).join(" ")}`;
    return { lines: [...sgenLines, sigLine, ...wrapUnfoldLines, callLine, ""], binders };
  }

  if (lockstep) {
    const [b1, b2] = lockstep;
    const rows1 = inductionRows(b1.type, ir, nextPat);
    const rows2 = inductionRows(b2.type, ir, nextPat);
    const hypsMentionLead = someExpression(law.hypotheses, (e) => e.kind === "Var" && (e.name === b1.name || e.name === b2.name));
    bodyLines = [];
    // Splitting both arguments lets the functions compute, but a recursive call need not
    // shorten both. Where one gets smaller, the law is known for it, whatever the other is.
    // An argument in brackets is left out: b2r prove reads the lists of hints without them.
    for (const r1 of rows1) {
      for (const r2 of rows2) {
        const ih: string[] = [];
        const oneSmaller = [
          ...r1.smaller.map((s1) => `${name} ${s1}`),
          ...(r1.pattern.includes("(") ? [] : r2.smaller.map((s2) => `${name} ${r1.pattern} ${s2}`)),
        ];
        for (const s1 of r1.smaller) {
          for (const s2 of r2.smaller) {
            ih.push(`${name} ${s1} ${s2}`);
            if (restBinders.length > 0) ih.push([name, s1, s2, restNames].join(" "));
            if (!hypsMentionLead && (restBinders.length > 0 || given.length > 0)) {
              ih.push([name, s1, s2, restNames, ...given].filter(Boolean).join(" "));
            }
          }
        }
        bodyLines.push(`${[name, r1.pattern, r2.pattern, restNames, ...given].filter(Boolean).join(" ")} = ${prove(ih, oneSmaller)}`);
      }
    }
  } else if (on && accGen && law.conclusion.kind === "Eq") {
    const go = fresh.claim("go");
    const accNames = accGen.accTypes.map((_, i) => fresh.claim(`acc_${i}`));
    const goEnv = new Map(env);
    for (const a of accNames) goEnv.set(a, a);
    const { lhs, rhs } = accGen.buildEq(accNames);
    const genConcl: IrProp = { ...law.conclusion, lhs, rhs };
    const onPat = nextPat();
    const callEnv = new Map<string, string>([[on.name, onPat]]);
    restBinders.forEach((b, i) => callEnv.set(b.name, restPats[i]!));
    const initArgs = accGen.inits.map((init) => emitAnttExpr(init, ir, callEnv, true));
    const goSig = [
      `(${on.name} : ${anttType(on.type, true)})`,
      ...restBinders.map((b) => `(${b.name} : ${anttType(b.type, true)})`),
      ...accNames.map((a, i) => `(${a} : ${anttType(accGen.accTypes[i]!, true)})`),
      ...[...law.hypotheses, genConcl].map((p) => emitAnttProp(p, ir, goEnv)),
    ].join(" → ");
    const goRestPats = restBinders.map(() => nextPat());
    const goRestNames = goRestPats.join(" ");
    const accPats = accGen.accTypes.map(() => nextPat());
    const rows = inductionRows(on.type, ir, nextPat);
    bodyLines = [
      `${[name, onPat, restNames, ...given].filter(Boolean).join(" ")} = ${[go, onPat, restNames, ...initArgs, ...given].filter(Boolean).join(" ")}`,
      "  where",
      `    ${go} : ${goSig}`,
      ...rows.map(({ pattern, smaller }) =>
        `    ${[go, pattern, goRestNames, ...accPats, ...given].filter(Boolean).join(" ")} = ${prove(smaller.map((x) => `${go} ${x}`))}`),
    ];
  } else if (on && stateGen) {
    const go = fresh.claim("go");
    const genNames = stateGen.paramTypes.map((_, i) => fresh.claim(`gen_${i}`));
    const goEnv = new Map(env);
    for (const g of genNames) goEnv.set(g, g);
    const { hypotheses: genHyps, conclusion: genConcl } = stateGen.buildProps(genNames);
    const onPat = nextPat();
    const callEnv = new Map<string, string>([[on.name, onPat]]);
    restBinders.forEach((b, i) => callEnv.set(b.name, restPats[i]!));
    const initArgs = stateGen.inits.map((init) => emitAnttExpr(init, ir, callEnv, true));
    const goSig = [
      `(${on.name} : ${anttType(on.type, true)})`,
      ...restBinders.map((b) => `(${b.name} : ${anttType(b.type, true)})`),
      ...genNames.map((g, i) => `(${g} : ${anttType(stateGen.paramTypes[i]!, true)})`),
      ...[...genHyps, genConcl].map((p) => emitAnttProp(p, ir, goEnv)),
    ].join(" → ");
    const hypsMentionOn = someExpression(genHyps, (e) => e.kind === "Var" && e.name === on.name);
    const goRestPats = restBinders.map(() => nextPat());
    const goRestNames = goRestPats.join(" ");
    const genPats = stateGen.paramTypes.map(() => nextPat());
    const rows = inductionRows(on.type, ir, nextPat);
    const goIh = (x: string): string[] => {
      const out = [`${go} ${x}`];
      if (restBinders.length > 0) out.push([go, x, goRestNames].join(" "));
      if (stateGen.allInvariant && !hypsMentionOn) {
        const full = [go, x, goRestNames, ...genPats, ...given].filter(Boolean).join(" ");
        if (!out.includes(full)) out.push(full);
      }
      return out;
    };
    bodyLines = [
      `${[name, onPat, restNames, ...given].filter(Boolean).join(" ")} = ${[go, onPat, restNames, ...initArgs, ...given].filter(Boolean).join(" ")}`,
      "  where",
      `    ${go} : ${goSig}`,
      ...rows.map(({ pattern, smaller }) =>
        `    ${[go, pattern, goRestNames, ...genPats, ...given].filter(Boolean).join(" ")} = ${prove(smaller.flatMap(goIh))}`),
    ];
  } else if (structInd) {
    const go = fresh.claim("go");
    const fields = structInd.ctor.fields.map(() => nextPat());
    const indVar = fresh.claim(`${structInd.binder.name}_field`);
    const structPat = `(specs.${structInd.ctor.shortName} ${fields.join(" ")})`;
    const rebuilt = `(specs.${structInd.ctor.shortName} ${fields.map((f, i) => (i === structInd.fieldIndex ? indVar : f)).join(" ")})`;
    const goEnv = new Map(env);
    goEnv.set(structInd.binder.name, rebuilt);
    const goSig = [
      `(${indVar} : ${anttType(structInd.fieldType, true)})`,
      ...restBinders.map((b) => `(${b.name} : ${anttType(b.type, true)})`),
      ...[...law.hypotheses, law.conclusion].map((p) => emitAnttProp(p, ir, goEnv)),
    ].join(" → ");
    const goRestPats = restBinders.map(() => nextPat());
    const goRestNames = goRestPats.join(" ");
    const rows = inductionRows(structInd.fieldType, ir, nextPat);
    bodyLines = [
      `${[name, structPat, restNames, ...given].filter(Boolean).join(" ")} = ${[go, fields[structInd.fieldIndex]!, restNames, ...given].filter(Boolean).join(" ")}`,
      "  where",
      `    ${go} : ${goSig}`,
      ...rows.map(({ pattern, smaller }) =>
        `    ${[go, pattern, goRestNames, ...given].filter(Boolean).join(" ")} = ${prove(smaller.map((x) => `${go} ${x}`))}`),
    ];
  } else {
    const rows = on ? inductionRows(on.type, ir, nextPat) : [{ pattern: "", smaller: [] }];
    const hypsMentionOn = Boolean(on && someExpression(law.hypotheses, (e) => e.kind === "Var" && e.name === on.name));
    const ihArgs = (x: string): string[] => {
      const out = [`${name} ${x}`];
      if (given.length === 0 || restBinders.length + given.length >= 3) {
        if (restBinders.length > 0) out.push([name, x, restNames].join(" "));
        if (!hypsMentionOn && (restBinders.length > 0 || given.length > 0)) {
          const full = [name, x, restNames, ...given].filter(Boolean).join(" ");
          if (!out.includes(full)) out.push(full);
        }
      }
      return out;
    };
    bodyLines = rows.map(({ pattern, smaller }) =>
      `${[name, pattern, restNames, ...given].filter(Boolean).join(" ")} = ${prove(smaller.flatMap(ihArgs))}`);
  }

  return { lines: [sigLine, ...unfoldLines, ...bodyLines, ""], binders };
}

/**
 * A generalization is a statement of its own and can be false where the law is true: a flag that
 * is set at the start need not be. Then there is nothing to prove, so leave the law as it is.
 */
function canHoldFor(
  types: readonly IrType[],
  law: IrLaw,
  ir: IrModule,
  build: (names: readonly string[]) => { readonly hypotheses: readonly IrProp[]; readonly conclusion: IrProp },
): boolean {
  const names = new Names(law.binders.map((b) => b.name));
  const general = types.map((type) => ({ name: names.claim("gen"), type }));
  return !failsOnSmallValues({ binders: [...law.binders, ...general], ...build(general.map((g) => g.name)) }, ir);
}

/**
 * A proof of a law about specs/. If functions in it recurse on one or two of its
 * arguments (directly, through a wrapper, or inside a record field), take those
 * apart: the law for the smaller parts is then known. Guarded-update wrappers are
 * proved via a small private unguarded helper without unfolding their deep guard.
 */
function lawProof(
  law: IrLaw,
  ir: IrModule,
  goal: string,
  opened: readonly IrDef[],
  closed: ReadonlySet<IrDef>,
  above: readonly string[],
  baseHints: readonly string[],
  baseLemmas: ReturnType<typeof emitBaseProofLemmas>,
  callGraph: CallGraphIndex,
  baseNames: ReadonlySet<string>,
  limit: string,
  related: readonly string[],
  inRange: (terms: LawTerm) => readonly string[],
): string[] {
  const slug = moduleName(law);
  const name = lemmaName(law);
  const tps = law.typeParams ?? [];
  const names = (bs: readonly IrLaw["binders"][number][]) =>
    [...tps, ...bs.map((b) => b.name)].join(" ");

  const emitForLaw = (
    declName: string,
    curLaw: IrLaw,
    curOpened: readonly IrDef[],
    curAbove: readonly string[],
    curBaseHints: readonly string[],
    allowSplit: boolean,
  ): { readonly lines: readonly string[]; readonly binders: readonly IrLaw["binders"][number][] } => {
    const wrapper = () => {
      const env = new Map(curLaw.binders.map((b) => [b.name, b.name]));
      const fresh = patternNames(ir, env);
      for (const tp of tps) fresh.claim(tp);
      const nextPat = patternVarAllocator(ir, fresh);
      const patOf = new Map(curLaw.binders.map((b) => [b.name, nextPat()]));
      const patNames = (bs: readonly IrLaw["binders"][number][]) =>
        [...tps, ...bs.map((b) => patOf.get(b.name)!)].join(" ");
      const given = curLaw.hypotheses.map(() => fresh.claim("given"));
      const sigLine = `${declName} : ${[
        ...tps.map((tp) => `(${tp} : Type 0)`),
        ...curLaw.binders.map((b) => `(${b.name} : ${anttType(b.type, true)})`),
        ...[...curLaw.hypotheses, curLaw.conclusion].map((p) => emitAnttProp(p, ir, env)),
      ].join(" → ")}`;
      return { given, sigLine, patNames };
    };
    if (allowSplit) {
      const parts = splitListEqualityLaw(curLaw, ir);
      if (parts) {
        const helperLines: string[] = [];
        const { given, sigLine, patNames } = wrapper();
        const partCalls: string[] = [];
        parts.forEach((partLaw, i) => {
          const partName = `b2r_law_${slug}__part${i}`;
          const partMentioned = calledDefs([partLaw.hypotheses, partLaw.conclusion], ir);
          for (const def of partMentioned) calledDefs(def.body, ir, partMentioned);
          const partFullOpened = [...partMentioned].filter((d) => closed.has(d));
          const partBaseHints = baseLemmas.forLaw(partMentioned);
          const partOpened = selectOpenedDefs(partLaw, ir, partFullOpened, closed, callGraph, partBaseHints.length);
          const emittedPart = emitForLaw(partName, partLaw, partOpened, curAbove, partBaseHints, false);
          helperLines.push(...emittedPart.lines);
          partCalls.push([partName, patNames(emittedPart.binders), ...given].filter(Boolean).join(" "));
        });
        const bodyLine = `${[declName, patNames(curLaw.binders), ...given].filter(Boolean).join(" ")} = grind (default_tactic, ${partCalls.join(", ")})${limit}`;
        return { lines: [...helperLines, sigLine, bodyLine, ""], binders: curLaw.binders };
      }
    }

    const guarded = selectGuardedWrapper(curLaw, ir, callGraph, baseNames);
    if (guarded && !failsOnSmallValues(guarded.ugLaw, ir)) {
      const ugName = declName === name ? `b2r_law_${slug}__ug` : `${declName}_ug`;
      const ugMentioned = calledDefs([guarded.ugLaw.hypotheses, guarded.ugLaw.conclusion], ir);
      for (const def of ugMentioned) calledDefs(def.body, ir, ugMentioned);
      const ugFullOpened = [...ugMentioned].filter((d) => closed.has(d));
      const ugBaseHints = baseLemmas.forLaw(ugMentioned);
      const ugOpened = selectOpenedDefs(guarded.ugLaw, ir, ugFullOpened, closed, callGraph, ugBaseHints.length);
      const ug = emitLemmaDecl(ugName, guarded.ugLaw, ir, ugOpened, closed, [], ugBaseHints, baseNames, limit);

      const { given, sigLine, patNames } = wrapper();
      const unfoldLines = closed.has(guarded.wrapper) ? [`unfolding specs.${guarded.wrapper.anttName}`] : [];
      const ugCall = [
        ugName,
        patNames(ug.binders),
        ...guarded.keptHypIndices.map((i) => given[i]!),
      ].filter(Boolean).join(" ");
      const bodyLine = `${[declName, patNames(curLaw.binders), ...given].filter(Boolean).join(" ")} = grind (default_tactic, ${ugCall})${limit}`;
      return { lines: [...ug.lines, sigLine, ...unfoldLines, bodyLine, ""], binders: curLaw.binders };
    }

    const singleArm = selectSingleArmMatchHelper(curLaw, ir, baseNames);
    if (singleArm && !failsOnSmallValues(singleArm.subLaw, ir)) {
      const genName = declName === name ? `b2r_law_${slug}__gen` : `${declName}_gen`;
      const subMentioned = calledDefs([singleArm.subLaw.hypotheses, singleArm.subLaw.conclusion], ir);
      for (const def of subMentioned) calledDefs(def.body, ir, subMentioned);
      const subFullOpened = [...subMentioned].filter((d) => closed.has(d));
      const subBaseHints = baseLemmas.forLaw(subMentioned);
      const subOpened = selectOpenedDefs(singleArm.subLaw, ir, subFullOpened, closed, callGraph, subBaseHints.length);
      const sub = emitLemmaDecl(genName, singleArm.subLaw, ir, subOpened, closed, [], subBaseHints, baseNames, limit, `${genName}_`);

      const { given, sigLine, patNames } = wrapper();
      const wrapOpened = singleArm.wrappers.filter((d) => closed.has(d));
      const unfoldLines = wrapOpened.length > 0 ? [`unfolding ${wrapOpened.map((d) => `specs.${d.anttName}`).join(" ")}`] : [];
      const genCall = [genName, patNames(sub.binders), ...given].filter(Boolean).join(" ");
      const bodyLine = `${[declName, patNames(curLaw.binders), ...given].filter(Boolean).join(" ")} = grind (default_tactic, ${genCall})${limit}`;
      return { lines: [...sub.lines, sigLine, ...unfoldLines, bodyLine, ""], binders: curLaw.binders };
    }

    const helperPrefix = declName === name ? `b2r_law_${slug}__` : `${declName}_`;
    const mentioned = calledDefs([curLaw.hypotheses, curLaw.conclusion], ir);
    for (const def of mentioned) calledDefs(def.body, ir, mentioned);
    // Without recursion, opening the functions is all that there is to do.
    const late = ![...mentioned].some((d) => d.recursive) ? []
      : [...(declName === name ? related : []), ...(curLaw.limits?.length ? inRange([...curLaw.hypotheses, curLaw.conclusion, ...[...mentioned].map((d) => d.body)]) : [])];
    return emitLemmaDecl(declName, curLaw, ir, curOpened, closed, curAbove, curBaseHints, baseNames, limit, helperPrefix, late);
  };

  const emitted = emitForLaw(name, law, opened, above, baseHints, true);
  const sameOrder = emitted.binders.length === law.binders.length &&
    emitted.binders.every((b, i) => b === law.binders[i]);
  return [
    ...emitted.lines,
    `pub ${goal} {𝓁} : needs.${goal}-goal {𝓁}`,
    `${goal} known = ${sameOrder ? name : `λ ${names(law.binders)}. ${name} ${names(emitted.binders)}`}`,
    "",
  ];
}

/** When no recursion induces on a binder, split a small ADT binder whose domain limit checks a word/family length. */
function lengthLimitSplitBinder(law: IrLaw, ir: IrModule): IrLaw["binders"][number] | undefined {
  if (!law.limits?.length || !ir.limitDefByName?.size) return;
  const usesLength = (name: string, seen = new Set<string>()): boolean => {
    if (seen.has(name)) return false;
    seen.add(name);
    const def = ir.limitDefByName?.get(name);
    if (!def) return false;
    if (def.returnType.kind === "Nat") return true;
    return [...def.calls].some((c) => usesLength(c, seen));
  };
  for (const lim of law.limits) {
    if (lim.kind !== "Eq" || lim.lhs.kind !== "Call") continue;
    if (!usesLength(lim.lhs.fn)) continue;
    const lastArg = lim.lhs.args[lim.lhs.args.length - 1];
    if (lastArg?.kind !== "Var") continue;
    const binder = law.binders.find((b) => b.name === lastArg.name);
    if (!binder || binder.type.kind !== "Adt") continue;
    const adt = ir.adtByName.get(binder.type.name);
    if (adt && adt.ctors.length > 0 && adt.ctors.length <= 8) return binder;
  }
}

const lemmaName = (law: IrLaw) => `law-${moduleName(law)}`;

function emitProofsLibAntt(
  ir: IrModule,
  crateName: string,
  plan: LawPlanningResult,
  { steps, closed }: SpecPlan,
  baseNames: ReadonlySet<string>,
): string {
  const lines: string[] = [];
  const branches = new Map(ir.structural ? ir.defs.map((d) => [d, branchProof(d)]) : []);
  const split = [...branches.values()].some(Boolean);
  lines.push(`from RattleGenerated.Prelude use ThisTarget${split ? ", inl, inr" : ""}`);
  lines.push("mod proofs ⦃this_target : ThisTarget⦄ where");
  lines.push("");
  lines.push(steps.size ? "from Rattle.core.specs.Lemmas.Auto use with_elements"
    : "pub from Rattle.core.specs.Lemmas.Auto use with_elements as default_tactic");
  lines.push("");
  if (ir.structural) {
    const prims = collectUsedPrims(ir);
    const bits = prims.has("F32.bits");
    const baseLemmas = emitBaseProofLemmas(ir, baseNames, closed);
    lines.push(`use Rattle.${crateName}.crate.needs as needs`, `use Rattle.${crateName}.specs as specs`);
    const helper = bits && floatBits(ir.support!.bits);
    if (ir.laws.some((l) => l.limits?.length) && ["U32.and", "U32.or", "U32.xor"].some((op) => prims.has(op))) lines.push(BIT_LEMMA_IMPORT);
    if (helper) lines.push(...helper.proofImports);
    if (ir.laws.length) lines.push(...specImports(ir), "from RattleGenerated.Prelude use \u25cc\u2261\u25cc, \u25cc\u2262\u25cc, \u25cc\u228e\u25cc");
    if (baseLemmas.lines.length > 0) lines.push("from std.Path use refl");
    if (steps.size) lines.push("", `pub ruleset default_tactic = (with_elements, ${[...steps].map((d) => `specs.${d.anttName}-step`).join(", ")})`);
    if (helper) lines.push("", helper.proof);
    if (baseLemmas.lines.length > 0) lines.push("", ...baseLemmas.lines);
    lines.push("");
    // A hundred comparisons exceed grind's default four million steps.
    const wide = (d: IrDef) => mentions(d.body, (e) => e.kind === "If" && !!e.literal && literalChain(e).rows.length >= 32);
    const prove = (name: string, opened: readonly IrDef[], proof = ` grind (default_tactic)${opened.some(wide) ? " steps 12800000" : ""}`) => lines.push(
      `pub ${name} {𝓁} : needs.${name}-goal {𝓁}`, `unfolding ${opened.map((d) => `specs.${d.anttName}`).join(" ")}`,
      `${name} known =${proof}`, "");
    // A function and its definition have the same shape, so one step into the
    // definition is enough. A law can need all that it mentions.
    for (const def of ir.defs) if (closed.has(def) && canReturn(def.body, ir)) {
      prove(`kernel-${def.rustName}-returns-clause-def_eq`, [def], branches.get(def));
    }
    const callGraph = buildCallGraphIndex(ir, baseNames);
    const domain = domainLemmas(ir);
    const stated = new Set<string>();
    const proved: { readonly name: string; readonly about: readonly IrDef[]; readonly quantified: boolean }[] = [];
    for (const source of ir.laws) {
      // All proof strategies, including private helpers, take the domain first.
      // Keep the original law for witness lookup and the limits for induction.
      const law = source.limits ? { ...source, hypotheses: [...source.limits, ...source.hypotheses] } : source;
      const about = calledDefs([law.hypotheses, law.conclusion], ir);
      const mentioned = new Set(about);
      // Iterating a set also visits what is added on the way.
      for (const def of mentioned) calledDefs(def.body, ir, mentioned);
      const fullOpened = [...mentioned].filter((d) => closed.has(d));
      const baseHints = baseLemmas.forLaw(mentioned);
      const opened = selectOpenedDefs(law, ir, fullOpened, closed, callGraph, baseHints.length);
      // A law about one of these domain functions can lead to another one, and so on.
      // Avoid cross-linking unrelated laws through ubiquitous Base helpers like String.eq.
      const domainRec = [...mentioned].filter((d) => d.recursive && !baseNames.has(d.fullName));
      const reached = new Set(domainRec.length > 0 ? domainRec : [...mentioned].filter((d) => d.recursive));
      const above = new Set<string>();
      // A recursive container can need a lemma about just its element
      // operation (e.g. double Word.not). Use such Base-only lemmas as
      // leaves: they must not connect unrelated domain functions.
      if (domainRec.length > 0) {
        for (const p of proved) {
          if (!p.quantified) continue;
          if (p.about.every((d) => baseNames.has(d.fullName)) &&
              p.about.some((d) => d.recursive && mentioned.has(d))) {
            above.add(p.name);
          }
        }
      }
      for (let more = true; more;) {
        more = false;
        for (const p of proved) {
          if (!p.quantified || above.has(p.name)) continue;
          if (p.about.some((d) => reached.has(d))) {
            above.add(p.name);
            for (const d of p.about) {
              if (!baseNames.has(d.fullName) && d.recursive) reached.add(d);
            }
            more = true;
          }
        }
      }
      // Any other law about a function that this one reaches can still be the missing step,
      // and so can a law about a function that only such laws mention.
      const near = new Set([...mentioned, ...proved.filter((p) => above.has(p.name)).flatMap((p) => p.about)]
        .filter((d) => !baseNames.has(d.fullName)));
      const related = new Set<string>();
      for (let more = true; more;) {
        more = false;
        for (const p of proved) {
          if (!p.quantified || above.has(p.name) || related.has(p.name)) continue;
          if (!p.about.some((d) => near.has(d)) && !p.about.every((d) => mentioned.has(d))) continue;
          related.add(p.name);
          for (const d of p.about) if (!baseNames.has(d.fullName)) near.add(d);
          more = true;
        }
      }
      const stateOnce = (name: string, print: () => readonly string[]) => {
        if (stated.has(name)) return;
        stated.add(name);
        lines.push(...print());
      };
      const inRange = (terms: LawTerm) => domain.forTerms(terms).map((lemma) => {
        if ("lines" in lemma) stateOnce(lemma.name, () => lemma.lines);
        else {
          for (const predicate of lemma.predicates) stateOnce(predicate.name, () => predicate.lines);
          stateOnce(lemma.name, () => emitLemmaDecl(
            lemma.name, lemma.law, domain.scope, [lemma.def].filter((d) => closed.has(d)), closed, lemma.uses.map((u) => u.name), [], baseNames, "").lines);
        }
        return lemma.name;
      });
      const placed = plan.witnesses.find((p) => p.law === source);
      const goal = placed ? `kernel-${placed.rustName}-returns-clause-${clauseName(law)}` : `laws-${moduleName(law)}-returns`;
      lines.push(...lawProof(law, ir, goal, opened, closed, [...above], baseHints, baseLemmas, callGraph, baseNames, opened.some(wide) ? " steps 12800000" : "", [...related], inRange));
      proved.push({ name: lemmaName(law), about: [...about], quantified: law.binders.length > 0 });
    }
  }

  if (ir.usesListLastStr || ir.usesListContainsStr || ir.listGetElems.size > 0) {
    lines.push(`use Rattle.${crateName}.crate.needs as needs`);
    lines.push(`use Rattle.${crateName}.specs as specs`);
    lines.push("from Prim.Native.Nat use suc, zero, ℕ, ◌+◌, ◌-◌, ◌<◌, ◌≤◌");
    lines.push("from RattleOwnership.References use RefValue");
    lines.push("from native.List use get_elem?, get_or, length");
    lines.push("from std.Bool use Bool, false, true, ◌||◌");
    lines.push("from std.List use List, [], ◌∷◌");
    lines.push("from std.Logic use inl, inr, ◌↔◌");
    lines.push("from std.Option use Option, none as None, some as Some");
    lines.push("from std.Path use ap, refl, sym, ◌∙◌, ◌≡◌");
    if (ir.usesListContainsStr) {
      lines.push("from Rattle.core.specs.Sequences.Search use HasAny");
      lines.push("from Rattle.core.specs.Sequences.Slice use HasAt");
    }
    lines.push("");
  }

  if (ir.usesListLastStr) {
    lines.push(
      "last_get_or : (xs : List (RefValue (List ℕ))) (d : RefValue (List ℕ)) → 0 < length xs → Some (get_or xs (length xs - 1) d).now ≡ specs.list_last_str (specs.deref_strs xs)",
    );
    lines.push("last_get_or [] _ pos = absurd (omega only pos)");
    lines.push("last_get_or (x ∷ []) _ _ = refl");
    lines.push(
      "last_get_or (x ∷ (y ∷ ys)) d _ = ap (λ i. Some (get_or (x ∷ (y ∷ ys)) i d).now) (let step : length (x ∷ (y ∷ ys)) - 1 ≡ suc (length (y ∷ ys) - 1) = omega in step) ∙ last_get_or (y ∷ ys) d omega",
    );
    lines.push("");
    lines.push("pub kernel-rt_list_last_str {𝓁} : needs.kernel-rt_list_last_str-needs {𝓁}");
    lines.push("kernel-rt_list_last_str = record {");
    lines.push("  overflow_sub-len = λ known. omega;");
    lines.push("  in_bounds-xs = λ known. omega;");
    lines.push("  returns = λ known. elim known.if-len-eq0.branch [");
    lines.push("    | inl is_empty ↦");
    lines.push(
      "        grind (elim known.args.xs.now as (λ xs. length xs ≡ 0 → None ≡ specs.list_last_str (specs.deref_strs xs)) [ | [] ↦ λ _. refl | _ ∷ _ ↦ λ eq. absurd (omega only eq) ] omega)",
    );
    lines.push(
      "    | inr non_empty ↦ grind (default_tactic, last_get_or known.args.xs.now (record { now = [] }) omega)",
    );
    lines.push("  ];");
    lines.push("}");
    lines.push("");
  }

  if (ir.usesListContainsStr) {
    lines.push(
      "has_at_to_contains : (xs : List (RefValue (List ℕ))) (i : ℕ) (x : RefValue (List ℕ)) (t : List ℕ) → HasAt xs i x → specs.str_eq x.now t ≡ true → specs.list_contains_str (specs.deref_strs xs) t ≡ true",
    );
    lines.push("has_at_to_contains [] _ _ _ at _ = absurd (grind only at)");
    lines.push("has_at_to_contains (h ∷ xs) zero x t at eq = grind only (at, eq)");
    lines.push(
      "has_at_to_contains (h ∷ xs) (suc i) x t at eq = grind only (has_at_to_contains xs i x t at eq)",
    );
    lines.push("");
    lines.push(
      "contains_to_has_any : (xs : List (RefValue (List ℕ))) (t : List ℕ) → specs.list_contains_str (specs.deref_strs xs) t ≡ true → HasAny (λ y. specs.str_eq y.now t) xs",
    );
    lines.push("contains_to_has_any [] _ e = absurd (grind only e)");
    lines.push(
      "contains_to_has_any (h ∷ xs) t e = elim (specs.str_eq h.now t) as (λ b. specs.str_eq h.now t ≡ b → (b || specs.list_contains_str (specs.deref_strs xs) t) ≡ true → HasAny (λ y. specs.str_eq y.now t) (h ∷ xs)) [",
    );
    lines.push("  | true ↦ λ eq _. (0, h, refl, eq)");
    lines.push(
      "  | false ↦ λ _ rest. let (i, x, at, eq) = contains_to_has_any xs t rest in (suc i, x, at, eq)",
    );
    lines.push("] refl e");
    lines.push("");
    lines.push("pub kernel-rt_list_contains_str {𝓁} : needs.kernel-rt_list_contains_str-needs {𝓁}");
    lines.push("kernel-rt_list_contains_str = record {");
    lines.push("  returns = λ known.");
    lines.push(
      "    elim known.contains.result as (λ b. (b ≡ true ↔ HasAny (λ x. specs.str_eq x.now known.args.target.now) known.args.xs.now) → b ≡ specs.list_contains_str (specs.deref_strs known.args.xs.now) known.args.target.now) [",
    );
    lines.push(
      "      | true ↦ λ iff. let (i, x, at, eq) = iff.0 refl in sym (has_at_to_contains known.args.xs.now i x known.args.target.now at eq)",
    );
    lines.push(
      "      | false ↦ λ iff. elim (specs.list_contains_str (specs.deref_strs known.args.xs.now) known.args.target.now) as (λ c. specs.list_contains_str (specs.deref_strs known.args.xs.now) known.args.target.now ≡ c → false ≡ c) [",
    );
    lines.push(
      "          | true ↦ λ eq. absurd (grind only (iff.1 (contains_to_has_any known.args.xs.now known.args.target.now eq)))",
    );
    lines.push("          | false ↦ λ _. refl");
    lines.push("        ] refl");
    lines.push("    ] known.contains.ensures.value;");
    lines.push("}");
    lines.push("");
  }

  if (ir.listGetElems.size > 0) {
    lines.push(
      "get_elem?_none : {A : Type 0} → (xs : List A) (i : ℕ) → length xs ≤ i → get_elem? xs i ≡ None",
    );
    lines.push("get_elem?_none [] _ _ = refl");
    lines.push("get_elem?_none (x ∷ xs) zero le = absurd (omega only le)");
    lines.push("get_elem?_none (x ∷ xs) (suc i) le = get_elem?_none xs i (omega only le)");
    lines.push("");
    for (const key of ir.listGetElems) {
      const rustName = listGetRustName(key, ir.ownedMode);
      lines.push(`pub kernel-${rustName} {𝓁} : needs.kernel-${rustName}-needs {𝓁}`);
      lines.push(`kernel-${rustName} = record {`);
      lines.push("  cast-len = λ known. omega;");
      lines.push("  cast-i = λ known. omega;");
      lines.push("  in_bounds-xs = λ known. omega;");
      lines.push(
        "  returns = λ known. grind (default_tactic, get_elem?_none known.args.xs.now known.args.i);",
      );
      lines.push("}");
      lines.push("");
    }
  }

  return `${lines.join("\n").trimEnd()}\n`;
}

interface RustCtx {
  ir: IrModule;
  /** Immutable recursive edges in the executable Wasm kernel only. */
  readonly sharedTrees?: ReadonlySet<string>;
  readonly textSlices?: ReadonlySet<string>;
  readonly clones?: ReturnType<typeof treeClones>;
  /** Only in the WebAssembly crate: the Array types that can be one block of memory. */
  readonly flat?: FlatArrays | undefined;
  /** Only there: a call that Bend marks with `!` goes through `crate::bang`, which asks the host first. */
  readonly bangs?: boolean | undefined;
  /** Variables whose String value is borrowed (&str); all other String vars are owned. */
  borrowed: Set<string>;
}

function isOwnedStringExpr(expr: IrExpr, ctx: RustCtx): boolean {
  if (!ctx.ir.ownedMode) return false;
  switch (expr.kind) {
    case "StrLit":
      return false;
    case "Var":
      return !ctx.borrowed.has(expr.name);
    case "Prim":
      if (expr.op === "String.append" || expr.op === "Nat.show") return true;
      if ((expr.op === "List.get" || expr.op === "List.head") && expr.elem?.kind === "String") {
        return true;
      }
      return false;
    case "SomeLit":
      return isOwnedStringExpr(expr.value, ctx);
    case "Call":
      return true;
    case "If":
      return isOwnedStringExpr(expr.thenBranch, ctx) || isOwnedStringExpr(expr.elseBranch, ctx);
    case "Let":
      return isOwnedStringExpr(expr.body, ctx);
    case "Match":
      return expr.arms.some((a) => isOwnedStringExpr(a.body, ctx));
    default:
      return false;
  }
}

function emitBorrowedString(expr: IrExpr, ctx: RustCtx, indent: number): string {
  const emitted = emitRustExpr(expr, ctx, indent);
  return isOwnedStringExpr(expr, ctx) ? `(${emitted}).as_str()` : emitted;
}

type ReturnOwnership = "string" | "list" | "borrow";

/** WebAssembly-only self-tail-call loop: fresh mutable parameter slots and argument temporaries. */
interface TailLoop {
  readonly fn: string;
  readonly params: readonly string[];
  readonly temps: readonly string[];
}

function hasTailSelfCall(expr: IrExpr, fn: string, bangs: boolean): boolean {
  switch (expr.kind) {
    case "Let":
      return hasTailSelfCall(expr.body, fn, bangs);
    case "If":
      return hasTailSelfCall(expr.thenBranch, fn, bangs) || hasTailSelfCall(expr.elseBranch, fn, bangs);
    case "Match":
      return expr.arms.some((a) => hasTailSelfCall(a.body, fn, bangs));
    case "Call":
      return expr.fn === fn && !(bangs && expr.bang);
    default:
      return false;
  }
}

function exprBinders(expr: IrExpr, out: Set<string>): void {
  switch (expr.kind) {
    case "Var":
      out.add(expr.name);
      return;
    case "Let":
      for (const b of expr.bindings) {
        out.add(b.name);
        exprBinders(b.value, out);
      }
      exprBinders(expr.body, out);
      return;
    case "If":
      exprBinders(expr.cond, out);
      exprBinders(expr.thenBranch, out);
      exprBinders(expr.elseBranch, out);
      return;
    case "Match":
      exprBinders(expr.scrutinee, out);
      for (const a of expr.arms) {
        const p = a.pattern;
        if (p.kind === "Wildcard" && p.bind) out.add(p.bind);
        else if (p.kind === "Some" || p.kind === "NatSucc") out.add(p.bind);
        else if (p.kind === "ListCons") { out.add(p.head); out.add(p.tail); }
        else if (p.kind === "Ctor") for (const b of p.binds) out.add(b);
        exprBinders(a.body, out);
      }
      return;
    case "Ctor":
    case "Call":
    case "Prim":
      for (const a of expr.args) exprBinders(a, out);
      return;
    case "SomeLit":
      exprBinders(expr.value, out);
      return;
    case "ListCons":
      exprBinders(expr.head, out);
      exprBinders(expr.tail, out);
      return;
    case "ListLit":
      for (const x of expr.items) exprBinders(x, out);
      return;
  }
}

const equalityArgs = (e: IrExpr) => e.kind === "Prim" && (e.op === "U32.is_eq" || e.op === "Nat.is_eq") ? e.args : undefined;

function literalChain(expr: IrExpr) {
  const rows = [];
  let fallback = expr;
  while (fallback.kind === "If" && fallback.literal) {
    rows.push(fallback);
    fallback = fallback.elseBranch;
  }
  return { rows, fallback };
}

// Drop parentheses around a whole condition, argument or body. The default mode
// keeps them, because the emitter written in Bend has to give the same bytes.
function bare(code: string, ir: IrModule): string {
  if (!ir.structural || !code.startsWith("(") || code.includes("{")) return code;
  let depth = 0;
  for (let i = 0; i < code.length; i++) {
    if (code[i] === "(") depth++;
    else if (code[i] === ")" && --depth === 0) return i === code.length - 1 ? code.slice(1, -1) : code;
  }
  return code;
}

// A name, a call and a chain of calls can take a method as they are.
function receiver(code: string, ir: IrModule): string {
  let rest = code;
  for (let last = ""; rest !== last;) [last, rest] = [rest, rest.replace(/\([^()]*\)/g, "")];
  return ir.structural && /^[\w.:]+$/.test(rest) ? code : `(${bare(code, ir)})`;
}

function emitRustExpr(expr: IrExpr, ctx: RustCtx, indent: number, ownership: ReturnOwnership = "borrow", tail?: TailLoop): string {
  const { ir } = ctx;
  const pad = " ".repeat(indent);
  const ownedWanted = ir.ownedMode && ownership === "string";
  switch (expr.kind) {
    case "Var":
      if (ownership === "list") {
        return `{\n${pad}    let input_list = &(${expr.name});\n${pad}    let mut result_list = Vec::new();\n${pad}    result_list.extend_from_slice(input_list);\n${pad}    result_list\n${pad}}`;
      }
      if (ownedWanted) {
        return ctx.borrowed.has(expr.name) ? `String::from(${expr.name})` : `${expr.name}.clone()`;
      }
      return ctx.clones?.has(expr) ? `${expr.name}.clone()` : expr.name;
    case "BoolLit":
      return expr.value ? "true" : "false";
    case "NatLit":
      return `${expr.value}u64`;
    case "U32Lit":
      return `${expr.value}u32`;
    case "F32Lit":
      return f32Literal.rust(expr.bits);
    case "Impossible":
      return "unreachable!()";
    case "StrLit":
      return ownedWanted ? `String::from(${quoteString(expr.value)})` : quoteString(expr.value);
    case "NoneLit":
      return "None";
    case "SomeLit":
      return `Some(${emitRustExpr(expr.value, ctx, indent, ownership)})`;
    case "ListNil":
      return "Vec::new()";
    case "ListLit": {
      const items = expr.items.map((x) => emitRustExpr(x, ctx, indent + 4));
      const v = expr.items.some((x) => mentionsVar(x, "v")) ? "b2r_v" : "v";
      const pushes = items.map((x) => `${pad}    ${v}.push(${x});`).join("\n");
      return `{\n${pad}    let mut ${v} = Vec::new();\n${pushes}\n${pad}    ${v}\n${pad}}`;
    }
    case "ListCons": {
      const head = emitRustExpr(expr.head, ctx, indent + 4, expr.elem.kind === "String" ? "string" : "borrow");
      const tail = emitRustExpr(expr.tail, ctx, indent + 4);
      const v = mentionsVar(expr.head, "v") || mentionsVar(expr.tail, "v") ? "b2r_v" : "v";
      return `{\n${pad}    let mut ${v} = Vec::new();\n${pad}    ${v}.push(${head});\n${pad}    ${v}.extend_from_slice(&(${tail}));\n${pad}    ${v}\n${pad}}`;
    }
    case "Ctor": {
      const adt = ir.adtByName.get(expr.adt)!;
      if (adt.empty) throw new Error(`Code that makes a value of the empty type ${expr.adt}`);
      const turbo = expr.typeArgs?.length ? `::<${expr.typeArgs.map((t) => rustValueType(t, ir.ownedMode)).join(", ")}>` : "";
      if (adt.kind === "enum") {
        if (expr.args.length === 0) return `${adt.shortName}${turbo}::${expr.ctor}`;
        const ctor = adt.ctors.find(c => c.shortName === expr.ctor);
        const flat = ctx.flat?.has(adt.shortName) ? ctx.flat : undefined;
        const args = expr.args.map((a, i) => {
          const value = emitRustExpr(a, ctx, indent);
          const field = ctor?.fields[i];
          if (flat || !field || !childField(adt, field, ir.trees)) return bare(value, ir);
          const edge = ctx.sharedTrees?.has(adt.shortName) ? "::std::rc::Rc" : "Box";
          return `${edge}::new(${bare(value, ir)})`;
        }).join(", ");
        return `${adt.shortName}${turbo}::${flat ? flat.maker(adt, expr.ctor) : expr.ctor}(${args})`;
      }
      const ctor = adt.ctors[0]!;
      const fields = ctor.fields
        .map((f, i) => `${f.rustName}: ${bare(emitRustExpr(expr.args[i]!, ctx, indent), ir)}`)
        .join(", ");
      return `${adt.shortName}${turbo} { ${fields} }`;
    }
    case "Prim": {
      const a = expr.op === "String.append" ? [] : expr.args.map((x) => emitRustExpr(x, ctx, indent));
      const f32 = floatOperation(expr.op, ir);
      if (f32) return f32.rust(...a);
      switch (expr.op) {
        case "Bool.and":
          return `(${a[0]} && ${a[1]})`;
        case "Bool.or":
          return `(${a[0]} || ${a[1]})`;
        case "Bool.not":
          return `(!${a[0]})`;
        case "Nat.is_eq":
          return `(${a[0]} == ${a[1]})`;
        case "Nat.is_lt":
          return `(${a[0]} < ${a[1]})`;
        case "Nat.is_le":
          return `(${a[0]} <= ${a[1]})`;
        case "Nat.is_gt":
          return `(${a[0]} > ${a[1]})`;
        case "Nat.is_ge":
          return `(${a[0]} >= ${a[1]})`;
        case "Nat.max":
          if (ir.trees) return `{ let (x, y) = (${a[0]}, ${a[1]}); if x >= y { x } else { y } }`;
          return `if ${a[0]} >= ${a[1]} { ${a[0]} } else { ${a[1]} }`;
        case "Nat.min":
          if (ir.trees) return `{ let (x, y) = (${a[0]}, ${a[1]}); if x <= y { x } else { y } }`;
          return `if ${a[0]} <= ${a[1]} { ${a[0]} } else { ${a[1]} }`;
        case "Nat.add":
          return `(${a[0]} + ${a[1]})`;
        case "Nat.sub":
          // Bend's subtraction stops at zero.
          return `${receiver(a[0]!, ir)}.saturating_sub(${bare(a[1]!, ir)})`;
        case "Nat.mul":
          return `(${a[0]} * ${a[1]})`;
        case "Nat.div":
          return `(${a[0]} / ${a[1]})`;
        case "Nat.mod":
          return `(${a[0]} % ${a[1]})`;
        case "U32.add":
          return `${receiver(a[0]!, ir)}.wrapping_add(${bare(a[1]!, ir)})`;
        case "U32.sub":
          return `${receiver(a[0]!, ir)}.wrapping_sub(${bare(a[1]!, ir)})`;
        case "U32.mul":
          return `${receiver(a[0]!, ir)}.wrapping_mul(${bare(a[1]!, ir)})`;
        case "U32.div":
          if (isNonzero(expr.args[1])) return `(${a[0]} / ${a[1]})`;
          return `{ let (x, y) = (${a[0]}, ${a[1]}); if y == 0 { 0u32 } else { x / y } }`;
        case "U32.mod":
          if (isNonzero(expr.args[1])) return `(${a[0]} % ${a[1]})`;
          return `{ let (x, y) = (${a[0]}, ${a[1]}); if y == 0 { x } else { x % y } }`;
        case "U32.and":
          return `(${a[0]} & ${a[1]})`;
        case "U32.or":
          return `(${a[0]} | ${a[1]})`;
        case "U32.xor":
          return `(${a[0]} ^ ${a[1]})`;
        case "U32.not":
          return `(!${a[0]})`;
        case "U32.inc":
          return `${receiver(a[0]!, ir)}.wrapping_add(1u32)`;
        case "U32.shl":
          return `${receiver(a[0]!, ir)}.wrapping_shl(1u32)`;
        case "U32.shr":
          return `(${a[0]} >> 1u32)`;
        case "U32.shln":
          return `{ let (x, n) = (${a[0]}, ${a[1]}); if n < 32 { x.wrapping_shl(n as u32) } else { 0u32 } }`;
        case "U32.shrn":
          return `{ let (x, n) = (${a[0]}, ${a[1]}); if n < 32 { x >> (n as u32) } else { 0u32 } }`;
        case "U32.is_eq":
          return `(${a[0]} == ${a[1]})`;
        case "U32.is_lt":
          return `(${a[0]} < ${a[1]})`;
        case "U32.is_le":
          return `(${a[0]} <= ${a[1]})`;
        case "U32.is_gt":
          return `(${a[0]} > ${a[1]})`;
        case "U32.is_ge":
          return `(${a[0]} >= ${a[1]})`;
        case "U32.to_nat":
          return `u64::from(${a[0]})`;
        case "U32.from_nat":
          return `((${a[0]} % 4294967296u64) as u32)`;
        case "Nat.show":
          return `(${a[0]}).to_string()`;
        case "String.eq":
          return `(${emitBorrowedString(expr.args[0]!, ctx, indent)} == ${emitBorrowedString(expr.args[1]!, ctx, indent)})`;
        case "String.starts_with":
          return `(${a[0]}).as_bytes().starts_with((${a[1]}).as_bytes())`;
        case "String.is_empty":
          return `(${emitBorrowedString(expr.args[0]!, ctx, indent)}.is_empty())`;
        case "String.append": {
          const [left, right] = expr.args.map(x => emitRustExpr(x, ctx, indent + 4, "string"));
          const s = mentionsVar(expr.args[1]!, "s") ? "b2r_s" : "s";
          return `{\n${pad}    let mut ${s} = ${left}.clone();\n${pad}    ${s}.push_str(${right}.as_str());\n${pad}    ${s}\n${pad}}`;
        }
        case "List.last_str":
          return `rt_list_last_str(${a[0]})`;
        case "List.contains_str":
          return `rt_list_contains_str(${a[0]}, ${a[1]})`;
        case "List.length":
          return `(${a[0]}).len() as u64`;
        case "List.get": {
          const helper = listGetHelper(expr.elem, ir.ownedMode);
          return `${helper}(${a[0]}, ${a[1]})`;
        }
        case "List.head": {
          const helper = listGetHelper(expr.elem, ir.ownedMode);
          return `${helper}(${a[0]}, 0)`;
        }
        case "List.append": {
          const v = mentionsVar(expr.args[0]!, "v") || mentionsVar(expr.args[1]!, "v") ? "b2r_v" : "v";
          return `{\n${pad}    let mut ${v} = Vec::new();\n${pad}    ${v}.extend_from_slice(&(${a[0]}));\n${pad}    ${v}.extend_from_slice(&(${a[1]}));\n${pad}    ${v}\n${pad}}`;
        }
        case "List.is_empty":
          return `(${a[0]}).len() == 0`;
        default:
          throw new Error(`Unsupported runtime primitive: ${expr.op}`);
      }
    }
    case "Call": {
      const def = ir.defByName.get(expr.fn)!;
      const argExprs = expr.args.map((arg, i) => {
        const pt = def.params[i]!.type;
        if (pt.kind === "String") return emitBorrowedString(arg, ctx, indent);
        if (pt.kind === "List") return `&(${emitRustExpr(arg, ctx, indent)})`;
        if (pt.kind === "Maybe" && pt.inner.kind === "String" && ir.ownedMode) {
          if (arg.kind === "Var" && !ctx.borrowed.has(arg.name)) return `${arg.name}.clone()`;
          return emitRustExpr(arg, ctx, indent);
        }
        return bare(emitRustExpr(arg, ctx, indent), ir);
      });
      if (tail && expr.fn === tail.fn && !(ctx.bangs && expr.bang)) {
        if (tail.params.length === 0) return "continue";
        const assign = tail.params.map((p, i) => `${pad}    ${p} = ${tail.temps[i]};`).join("\n");
        return `{\n${pad}    let (${tail.temps.join(", ")},) = (${argExprs.join(", ")},);\n${assign}\n${pad}    continue;\n${pad}}`;
      }
      const turbo = expr.typeArgs?.length ? `::<${expr.typeArgs.map((t) => rustValueType(t, ir.ownedMode)).join(", ")}>` : "";
      return `${ctx.bangs && expr.bang ? "crate::bang::" : ""}${def.rustName}${turbo}(${argExprs.join(", ")})`;
    }
    case "If": {
      if (expr.literal) {
        const { rows, fallback } = literalChain(expr);
        const block = (x: IrExpr) => {
          const body = bare(emitRustExpr(x, ctx, indent + 4, ownership, tail), ir);
          return body.includes("\n") ? `{\n${pad}    ${body}\n${pad}}` : `{ ${body} }`;
        };
        const tests = rows.map(({ cond, thenBranch }) => {
          const args = equalityArgs(cond);
          const test = args ? args.map((arg) => arg.kind === "NatLit" || arg.kind === "U32Lit"
            ? String(arg.value) : emitRustExpr(arg, ctx, indent)).join(" == ") : bare(emitRustExpr(cond, ctx, indent), ir);
          return `if ${test} ${block(thenBranch)}`;
        });
        return [...tests, block(fallback)].join(`\n${pad}else `);
      }
      const c = bare(emitRustExpr(expr.cond, ctx, indent), ir);
      const t = bare(emitRustExpr(expr.thenBranch, ctx, indent + 4, ownership, tail), ir);
      const e = bare(emitRustExpr(expr.elseBranch, ctx, indent + 4, ownership, tail), ir);
      return `if ${c} {\n${pad}    ${t}\n${pad}} else {\n${pad}    ${e}\n${pad}}`;
    }
    case "Let": {
      const nextCtx: RustCtx = { ...ctx, borrowed: new Set(ctx.borrowed) };
      const stmts = expr.bindings
        .map((b) => {
          const val = emitRustExpr(b.value, nextCtx, indent + 4);
          if (isOwnedStringExpr(b.value, nextCtx)) nextCtx.borrowed.delete(b.name);
          else nextCtx.borrowed.add(b.name);
          return `${pad}    let ${b.name} = ${bare(val, ir)};`;
        })
        .join("\n");
      const body = bare(emitRustExpr(expr.body, nextCtx, indent + 4, ownership, tail), ir);
      return `{\n${stmts}\n${pad}    ${body}\n${pad}}`;
    }
    case "Match": {
      const scrut = emitRustExpr(expr.scrutinee, ctx, indent);
      const first = expr.arms[0]?.pattern;
      if (first?.kind === "Ctor" && ir.adtByName.get(first.adt)!.empty) return `match ${scrut}.never {}`;
      if (first && (first.kind === "ListNil" || first.kind === "ListCons")) {
        return emitListMatch(expr, ctx, indent, scrut, ownership, tail);
      }
      if (first && (first.kind === "NatZero" || first.kind === "NatSucc")) {
        return emitNatMatch(expr, ctx, indent, scrut, ownership, tail);
      }
      const armLines = expr.arms.map((arm) => {
        const pat = emitRustPattern(arm.pattern, ir);
        const armCtx: RustCtx = { ...ctx, borrowed: new Set(ctx.borrowed) };
        if (arm.pattern.kind === "Some" && !ir.ownedMode) armCtx.borrowed.add(arm.pattern.bind);
        const body = bare(emitRustExpr(arm.body, armCtx, indent + 8, ownership, tail), ir);
        if (arm.pattern.kind === "Ctor" && ir.trees?.sizes.has(arm.pattern.adt)) {
          const adt = ir.adtByName.get(arm.pattern.adt);
          if (!adt) throw new Bend2RattleUnsupportedError(arm.pattern.adt, "missing tree type");
          const children = childBindings(adt, arm.pattern, ir.trees);
          if (children.length) {
            const shared = ctx.sharedTrees?.has(adt.shortName);
            const moves = children.flatMap(name => {
              if (shared && !mentionsVar(arm.body, name)) return [];
              const value = shared ? `::std::rc::Rc::unwrap_or_clone(${name})` : `*${name}`;
              return [`${pad}        let ${name} = ${value};`];
            }).join("\n");
            return `${pad}    ${pat} => {\n${moves}\n${pad}        ${body}\n${pad}    },`;
          }
        }
        return `${pad}    ${pat} => ${body},`;
      });
      // A flat array shows its constructor only after open(), which never returns the flat form.
      if (first?.kind === "Ctor" && ctx.flat?.has(first.adt)) {
        return `match ${receiver(scrut, ir)}.open() {\n${armLines.join("\n")}\n${pad}    ${first.adt}::Flat(_) => unreachable!(),\n${pad}}`;
      }
      return `match ${scrut} {\n${armLines.join("\n")}\n${pad}}`;
    }
  }
}

function emitListMatch(
  expr: Extract<IrExpr, { kind: "Match" }>,
  ctx: RustCtx,
  indent: number,
  scrut: string,
  ownership: ReturnOwnership,
  tail?: TailLoop,
): string {
  const pad = " ".repeat(indent);
  const nilArm = expr.arms.find((a) => a.pattern.kind === "ListNil");
  const consArm = expr.arms.find((a) => a.pattern.kind === "ListCons");
  const wildcard = expr.arms.find((a) => a.pattern.kind === "Wildcard");
  const emitArm = (arm: (typeof expr.arms)[number] | undefined, binds: string[]): string => {
    if (!arm) return "";
    const armCtx: RustCtx = { ...ctx, borrowed: new Set(ctx.borrowed) };
    for (const b of binds) armCtx.borrowed.add(b);
    return emitRustExpr(arm.body, armCtx, indent + 8, ownership, tail);
  };
  const nilBody = nilArm
    ? emitArm(nilArm, [])
    : wildcard
      ? emitArm(wildcard, wildcard.pattern.kind === "Wildcard" && wildcard.pattern.bind ? [wildcard.pattern.bind] : [])
      : "unreachable!()";
  let consBody: string;
  if (consArm && consArm.pattern.kind === "ListCons") {
    const p = consArm.pattern;
    const text = ctx.textSlices?.has(scrut);
    const next = new Set(ctx.textSlices);
    if (text) next.add(p.tail);
    const armCtx: RustCtx = { ...ctx, borrowed: new Set(ctx.borrowed), textSlices: next };
    armCtx.borrowed.add(p.head);
    const value = `${scrut}[0]${text ? ".as_str()" : ""}`;
    consBody = `${pad}    let ${p.head} = ${value};\n${pad}    let ${p.tail} = &${scrut}[1..];\n${pad}    ${emitRustExpr(consArm.body, armCtx, indent + 8, ownership, tail)}`;
  } else if (wildcard) {
    consBody = `${pad}    ${emitArm(wildcard, wildcard.pattern.kind === "Wildcard" && wildcard.pattern.bind ? [wildcard.pattern.bind] : [])}`;
  } else {
    consBody = `${pad}    unreachable!()`;
  }
  return `if ${scrut}.len() == 0 {\n${pad}    ${nilBody}\n${pad}} else {\n${consBody}\n${pad}}`;
}

function emitNatMatch(
  expr: Extract<IrExpr, { kind: "Match" }>,
  ctx: RustCtx,
  indent: number,
  scrut: string,
  ownership: ReturnOwnership,
  tail?: TailLoop,
): string {
  const pad = " ".repeat(indent);
  const zeroArm = expr.arms.find((a) => a.pattern.kind === "NatZero");
  const succArm = expr.arms.find((a) => a.pattern.kind === "NatSucc");
  const wildcard = expr.arms.find((a) => a.pattern.kind === "Wildcard");
  const emitArm = (arm: (typeof expr.arms)[number] | undefined): string => {
    if (!arm) return "unreachable!()";
    const body = emitRustExpr(arm.body, ctx, indent + 8, ownership, tail);
    return arm.pattern.kind === "Wildcard" && arm.pattern.bind ? `{ let ${arm.pattern.bind} = ${scrut}; ${body} }` : body;
  };
  const zeroBody = zeroArm ? emitArm(zeroArm) : wildcard ? emitArm(wildcard) : "unreachable!()";
  let succBody: string;
  if (succArm && succArm.pattern.kind === "NatSucc") {
    const p = succArm.pattern;
    succBody = `${pad}    let ${p.bind} = ${scrut} - 1;\n${pad}    ${emitArm(succArm)}`;
  } else if (wildcard) {
    succBody = `${pad}    ${emitArm(wildcard)}`;
  } else {
    succBody = `${pad}    unreachable!()`;
  }
  return `if ${scrut} == 0 {\n${pad}    ${zeroBody}\n${pad}} else {\n${succBody}\n${pad}}`;
}

function emitRustPattern(pat: IrPattern, ir: IrModule): string {
  switch (pat.kind) {
    case "Wildcard":
      return pat.bind ?? "_";
    case "Bool":
      return pat.value ? "true" : "false";
    case "None":
      return "None";
    case "Some":
      return `Some(${pat.bind})`;
    case "Ctor": {
      const adt = ir.adtByName.get(pat.adt)!;
      if (adt.kind === "enum") {
        if (pat.binds.length === 0) return `${adt.shortName}::${pat.ctor}`;
        return `${adt.shortName}::${pat.ctor}(${pat.binds.join(", ")})`;
      }
      const ctor = adt.ctors[0]!;
      const fieldPats = ctor.fields
        .map((f, i) => `${f.rustName}: ${pat.binds[i]!}`)
        .join(", ");
      return `${adt.shortName} { ${fieldPats} }`;
    }
    default:
      throw new Error(`Unsupported Rust pattern: ${pat.kind}`);
  }
}

function emitDirectEnsuresClause(plan: DirectLawAttachment, ir: IrModule): string {
  const used = new Names([
    ...plan.targetDef.params.map((p) => p.rustName),
    "result",
    "specs",
    ...(ir.anttNames ?? []),
  ]);
  const env = new Map<string, string>();
  for (const [lawVar, paramExpr] of plan.paramBindings.entries()) {
    env.set(lawVar, paramExpr);
  }
  for (const q of plan.extraQuantifiers) env.set(q.name, used.claim(q.name));

  const quantPrefix = plan.extraQuantifiers
    .map((q) => `(${env.get(q.name)} : ${anttType(q.type, true)}) → `)
    .join("");

  const premises: string[] = [];
  for (const eq of plan.argEqualityPremises) {
    const rhs = emitAnttExpr(eq.expectedExpr, ir, env, true);
    premises.push(`(${eq.paramExpr} ≡ ${rhs})`);
  }
  const replacement = returnModelRef(plan.targetDef.returnType, ir.ownedMode);
  const replaceTarget = { call: plan.targetCallExpr, replacement };
  for (const h of plan.law.hypotheses) {
    premises.push(emitAnttProp(h, ir, env, replaceTarget));
  }
  const concl = emitAnttProp(plan.law.conclusion, ir, env, replaceTarget);
  const body = premises.length === 0 ? concl : `${premises.join(" → ")} → ${concl}`;
  return `    ensures ${clauseName(plan.law)} { ${quantPrefix}${body} }`;
}

/** The float models that the text of a law mentions. A function's contract needs none. */
function lawModels(ir: IrModule): string[] {
  const text = JSON.stringify([...lawStatements(ir).values()]);
  return F32_SPEC_IMPORTS.filter((line) => text.includes(`${line.split(" as ")[1]}.`));
}

function lawStatements(ir: IrModule): Map<string, LawStatement> {
  const statements = new Map<string, LawStatement>();
  for (const law of ir.laws) {
    const env = new Map(law.binders.map((b) => [b.name, b.name]));
    statements.set(law.shortName, {
      name: moduleName(law),
      binders: [
        ...(law.typeParams ?? []).map((name) => ({ name, type: "Type 0" })),
        ...law.binders.map((b) => ({ name: b.name, type: anttType(b.type, true) })),
      ],
      hypotheses: [...(law.limits ?? []), ...law.hypotheses].map((h) => emitAnttProp(h, ir, env)),
      conclusion: emitAnttProp(law.conclusion, ir, env),
    });
  }
  return statements;
}

function emitWitnessFn(plan: WitnessLawPlan, ir: IrModule): string {
  const lines: string[] = [];
  lines.push("#[total]");
  if (plan.mode === "executable" && plan.bodyExpr && plan.returnType) {
    const needsLt =
      !ir.ownedMode && hasBorrowedType(plan.returnType) && plan.params.some((p) => hasBorrowedType(p.type));
    const lt = needsLt ? "a" : null;
    const ltDecl = lt ? "<'a>" : "";
    const retRust = rustReturnType(plan.returnType, ir.ownedMode, lt);
    const paramList = plan.params
      .map((p) => `${p.rustName}: ${rustParamType(p.type, ir.ownedMode, lt)}`)
      .join(", ");
    const env = new Map<string, string>();
    for (const p of plan.params) {
      env.set(p.name, paramModelRef(p.rustName, p.type, ir.ownedMode));
    }
    const concl = plan.law.conclusion as Extract<IrProp, { kind: "Eq" }>;
    const rhsStr = emitAnttExpr(concl.rhs, ir, env, true);
    const resRef = returnModelRef(plan.returnType, ir.ownedMode);
    lines.push(`pub fn ${plan.rustName}${ltDecl}(${paramList}) -> ${retRust}`);
    lines.push(`    ensures ${clauseName(plan.law)} { (${resRef} ≡ ${rhsStr}) }`);
    lines.push("{");
    const bodyEnvRenames = new Map(plan.params.map((p) => [p.name, p.rustName]));
    const renamedBody = renameExprVars(plan.bodyExpr, bodyEnvRenames);
    const ctx: RustCtx = {
      ir,
      clones: treeClones(ir, plan.params, renamedBody),
      borrowed: new Set(
        plan.params
          .filter((p) => p.type.kind === "String")
          .map((p) => p.rustName),
      ),
    };
    lines.push(`    ${emitRustExpr(renamedBody, ctx, 4, plan.returnType.kind === "String" ? "string" : "borrow")}`);
    lines.push("}");
    return lines.join("\n");
  }

  const env = new Map<string, string>();
  for (const b of plan.law.binders) env.set(b.name, b.name);
  const quantPrefix = [
    ...(plan.law.typeParams ?? []).map((p) => `(${p} : Type 0) → `),
    ...plan.law.binders.map((b) => `(${b.name} : ${anttType(b.type, true)}) → `),
  ].join("");
  const hyps = [...(plan.law.limits ?? []), ...plan.law.hypotheses].map((h) => emitAnttProp(h, ir, env));
  const concl = emitAnttProp(plan.law.conclusion, ir, env);
  const prop = hyps.length === 0 ? concl : `${hyps.join(" → ")} → ${concl}`;
  lines.push(`pub fn ${plan.rustName}()`);
  lines.push(`    ensures ${clauseName(plan.law)} { ${quantPrefix}${prop} }`);
  lines.push("{}");
  return lines.join("\n");
}

function mentionsVar(e: IrExpr, name: string): boolean {
  switch (e.kind) {
    case "Var":
      return e.name === name;
    case "SomeLit":
      return mentionsVar(e.value, name);
    case "ListCons":
      return mentionsVar(e.head, name) || mentionsVar(e.tail, name);
    case "ListLit":
      return e.items.some((x) => mentionsVar(x, name));
    case "Ctor":
    case "Prim":
    case "Call":
      return e.args.some((x) => mentionsVar(x, name));
    case "If":
      return mentionsVar(e.cond, name) || mentionsVar(e.thenBranch, name) || mentionsVar(e.elseBranch, name);
    case "Let":
      return e.bindings.some((b) => mentionsVar(b.value, name)) || mentionsVar(e.body, name);
    case "Match":
      return mentionsVar(e.scrutinee, name) || e.arms.some((a) => mentionsVar(a.body, name));
    default:
      return false;
  }
}

function renameExprVars(e: IrExpr, map: Map<string, string>): IrExpr {
  switch (e.kind) {
    case "Var":
      return { kind: "Var", name: map.get(e.name) ?? e.name };
    case "SomeLit":
      return { kind: "SomeLit", value: renameExprVars(e.value, map) };
    case "ListNil":
      return e;
    case "ListCons":
      return { ...e, head: renameExprVars(e.head, map), tail: renameExprVars(e.tail, map) };
    case "ListLit":
      return { kind: "ListLit", items: e.items.map((x) => renameExprVars(x, map)) };
    case "Ctor":
      return { ...e, args: e.args.map((x) => renameExprVars(x, map)) };
    case "Prim":
      return { ...e, args: e.args.map((x) => renameExprVars(x, map)) };
    case "Call":
      return { ...e, args: e.args.map((x) => renameExprVars(x, map)) };
    case "If":
      return {
        ...e,
        cond: renameExprVars(e.cond, map),
        thenBranch: renameExprVars(e.thenBranch, map),
        elseBranch: renameExprVars(e.elseBranch, map),
      };
    case "Let": {
      const nextMap = new Map(map);
      const bindings: { name: string; value: IrExpr; type?: IrType }[] = [];
      for (const b of e.bindings) {
        const value = renameExprVars(b.value, nextMap);
        const free = new Set([...nextMap.entries()].filter(([k]) => k !== b.name).map(([, v]) => v));
        const name = free.has(b.name) ? new Names([...free, ...nextMap.keys()]).claim(b.name) : b.name;
        nextMap.set(b.name, name);
        bindings.push({ ...b, name, value });
      }
      return { kind: "Let", bindings, body: renameExprVars(e.body, nextMap) };
    }
    case "Match": {
      const renamePat = (pat: IrPattern): { pattern: IrPattern; armMap: Map<string, string> } => {
        const armMap = new Map(map);
        const claim = (orig: string, exclude: ReadonlySet<string>, taken: Set<string>) => {
          const free = new Set([...map.entries()].filter(([k]) => !exclude.has(k)).map(([, v]) => v));
          const fresh = free.has(orig) || taken.has(orig)
            ? new Names([...free, ...map.keys(), ...taken]).claim(orig)
            : orig;
          taken.add(fresh);
          armMap.set(orig, fresh);
          return fresh;
        };
        const taken = new Set<string>();
        switch (pat.kind) {
          case "Wildcard":
            return { pattern: pat.bind ? { kind: "Wildcard", bind: claim(pat.bind, new Set([pat.bind]), taken) } : pat, armMap };
          case "Some":
            return { pattern: { kind: "Some", bind: claim(pat.bind, new Set([pat.bind]), taken) }, armMap };
          case "NatSucc":
            return { pattern: { kind: "NatSucc", bind: claim(pat.bind, new Set([pat.bind]), taken) }, armMap };
          case "ListCons": {
            const ex = new Set([pat.head, pat.tail]);
            return { pattern: { kind: "ListCons", head: claim(pat.head, ex, taken), tail: claim(pat.tail, ex, taken) }, armMap };
          }
          case "Ctor": {
            const ex = new Set(pat.binds);
            return { pattern: { ...pat, binds: pat.binds.map((b) => claim(b, ex, taken)) }, armMap };
          }
          default:
            return { pattern: pat, armMap };
        }
      };
      return {
        kind: "Match",
        scrutinee: renameExprVars(e.scrutinee, map),
        arms: e.arms.map((a) => {
          const { pattern, armMap } = renamePat(a.pattern);
          return { pattern, body: renameExprVars(a.body, armMap) };
        }),
      };
    }
    default:
      return e;
  }
}

// That a derived clone equals its original rests on the same for each field,
// which leads nowhere if the types contain each other. So write it out.
function cloneImpl(adt: IrAdt, ir: IrModule, flat?: FlatArrays): string[] {
  const tps = adt.typeParams ?? [];
  const tyParams = tps.length ? `<${tps.join(", ")}>` : "";
  const implParams = tps.length ? `<${tps.map((p) => `${p}: Clone`).join(", ")}>` : "";
  const arms = adt.ctors.map((c) => {
    const names = c.fields.map((_, n) => `x${n}`);
    const copies = c.fields.map((f, n) =>
      f.type.kind === "Adt" && childField(adt, f, ir.trees) ? `Box::new(${f.type.name}::clone(x${n}))` : `x${n}.clone()`);
    const of = (parts: readonly string[]) => adt.kind === "struct"
      ? `${adt.shortName} { ${c.fields.map((f, n) => `${f.rustName}: ${parts[n]}`).join(", ")} }`
      : `${adt.shortName}::${c.shortName}${parts.length ? `(${parts.join(", ")})` : ""}`;
    return `            ${of(names)} => ${of(copies)},`;
  });
  if (flat && (flat.has(adt.shortName) || flat.isCells(adt.shortName))) {
    arms.push(`            ${adt.shortName}::Flat(x0) => ${adt.shortName}::Flat(x0.clone()),`);
  }
  return [
    `impl${implParams} Clone for ${adt.shortName}${tyParams} {`, "    ghost { from Rattle.core.specs.Traits.Clone use always };",
    "    ghost is_clone = { λ it clone. clone ≡ it };", "    ghost exact = { always };", "", "    #[total]",
    `    fn clone(&self) -> ${adt.shortName}${tyParams} {`, "        match self {", ...arms, "        }", "    }", "}",
  ];
}

// A derived clone states a relation on fields/variants instead of direct
// equality. Write an exact `impl Clone` (`clone ≡ it`, `exact = always`) when:
//  - the type belongs to a mutually recursive cycle (derived exactness loops),
//  - a non-recursive owned monomorphic ADT is cloned (a caller needs equality
//    of the whole value rather than a fieldwise relation), or
//  - an owned monomorphic ADT is cloned in or passed to a lexicographic
//    recursive function (whose `-calls` termination goal needs `clone.result ≡ orig`).
// Close transitively over owned monomorphic ADT fields so each written `clone`
// proves `clone ≡ it` directly from exact clones of its fields.
function exactClones(
  ir: IrModule,
  defClones?: ReadonlyMap<string, ReturnType<typeof treeClones>>,
): ReadonlySet<string> {
  const exact = new Set<string>(ir.trees?.cycles.keys() ?? []);
  if (!ir.structural || !ir.trees) return exact;
  const canWrite = (name: string): IrAdt | undefined => {
    const adt = ir.adtByName.get(name);
    if (!adt || adt.empty || adt.typeParams?.length || !ir.trees!.owned.has(name)) return;
    return adt;
  };
  const add = (name: string): void => {
    if (exact.has(name)) return;
    const adt = canWrite(name);
    if (!adt) return;
    exact.add(name);
    for (const ctor of adt.ctors) {
      for (const f of ctor.fields) {
        for (const dep of adtsInType(f.type)) add(dep);
      }
    }
  };
  for (const name of [...exact]) {
    const adt = ir.adtByName.get(name);
    if (!adt || adt.empty || adt.typeParams?.length) continue;
    for (const ctor of adt.ctors) {
      for (const f of ctor.fields) {
        for (const dep of adtsInType(f.type)) {
          if (!ir.trees.sizes.has(dep)) add(dep);
        }
      }
    }
  }
  for (const def of ir.defs) {
    const clones = defClones?.get(def.shortName) ?? treeClones(ir, def.params, def.body);
    if (!clones?.size) continue;
    const lex = def.decreasing === "lexicographic";
    for (const [, ty] of clones) {
      if (ty?.kind !== "Adt") continue;
      if (lex || !ir.trees.sizes.has(ty.name)) add(ty.name);
    }
    if (!lex) {
      mentions(def.body, (e) => {
        if (e.kind !== "Call" || ir.defByName.get(e.fn)?.decreasing !== "lexicographic") return false;
        mentions(e.args, (arg) => {
          const ty = clones.get(arg);
          if (ty?.kind === "Adt") add(ty.name);
          return false;
        });
        return false;
      });
    }
  }
  return exact;
}

function emitAdtRust(adt: IrAdt, ir: IrModule, exactClone: boolean, { flat, sharedTrees }: WasmKernel): string {
  const lines: string[] = [];
  const tps = adt.typeParams ?? [];
  const tyParams = tps.length ? `<${tps.join(", ")}>` : "";
  const implParams = tps.length ? `<${tps.map((p) => `${p}: Model`).join(", ")}>` : "";
  const specVal = tps.length ? `specs.${adt.shortName} ${tps.map((p) => `${p}::Value`).join(" ")}` : `specs.${adt.shortName}`;
  // Bend may drop any value; Rattle asks each type to say so.
  const drop = ir.structural ? ", Drop" : "";
  // A recursive drop ends because the value is finite; its size says so.
  const total = ir.structural && ir.trees?.sizes.has(adt.shortName) ? "\n#[total]" : "";
  if (adt.empty) {
    return `#[derive(Clone, Copy)]
pub struct ${adt.shortName} {
    pub never: Infallible,
}

impl Model for ${adt.shortName} {
    ghost Value = { specs.${adt.shortName} };
    ghost ${adt.shortName} = { λ never. specs.${adt.ctors[0]!.shortName} };
}`;
  }
  const derive = exactClone ? `#[derive(Drop)]${total}` : (ir.trees?.owned.has(adt.shortName) || tps.length > 0) ? `#[derive(Clone${drop})]${total}` : "#[derive(Clone, Copy)]";
  if (adt.kind === "enum") {
    lines.push(derive);
    lines.push(`pub enum ${adt.shortName}${tyParams} {`);
    for (const c of adt.ctors) {
      if (c.fields.length === 0) {
        lines.push(`    ${c.shortName},`);
      } else {
        const edge = sharedTrees?.has(adt.shortName) ? "::std::rc::Rc" : "Box";
        const tys = c.fields.map(f =>
          childField(adt, f, ir.trees) ? `${edge}<${rustValueType(f.type, false)}>` : rustValueType(f.type, false),
        ).join(", ");
        lines.push(`    ${c.shortName}(${tys}),`);
      }
    }
    const item = flat?.has(adt.shortName) ? rustValueType(adt.ctors[0]!.fields[0]!.type, false) : undefined;
    const block = flat?.isCells(adt.shortName) ? rustValueType(flat.cellBlock()!, false) : undefined;
    if (item) lines.push(`    Flat(Vec<${item}>),`);
    if (block) lines.push(`    Flat(Vec<${block}>),`);
    lines.push("}");
    lines.push("");
    lines.push(`impl${implParams} Model for ${adt.shortName}${tyParams} {`);
    lines.push(`    ghost Value = { ${specVal} };`);
    for (const c of adt.ctors) {
      if (c.fields.length === 0) {
        lines.push(`    ghost ${c.shortName} = { specs.${c.shortName} };`);
      } else {
        const params = c.fields.map((f) => f.rustName).join(" ");
        lines.push(`    ghost ${c.shortName} = { λ ${params}. specs.${c.shortName} ${params} };`);
      }
    }
    if (adt.any) lines.push(`    ghost any = { specs.${adt.anyName} };`);
    lines.push("}");
    if (exactClone) lines.push("", ...cloneImpl(adt, ir, flat));
    if (flat && item) lines.push("", flat.operations(adt, item));
    if (flat && block) lines.push("", flat.cellOps(adt, block));
    return lines.join("\n");
  }

  const ctor = adt.ctors[0]!;
  lines.push(derive);
  lines.push(`pub struct ${adt.shortName}${tyParams} {`);
  for (const f of ctor.fields) {
    lines.push(`    pub ${f.rustName}: ${rustValueType(f.type, false)},`);
  }
  lines.push("}");
  lines.push("");
  lines.push(`impl${implParams} Model for ${adt.shortName}${tyParams} {`);
  lines.push(`    ghost Value = { ${specVal} };`);
  const lambdaParams = ctor.fields.map((f) => f.rustName).join(" ");
  lines.push(
    `    ghost ${adt.shortName} = { λ ${lambdaParams}. specs.${ctor.shortName} ${lambdaParams} };`,
  );
  lines.push("}");
  if (exactClone) lines.push("", ...cloneImpl(adt, ir, flat));
  return lines.join("\n");
}

const isNonzero = (e: IrExpr | undefined) => e?.kind === "U32Lit" && e.value !== 0;

function usesNatAdd(e: IrExpr): boolean {
  switch (e.kind) {
    case "Prim":
      return e.op === "Nat.add" || e.args.some(usesNatAdd);
    case "SomeLit":
      return usesNatAdd(e.value);
    case "ListCons":
      return usesNatAdd(e.head) || usesNatAdd(e.tail);
    case "ListLit":
      return e.items.some(usesNatAdd);
    case "Ctor":
    case "Call":
      return e.args.some(usesNatAdd);
    case "If":
      return usesNatAdd(e.cond) || usesNatAdd(e.thenBranch) || usesNatAdd(e.elseBranch);
    case "Let":
      return e.bindings.some((b) => usesNatAdd(b.value)) || usesNatAdd(e.body);
    case "Match":
      return usesNatAdd(e.scrutinee) || e.arms.some((a) => usesNatAdd(a.body));
    default:
      return false;
  }
}

function listGetHelper(elem: IrType | undefined, owned: boolean): string {
  if (!elem) throw new Error("List.get without element type");
  switch (elem.kind) {
    case "Nat":
      return "rt_list_get_nat";
    case "Bool":
      return "rt_list_get_bool";
    case "String":
      return owned ? "rt_list_get_string" : "rt_list_get_str";
    case "Adt":
      return `rt_list_get_${toSnakeIdent(elem.name)}`;
    default:
      throw new Error(`Unsupported List.get element type: ${elem.kind}`);
  }
}

function listGetRustName(key: string, owned: boolean): string {
  if (key === "Nat") return "rt_list_get_nat";
  if (key === "Bool") return "rt_list_get_bool";
  if (key === "String") return owned ? "rt_list_get_string" : "rt_list_get_str";
  if (key.startsWith("Adt:")) return `rt_list_get_${toSnakeIdent(key.slice(4))}`;
  throw new Error(`Unknown List.get element key: ${key}`);
}

function emitListGetHelpers(ir: IrModule): string[] {
  const lines: string[] = [];
  for (const key of ir.listGetElems) {
    let rustName: string;
    let paramType: string;
    let returnType: string;
    let someExpr: string;
    if (key === "Nat") {
      rustName = "rt_list_get_nat";
      paramType = "&[u64]";
      returnType = "Option<u64>";
      someExpr = "Some(xs[i as usize])";
    } else if (key === "Bool") {
      rustName = "rt_list_get_bool";
      paramType = "&[bool]";
      returnType = "Option<bool>";
      someExpr = "Some(xs[i as usize])";
    } else if (key === "String" && ir.ownedMode) {
      rustName = "rt_list_get_string";
      paramType = "&[String]";
      returnType = "Option<String>";
      someExpr = "Some(xs[i as usize].clone())";
    } else if (key === "String") {
      rustName = "rt_list_get_str";
      paramType = "&[&str]";
      returnType = "Option<&str>";
      someExpr = "Some(xs[i as usize])";
    } else if (key.startsWith("Adt:")) {
      const adtName = key.slice(4);
      rustName = `rt_list_get_${toSnakeIdent(adtName)}`;
      paramType = `&[${adtName}]`;
      returnType = `Option<${adtName}>`;
      someExpr = "Some(xs[i as usize])";
    } else {
      throw new Error(`Unknown List.get element key: ${key}`);
    }
    const lt = key === "String" && !ir.ownedMode ? "<'a>" : "";
    const param = key === "String" && !ir.ownedMode ? "&'a [&'a str]" : paramType;
    const ret = key === "String" && !ir.ownedMode ? "Option<&'a str>" : returnType;
    lines.push("#[total]");
    lines.push(`pub fn ${rustName}${lt}(xs: ${param}, i: u64) -> ${ret}`);
    lines.push("    ensures { result ≡ get_elem? xs.now i }");
    lines.push("{");
    lines.push("    if i < xs.len() as u64 {");
    lines.push(`        ${someExpr}`);
    lines.push("    } else {");
    lines.push("        None");
    lines.push("    }");
    lines.push("}");
    lines.push("");
  }
  return lines;
}

/** What the kernel of the WebAssembly crate has and the one for Rattle does not. */
export interface WasmKernel {
  readonly flat?: FlatArrays;
  readonly bangs?: boolean;
  readonly loops?: boolean;
  readonly sharedTrees?: ReadonlySet<string>;
}

function emitKernelRt(ir: IrModule, plan: LawPlanningResult, { conditions }: Pick<SpecPlan, "conditions">, options: WasmKernel = {}): string {
  const { flat, bangs, loops, sharedTrees } = options;
  const lines: string[] = [];
  if (ir.adts.some((a) => a.empty)) lines.push("use core::convert::Infallible;");
  if (ir.adts.length > 0) lines.push("use core::marker::Model;");
  if (usesF32(ir)) lines.push(...F32_KERNEL_IMPORTS);
  if (lines.length > 0) lines.push("");
  const models = ir.structural && plan.witnesses.length ? lawModels(ir) : [];
  if (models.length) lines.push(...models.map((line) => `ghost { ${line} };`), "");

  if (ir.listGetElems.size > 0) {
    lines.push("ghost { from native.List use get_elem? };");
    lines.push("");
  }

  const defClones = new Map(ir.defs.map((d) => [d.shortName, treeClones(ir, d.params, d.body)]));
  const exact = exactClones(ir, defClones);
  for (const adt of ir.adts) {
    // Rattle still needs its exact clone proof. Derived Clone for the
    // executable shares each immutable edge instead of rebuilding the tree.
    lines.push(emitAdtRust(adt, ir, exact.has(adt.shortName) && !sharedTrees?.has(adt.shortName), options));
    lines.push("");
  }

  if (ir.usesListLastStr) {
    lines.push("#[total]");
    lines.push("pub fn rt_list_last_str<'a>(xs: &'a [&'a str]) -> Option<&'a str>");
    lines.push(
      "    ensures { specs.opt_str_now result ≡ specs.list_last_str (specs.deref_strs xs.now) }",
    );
    lines.push("{");
    lines.push("    if xs.len() == 0 {");
    lines.push("        None");
    lines.push("    } else {");
    lines.push("        Some(xs[xs.len() - 1])");
    lines.push("    }");
    lines.push("}");
    lines.push("");
  }

  if (ir.usesListContainsStr) {
    lines.push("#[total]");
    lines.push("pub fn rt_list_contains_str(xs: &[&str], target: &str) -> bool");
    lines.push(
      "    ensures { result ≡ specs.list_contains_str (specs.deref_strs xs.now) target.now }",
    );
    lines.push("{");
    lines.push("    xs.contains(&target)");
    lines.push("}");
    lines.push("");
  }

  lines.push(...emitListGetHelpers(ir));
  if (collectUsedPrims(ir).has("F32.bits")) lines.push(floatBits(ir.support!.bits).rust);

  const cloneParams = new Map<string, Set<string>>();
  for (const d of ir.defs) {
    const needed = new Set<string>();
    if (d.typeParams?.length) {
      for (const [, ty] of defClones.get(d.shortName) ?? []) {
        if (ty) typeVarsInType(ty, needed);
        else for (const tp of d.typeParams) needed.add(tp);
      }
    }
    cloneParams.set(d.shortName, needed);
  }
  for (let changed = true; changed;) {
    changed = false;
    for (const d of ir.defs) {
      if (!d.typeParams?.length) continue;
      const needed = cloneParams.get(d.shortName)!;
      mentions(d.body, (e) => {
        if (e.kind === "Call" && e.typeArgs?.length) {
          const callee = ir.defByName.get(e.fn);
          const calleeNeeds = callee && cloneParams.get(callee.shortName);
          if (callee?.typeParams && calleeNeeds?.size) {
            callee.typeParams.forEach((tp, i) => {
              if (!calleeNeeds.has(tp)) return;
              for (const v of typeVarsInType(e.typeArgs![i]!)) {
                if (!needed.has(v)) {
                  needed.add(v);
                  changed = true;
                }
              }
            });
          }
        }
        return false;
      });
    }
  }

  for (const def of ir.defs) {
    const owned = ir.ownedMode;
    const needsLt =
      !owned && hasBorrowedType(def.returnType) && def.params.some((p) => hasBorrowedType(p.type));
    const lt = needsLt ? "a" : null;
    const tps = def.typeParams ?? [];
    const tpBounds = tps.map((p) => cloneParams.get(def.shortName)?.has(p) ? `${p}: Clone` : p);
    const generics = [...(lt ? [`'${lt}`] : []), ...tpBounds];
    const ltDecl = generics.length ? `<${generics.join(", ")}>` : "";
    const retRust = rustReturnType(def.returnType, owned, lt);
    const useLoop = Boolean(loops)
      && !hasBorrowedType(def.returnType)
      && !def.params.some((p) => hasBorrowedType(p.type))
      && (!flat || flat.body(def, "X") === "X")
      && hasTailSelfCall(def.body, def.shortName, Boolean(bangs));
    let tail: TailLoop | undefined;
    if (useLoop) {
      const used = new Set(def.params.map((p) => p.rustName));
      exprBinders(def.body, used);
      const fresh = new Names(used);
      tail = {
        fn: def.shortName,
        params: def.params.map((_, i) => fresh.claim(`b2r_loop${i}`)),
        temps: def.params.map((_, i) => fresh.claim(`b2r_next${i}`)),
      };
    }
    const paramList = def.params
      .map((p, i) => `${tail ? `mut ${tail.params[i]}` : p.rustName}: ${rustParamType(p.type, owned, lt)}`)
      .join(", ");

    if (def.literal !== undefined) lines.push(`// ${def.literal}`);
    lines.push("#[total]");
    lines.push(`${def.literal === undefined ? "pub " : ""}fn ${def.rustName}${ltDecl}(${paramList}) -> ${retRust}`);

    const resRef = returnModelRef(def.returnType, owned);
    const specArgs = [...tps.map((p) => `${p}::Value`), ...def.params.map((p) => `(${paramModelRef(p.rustName, p.type, owned)})`)];
    const specCall =
      specArgs.length === 0
        ? `specs.${def.anttName}`
        : `specs.${def.anttName} ${specArgs.join(" ")}`;
    const condition = conditions.get(def.shortName);
    if (condition) {
      lines.push(`    requires fits { ${specCall.replace(`specs.${def.anttName}`, `specs.${condition.anttName}`)} ≡ true }`);
    } else if (!ir.structural && def.returnType.kind === "Nat" && usesNatAdd(def.body)) {
      lines.push(`    requires { ${specCall} < 2 ^ 64 }`);
    }
    lines.push(`    ensures def_eq { ${resRef} ≡ ${specCall} }`);

    const attached = plan.directByDef.get(def.shortName) ?? [];
    for (const att of attached) {
      lines.push(emitDirectEnsuresClause(att, ir));
    }

    lines.push("{");
    const clones = defClones.get(def.shortName);
    const shared = !ir.structural && copiedArray(ir, clones);
    if (shared) throw new Bend2RattleUnsupportedError(def.shortName, `${shared} holds an array and is used twice, so each use would see what the other writes`);
    const ctx: RustCtx = {
      ir,
      clones,
      flat,
      sharedTrees,
      bangs,
      textSlices: new Set(def.params.filter(p => owned && p.type.kind === "List" && p.type.inner.kind === "String")
        .map(p => p.rustName)),
      borrowed: new Set(
        def.params
          .filter(
            (p) =>
              p.type.kind === "String" ||
              (p.type.kind === "Maybe" && p.type.inner.kind === "String" && !owned),
          )
          .map((p) => p.rustName),
      ),
    };
    const wantOwned =
      def.returnType.kind === "String" ||
      (def.returnType.kind === "Maybe" && def.returnType.inner.kind === "String");
    const ownership = def.returnType.kind === "List" ? "list" : wantOwned ? "string" : "borrow";
    const append = appendLoop(ir, def, sharedTrees);
    if (append) {
      lines.push(append);
    } else if (tail) {
      const body = bare(emitRustExpr(def.body, ctx, 8, ownership, tail), ir);
      const bind = def.params.map((p, i) => `        let ${p.rustName} = ${tail.params[i]};`);
      lines.push("    loop {", ...bind, `        return ${body};`, "    }");
    } else {
      const body = bare(emitRustExpr(def.body, ctx, 4, ownership), ir);
      lines.push(`    ${flat ? flat.body(def, body) : body}`);
    }
    lines.push("}");
    lines.push("");
  }

  for (const witness of plan.witnesses) {
    lines.push(emitWitnessFn(witness, ir));
    lines.push("");
  }

  return `${lines.join("\n").trimEnd()}\n`;
}

function emitInvariantsAntt(ir: IrModule, crateName: string): string {
  const lines: string[] = [];
  lines.push("from RattleGenerated.Prelude use ThisTarget");
  lines.push("mod invariants {𝓁} ⦃this_target : ThisTarget⦄ where");
  lines.push(`use Rattle.${crateName}.crate.given {𝓁} as given`);
  if (ir.trees || ir.defs.some((d) => d.decreasing === "lexicographic")) lines.push(`use Rattle.${crateName}.specs as specs`);
  lines.push("from native.List use length");
  if (ir.structural) lines.push("from RattleGenerated.Prelude use ℕ", "from RattleOwnership.References use RefValue");
  lines.push("");
  if (ir.structural) {
    const exact = exactClones(ir);
    for (const [name, size] of ir.trees?.sizes ?? []) {
      const adt = ir.adtByName.get(name);
      const tps = adt?.typeParams ?? [];
      const tpSig = tps.length ? `${tps.map((p) => `(${p} : Type 0)`).join(" → ")} → ` : "";
      const tpArgs = tps.length ? ` ${tps.join(" ")}` : "";
      const specTy = tps.length ? `(specs.${name}${tpArgs})` : `specs.${name}`;
      lines.push(`abbrev pub kernel-${name}-impl-Drop-drop-size : ${tpSig}${specTy} → ℕ`);
      lines.push(`kernel-${name}-impl-Drop-drop-size${tpArgs} = specs.${size}${tpArgs}`);
      const clone = exact.has(name) ? `kernel-impl-Clone-for-${name}-clone` : `kernel-${name}-impl-Clone-clone`;
      lines.push(`abbrev pub ${clone}-size : ${tpSig}RefValue ${specTy} → ℕ`);
      lines.push(`${clone}-size${tpArgs} self = specs.${size}${tpArgs} self.now`);
      lines.push("");
    }
  }
  for (const def of ir.defs) {
    if (!def.recursive) continue;
    const tps = def.typeParams ?? [];
    const tpPrefix = tps.length ? `${tps.join(" ")} ` : "";
    const params = def.params.map((p) => p.rustName).join(" ");
    const first = def.params[typeof def.decreasing === "number" ? def.decreasing : 0]!;
    let measure: string;
    if (def.decreasing === "lexicographic") {
      measure = `specs.${def.anttName}-calls ${tpPrefix}${params}`;
    } else if (first.type.kind === "Nat") {
      measure = first.rustName;
    } else if (first.type.kind === "List") {
      measure = `length ${first.rustName}.now`;
    } else if (first.type.kind === "Adt" && ir.trees?.sizes.has(first.type.name)) {
      const sizeTps = first.type.typeArgs?.length ? `${first.type.typeArgs.map((a) => anttTypeAtom(a, true)).join(" ")} ` : "";
      measure = `specs.${ir.trees.sizes.get(first.type.name)} ${sizeTps}${first.rustName}`;
    } else {
      throw new Bend2RattleUnsupportedError(
        def.shortName,
        `recursion on ${first.type.kind} is outside the boot subset (recurse on Nat or List first parameters)`,
      );
    }
    lines.push(`abbrev pub kernel-${def.rustName}-size : given.kernel-${def.rustName}-size-type`);
    lines.push(`kernel-${def.rustName}-size ${tpPrefix}${params} = ${measure}`);
    lines.push("");
  }
  return `${lines.join("\n").trimEnd()}\n`;
}

/**
 * The kernel as the WebAssembly crate has it, before plainRust drops its contracts. It is not for
 * Rattle. No law is in it: JavaScript cannot call one.
 */
export function emitWasmKernel(ir: IrModule, options: WasmKernel): string {
  return emitKernelRt(ir, { directByDef: new Map(), witnesses: [], allPlans: [] }, { conditions: new Map() }, options);
}

export function emitRattleCrate(
  bundle: LoadedBendBundle,
  ir: IrModule,
  opts: EmitOptions,
): EmitOutput {
  if (!/^[a-z][a-z0-9_]*$/.test(opts.crateName)) {
    throw new Error(`Invalid Rattle crate name: ${opts.crateName}`);
  }
  // A separate file states every law about the specs. Each kernel function keeps
  // its def_eq contract, which ties the running code to those specs.
  const plan = opts.lawsSource === undefined
    ? planLaws(ir)
    : { directByDef: new Map<string, DirectLawAttachment[]>(), witnesses: [], allPlans: [] };
  const files: GeneratedFile[] = [];

  const isBinary = Boolean(opts.wireSource);
  const needsStd = isBinary || ir.ownedMode || Boolean(ir.trees);
  const buildBazel = isBinary
    ? `load("//bazel:rules.bzl", "rattle_binary")\n\nrattle_binary(\n    name = "${opts.crateName}",\n    deps = ["//library/std"],\n)\n`
    : `load("//bazel:rules.bzl", "rattle_library")\n\nrattle_library(\n    name = "${opts.crateName}",${needsStd ? '\n    deps = ["//library/std"],' : ""}\n)\n`;

  files.push({ relPath: "BUILD.bazel", content: buildBazel });
  const specs = specPlan(ir);
  files.push({ relPath: "specs/Lib.antt", content: emitSpecsLibAntt(ir, specs) });
  files.push({ relPath: "proofs/Lib.antt", content: emitProofsLibAntt(ir, opts.crateName, plan, specs, bundle.baseNames) });
  if (ir.defs.some((d) => d.recursive) || (ir.structural && ir.trees)) {
    files.push({
      relPath: "proofs/Invariants.antt",
      content: emitInvariantsAntt(ir, opts.crateName),
    });
  }
  files.push({ relPath: "src/kernel.rt", content: emitKernelRt(ir, plan, specs) });
  if (opts.lawsSource !== undefined) {
    const skippedMap = ir.skippedLaws?.length
      ? new Map(ir.skippedLaws.map((s) => [s.name, s.reason]))
      : undefined;
    files.push({
      relPath: "src/laws.rt",
      content: printLawsModule(opts.crateName, lawStatements(ir), opts.lawsSource, lawModels(ir), skippedMap),
    });
  }
  const lawsMod = opts.lawsSource === undefined ? "" : "mod laws;\n";

  if (isBinary && opts.wireSource) {
    files.push({
      relPath: "src/main.rt",
      content: `#![targets("x86_64-linux")]\n\nmod kernel;\n${lawsMod}mod wire;\n\n#[unconfined]\nfn main() -> u8 {\n    wire::run()\n}\n`,
    });
    files.push({ relPath: "src/wire.rt", content: opts.wireSource });
  } else {
    files.push({
      relPath: "src/lib.rt",
      content: `#![targets("x86_64-linux")]\n\npub mod kernel;\n${lawsMod && `pub ${lawsMod}`}`,
    });
  }

  const runtimePrimitivesUsed = Array.from(ir.listGetElems, key => listGetRustName(key, ir.ownedMode));
  if (ir.usesListLastStr) runtimePrimitivesUsed.push("rt_list_last_str");
  if (ir.usesListContainsStr) runtimePrimitivesUsed.push("rt_list_contains_str");

  // A module path and an effect name can collapse to the same constructor.
  const foreign = (ir.programs ?? []).flatMap((p) => p.requests.flatMap(({ ctor, action }) => {
    const d = bundle.book.tlds[action];
    return d?.$ === "Def" && d.i && !bundle.baseNames.has(action) ? [[ctor, stripPrefix(action, bundle.kernelNamespace)]] : [];
  }));
  const manifest: Bend2RattleManifest = {
    format: "bend2rattle-manifest-v1",
    crate_name: opts.crateName,
    compiler: {
      version: bundle.lock.version,
      revision: bundle.lock.revision,
      lock_sha256: bundle.lockSha256,
    },
    inputs: bundle.inputHashes,
    bend_proof_verified: bundle.proofVerified,
    assumptions: {
      nat_representation: "u64",
      nat_safe_upper_bound: MAX_SAFE_NAT.toString(),
      string_representation: "utf8_bytes_list_nat",
      list_representation: ir.ownedMode ? "borrowed_slice_owned_vec_results" : "borrowed_slice",
      owned_mode: ir.ownedMode,
      total_functions_stack_caveat:
        "A Rattle verdict permits stack overflow at any call. Heap exhaustion can also abort execution. Emission alone proves no target contracts.",
    },
    adts: ir.adts.map((a) => ({
      name: a.shortName,
      kind: a.kind,
      constructors: a.empty ? [] : a.ctors.map((c) => c.shortName),
      ...(ir.renamed?.has(a.shortName) && { bend_name: ir.renamed.get(a.shortName) }),
      ...(!a.empty && a.ctors.some((c) => ir.renamed?.has(c.shortName)) && {
        bend_constructors: a.ctors.map((c) => ir.renamed?.get(c.shortName) ?? stripPrefix(c.fullName, bundle.kernelNamespace)),
      }),
    })),
    runtime_defs: ir.defs.filter((d) => d.literal === undefined).map((d) => ({
      bend_name: d.shortName,
      rust_name: d.rustName,
      antt_name: d.anttName,
      attached_laws: (plan.directByDef.get(d.shortName) ?? []).map((l) => l.law.shortName),
    })),
    erased_type_defs: [...ir.erasedTypeDefs],
    specialized_defs: ir.specialized,
    ...(ir.uncalled && { uncalled_generic_defs: ir.uncalled }),
    runtime_primitives_used: runtimePrimitivesUsed,
    ...(foreign.length && { foreign_effects: Object.fromEntries(foreign) }),
    laws: opts.lawsSource !== undefined
      ? ir.laws.map((l) => ({
        name: l.shortName,
        placement: "laws_module" as const,
        rattle_fn: `laws::${moduleName(l)}`,
      }))
      : plan.allPlans.map((p) =>
      p.kind === "direct"
        ? {
            name: p.law.shortName,
            placement: "direct_ensures",
            rattle_fn: p.targetDef.rustName,
            clause_name: clauseName(p.law),
          }
        : {
            name: p.law.shortName,
            placement: p.mode === "executable" ? "executable_witness" : "pure_lemma_witness",
            rattle_fn: p.rustName,
            clause_name: clauseName(p.law),
          },
    ),
    ...(ir.skippedLaws?.length && { skipped_laws: ir.skippedLaws.map(({ name, reason }) => ({ name, reason })) }),
  };

  files.push({
    relPath: "bend2rattle.manifest.json",
    content: `${JSON.stringify(manifest, null, 2)}\n`,
  });

  files.sort((a, b) => a.relPath.localeCompare(b.relPath));
  return { files, manifest };
}

export { toSnakeIdent };
