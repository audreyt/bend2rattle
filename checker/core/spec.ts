// not Bend: b2r's TypeScript generator assembles the independently checked Bend proofs.
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { expr, parseSpecs, type Clause, type Expr, type Specs } from "../antt.ts";
import { Source, subst, TOO_LARGE, type Engine } from "../book.ts";
import { Catalog, message, type Function as CatalogFn } from "../catalog.ts";
import { file } from "../pins.ts";
import { arms, bind, cases, ctor, obligation, possible, select } from "../clauses.ts";
import { links } from "../contracts.ts";
import { crateName } from "../crate.ts";
import { SQUARE_LEMMA, squareProof } from "../f32_square.ts";
import { infer } from "../primitives.ts";
import { Reader, readingMasks } from "../reader.ts";
import { reject } from "../source.ts";
import { NaNPayload, table } from "../tables.ts";
import { args as typeArgs, root as typeRoot } from "../types.ts";
import {
  bendList,
  collectDatas,
  collectDefs,
  collectElimScrutineeNames,
  collectTreeNames,
  containerTypes,
  emitTrieHelper,
  emitWholeFileProofs,
  FallbackReason,
  findLargeNumeral,
  hasEl,
  isLawLimitHelper,
  isStrHelperDef,
  MAX_CORE_SPEC_BYTES,
  parseSpecFile,
  peelPa,
  quote,
  renderArmsAst,
  renderTree,
  RULE,
  signatureTypes,
  stripLeadingImportBase,
  treeHasSucApp,
  U64_LIMIT,
  unwindLhs,
  type DataAst,
  type DefAst,
  type SpecFileAst,
  type Tree,
  unreadName,
  splitCommas,
} from "./spec_common.ts";
import { FREE, LOW, ofType, rangeProofs, typed, WHOLE, wide, widthOf, type Range } from "./ranges.ts";
import { Guards } from "./guard_proofs.ts";
import { mixedNat, predecessor } from "./spec_calls.ts";
import { cellCases, cellDispatch, cellMeaning, cellProofs, cellTable, indexedCells } from "./spec_cells.ts";
import { indexedTransition, transitionCases, transitionFields, transitionProofs, transitionTable } from "./spec_transition.ts";
import { cycleField, cycleGuard, cycleMeaning, cycleTable, cycleVariants, fieldCycle, type FieldCycle } from "./spec_cycle.ts";
import { fixedSpine, spineFields, spineMeaning, spineSignature, spineTable, spineVariants, type FixedSpine } from "./spec_fixed_spine.ts";
import { natSpine, rowGuards, rowMeaning, rowSignature, rowTable } from "./spec_nat_spine.ts";
import { binaryTree, treeField, treeGuard, treeMeaning, treeSignature, treeTable, type BinaryTree } from "./spec_binary_tree.ts";
import { indexedMaybe, indexedMaybeMeaning, indexedMaybeSignature, indexedMaybeTable, type IndexedMaybe } from "./spec_indexed_maybe.ts";
import { kernelProofs } from "./kernel_items.ts";
import { specTypeScope } from "./spec_type_scope.ts";
import { cycleConstructor, cycleModels } from "./spec_cycles.ts";
import { segment, segmentCoverage, segmentProofs, verifiedSegment } from "./spec_segments.ts";
import { binaryGuard, GUARD_LEMMAS, natArithmetic, type GuardExpr } from "./spec_guards.ts";
import { binaryResult, smallChoices } from "./spec_numbers.ts";
import { callbackGuardSplit, phantomInput, type PhantomInput } from "./spec_phantom.ts";
import { boundedBoolCall } from "./law_instances.ts";
import { recursiveProduct } from "./spec_product.ts";
import { LiteralProofs, rewriteLiterals } from "./spec_literals.ts";
import { CaseHelpers, type CharMiss } from "./spec_char_patterns.ts";
import { poolLink, u32Pool } from "./spec_list.ts";
import { caseBinders, decodedArguments, insideTilde, substVar, type Callee } from "./decoded.ts";
import { wordColumns } from "./spec_word_columns.ts";
import { uniformBool } from "./spec_uniform.ts";
import { natTable, suffixProofs, tableMeaning, wordTable, wordTableProof, type NatTable } from "./spec_tables.ts";
import { bindWideAdds } from "./wide_parts.ts";
import { F32_FILE_PROOF, F32_LEMMAS, F32_TYPE, F32Spec, f32Calls, f32Literal, f32Ranges, productDispatch, TAKEN_APART } from "./f32.ts";

export interface CoreSpecResult {
  readonly wholeFileChecked: boolean;
  readonly checked: string[];
  readonly fallback: { name: string; reason: string }[];
  readonly outside: { name: string; reason: string }[];
  readonly errors: { name: string; reason: string }[];
  readonly equations?: number;
  readonly proofFile?: string;
  readonly component?: readonly string[];
}

export interface CoreSpecPreloaded {
  readonly read: (p: string) => string;
  readonly manifest: string;
  readonly rows: ReturnType<typeof links>;
  readonly specText: string;
  readonly spec: Specs;
  readonly source: Source;
  readonly catalog: Catalog;
}

const CORE_DIR = import.meta.dir;

const ARITH_OPERATORS: Record<string, [string, string]> = {
  "+": ["Nat.add", "B.bin_add"],
  "-": ["Nat.sub", "B.bin_sub"],
  "*": ["Nat.mul", "B.bin_mul"],
  "/": ["Nat.div", "B.bin_div"],
  "%": ["Nat.mod", "B.bin_mod"],
  "^": ["Nat.pow", "B.bin_pow"],
};

const BOOL_OPERATORS: Record<string, string> = {
  "&&": "Bool.and",
  "||": "Bool.or",
};

const OPERATORS: Record<string, [string, string, string]> = {
  "+": ["Nat.add", "Num", "Num"],
  "-": ["Nat.sub", "Num", "Num"],
  "*": ["Nat.mul", "Num", "Num"],
  "/": ["Nat.div", "Num", "Num"],
  "%": ["Nat.mod", "Num", "Num"],
  "^": ["Nat.pow", "Num", "Num"],
  "&&": ["Bool.and", "Boo", "Boo"],
  "||": ["Bool.or", "Boo", "Boo"],
};

const PRIM_CMP_FUNCTIONS: Record<string, [string, string]> = {
  leb: ["Nat.is_le", "B.bin_is_le"],
  ltb: ["Nat.is_lt", "B.bin_is_lt"],
  eqb: ["Nat.is_eq", "B.bin_is_eq"],
};

const PRIM_BIN_FUNCTIONS: Record<string, [string | null, string]> = {
  min: ["Nat.min", "B.bin_min"],
  max: ["Nat.max", "B.bin_max"],
  bit_and: [null, "B.bin_and"],
  bit_or: [null, "B.bin_or"],
  bit_xor: [null, "B.bin_xor"],
};

const PRIM_FUNCTIONS: Record<string, [string, string[], string]> = {
  not: ["Bool.not", ["Boo"], "Boo"],
};

// ---------------------------------------------------------------------------
// In-memory Bend equation discovery (untrusted hints; Bend checks everything).
// ---------------------------------------------------------------------------

interface BackLaw {
  readonly cycleArg?: { readonly name: string; readonly type: string; readonly ctor: string };
  law: string;
  anttName: string;
  suffix: string;
  variables: string[];
  binders: { name: string; type: string; erased: boolean }[];
  callee: string;
  patterns: string[];
  right: string;
  left: string;
  resultType: string;
  body: string;
  rawText: string;
}

function parseEmittedLaws(text: string, anttName: string): BackLaw[] {
  const out: BackLaw[] = [];
  const forCase = caseBinders(text);
  for (const block of text.split(/\n(?=law )/)) {
    const trimmed = block.trim();
    if (!trimmed.startsWith("law back_")) continue;
    const lines = trimmed.split("\n");
    const hm = /^law (back_\w+):$/.exec(lines[0]!.trim());
    if (!hm) continue;
    const law = hm[1]!;
    const suffix = law.slice(5 + anttName.length + 1);
    const params: BackLaw["binders"] = [];
    let claimLine = "";
    let defStart = -1;
    for (let i = 1; i < lines.length; i++) {
      const l = lines[i]!;
      const fm = /^  for ([-+]?)(\w+): (.*)$/.exec(l);
      if (fm) params.push({ name: fm[2]!, type: fm[3]!.trim(), erased: fm[1] === "-" });
      else if (l.startsWith("  {") && !claimLine) claimLine = l.trim();
      else if (l.startsWith("def ")) { defStart = i + 1; break; }
    }
    const body = defStart >= 0 ? lines.slice(defStart).join("\n").trim() : "";
    const { binders, equation } = forCase(params, claimLine);
    const cm = /^\{([A-Za-z0-9_.]+)\((.*)\) == (.*) : (.*)\}$/.exec(equation);
    if (!cm) {
      if (claimLine === "{True{} == False{} : Bool}") {
        out.push({
          law, anttName, suffix, variables: binders.map((b) => b.name), binders,
          callee: "", patterns: [], right: "EmptyNever", left: "", resultType: "Empty", body, rawText: trimmed,
        });
      }
      continue;
    }
    const [, callee, rawArgs, right, resultType] = cm;
    out.push({
      law, anttName, suffix, variables: binders.map((b) => b.name), binders,
      callee: callee!, patterns: rawArgs!.trim() ? splitCommas(rawArgs!) : [],
      right: right!, left: `${callee}(${rawArgs})`, resultType: resultType!, body, rawText: trimmed,
    });
  }
  return out;
}

function discoverDirect(c: Catalog, goal: ReturnType<typeof obligation>, row: Clause, name: string, depth = 0): string {
  if (depth > 48) reject("continuation expansion limit");
  if (/\.then(?: |$)/.test(c.generated.get(row.body.head) ?? "")) {
    const def = c.specs.defs.get(row.body.head) ?? reject("missing continuation");
    const body = select(c, def, row.body.args);
    if (body.head === "elim") return discoverDirect(c, goal, { ...row, body }, name, depth + 1);
  }
  if (row.body.head === "elim") {
    const x = row.body.args[0]!;
    const { type } = arms(c.specs, row.body);
    const domain = infer(c, x, goal.scope) ?? c.byTarget.get(type);
    if (domain) {
      for (const context of c.source.stuck(goal.law(name, "0n"))) {
        const reader = new Reader(c, 0);
        const link = goal.law(name, context(reader.read(x, domain, goal.scope)));
        if (!c.source.tryLaw(link, undefined, true)) {
          const v = expr("back_case");
          const parts = cases(c, { patterns: [v], body: expr("elim", v, ...row.body.args.slice(1)) });
          const proofs = [link];
          for (const [i, part] of parts.entries()) {
            const scope = new Map(goal.scope);
            const a = possible(() => bind(c, part.patterns[0]!, domain, scope));
            if (a === undefined) continue;
            const left = context(a);
            proofs.push(discoverDirect(
              c,
              { ...goal, scope, law: (n, rhs, lhs = left, env = scope) => goal.law(n, rhs, lhs, env) },
              part,
              `${name}_case${i}`,
              depth + 1,
            ));
          }
          return proofs.join("\n");
        }
      }
    }
  }
  let why = "no reading";
  const masks = [0];
  let expanded = false;
  let failure: unknown;
  for (let idx = 0; idx < masks.length; idx++) {
    const reader = new Reader(c, masks[idx]!);
    let rhs: string;
    try {
      rhs = reader.read(row.body, goal.type, goal.scope);
    } catch (e) {
      if (!idx) failure = e;
      continue;
    } finally {
      if (!expanded && reader.choices > 0) {
        expanded = true;
        masks.push(...readingMasks(reader.choices, reader.directOrder));
      }
    }
    const text = goal.law(name, rhs);
    const err = c.source.tryLaw(text, undefined, true);
    if (!err) {
      // Keep the source case split in a checked lemma, not in a target
      // equation. Payload-bearing equations still fail the F32 gate below.
      const square = squareProof(goal.lhs, rhs);
      return square ? text.replace(square.split, square.call) : text;
    }
    if (!idx) why = err;
  }
  if (failure) throw failure;
  return reject(`Bend rejected ${name}: ${why}`);
}

function discoverFnLaws(c: Catalog, name: string, fn: CatalogFn, onFailure?: (law: string) => void): BackLaw[] {
  const blocks: string[] = [];
  const cycles = new Map<string, ReturnType<typeof obligation>>();
  let n = 0;
  for (const clause of fn.def.clauses) {
    const parts = cases(c, clause);
    for (const row of parts) {
      const goal = possible(() => obligation(c, fn, row));
      if (!goal) continue;
      const lawName = `back_${name}_${++n}`;
      if ([...goal.scope.values()].some(v => v.cycle)) cycles.set(lawName, goal);
      try {
        blocks.push(discoverDirect(c, goal, row, lawName));
      } catch (err) {
        const tbl = table(c, goal, row.body, lawName);
        if (!tbl) {
          onFailure?.(lawName);
          throw err;
        }
        blocks.push(tbl.text);
      }
    }
  }
  // A cycle law proves a contradiction for its payload alone. Its statement
  // no longer contains the caller's pattern (e.g. Some{void0}); keep that
  // pattern from the obligation, not from the target or the law's binder x.
  return parseEmittedLaws(blocks.join("\n"), name).map(b => {
    const goal = cycles.get(b.law);
    if (!goal) return b;
    const args = [...goal.scope.values()].filter(v => !v.inline);
    const cycle = args.find(v => v.cycle);
    if (!cycle?.cycle || b.callee || !goal.lhs.startsWith(`${fn.callee}(`)) {
      throw new FallbackReason(`unsupported recursive empty pattern in ${name}`);
    }
    return {
      ...b, cycleArg: { name: cycle.text, type: cycle.type, ctor: cycle.cycle }, left: goal.lhs,
      patterns: splitCommas(goal.lhs.slice(fn.callee.length + 1, -1)),
      binders: args.map(v => ({ name: v.text, type: v.type, erased: !!v.erased })),
    };
  });
}

// ---------------------------------------------------------------------------
// Type table, mirror generation, and rewrite engine.
// ---------------------------------------------------------------------------

function normBendType(t: string): string {
  return t.replace(/&2\s*<&>\s*&2/g, "&2").replace(/&1\s*<&>\s*&[12]|&2\s*<&>\s*&1/g, "&1");
}

function wordWidthOf(rawType: string): string | null {
  const t = normBendType(rawType).trim();
  if (t === "Word.Nil") return "0n";
  if (t.startsWith("Word.Con<") && t.endsWith(">")) return `1n+(${t.slice(9, -1).trim()})`;
  if (t.startsWith("Word(") && t.endsWith(")")) {
    let d = 0;
    for (let i = 4; i < t.length; i++) {
      if (t[i] === "(") d++;
      else if (t[i] === ")") {
        d--;
        if (d === 0) return i === t.length - 1 ? t.slice(5, -1).trim() : null;
      }
    }
  }
  return null;
}

function extractWidthArg(rawType: string): string | null {
  const direct = wordWidthOf(rawType);
  if (direct !== null) return direct;
  const t = normBendType(rawType).trim();
  // Look for a unique `Word(...)` / `Word.Nil` / `Word.Con<...>` inside compound types like `Pair(Bool, Word(32n))`.
  const idx = t.indexOf("Word");
  if (idx < 0) return null;
  if (t.slice(idx).startsWith("Word.Nil")) return "0n";
  if (t.slice(idx).startsWith("Word.Con<")) {
    let d = 0;
    for (let i = idx + 8; i < t.length; i++) {
      if (t[i] === "<") d++;
      else if (t[i] === ">") {
        d--;
        if (d === 0) return `1n+(${t.slice(idx + 9, i).trim()})`;
      }
    }
    return null;
  }
  if (t.slice(idx).startsWith("Word(")) {
    let d = 0;
    for (let i = idx + 4; i < t.length; i++) {
      if (t[i] === "(") d++;
      else if (t[i] === ")") {
        d--;
        if (d === 0) return t.slice(idx + 5, i).trim();
      }
    }
  }
  return null;
}

function replaceFirstWordWidth(rawType: string, rep: string): string | null {
  const t = normBendType(rawType).trim();
  if (t === "Word.Nil") return `Word(${rep})`;
  if (t.startsWith("Word.Con<") && t.endsWith(">")) return `Word(${rep})`;
  const idx = t.indexOf("Word(");
  if (idx >= 0) {
    let d = 0;
    for (let i = idx + 4; i < t.length; i++) {
      if (t[i] === "(") d++;
      else if (t[i] === ")") {
        d--;
        if (d === 0) return `${t.slice(0, idx)}Word(${rep})${t.slice(i + 1)}`;
      }
    }
  }
  const idxNil = t.indexOf("Word.Nil");
  if (idxNil >= 0) return `${t.slice(0, idxNil)}Word(${rep})${t.slice(idxNil + 8)}`;
  const idxCon = t.indexOf("Word.Con<");
  if (idxCon >= 0) {
    let d = 0;
    for (let i = idxCon + 8; i < t.length; i++) {
      if (t[i] === "<") d++;
      else if (t[i] === ">") {
        d--;
        if (d === 0) return `${t.slice(0, idxCon)}Word(${rep})${t.slice(i + 1)}`;
      }
    }
  }
  return null;
}

function peelSuccWidth(w: string): string | null {
  const s = w.trim();
  const hit = findSucc(s);
  if (hit && !hit[0] && !hit[2]) return hit[1].trim();
  if (s.startsWith("1n+")) {
    const rest = s.slice(3).trim();
    return rest.startsWith("(") && rest.endsWith(")") ? rest.slice(1, -1).trim() : rest;
  }
  const m = /^(\d+)n$/.exec(s);
  if (m) {
    const k = Number(m[1]!);
    if (k > 0) return `${k - 1}n`;
  }
  return null;
}

export function isBendData(catalog: Catalog, rawType: string): boolean {
  const t = normBendType(rawType).trim();
  if (["Nat", "Bool", "Unit", "Empty", "Cmp", "U32", "Char", "F32", "String", "Set", "Image"].includes(t)) return true;
  if (t.startsWith("Pair(") || t.startsWith("Sigma<") || t.startsWith("Or(") || t.startsWith("Array<") ||
      t.startsWith("IO(") || t.startsWith("IO.OP<") || t.startsWith("@") || t.startsWith("&") || t.startsWith("{")) {
    return false;
  }
  if (wordWidthOf(t) !== null) return true;
  const base = typeRoot(t);
  const key = catalog.byName.get(base);
  if (!key) return false;
  const decl = catalog.source.book.tlds[key];
  if (!decl || decl.$ !== "ADT") return false;
  const sig = catalog.source.signature(decl.T);
  if (sig.result === "Data") return true;
  if (sig.result === "Type") return false;
  const tArgs = typeArgs(t);
  if (tArgs.length !== decl.n) return false;
  for (let i = 0; i < decl.n; i++) {
    if (sig.params[i]?.type === "Quant" && tArgs[i] !== "&2") return false;
  }
  return sig.result.startsWith("Kind(");
}

interface TypeInfo {
  readonly cycleCtor?: string;
  readonly indexedResult?: "family" | "twoIndices" | "maybe";
  code: string;
  antt: string;
  bend: string;
  elType: string;
  mirrored: boolean;
  canReify: boolean;
  canReifyLossy: boolean;
  encName: string | null;
  decName: string | null;
  decEncName: string | null;
  widthParam: boolean;
  bendTemplate: string | null;
  lenName: string | null;
  toBendName: string | null;
  substName: string | null;
  isData: boolean;
  isEmpty: boolean;
  variants: {
    antt: string;
    bend: string;
    liveFieldAnTTs: string[];
    liveFieldBends: string[];
    allFields: { name: string; type: string; erased?: boolean; proof?: boolean }[];
  }[];
}

interface CtorEntry {
  antt: string;
  bend: string;
  elCtor: string;
  args: string[];
  result: string;
}

interface ErasedWidthRec {
  paramName: string;
  paramIdx: number;
  liveIdx: number;
  ti: TypeInfo;
}

interface FnEntry {
  antt: string;
  bend: string;
  uniform?: ReturnType<typeof uniformBool>;
  prefix: string[];
  fixed: Map<string, string>;
  params: { name: string; type: string; erased: boolean; proof: boolean }[];
  liveParamTypes: string[];
  argCodes: string[];
  resultBend: string;
  resultCode: string;
  erasedWidthRec: ErasedWidthRec | null;
  phantom?: PhantomInput;
  bounded?: ReturnType<typeof boundedBoolCall>;
}

interface LitEntry {
  antt: string;
  resAnTT: string;
  resCode: string;
  valExpr: string;
  definition?: string;
}

interface SizeEntry {
  antt: string;
  dataName: string;
  dataCode: string;
  def: DefAst;
}

interface GuardEntry {
  antt: string;
  target: string;
  argCodes: string[];
  def: DefAst;
}

function encFor(bendType: string, anttType: string, typeByAnTT: Map<string, TypeInfo>): string | null {
  if (bendType === "U32") return "B.u32_to_bin";
  if (bendType === "Char") return "B.char_to_bin";
  return typeByAnTT.get(anttType)?.encName ?? null;
}

function decFor(bendType: string, anttType: string, typeByAnTT: Map<string, TypeInfo>): string | null {
  if (bendType === "U32") return "B.u32_from_bin";
  if (bendType === "Char") return "B.char_from_bin";
  return typeByAnTT.get(anttType)?.decName ?? null;
}

function decEncFor(bendType: string, anttType: string, typeByAnTT: Map<string, TypeInfo>): string | null {
  if (bendType === "U32") return "UL.u32_from_to_bin";
  if (bendType === "Char") return "UL.char_from_to_bin";
  return typeByAnTT.get(anttType)?.decEncName ?? null;
}

function encExpr(bendType: string, anttType: string, expr: string, typeByAnTT: Map<string, TypeInfo>): string {
  if (bendType === "U32") return `B.u32_to_bin(${expr})`;
  if (bendType === "Char") return `B.char_to_bin(${expr})`;
  const ti = typeByAnTT.get(anttType);
  if (!ti?.encName) return expr;
  if (ti.indexedResult) {
    const family = ti.indexedResult === "maybe" ? typeArgs(bendType)[1] : bendType;
    const indices = family ? typeArgs(family) : [];
    if (indices.length !== (ti.indexedResult === "twoIndices" ? 2 : 1) || indices.some(i => !i)) {
      throw new FallbackReason(`missing source index in ${bendType}`);
    }
    return `${ti.encName}(${indices.join(", ")}, ${expr})`;
  }
  if (ti.widthParam) {
    const w = extractWidthArg(bendType);
    if (!w) throw new FallbackReason(`cannot extract Word width from ${bendType}`);
    return `${ti.encName}(${w}, ${expr})`;
  }
  return `${ti.encName}(${expr})`;
}

function decExpr(bendType: string, anttType: string, expr: string, typeByAnTT: Map<string, TypeInfo>): string {
  if (bendType === "U32") return `B.u32_from_bin(${expr})`;
  if (bendType === "Char") return `B.char_from_bin(${expr})`;
  const ti = typeByAnTT.get(anttType);
  if (!ti?.decName) return expr;
  if (ti.widthParam) {
    const w = extractWidthArg(bendType);
    if (!w) throw new FallbackReason(`cannot extract Word width from ${bendType}`);
    return `${ti.decName}(${w}, ${expr})`;
  }
  return `${ti.decName}(${expr})`;
}

function decEncExpr(bendType: string, anttType: string, expr: string, typeByAnTT: Map<string, TypeInfo>): string | null {
  if (bendType === "U32") return `UL.u32_from_to_bin(${expr})`;
  if (bendType === "Char") return `UL.char_from_to_bin(${expr})`;
  const ti = typeByAnTT.get(anttType);
  if (!ti?.decEncName) return null;
  if (ti.widthParam) {
    const w = extractWidthArg(bendType);
    if (!w) return null;
    return `${ti.decEncName}(${w}, ${expr})`;
  }
  return `${ti.decEncName}(${expr})`;
}

function renderLitValue(t: Tree, ctorByAnTT: Map<string, CtorEntry>, litVals: Map<string, string>, expectedCode?: string): string {
  if (t.k === "Pa") return renderLitValue(t.t, ctorByAnTT, litVals, expectedCode);
  if (t.k === "Nu") {
    if (expectedCode === "Big") {
      return t.s.length <= 4 ? `B.nat_to_bin(${t.s}n)` : `B.dec_to_bin(${quote(t.s)})`;
    }
    if (t.s.length > 4) return `B.dec_to_bin(${quote(t.s)})`;
    return `${t.s}n`;
  }
  if (t.k === "Nm") {
    const c = ctorByAnTT.get(t.s);
    if (c && c.args.length === 0) return `${c.elCtor}{}`;
    const prev = litVals.get(t.s);
    if (prev !== undefined) return prev;
    throw new FallbackReason(`unsupported literal leaf ${t.s}`);
  }
  const float = f32Literal(t);
  if (float) return float;
  if (t.k === "Ap") {
    const xs: Tree[] = [];
    let cur: Tree = t;
    while (cur.k === "Ap") { xs.unshift(cur.x); cur = cur.f; }
    if (cur.k === "Pa") cur = cur.t;
    if (cur.k !== "Nm") throw new FallbackReason("non-name head in literal");
    const c = ctorByAnTT.get(cur.s);
    if (!c || c.args.length !== xs.length) throw new FallbackReason(`unknown constructor ${cur.s} in literal`);
    return `${c.elCtor}{${xs.map((a, i) => renderLitValue(a, ctorByAnTT, litVals, c.args[i])).join(", ")}}`;
  }
  throw new FallbackReason(`unsupported literal kind ${t.k}`);
}

function findCall(s: string, head: string): [string, string[], string] | null {
  const needle = head + "(";
  let pos = 0;
  while (true) {
    const i = s.indexOf(needle, pos);
    if (i < 0) return null;
    if (i > 0 && /[\w.]/.test(s[i - 1]!)) { pos = i + 1; continue; }
    let inStr = false;
    for (let k = 0; k < i; k++) {
      if (s[k] === '"') inStr = !inStr;
      else if (inStr && s[k] === "\\") k++;
    }
    if (inStr) { pos = i + 1; continue; }
    let depth = 0;
    let end = -1;
    for (let j = i + head.length; j < s.length; j++) {
      if (s[j] === '"') {
        j++;
        while (j < s.length && s[j] !== '"') {
          if (s[j] === "\\") j++;
          j++;
        }
        continue;
      }
      if (s[j] === "(") depth++;
      else if (s[j] === ")") { depth--; if (depth === 0) { end = j; break; } }
    }
    if (end < 0) return null;
    return [s.slice(0, i), splitCommas(s.slice(i + needle.length, end)), s.slice(end + 1)];
  }
}

function findSucc(s: string): [string, string, string] | null {
  let pos = 0;
  while (true) {
    const i = s.indexOf("(1n+", pos);
    if (i < 0) return null;
    if (i > 0 && /[\w.]/.test(s[i - 1]!)) { pos = i + 1; continue; }
    let inStr = false;
    for (let k = 0; k < i; k++) {
      if (s[k] === '"') inStr = !inStr;
      else if (inStr && s[k] === "\\") k++;
    }
    if (inStr) { pos = i + 1; continue; }
    let depth = 0;
    let hasTopComma = false;
    let end = -1;
    for (let j = i; j < s.length; j++) {
      if (s[j] === '"') {
        j++;
        while (j < s.length && s[j] !== '"') {
          if (s[j] === "\\") j++;
          j++;
        }
        continue;
      }
      if (s[j] === "(") depth++;
      else if (s[j] === ")") { depth--; if (depth === 0) { end = j; break; } }
      else if (s[j] === "," && depth === 1) hasTopComma = true;
    }
    if (end < 0) return null;
    if (hasTopComma) { pos = i + 1; continue; }
    return [s.slice(0, i), s.slice(i + 4, end), s.slice(end + 1)];
  }
}

function evalSmallNat(s: string): number | null {
  const t = s.trim();
  const m = /^(\d+)n$/.exec(t);
  if (m) return Number(m[1]!);
  if (t.startsWith("(") && t.endsWith(")")) {
    let d = 0;
    let wraps = true;
    for (let i = 0; i < t.length - 1; i++) {
      if (t[i] === "(") d++;
      else if (t[i] === ")") { d--; if (d === 0) { wraps = false; break; } }
    }
    if (wraps) return evalSmallNat(t.slice(1, -1));
  }
  const addM = /^(\d+)n\+(.+)$/.exec(t);
  if (addM) {
    const rhs = evalSmallNat(addM[2]!);
    return rhs !== null ? Number(addM[1]!) + rhs : null;
  }
  return null;
}

function findAddNatPat(s: string): [string, number, string, string] | null {
  const m = /\((\d+)n\+/.exec(s);
  if (!m || m.index === undefined) return null;
  const i = m.index;
  const k = Number(m[1]!);
  let depth = 0;
  for (let j = i; j < s.length; j++) {
    if (s[j] === "(") depth++;
    else if (s[j] === ")") depth--;
    if (depth === 0) return [s.slice(0, i), k, s.slice(i + m[0]!.length, j), s.slice(j + 1)];
  }
  return null;
}

function stripTupleSecondPlus(s: string): string {
  let out = "";
  let i = 0;
  while (i < s.length) {
    if (s.startsWith("Tuple{", i) && (i === 0 || !/[\w.]/.test(s[i - 1]!))) {
      let depth = 0;
      let end = -1;
      for (let j = i + 5; j < s.length; j++) {
        if (s[j] === "{") depth++;
        else if (s[j] === "}") { depth--; if (depth === 0) { end = j; break; } }
      }
      if (end > 0) {
        const parts = splitCommas(s.slice(i + 6, end));
        if (parts.length === 2) {
          const p0 = stripTupleSecondPlus(parts[0]!);
          let p1 = stripTupleSecondPlus(parts[1]!);
          if (/^\+\w+$/.test(p1.trim())) p1 = p1.trim().slice(1);
          out += `Tuple{${p0}, ${p1}}`;
          i = end + 1;
          continue;
        }
      }
    }
    out += s[i++];
  }
  return out;
}

function convertPattern(pat: string, dataVars: Set<string>): string {
  let s = pat.trim();
  while (true) {
    const hit = findAddNatPat(s);
    if (!hit) break;
    const [before, k, inner, after] = hit;
    if (k > 500) throw new FallbackReason(`numeric pattern too deep: ${k}n`);
    s = `${before}${"Succ{".repeat(k)}${inner}${"}".repeat(k)}${after}`;
  }
  s = s.replace(/\b(\d+)n\b/g, (_, d) => {
    const k = Number(d);
    if (k > 500) throw new FallbackReason(`numeric pattern too deep: ${k}n`);
    return `${"Succ{".repeat(k)}Zero{}${"}".repeat(k)}`;
  });
  if (!dataVars.size) return s;
  const escaped = [...dataVars].map((v) => v.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")).join("|");
  s = s.replace(new RegExp(`\\b(${escaped})\\b(?!\\{)`, "g"), "+$1");
  return stripTupleSecondPlus(s);
}

// ---------------------------------------------------------------------------
// Generic Bend synthesis for `_fits` guards (uses exact `fits_u64` = < 2^64).
// ---------------------------------------------------------------------------

function renderGuardPat(
  p: Tree,
  code: string,
  ctorByAnTT: Map<string, CtorEntry>,
  typeByCode: Map<string, TypeInfo>,
  varTypes: Map<string, string>,
): string {
  if (p.k === "Pa") return renderGuardPat(p.t, code, ctorByAnTT, typeByCode, varTypes);
  if (p.k === "Nm") {
    const c = ctorByAnTT.get(p.s);
    if (c) return `${c.elCtor}{}`;
    if (p.s === "_") return "_";
    varTypes.set(p.s, typeByCode.get(code)!.elType);
    return `+${p.s}`;
  }
  if (p.k === "Ap") {
    const xs: Tree[] = [];
    let cur: Tree = p;
    while (cur.k === "Ap" || cur.k === "Pa") {
      if (cur.k === "Pa") cur = cur.t;
      else { xs.unshift(cur.x); cur = cur.f; }
    }
    if (cur.k !== "Nm") throw new FallbackReason("bad pattern head in guard");
    const c = ctorByAnTT.get(cur.s);
    if (!c || c.args.length !== xs.length) throw new FallbackReason(`bad pattern ctor ${cur.s} in guard`);
    return `${c.elCtor}{${xs.map((a, i) => renderGuardPat(a, c.args[i]!, ctorByAnTT, typeByCode, varTypes)).join(", ")}}`;
  }
  throw new FallbackReason(`unsupported pattern in guard: ${p.k}`);
}

function replaceVarInPat(p: Tree, vName: string, rep: Tree): [Tree, boolean] {
  if (p.k === "Pa") {
    const [nt, hit] = replaceVarInPat(p.t, vName, rep);
    return [{ k: "Pa", t: nt }, hit];
  }
  if (p.k === "Nm") {
    return p.s === vName ? [rep, true] : [p, false];
  }
  if (p.k === "Ap") {
    const [nf, hf] = replaceVarInPat(p.f, vName, rep);
    if (hf) return [{ k: "Ap", f: nf, x: p.x }, true];
    const [nx, hx] = replaceVarInPat(p.x, vName, rep);
    return [{ k: "Ap", f: p.f, x: nx }, hx];
  }
  return [p, false];
}

function guardToBin(e: GuardExpr): string {
  return e.isBin ? e.code : `B.nat_to_bin(${e.code})`;
}

function guardCoerce(e: GuardExpr, targetCode: string): string {
  if (targetCode === "Big") return e.isBin ? e.code : `B.nat_to_bin(${e.code})`;
  if (targetCode === "Num") return e.isBin ? `B.bin_to_nat(${e.code})` : e.code;
  return e.code;
}

function renderGuardExpr(
  t: Tree,
  varTypes: Map<string, string>,
  letSubst: Map<string, GuardExpr>,
  ctorByAnTT: Map<string, CtorEntry>,
  typeByCode: Map<string, TypeInfo>,
  fnCallMap: Map<string, { tpl: string; argCodes: string[]; resCode: string }>,
  guardMap: Map<string, GuardEntry>,
  binary = false,
  callbackFlag?: string,
): GuardExpr {
  const float = f32Literal(t);
  if (float) return { code: float, isBin: false, ty: "F32" };
  const rec = (u: Tree) => renderGuardExpr(u, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardMap, binary, callbackFlag);
  switch (t.k) {
    case "Pa": return rec(t.t);
    case "Nu":
      return t.s.length > 4
        ? { code: `B.dec_to_bin(${quote(t.s)})`, isBin: true, ty: "B.Bin" }
        : { code: `${t.s}n`, isBin: false, ty: "Nat", lead: { n: Number(t.s), closed: true } };
    case "Nm": {
      const sub = letSubst.get(t.s);
      if (sub !== undefined) return sub;
      const vt = varTypes.get(t.s);
      if (vt !== undefined) return { code: t.s, isBin: vt === "B.Bin", ty: vt };
      if (t.s === "true") return { code: "True{}", isBin: false, ty: "Bool" };
      if (t.s === "false") return { code: "False{}", isBin: false, ty: "Bool" };
      const c = ctorByAnTT.get(t.s);
      if (c && c.args.length === 0) return { code: `${c.elCtor}{}`, isBin: false, ty: typeByCode.get(c.result)!.elType };
      const f = fnCallMap.get(t.s);
      if (f) return { code: f.tpl, isBin: f.resCode === "Big", ty: typeByCode.get(f.resCode)!.elType };
      throw new FallbackReason(`unsupported guard leaf ${t.s}`);
    }
    case "Op": {
      const lx = rec(t.x);
      const ly = rec(t.y);
      if (t.o in BOOL_OPERATORS) {
        return { code: `${BOOL_OPERATORS[t.o]!}(${lx.code}, ${ly.code})`, isBin: false, ty: "Bool" };
      }
      const ao = ARITH_OPERATORS[t.o];
      if (!ao) throw new FallbackReason(`unsupported guard operator ${t.o}`);
      if (t.o === "^") {
        if (!ly.isBin) {
          return { code: `B.bin_pow_nat(${guardToBin(lx)}, ${ly.code})`, isBin: true, ty: "B.Bin" };
        }
        return { code: `B.bin_pow(${guardToBin(lx)}, ${ly.code})`, isBin: true, ty: "B.Bin" };
      }
      if (lx.isBin || ly.isBin) {
        return { code: `${ao[1]}(${guardToBin(lx)}, ${guardToBin(ly)})`, isBin: true, ty: "B.Bin" };
      }
      if (binary) return natArithmetic(t.o, ao, lx, ly);
      return { code: `${ao[0]}(${lx.code}, ${ly.code})`, isBin: false, ty: "Nat" };
    }
    case "Ap":
    case "ApNl": {
      const xs: Tree[] = [];
      let cur: Tree = t;
      while (cur.k === "Ap" || cur.k === "ApNl" || cur.k === "Pa") {
        if (cur.k === "Pa") cur = cur.t;
        else { xs.unshift(cur.x); cur = cur.f; }
      }
      if (cur.k !== "Nm") throw new FallbackReason("non-name call in guard");
      const h = cur.s;
      if (h === "ltb" && xs.length === 2) {
        const rhs = peelPa(xs[1]!);
        const lx = rec(xs[0]!);
        if (rhs.k === "Nu" && rhs.s === U64_LIMIT) {
          return { code: lx.isBin ? `B.fits_u64_bin(${lx.code})` : `B.fits_u64(${lx.code})`, isBin: false, ty: "Bool" };
        }
        const ly = rec(xs[1]!);
        if (lx.isBin || ly.isBin) {
          return { code: `B.bin_is_lt(${guardToBin(lx)}, ${guardToBin(ly)})`, isBin: false, ty: "Bool" };
        }
        return { code: `Nat.is_lt(${lx.code}, ${ly.code})`, isBin: false, ty: "Bool" };
      }
      if (h in PRIM_CMP_FUNCTIONS && xs.length === 2) {
        const [natOp, binOp] = PRIM_CMP_FUNCTIONS[h]!;
        const lx = rec(xs[0]!);
        const ly = rec(xs[1]!);
        if (lx.isBin || ly.isBin) {
          return { code: `${binOp}(${guardToBin(lx)}, ${guardToBin(ly)})`, isBin: false, ty: "Bool" };
        }
        return { code: `${natOp}(${lx.code}, ${ly.code})`, isBin: false, ty: "Bool" };
      }
      if (h in PRIM_BIN_FUNCTIONS && xs.length === 2) {
        const [natOp, binOp] = PRIM_BIN_FUNCTIONS[h]!;
        const lx = rec(xs[0]!);
        const ly = rec(xs[1]!);
        if (lx.isBin || ly.isBin) {
          return { code: `${binOp}(${guardToBin(lx)}, ${guardToBin(ly)})`, isBin: true, ty: "B.Bin" };
        }
        if (natOp) return { code: `${natOp}(${lx.code}, ${ly.code})`, isBin: false, ty: "Nat" };
        return { code: `B.bin_to_nat(${binOp}(B.nat_to_bin(${lx.code}), B.nat_to_bin(${ly.code})))`, isBin: false, ty: "Nat" };
      }
      if (h === "cond" && xs.length === 3) {
        const lc = rec(xs[0]!);
        const lt = rec(xs[1]!);
        const lf = rec(xs[2]!);
        if (lt.isBin || lf.isBin) {
          return { code: `Bool.pick(B.Bin, ${lc.code}, ${guardToBin(lt)}, ${guardToBin(lf)})`, isBin: true, ty: "B.Bin" };
        }
        const pickTy = lt.ty ?? lf.ty ?? "Bool";
        return { code: `Bool.pick(${pickTy}, ${lc.code}, ${lt.code}, ${lf.code})`, isBin: false, ty: pickTy };
      }
      const ge = guardMap.get(h);
      if (ge) {
        const args = xs.map((a, i) => guardCoerce(rec(a), ge.argCodes[i]!));
        return { code: `fits_${h}(${args.join(", ")})`, isBin: false, ty: "Bool" };
      }
      if (h in PRIM_FUNCTIONS) {
        return { code: `${PRIM_FUNCTIONS[h]![0]}(${xs.map((a) => rec(a).code).join(", ")})`, isBin: false, ty: "Bool" };
      }
      const c = ctorByAnTT.get(h);
      if (c && c.args.length === xs.length) {
        const args = xs.map((a, i) => guardCoerce(rec(a), c.args[i]!));
        return { code: `${c.elCtor}{${args.join(", ")}}`, isBin: false, ty: typeByCode.get(c.result)!.elType };
      }
      const fnInfo = fnCallMap.get(h);
      if (fnInfo) {
        const renderedArgs = xs.map((a, i) => guardCoerce(rec(a), fnInfo.argCodes[i]!));
        return {
          code: fnInfo.tpl.replace(/\$(\d+)/g, (_, i) => renderedArgs[Number(i)]!),
          isBin: fnInfo.resCode === "Big",
          ty: typeByCode.get(fnInfo.resCode)!.elType,
        };
      }
      throw new FallbackReason(`unsupported guard call ${h}`);
    }
    case "Le": {
      const val = rec(t.x);
      const nextSubst = new Map(letSubst);
      nextSubst.set(t.v, val);
      return renderGuardExpr(t.t, varTypes, nextSubst, ctorByAnTT, typeByCode, fnCallMap, guardMap, binary, callbackFlag);
    }
    case "El": {
      const firstCtor = t.arms[0] && ctorByAnTT.get(t.arms[0].c);
      if (!firstCtor) throw new FallbackReason("unknown ctor in guard elim");
      const domCode = firstCtor.result;
      const domTy = typeByCode.get(domCode)!.elType;
      const scrutCode = rec(t.x).code;
      if (domCode === "Boo" && t.arms.length === 2) {
        const ta = t.arms.find((a) => a.c === "true" && a.vs.length === 0);
        const fa = t.arms.find((a) => a.c === "false" && a.vs.length === 0);
        if (ta && fa) {
          const tb = rec(ta.body);
          const fb = rec(fa.body);
          // In a sum's overflow test the selected callback returns Nat,
          // although the surrounding guard itself returns Bool.
          if (scrutCode === callbackFlag && tb.ty === "Nat" && fb.ty === "Nat") {
            return { code: `Bool.pick(Nat, ${scrutCode}, ${tb.code}, ${fb.code})`, isBin: false, ty: "Nat" };
          }
          return { code: `Bool.pick(Bool, ${scrutCode}, ${tb.code}, ${fb.code})`, isBin: false };
        }
      }
      const armStrs = t.arms.map((a) => {
        const c = ctorByAnTT.get(a.c);
        if (!c || c.args.length !== a.vs.length) throw new FallbackReason(`unknown ctor ${a.c} in guard elim`);
        const nextTypes = new Map(varTypes);
        const nextSubst = new Map(letSubst);
        const lamParts: string[] = [];
        for (let i = 0; i < a.vs.length; i++) {
          const v = a.vs[i]!;
          if (v === "_") {
            lamParts.push("_");
          } else {
            nextTypes.set(v, typeByCode.get(c.args[i]!)!.elType);
            nextSubst.delete(v);
            lamParts.push(`+${v}`);
          }
        }
        const body = renderGuardExpr(a.body, nextTypes, nextSubst, ctorByAnTT, typeByCode, fnCallMap, guardMap).code;
        const tag = c.elCtor.split(".").at(-1)!;
        return lamParts.length === 0 ? `${tag}: ${body}` : `${tag}: ${lamParts.join(" => ")} => ${body}`;
      });
      return { code: `app_el(${domTy}, Bool, ${scrutCode}, \\{${armStrs.join("; ")}})`, isBin: false };
    }
  }
}

/** Expand guard clauses into Bend match cases, lifting nested `elim`s over pattern variables into flat patterns. */
function emitGuardDefAndProof(
  g: GuardEntry,
  typeByCode: Map<string, TypeInfo>,
  ctorByAnTT: Map<string, CtorEntry>,
  fnCallMap: Map<string, { tpl: string; argCodes: string[]; resCode: string }>,
  guardMap: Map<string, GuardEntry>,
  eqsOf: (name: string) => string,
  phantomCalls: ReadonlySet<string>,
  cycle?: FieldCycle,
): { defCode: string; proofCode: string; binary: boolean } {
  const params = g.argCodes.map((c, i) => `+a${i}: ${typeByCode.get(c)!.elType}`);
  const pNames = g.argCodes.map((_, i) => `a${i}`);

  interface GuardBranch {
    pats: string[];
    varTypes: Map<string, string>;
    body: Tree;
    bodyCode: string;
    binaryProof?: string;
    callbackProof?: string;
  }

  /** What `run` binds: the name in the specification, and its value as a pattern. */
  type Bound = { name: string; code: string; pat: Tree };
  const boundBy = (p: Tree, code: string): Bound[] => {
    const app = unwindApp(p, "pattern");
    if (!app) throw new FallbackReason(`unsupported pattern in guard ${g.antt}`);
    const { head, args } = app;
    const c = ctorByAnTT.get(head);
    if (c) return args.flatMap((a, i) => boundBy(a, c.args[i]!));
    return head === "_" ? [] : [{ name: head, code, pat: { k: "Nm", s: head } }];
  };

  type OpenClause = { pats: string[]; varTypes: Map<string, string>; body: Tree; bound: Bound[] };
  function expandClause(patTrees: Tree[], body: Tree, bound: Bound[]): OpenClause[] {
    const cur = peelPa(body);
    if (cur.k === "El") {
      const sx = peelPa(cur.x);
      if (sx.k === "Nm") {
        let hitIdx = -1;
        for (let i = 0; i < patTrees.length; i++) {
          const [, hit] = replaceVarInPat(patTrees[i]!, sx.s, { k: "Nm", s: sx.s });
          if (hit) { hitIdx = i; break; }
        }
        if (hitIdx >= 0) {
          const out: OpenClause[] = [];
          for (const arm of cur.arms) {
            let armPat: Tree = { k: "Nm", s: arm.c };
            for (const v of arm.vs) armPat = { k: "Ap", f: armPat, x: { k: "Nm", s: v } };
            const [newPat] = replaceVarInPat(patTrees[hitIdx]!, sx.s, armPat);
            const opened = bound.map((b) => ({ ...b, pat: replaceVarInPat(b.pat, sx.s, armPat)[0] }));
            out.push(...expandClause(patTrees.with(hitIdx, newPat), arm.body, [...boundBy(armPat, ""), ...opened]));
          }
          return out;
        }
      }
    }
    const varTypes = new Map<string, string>();
    const pats = patTrees.map((p, i) => renderGuardPat(p, g.argCodes[i]!, ctorByAnTT, typeByCode, varTypes));
    return [{ pats, varTypes, body: cycle && hasEl(body) ? cycleGuard(body, cycle) : body, bound }];
  }

  const patternTable = { ctorByAnTT, typeByCode, typeByAnTT: new Map([...typeByCode.values()].map(t => [t.antt, t])) };
  const patternSlots = (pats: readonly string[]): PatternSlot[] => pats.map((pat, i) => {
    const code = g.argCodes[i]!;
    return { code, bendType: typeByCode.get(code)!.bend, bendPat: pat.replaceAll("+", "") };
  });
  const codeOf = (type: string) => [...typeByCode.values()].find((ti) => ti.elType === type)?.code;
  const proofHelpers: string[] = [];

  // Keep the body abstract while `run` selects it: only then can the proof
  // of the body meet the goal without a second evaluation of its Nats.
  const proveBinary = ({ pats, varTypes, body, bound }: OpenClause, eqIndex: number, id: number): { code: string; proof: string } | undefined => {
    const args = patternSlots(pats);
    const undecided = g.def.eqs.slice(0, eqIndex + 1).some(({ l }) => {
      const fit = fitClauseEnv(l, { name: g.antt, args }, patternTable);
      return fit !== null && !Array.isArray(fit);
    });
    if (undecided || new Set(bound.map((b) => b.name)).size !== bound.length) return;
    const bindings = bound.map(({ name, code, pat }) => `Bind{${quote(name)}, Ok{${code}{}, ${renderGuardPat(pat, code, ctorByAnTT, typeByCode, new Map()).replaceAll("+", "")}}}`);
    const guard = binaryGuard(body, bindings, {
      render: (t, lets) => renderGuardExpr(t, varTypes, new Map(lets), ctorByAnTT, typeByCode, fnCallMap, guardMap, true),
      codeOf,
    });
    if (!guard) return;
    const hole = (t: Tree): Tree => {
      if (t === body) return { k: "Nm", s: "b2r_body" };
      if (t.k === "Pa") return { ...t, t: hole(t.t) };
      return t.k === "El" ? { ...t, arms: t.arms.map((a) => ({ ...a, body: hole(a.body) })) } : t;
    };
    const eqs = g.def.eqs.map(({ l, r }, i) => `Eq{${renderTree(l)}, ${renderTree(i === eqIndex ? hole(r) : r)}}`);
    const name = `${g.antt}_${id}`;
    const vars = [...varTypes].map(([v, ty]) => `, +${v}: ${ty}`).join("");
    const inputs = bendList(args.map((a) => `Ok{${a.code}{}, ${a.bendPat}}`).reverse());
    const run = (es: string) => `run(${es}, ${quote(g.antt)}, ${inputs})`;
    proofHelpers.push(
      `def guard_eqs_${name}(b2r_body: T) -> List<&2, Eq>:\n  ${bendList(eqs).replace('Nm{"b2r_body"}', "b2r_body")}\n`,
      `def guard_run_${name}(+b2r_body: T${vars}, +b2r_c: Bool, h: {eval(b2r_body, ${bendList(bindings)}, Nil{}) == Ok{Boo{}, b2r_c} : Val}) -> {${run(`guard_eqs_${name}(b2r_body)`)} == Ok{Boo{}, b2r_c} : Val}:\n  h\n`,
      `def guard_same_${name}() -> {guard_eqs_${name}(${renderTree(body)}) == d_${g.antt}() : List<&2, Eq>}:\n  {==}\n`,
    );
    const goal = `Ok{Boo{}, fits_${g.antt}(${args.map((a) => a.bendPat).join(", ")})}`;
    const opened = `guard_run_${name}(${[renderTree(body), ...varTypes.keys(), guard.code, guard.proof].join(", ")})`;
    const proof = `%guard_same_${name}() : {${run("_")} == ${goal} : Val}\ntrans(Val, ${run(`guard_eqs_${name}(${renderTree(body)})`)}, Ok{Boo{}, ${guard.code}}, ${goal}, ${opened}, {==})`;
    return { code: guard.code, proof };
  };

  const branches: GuardBranch[] = [];
  for (const [i, eq] of g.def.eqs.entries()) {
    const patTrees = unwindLhs(eq.l);
    for (const raw of expandClause(patTrees, eq.r, patTrees.flatMap((p, j) => boundBy(p, g.argCodes[j]!)))) {
      const binary = proveBinary(raw, i, branches.length);
      const callback = callbackGuardSplit(raw.body, raw.varTypes, phantomCalls);
      const bodyCode = binary?.code ?? renderGuardExpr(raw.body, raw.varTypes, new Map(), ctorByAnTT, typeByCode, fnCallMap, guardMap, false, callback?.flag).code;
      branches.push({ ...raw, bodyCode, binaryProof: binary?.proof, callbackProof: callback?.proof });
    }
  }

  const defLines: string[] = [];
  const proofLines: string[] = [];

  if (pNames.length === 0) {
    defLines.push(`def fits_${g.antt}() -> Bool:\n  ${branches[0]!.bodyCode}\n`);
  } else {
    defLines.push(`def fits_${g.antt}(${params.join(", ")}) -> Bool:\n  match ${pNames.join(" ")}:`);
    for (const br of branches) {
      defLines.push(`    case ${br.pats.join(" ")}:\n      ${br.bodyCode}`);
    }
    defLines.push("");
  }

  const sigArgs = bendList(g.argCodes.map((c) => `${c}{}`));
  const revVals = g.argCodes.map((c, i) => `Ok{${c}{}, a${i}}`).reverse().join(", ");
  const binders = g.argCodes.map((c, i) => `  for +a${i}: ${typeByCode.get(c)!.elType}\n`).join("");
  let elSerial = 0;

  type ScopeVar = { bend: string; code: string; elType: string };
  const indentBlock = (s: string, spaces: number) => {
    const pad = " ".repeat(spaces);
    return s.split("\n").map((l, i) => (i === 0 ? l : pad + l)).join("\n");
  };
  const scopeVarTypes = (scope: ScopeVar[]) => new Map(scope.map((v) => [v.bend, v.elType]));

  const proveNode = (
    rawNode: Tree,
    scope: ScopeVar[],
    letSubst: Map<string, GuardExpr>,
    envItems: string[],
    inTail: boolean,
  ): string => {
    const node = peelPa(rawNode);
    if (!hasEl(node)) return "{==}";

    const vTypes = scopeVarTypes(scope);

    if (node.k === "Le") {
      if (hasEl(node.x)) throw new FallbackReason(`elim in let scrutinee inside guard ${g.antt}`);
      const inner = peelPa(node.t);
      if (inner.k === "El") {
        const sx = peelPa(inner.x);
        if (sx.k === "Nm" && sx.s === node.v) {
          return proveComputedEl(node.x, node.v, inner.arms, scope, letSubst, envItems);
        }
      }
      const valExpr = renderGuardExpr(node.x, vTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardMap);
      const nextSubst = new Map(letSubst);
      nextSubst.set(node.v, valExpr);
      const nextEnv = [`Bind{${quote(node.v)}, eval(${renderTree(node.x)}, [${envItems.join(", ")}], Nil{})}`, ...envItems];
      return proveNode(node.t, scope, nextSubst, nextEnv, inTail);
    }

    if (node.k === "Op" && (node.o === "&&" || node.o === "||")) {
      const cong = node.o === "&&" ? "guard_and_cong" : "guard_or_cong";
      const lCode = renderGuardExpr(node.x, vTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardMap).code;
      const rCode = renderGuardExpr(node.y, vTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardMap).code;
      const pL = hasEl(node.x) ? proveNode(node.x, scope, letSubst, envItems, false) : "{==}";
      const pR = hasEl(node.y) ? proveNode(node.y, scope, letSubst, envItems, false) : "{==}";
      const lVal = `eval(${renderTree(node.x)}, [${envItems.join(", ")}], Nil{})`;
      const rVal = `eval(${renderTree(node.y)}, [${envItems.join(", ")}], Nil{})`;
      return `${cong}(${lVal}, ${rVal}, ${lCode}, ${rCode}, ${pL}, ${pR})`;
    }

    if (node.k === "El") {
      const sx = peelPa(node.x);
      if (sx.k === "Nm" && inTail) {
        const bendName = letSubst.get(sx.s)?.code ?? sx.s;
        if (scope.some((v) => v.bend === bendName)) {
          return emitArmMatch(bendName, node.arms, scope, letSubst, envItems);
        }
      }
      return proveComputedEl(node.x, null, node.arms, scope, letSubst, envItems);
    }

    throw new FallbackReason(`complex elim inside guard ${g.antt}`);
  };

  const emitArmMatch = (
    scrutBend: string,
    arms: { c: string; vs: string[]; body: Tree }[],
    scope: ScopeVar[],
    letSubst: Map<string, GuardExpr>,
    envItems: string[],
  ): string => {
    const cases = arms.map((a) => {
      const c = ctorByAnTT.get(a.c);
      if (!c || c.args.length !== a.vs.length) throw new FallbackReason(`unknown ctor ${a.c} in guard ${g.antt}`);
      const nextScope = [...scope];
      const nextSubst = new Map(letSubst);
      const armBinds: string[] = [];
      const patVars = a.vs.map((v, i) => {
        if (v === "_") return "_";
        const gf = `b2r_gf_${++elSerial}`;
        const argCode = c.args[i]!;
        const argTy = typeByCode.get(argCode)!.elType;
        nextScope.push({ bend: gf, code: argCode, elType: argTy });
        nextSubst.set(v, { code: gf, isBin: argTy === "B.Bin" });
        armBinds.push(`Bind{${quote(v)}, Ok{${argCode}{}, ${gf}}}`);
        return `+${gf}`;
      });
      const nextEnv = [...armBinds, ...envItems];
      const armProof = proveNode(a.body, nextScope, nextSubst, nextEnv, true);
      return `  case ${c.elCtor}{${patVars.join(", ")}}:\n    ${indentBlock(armProof, 4)}`;
    });
    return `match ${scrutBend}:\n${cases.join("\n")}`;
  };

  const proveComputedEl = (
    scrutTree: Tree,
    letVar: string | null,
    arms: { c: string; vs: string[]; body: Tree }[],
    scope: ScopeVar[],
    letSubst: Map<string, GuardExpr>,
    envItems: string[],
  ): string => {
    if (hasEl(scrutTree)) throw new FallbackReason(`nested elim in scrutinee of guard ${g.antt}`);
    const firstCtor = arms[0] && ctorByAnTT.get(arms[0].c);
    if (!firstCtor) throw new FallbackReason(`unknown ctor in guard ${g.antt}`);
    const domCode = firstCtor.result;
    const domTy = typeByCode.get(domCode)!.elType;
    const vTypes = scopeVarTypes(scope);
    const scrutCode = renderGuardExpr(scrutTree, vTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardMap).code;
    const id = ++elSerial;
    const pName = `mean_el_${g.antt}_${id}`;
    const gsVar = `b2r_gs_${id}`;
    const sWrap = `Ok{${domCode}{}, ${gsVar}}`;
    const helperEnv = letVar ? [`Bind{${quote(letVar)}, ${sWrap}}`, ...envItems] : envItems;
    const helperScope: ScopeVar[] = [...scope, { bend: gsVar, code: domCode, elType: domTy }];
    const helperVTypes = scopeVarTypes(helperScope);
    const helperSubst = new Map(letSubst);
    if (letVar) helperSubst.set(letVar, { code: gsVar, isBin: domTy === "B.Bin" });
    const rhsEl = renderGuardExpr({ k: "El", x: { k: "Nm", s: gsVar }, arms }, helperVTypes, helperSubst, ctorByAnTT, typeByCode, fnCallMap, guardMap).code;
    const pParams = helperScope.map((v) => `+${v.bend}: ${v.elType}`).join(", ");
    const pLhs = `eval_m(${renderArmsAst(arms)}, [${helperEnv.join(", ")}], EvArms{open(${sWrap})})`;
    const pRhs = `Ok{Boo{}, ${rhsEl}}`;
    const body = emitArmMatch(gsVar, arms, helperScope, helperSubst, helperEnv);
    proofHelpers.push(`def ${pName}(${pParams}) -> {${pLhs} == ${pRhs} : Val}:\n  ${indentBlock(body, 2)}\n`);
    return `${pName}(${[...scope.map((v) => v.bend), scrutCode].join(", ")})`;
  };

  // `fit` tests the last field first, even when an earlier Bool field
  // already determines the source branch. Split only a variable needed to
  // rule out a preceding equation. Leave the guard itself unchanged.
  let splits = 0;
  const proveGuardCase = (args: readonly PatternSlot[], proof: string): string => {
    for (const { l } of g.def.eqs) {
      const fit = fitClauseEnv(l, { name: g.antt, args }, patternTable);
      if (Array.isArray(fit)) return proof;
      if (!fit) continue;
      const { code, bendPat: name } = fit;
      const type = typeByCode.get(code);
      if (!type || type.mirrored || type.widthParam || name === "_") return proof;
      const variants = [...ctorByAnTT.values()].filter(v => v.result === code);
      if (!variants.length) return proof;
      if (++splits > 256) throw new FallbackReason(`too many pattern splits in ${g.antt}`);
      const cases = variants.map(v => {
        const fields = v.args.map((_, i) => `guard_${splits}_${i}`);
        const val = ctor(v.bend, fields);
        const sub = args.map(a => ({ ...a, bendPat: substVar(a.bendPat, name, val) }));
        const body = proveGuardCase(sub, substVar(proof, name, val));
        return `  case ${v.elCtor}{${fields.map(f => `+${f}`).join(", ")}}:\n    ${indentBlock(body, 4)}`;
      });
      return `match ${name}:\n${cases.join("\n")}`;
    }
    return proof;
  };
  const renderBranchProof = (br: GuardBranch): string => {
    if (br.binaryProof) return br.binaryProof;
    const scope: ScopeVar[] = [...br.varTypes.entries()].map(([n, ty]) => ({ bend: n, code: codeOf(ty)!, elType: ty }));
    const envItems = scope.map((v) => `Bind{${quote(v.bend)}, Ok{${v.code}{}, ${v.bend}}}`);
    const proof = br.callbackProof ?? proveNode(br.body, scope, new Map(), envItems, true);
    return proveGuardCase(patternSlots(br.pats), proof);
  };

  if (pNames.length === 0) {
    const bp = renderBranchProof(branches[0]!);
    proofLines.push(...proofHelpers);
    proofLines.push(
      `law sig_match_${g.antt}:\n  {def_sig(spec(), ${quote(g.antt)}) == Some{antt_sig(SigTy{${sigArgs}, Boo{}})} : Maybe<&2, List<&2, String>>}\ndef sig_match_${g.antt}():\n  {==}\n`,
      `law def_eqs_${g.antt}:\n  {def_eqs(spec(), ${quote(g.antt)}) == ${eqsOf(g.antt)} : List<&2, Eq>}\ndef def_eqs_${g.antt}():\n  {==}\n`,
      `law mean_${g.antt}:\n  {run(d_${g.antt}(), ${quote(g.antt)}, []) == Ok{Boo{}, fits_${g.antt}()} : Val}\ndef mean_${g.antt}():\n  ${indentBlock(bp, 2)}\n`,
    );
  } else {
    const bodyCases = branches.map((br) => `    case ${br.pats.join(" ")}:\n      ${indentBlock(renderBranchProof(br), 6)}`);
    proofLines.push(...proofHelpers);
    proofLines.push(
      `law sig_match_${g.antt}:\n  {def_sig(spec(), ${quote(g.antt)}) == Some{antt_sig(SigTy{${sigArgs}, Boo{}})} : Maybe<&2, List<&2, String>>}\ndef sig_match_${g.antt}():\n  {==}\n`,
      `law def_eqs_${g.antt}:\n  {def_eqs(spec(), ${quote(g.antt)}) == ${eqsOf(g.antt)} : List<&2, Eq>}\ndef def_eqs_${g.antt}():\n  {==}\n`,
      `law mean_${g.antt}:\n${binders}  {run(d_${g.antt}(), ${quote(g.antt)}, [${revVals}]) == Ok{Boo{}, fits_${g.antt}(${pNames.join(", ")})} : Val}`,
      `def mean_${g.antt}(${pNames.join(", ")}):\n  match ${pNames.join(" ")}:\n${bodyCases.join("\n")}\n`,
    );
  }

  return { defCode: defLines.join("\n"), proofCode: proofLines.join("\n"), binary: branches.some((br) => br.binaryProof !== undefined) };
}

// ---------------------------------------------------------------------------
// Proved untrusted lemma libraries (checked by Bend, zero axioms).
// ---------------------------------------------------------------------------

const CORE_LEMMAS = `def bool_absurd(-A: Type, h: {False{} == True{} : Bool}) -> A:
  %h : Bool.pick(Type, _, A, Unit)
  Unit{}

def run_fast(es: List<&2, Eq>, +c: String, +fs: List<&2, Val>) -> Val:
  match es:
    case Nil{}: Bad{}
    case Eq{l, r} <> rest: run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run_fast(rest, c, fs))

def all_decided(es: List<&2, Eq>) -> Bool:
  match es:
    case Nil{}: True{}
    case Eq{l, _} <> rest: Bool.and(decided(l), all_decided(rest))

def run_go_cong(env: Maybe<&2, List<&2, Bind>>, r: T, f: Unit -> Val, g: Unit -> Val, eq: {f(Unit{}) == g(Unit{}) : Val}) -> {run_go(env, r, f) == run_go(env, r, g) : Val}:
  match env:
    case None{}: eq
    case Some{_}: {==}

def run_of_decided_step(d: Bool, +l: T, r: T, +rest: List<&2, Eq>, +c: String, +fs: List<&2, Val>,
  h: {Bool.and(d, all_decided(rest)) == True{} : Bool},
  ih: {all_decided(rest) == True{} : Bool} -> {run(rest, c, fs) == run_fast(rest, c, fs) : Val}) -> {run_chk(d, _ => run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run(rest, c, fs))) == run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run_fast(rest, c, fs)) : Val}:
  match d:
    case True{}: run_go_cong(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run(rest, c, fs), _ => run_fast(rest, c, fs), ih(h))
    case False{}: bool_absurd({Bad{} == run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run_fast(rest, c, fs)) : Val}, h)

def run_of_decided(es: List<&2, Eq>, +c: String, +fs: List<&2, Val>, h: {all_decided(es) == True{} : Bool}) -> {run(es, c, fs) == run_fast(es, c, fs) : Val}:
  match es:
    case Nil{}: {==}
    case Eq{+l, r} <> +rest:
      run_of_decided_step(decided(l), l, r, rest, c, fs, h, hr => run_of_decided(rest, c, fs, hr))

def use_reify(-A: Type, -M: Data, -dec: M -> A, -P: A -> Type, -x: A,
              p: Sigma<&2, &1, M, m => {dec(m) == x : A}>,
              k: @+m: M -> P(dec(m))) -> P(x):
  match p:
    case Tuple{+m, e}:
      %e : P(_)
      k(m)

type Reified<A: Type, M: Data, enc: A -> M, dec: M -> A, x: A> is Type:
  Reify{m: M, ed: {dec(m) == x : A}, ee: {m == enc(dec(m)) : M}}

def use_reify_lossy(-A: Type, -M: Data, -enc: A -> M, -dec: M -> A, -P: A -> Type, -x: A,
                    p: Reified<A, M, enc, dec, x>,
                    k: @+m: M -> @+ee: {m == enc(dec(m)) : M} -> P(dec(m))) -> P(x):
  match p:
    case Reify{+m, ed, +ee}:
      %ed : P(_)
      k(m, ee)

def dup_u32(-P: U32 -> Type, x: U32, k: @+y: U32 -> P(y)) -> P(x):
  match x:
    case U32{w}: k(U32{w})

def dup_char(-P: Char -> Type, x: Char, k: @+y: Char -> P(y)) -> P(x):
  match x:
    case Chr{u}: k(Chr{u})

def dup_nat(-P: Nat -> Type, x: Nat, k: @+y: Nat -> P(y)) -> P(x):
  match x:
    case 0n: k(0n)
    case 1n+p: k(1n+p)

def dup_word(+n: Nat, -P: Word(n) -> Type, w: Word(n), k: @+y: Word(n) -> P(y)) -> P(w):
  match n:
    case 0n:
      match w:
        case WNil{}: k(WNil{})
    case 1n+p:
      match w:
        case WCon{+b, t}: dup_word(p, y => P(WCon{b, y}), t, +yt => k(WCon{b, yt}))

law sym:
  for -A: Type
  for -a: A
  for -b: A
  for e: {a == b : A}
  {b == a : A}
def sym(A, a, b, e):
  %e : {_ == a : A}
  {==}

law trans:
  for -A: Type
  for -a: A
  for -b: A
  for -c: A
  for p: {a == b : A}
  for q: {b == c : A}
  {a == c : A}
def trans(A, a, b, c, p, q):
  %q : {a == _ : A}
  p

law pick:
  for -A: Type
  for -B: Type
  for b: Bool
  for -f: A -> B
  for -x: A
  for -y: A
  {Bool.pick(B, b, f(x), f(y)) == f(Bool.pick(A, b, x, y)) : B}
def pick(A, B, b, f, x, y):
  match b:
    case True{}: {==}
    case False{}: {==}

law succ:
  for n: Nat
  {Nat.add(n, 1n) == 1n+n : Nat}
def succ(n):
  match n:
    case 0n: {==}
    case 1n+p:
      %succ(p) : {1n+Nat.add(p, 1n) == 1n+_ : Nat}
      {==}

law nat_double:
  for n: Nat
  {Nat.mul(n, 2n) == Nat.double(n) : Nat}
def nat_double(n):
  match n:
    case 0n: {==}
    case 1n+p:
      %nat_double(p) : {2n+Nat.mul(p, 2n) == 2n+_ : Nat}
      {==}

law nat_gt:
  for a: Nat
  for b: Nat
  {Nat.is_lt(b, a) == Nat.is_gt(a, b) : Bool}
def nat_gt(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: nat_gt(ap, bp)

law nat_ge:
  for a: Nat
  for b: Nat
  {Nat.is_le(b, a) == Nat.is_ge(a, b) : Bool}
def nat_ge(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: nat_ge(ap, bp)

law nat_cmp_cond:
  for +a: Nat
  for +b: Nat
  {Bool.pick(Cmp, Nat.is_lt(a, b), LT{}, Bool.pick(Cmp, Nat.is_eq(a, b), EQ{}, GT{})) == Nat.cmp(a, b) : Cmp}
def nat_cmp_cond(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: nat_cmp_cond(ap, bp)

law pair_divmod_eta:
  for p: Pair(Nat, Nat)
  {Tuple{Nat.div.go(p), Nat.mod.go(p)} == p : Pair(Nat, Nat)}
def pair_divmod_eta(p):
  match p:
    case Tuple{q, r}: {==}

law nat_divmod_eq:
  for +a: Nat
  for +b: Nat
  {Bool.pick(Pair(Nat, Nat), Nat.is_eq(b, 0n), Tuple{0n, a}, Tuple{Nat.div(a, b), Nat.mod(a, b)}) == Nat.divmod(a, b) : Pair(Nat, Nat)}
def nat_divmod_eq(a, b):
  match b:
    case 0n: {==}
    case 1n+bp: pair_divmod_eta(Nat.divmod.go(a, bp, 0n, 0n))
`;

const CORE_BIN_LEMMAS = `law val_to_bin_pick:
  for b: Bool
  for -x: Val
  for -y: Val
  {val_to_bin(Bool.pick(Val, b, x, y)) == Bool.pick(Val, b, val_to_bin(x), val_to_bin(y)) : Val}
def val_to_bin_pick(b, x, y):
  match b:
    case True{}: {==}
    case False{}: {==}

law bin_pow2_nat_eq:
  for +k: Nat
  {B.bin_pow_nat(B.bin_two(), k) == B.nat_to_bin(Nat.pow(2n, k)) : B.Bin}
def bin_pow2_nat_eq(k):
  Equal.trans(B.Bin, B.bin_pow_nat(B.bin_two(), k), B.bin_pow(B.bin_two(), B.nat_to_bin(k)), B.nat_to_bin(Nat.pow(2n, k)),
    Equal.trans(B.Bin, B.bin_pow_nat(B.bin_two(), k), B.bin_pow2(k), B.bin_pow(B.bin_two(), B.nat_to_bin(k)),
      Equal.sym(B.Bin, B.bin_pow2(k), B.bin_pow_nat(B.bin_two(), k), BL.bin_pow2_eq_pow_nat(k)),
      BL.bin_pow2_eq_pow(k)),
    Equal.sym(B.Bin, B.nat_to_bin(Nat.pow(2n, k)), B.bin_pow(B.bin_two(), B.nat_to_bin(k)), BL.bin_pow_nat_hom(2n, k)))

law u32_shln_spec:
  for +a: U32
  for +k: Nat
  {Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.nat_to_bin(Nat.pow(2n, k))), B.bin_pow2(32n)), B.bin_zero()) == B.u32_to_bin(U32.shln(a, k)) : B.Bin}
def u32_shln_spec(a, k):
  Equal.sym(B.Bin, B.u32_to_bin(U32.shln(a, k)),
    Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.nat_to_bin(Nat.pow(2n, k))), B.bin_pow2(32n)), B.bin_zero()),
    Equal.trans(B.Bin, B.u32_to_bin(U32.shln(a, k)),
      Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_pow2(32n)), B.bin_zero()),
      Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_mod(B.bin_mul(B.u32_to_bin(a), B.nat_to_bin(Nat.pow(2n, k))), B.bin_pow2(32n)), B.bin_zero()),
      UL.u32_shln_bin_nat(a, k),
      Equal.cong(B.Bin, B.Bin, p => Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_mod(B.bin_mul(B.u32_to_bin(a), p), B.bin_pow2(32n)), B.bin_zero()),
        B.bin_pow_nat(B.bin_two(), k), B.nat_to_bin(Nat.pow(2n, k)), bin_pow2_nat_eq(k))))

law u32_shrn_spec:
  for +a: U32
  for +k: Nat
  {Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_div(B.u32_to_bin(a), B.nat_to_bin(Nat.pow(2n, k))), B.bin_zero()) == B.u32_to_bin(U32.shrn(a, k)) : B.Bin}
def u32_shrn_spec(a, k):
  Equal.sym(B.Bin, B.u32_to_bin(U32.shrn(a, k)),
    Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_div(B.u32_to_bin(a), B.nat_to_bin(Nat.pow(2n, k))), B.bin_zero()),
    Equal.trans(B.Bin, B.u32_to_bin(U32.shrn(a, k)),
      Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_div(B.u32_to_bin(a), B.bin_pow_nat(B.bin_two(), k)), B.bin_zero()),
      Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_div(B.u32_to_bin(a), B.nat_to_bin(Nat.pow(2n, k))), B.bin_zero()),
      UL.u32_shrn_bin_nat(a, k),
      Equal.cong(B.Bin, B.Bin, p => Bool.pick(B.Bin, Nat.is_lt(k, 32n), B.bin_div(B.u32_to_bin(a), p), B.bin_zero()),
        B.bin_pow_nat(B.bin_two(), k), B.nat_to_bin(Nat.pow(2n, k)), bin_pow2_nat_eq(k))))

law nat_add_bin_r:
  for +a: Nat
  for +b: B.Bin
  {B.bin_to_nat(B.bin_add(B.nat_to_bin(a), b)) == Nat.add(a, B.bin_to_nat(b)) : Nat}
def nat_add_bin_r(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_add(B.nat_to_bin(a), b)), Nat.add(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(b)), Nat.add(a, B.bin_to_nat(b)),
    BL.bin_to_nat_add(B.nat_to_bin(a), b),
    Equal.cong(Nat, Nat, k => Nat.add(k, B.bin_to_nat(b)), B.bin_to_nat(B.nat_to_bin(a)), a, BL.bin_to_nat_nat_to_bin(a)))

law nat_add_bin_l:
  for +a: B.Bin
  for +b: Nat
  {B.bin_to_nat(B.bin_add(a, B.nat_to_bin(b))) == Nat.add(B.bin_to_nat(a), b) : Nat}
def nat_add_bin_l(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_add(a, B.nat_to_bin(b))), Nat.add(B.bin_to_nat(a), B.bin_to_nat(B.nat_to_bin(b))), Nat.add(B.bin_to_nat(a), b),
    BL.bin_to_nat_add(a, B.nat_to_bin(b)),
    Equal.cong(Nat, Nat, k => Nat.add(B.bin_to_nat(a), k), B.bin_to_nat(B.nat_to_bin(b)), b, BL.bin_to_nat_nat_to_bin(b)))

law nat_sub_bin_r:
  for +a: Nat
  for +b: B.Bin
  {B.bin_to_nat(B.bin_sub(B.nat_to_bin(a), b)) == Nat.sub(a, B.bin_to_nat(b)) : Nat}
def nat_sub_bin_r(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_sub(B.nat_to_bin(a), b)), Nat.sub(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(b)), Nat.sub(a, B.bin_to_nat(b)),
    BL.bin_to_nat_sub(B.nat_to_bin(a), b),
    Equal.cong(Nat, Nat, k => Nat.sub(k, B.bin_to_nat(b)), B.bin_to_nat(B.nat_to_bin(a)), a, BL.bin_to_nat_nat_to_bin(a)))

law nat_sub_bin_l:
  for +a: B.Bin
  for +b: Nat
  {B.bin_to_nat(B.bin_sub(a, B.nat_to_bin(b))) == Nat.sub(B.bin_to_nat(a), b) : Nat}
def nat_sub_bin_l(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_sub(a, B.nat_to_bin(b))), Nat.sub(B.bin_to_nat(a), B.bin_to_nat(B.nat_to_bin(b))), Nat.sub(B.bin_to_nat(a), b),
    BL.bin_to_nat_sub(a, B.nat_to_bin(b)),
    Equal.cong(Nat, Nat, k => Nat.sub(B.bin_to_nat(a), k), B.bin_to_nat(B.nat_to_bin(b)), b, BL.bin_to_nat_nat_to_bin(b)))

law nat_mul_bin_r:
  for +a: Nat
  for +b: B.Bin
  {B.bin_to_nat(B.bin_mul(B.nat_to_bin(a), b)) == Nat.mul(a, B.bin_to_nat(b)) : Nat}
def nat_mul_bin_r(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_mul(B.nat_to_bin(a), b)), Nat.mul(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(b)), Nat.mul(a, B.bin_to_nat(b)),
    BL.bin_to_nat_mul(B.nat_to_bin(a), b),
    Equal.cong(Nat, Nat, k => Nat.mul(k, B.bin_to_nat(b)), B.bin_to_nat(B.nat_to_bin(a)), a, BL.bin_to_nat_nat_to_bin(a)))

law nat_mul_bin_l:
  for +a: B.Bin
  for +b: Nat
  {B.bin_to_nat(B.bin_mul(a, B.nat_to_bin(b))) == Nat.mul(B.bin_to_nat(a), b) : Nat}
def nat_mul_bin_l(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_mul(a, B.nat_to_bin(b))), Nat.mul(B.bin_to_nat(a), B.bin_to_nat(B.nat_to_bin(b))), Nat.mul(B.bin_to_nat(a), b),
    BL.bin_to_nat_mul(a, B.nat_to_bin(b)),
    Equal.cong(Nat, Nat, k => Nat.mul(B.bin_to_nat(a), k), B.bin_to_nat(B.nat_to_bin(b)), b, BL.bin_to_nat_nat_to_bin(b)))

law nat_div_bin_r:
  for +a: Nat
  for +b: B.Bin
  {B.bin_to_nat(B.bin_div(B.nat_to_bin(a), b)) == Nat.div(a, B.bin_to_nat(b)) : Nat}
def nat_div_bin_r(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_div(B.nat_to_bin(a), b)), Nat.div(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(b)), Nat.div(a, B.bin_to_nat(b)),
    BL.bin_to_nat_div(B.nat_to_bin(a), b),
    Equal.cong(Nat, Nat, k => Nat.div(k, B.bin_to_nat(b)), B.bin_to_nat(B.nat_to_bin(a)), a, BL.bin_to_nat_nat_to_bin(a)))

law nat_div_bin_l:
  for +a: B.Bin
  for +b: Nat
  {B.bin_to_nat(B.bin_div(a, B.nat_to_bin(b))) == Nat.div(B.bin_to_nat(a), b) : Nat}
def nat_div_bin_l(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_div(a, B.nat_to_bin(b))), Nat.div(B.bin_to_nat(a), B.bin_to_nat(B.nat_to_bin(b))), Nat.div(B.bin_to_nat(a), b),
    BL.bin_to_nat_div(a, B.nat_to_bin(b)),
    Equal.cong(Nat, Nat, k => Nat.div(B.bin_to_nat(a), k), B.bin_to_nat(B.nat_to_bin(b)), b, BL.bin_to_nat_nat_to_bin(b)))

law nat_mod_bin_r:
  for +a: Nat
  for +b: B.Bin
  {B.bin_to_nat(B.bin_mod(B.nat_to_bin(a), b)) == Nat.mod(a, B.bin_to_nat(b)) : Nat}
def nat_mod_bin_r(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_mod(B.nat_to_bin(a), b)), Nat.mod(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(b)), Nat.mod(a, B.bin_to_nat(b)),
    BL.bin_to_nat_mod(B.nat_to_bin(a), b),
    Equal.cong(Nat, Nat, k => Nat.mod(k, B.bin_to_nat(b)), B.bin_to_nat(B.nat_to_bin(a)), a, BL.bin_to_nat_nat_to_bin(a)))

law nat_mod_bin_l:
  for +a: B.Bin
  for +b: Nat
  {B.bin_to_nat(B.bin_mod(a, B.nat_to_bin(b))) == Nat.mod(B.bin_to_nat(a), b) : Nat}
def nat_mod_bin_l(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_mod(a, B.nat_to_bin(b))), Nat.mod(B.bin_to_nat(a), B.bin_to_nat(B.nat_to_bin(b))), Nat.mod(B.bin_to_nat(a), b),
    BL.bin_to_nat_mod(a, B.nat_to_bin(b)),
    Equal.cong(Nat, Nat, k => Nat.mod(B.bin_to_nat(a), k), B.bin_to_nat(B.nat_to_bin(b)), b, BL.bin_to_nat_nat_to_bin(b)))

law nat_is_eq_bin_r:
  for +a: Nat
  for +b: B.Bin
  {B.bin_is_eq(B.nat_to_bin(a), b) == Nat.is_eq(a, B.bin_to_nat(b)) : Bool}
def nat_is_eq_bin_r(a, b):
  Equal.trans(Bool, B.bin_is_eq(B.nat_to_bin(a), b), Nat.is_eq(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(b)), Nat.is_eq(a, B.bin_to_nat(b)),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), B.bin_cmp(B.nat_to_bin(a), b), Nat.cmp(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(b)), BL.bin_cmp_to_nat(B.nat_to_bin(a), b)),
    Equal.cong(Nat, Bool, k => Nat.is_eq(k, B.bin_to_nat(b)), B.bin_to_nat(B.nat_to_bin(a)), a, BL.bin_to_nat_nat_to_bin(a)))

law nat_is_eq_bin_l:
  for +a: B.Bin
  for +b: Nat
  {B.bin_is_eq(a, B.nat_to_bin(b)) == Nat.is_eq(B.bin_to_nat(a), b) : Bool}
def nat_is_eq_bin_l(a, b):
  Equal.trans(Bool, B.bin_is_eq(a, B.nat_to_bin(b)), Nat.is_eq(B.bin_to_nat(a), B.bin_to_nat(B.nat_to_bin(b))), Nat.is_eq(B.bin_to_nat(a), b),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), B.bin_cmp(a, B.nat_to_bin(b)), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(B.nat_to_bin(b))), BL.bin_cmp_to_nat(a, B.nat_to_bin(b))),
    Equal.cong(Nat, Bool, k => Nat.is_eq(B.bin_to_nat(a), k), B.bin_to_nat(B.nat_to_bin(b)), b, BL.bin_to_nat_nat_to_bin(b)))

law nat_is_lt_bin_r:
  for +a: Nat
  for +b: B.Bin
  {B.bin_is_lt(B.nat_to_bin(a), b) == Nat.is_lt(a, B.bin_to_nat(b)) : Bool}
def nat_is_lt_bin_r(a, b):
  Equal.trans(Bool, B.bin_is_lt(B.nat_to_bin(a), b), Nat.is_lt(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(b)), Nat.is_lt(a, B.bin_to_nat(b)),
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), B.bin_cmp(B.nat_to_bin(a), b), Nat.cmp(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(b)), BL.bin_cmp_to_nat(B.nat_to_bin(a), b)),
    Equal.cong(Nat, Bool, k => Nat.is_lt(k, B.bin_to_nat(b)), B.bin_to_nat(B.nat_to_bin(a)), a, BL.bin_to_nat_nat_to_bin(a)))

law nat_is_lt_bin_l:
  for +a: B.Bin
  for +b: Nat
  {B.bin_is_lt(a, B.nat_to_bin(b)) == Nat.is_lt(B.bin_to_nat(a), b) : Bool}
def nat_is_lt_bin_l(a, b):
  Equal.trans(Bool, B.bin_is_lt(a, B.nat_to_bin(b)), Nat.is_lt(B.bin_to_nat(a), B.bin_to_nat(B.nat_to_bin(b))), Nat.is_lt(B.bin_to_nat(a), b),
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), B.bin_cmp(a, B.nat_to_bin(b)), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(B.nat_to_bin(b))), BL.bin_cmp_to_nat(a, B.nat_to_bin(b))),
    Equal.cong(Nat, Bool, k => Nat.is_lt(B.bin_to_nat(a), k), B.bin_to_nat(B.nat_to_bin(b)), b, BL.bin_to_nat_nat_to_bin(b)))

law nat_is_le_bin_r:
  for +a: Nat
  for +b: B.Bin
  {B.bin_is_le(B.nat_to_bin(a), b) == Nat.is_le(a, B.bin_to_nat(b)) : Bool}
def nat_is_le_bin_r(a, b):
  Equal.trans(Bool, B.bin_is_le(B.nat_to_bin(a), b), Nat.is_le(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(b)), Nat.is_le(a, B.bin_to_nat(b)),
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), B.bin_cmp(B.nat_to_bin(a), b), Nat.cmp(B.bin_to_nat(B.nat_to_bin(a)), B.bin_to_nat(b)), BL.bin_cmp_to_nat(B.nat_to_bin(a), b)),
    Equal.cong(Nat, Bool, k => Nat.is_le(k, B.bin_to_nat(b)), B.bin_to_nat(B.nat_to_bin(a)), a, BL.bin_to_nat_nat_to_bin(a)))

law nat_is_le_bin_l:
  for +a: B.Bin
  for +b: Nat
  {B.bin_is_le(a, B.nat_to_bin(b)) == Nat.is_le(B.bin_to_nat(a), b) : Bool}
def nat_is_le_bin_l(a, b):
  Equal.trans(Bool, B.bin_is_le(a, B.nat_to_bin(b)), Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(B.nat_to_bin(b))), Nat.is_le(B.bin_to_nat(a), b),
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), B.bin_cmp(a, B.nat_to_bin(b)), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(B.nat_to_bin(b))), BL.bin_cmp_to_nat(a, B.nat_to_bin(b))),
    Equal.cong(Nat, Bool, k => Nat.is_le(B.bin_to_nat(a), k), B.bin_to_nat(B.nat_to_bin(b)), b, BL.bin_to_nat_nat_to_bin(b)))

law nat_is_eq_bin_bb:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_is_eq(a, b) == Nat.is_eq(B.bin_to_nat(a), B.bin_to_nat(b)) : Bool}
def nat_is_eq_bin_bb(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), B.bin_cmp(a, b), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)), BL.bin_cmp_to_nat(a, b))

law nat_is_lt_bin_bb:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_is_lt(a, b) == Nat.is_lt(B.bin_to_nat(a), B.bin_to_nat(b)) : Bool}
def nat_is_lt_bin_bb(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), B.bin_cmp(a, b), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)), BL.bin_cmp_to_nat(a, b))

law nat_is_le_bin_bb:
  for +a: B.Bin
  for +b: B.Bin
  {B.bin_is_le(a, b) == Nat.is_le(B.bin_to_nat(a), B.bin_to_nat(b)) : Bool}
def nat_is_le_bin_bb(a, b):
  Equal.cong(Cmp, Bool, c => Cmp.is_le(c), B.bin_cmp(a, b), Nat.cmp(B.bin_to_nat(a), B.bin_to_nat(b)), BL.bin_cmp_to_nat(a, b))

law nat_is_eq_to_bin:
  for +a: Nat
  for +b: Nat
  {B.bin_is_eq(B.nat_to_bin(a), B.nat_to_bin(b)) == Nat.is_eq(a, b) : Bool}
def nat_is_eq_to_bin(a, b):
  Equal.trans(Bool, B.bin_is_eq(B.nat_to_bin(a), B.nat_to_bin(b)), Nat.is_eq(a, B.bin_to_nat(B.nat_to_bin(b))), Nat.is_eq(a, b),
    nat_is_eq_bin_r(a, B.nat_to_bin(b)),
    Equal.cong(Nat, Bool, k => Nat.is_eq(a, k), B.bin_to_nat(B.nat_to_bin(b)), b, BL.bin_to_nat_nat_to_bin(b)))

law nat_is_lt_to_bin:
  for +a: Nat
  for +b: Nat
  {B.bin_is_lt(B.nat_to_bin(a), B.nat_to_bin(b)) == Nat.is_lt(a, b) : Bool}
def nat_is_lt_to_bin(a, b):
  Equal.trans(Bool, B.bin_is_lt(B.nat_to_bin(a), B.nat_to_bin(b)), Nat.is_lt(a, B.bin_to_nat(B.nat_to_bin(b))), Nat.is_lt(a, b),
    nat_is_lt_bin_r(a, B.nat_to_bin(b)),
    Equal.cong(Nat, Bool, k => Nat.is_lt(a, k), B.bin_to_nat(B.nat_to_bin(b)), b, BL.bin_to_nat_nat_to_bin(b)))

law nat_is_le_to_bin:
  for +a: Nat
  for +b: Nat
  {B.bin_is_le(B.nat_to_bin(a), B.nat_to_bin(b)) == Nat.is_le(a, b) : Bool}
def nat_is_le_to_bin(a, b):
  Equal.trans(Bool, B.bin_is_le(B.nat_to_bin(a), B.nat_to_bin(b)), Nat.is_le(a, B.bin_to_nat(B.nat_to_bin(b))), Nat.is_le(a, b),
    nat_is_le_bin_r(a, B.nat_to_bin(b)),
    Equal.cong(Nat, Bool, k => Nat.is_le(a, k), B.bin_to_nat(B.nat_to_bin(b)), b, BL.bin_to_nat_nat_to_bin(b)))

law nat_add_to_bin:
  for +a: Nat
  for +b: Nat
  {B.bin_to_nat(B.bin_add(B.nat_to_bin(a), B.nat_to_bin(b))) == Nat.add(a, b) : Nat}
def nat_add_to_bin(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_add(B.nat_to_bin(a), B.nat_to_bin(b))), B.bin_to_nat(B.nat_to_bin(Nat.add(a, b))), Nat.add(a, b),
    Equal.cong(B.Bin, Nat, k => B.bin_to_nat(k), B.bin_add(B.nat_to_bin(a), B.nat_to_bin(b)), B.nat_to_bin(Nat.add(a, b)),
      Equal.sym(B.Bin, B.nat_to_bin(Nat.add(a, b)), B.bin_add(B.nat_to_bin(a), B.nat_to_bin(b)), BL.bin_add_nat(a, b))),
    BL.bin_to_nat_nat_to_bin(Nat.add(a, b)))

law nat_sub_to_bin:
  for +a: Nat
  for +b: Nat
  {B.bin_to_nat(B.bin_sub(B.nat_to_bin(a), B.nat_to_bin(b))) == Nat.sub(a, b) : Nat}
def nat_sub_to_bin(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_sub(B.nat_to_bin(a), B.nat_to_bin(b))), B.bin_to_nat(B.nat_to_bin(Nat.sub(a, b))), Nat.sub(a, b),
    Equal.cong(B.Bin, Nat, k => B.bin_to_nat(k), B.bin_sub(B.nat_to_bin(a), B.nat_to_bin(b)), B.nat_to_bin(Nat.sub(a, b)),
      Equal.sym(B.Bin, B.nat_to_bin(Nat.sub(a, b)), B.bin_sub(B.nat_to_bin(a), B.nat_to_bin(b)), BL.bin_sub_nat(a, b))),
    BL.bin_to_nat_nat_to_bin(Nat.sub(a, b)))

law nat_mul_to_bin:
  for +a: Nat
  for +b: Nat
  {B.bin_to_nat(B.bin_mul(B.nat_to_bin(a), B.nat_to_bin(b))) == Nat.mul(a, b) : Nat}
def nat_mul_to_bin(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_mul(B.nat_to_bin(a), B.nat_to_bin(b))), B.bin_to_nat(B.nat_to_bin(Nat.mul(a, b))), Nat.mul(a, b),
    Equal.cong(B.Bin, Nat, k => B.bin_to_nat(k), B.bin_mul(B.nat_to_bin(a), B.nat_to_bin(b)), B.nat_to_bin(Nat.mul(a, b)),
      Equal.sym(B.Bin, B.nat_to_bin(Nat.mul(a, b)), B.bin_mul(B.nat_to_bin(a), B.nat_to_bin(b)), BL.bin_mul_nat(a, b))),
    BL.bin_to_nat_nat_to_bin(Nat.mul(a, b)))

law nat_div_to_bin:
  for +a: Nat
  for +b: Nat
  {B.bin_to_nat(B.bin_div(B.nat_to_bin(a), B.nat_to_bin(b))) == Nat.div(a, b) : Nat}
def nat_div_to_bin(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_div(B.nat_to_bin(a), B.nat_to_bin(b))), B.bin_to_nat(B.nat_to_bin(Nat.div(a, b))), Nat.div(a, b),
    Equal.cong(B.Bin, Nat, k => B.bin_to_nat(k), B.bin_div(B.nat_to_bin(a), B.nat_to_bin(b)), B.nat_to_bin(Nat.div(a, b)),
      Equal.sym(B.Bin, B.nat_to_bin(Nat.div(a, b)), B.bin_div(B.nat_to_bin(a), B.nat_to_bin(b)), BL.bin_div_nat(a, b))),
    BL.bin_to_nat_nat_to_bin(Nat.div(a, b)))

law nat_mod_to_bin:
  for +a: Nat
  for +b: Nat
  {B.bin_to_nat(B.bin_mod(B.nat_to_bin(a), B.nat_to_bin(b))) == Nat.mod(a, b) : Nat}
def nat_mod_to_bin(a, b):
  Equal.trans(Nat, B.bin_to_nat(B.bin_mod(B.nat_to_bin(a), B.nat_to_bin(b))), B.bin_to_nat(B.nat_to_bin(Nat.mod(a, b))), Nat.mod(a, b),
    Equal.cong(B.Bin, Nat, k => B.bin_to_nat(k), B.bin_mod(B.nat_to_bin(a), B.nat_to_bin(b)), B.nat_to_bin(Nat.mod(a, b)),
      Equal.sym(B.Bin, B.nat_to_bin(Nat.mod(a, b)), B.bin_mod(B.nat_to_bin(a), B.nat_to_bin(b)), BL.bin_mod_nat(a, b))),
    BL.bin_to_nat_nat_to_bin(Nat.mod(a, b)))

def nat_min_to_bin(+a: Nat, +b: Nat) -> {B.bin_to_nat(B.bin_min(B.nat_to_bin(a), B.nat_to_bin(b))) == Nat.min(a, b) : Nat}:
  %BL.bin_min_nat(a, b) : {B.bin_to_nat(_) == Nat.min(a, b) : Nat}
  BL.bin_to_nat_nat_to_bin(Nat.min(a, b))

def nat_max_to_bin(+a: Nat, +b: Nat) -> {B.bin_to_nat(B.bin_max(B.nat_to_bin(a), B.nat_to_bin(b))) == Nat.max(a, b) : Nat}:
  %BL.bin_max_nat(a, b) : {B.bin_to_nat(_) == Nat.max(a, b) : Nat}
  BL.bin_to_nat_nat_to_bin(Nat.max(a, b))

def word_bit_diff(d: Nat, n: Nat, a: Word(n), b: Word(n)) -> Bool:
  match d n:
    case 0n 1n+p:
      match a b:
        case WCon{ab, _} WCon{bb, _}: Bool.xor(ab, bb)
    case 1n+dp 1n+p:
      match a b:
        case WCon{_, at} WCon{_, bt}: word_bit_diff(dp, p, at, bt)
    case _ _: False{}

law cmp_is_eq_fin_same:
  for b: Bool
  for c: Cmp
  {Cmp.is_eq(Word.cmp.fin(b, b, c)) == Cmp.is_eq(c) : Bool}
def cmp_is_eq_fin_same(b, c):
  match b c:
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

law cmp_is_eq_fin_tf:
  for c: Cmp
  {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == False{} : Bool}
def cmp_is_eq_fin_tf(c):
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

law cmp_is_eq_fin_ft:
  for c: Cmp
  {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}
def cmp_is_eq_fin_ft(c):
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

law word_is_eq_neq_at:
  for d: Nat
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  for h: {word_bit_diff(d, n, a, b) == True{} : Bool}
  {Cmp.is_eq(Word.cmp(n, a, b)) == False{} : Bool}
def word_is_eq_neq_at(d, n, a, b, h):
  match d n:
    case 0n 0n: bool_absurd({Cmp.is_eq(Word.cmp(0n, a, b)) == False{} : Bool}, h)
    case 1n+dp 0n: bool_absurd({Cmp.is_eq(Word.cmp(0n, a, b)) == False{} : Bool}, h)
    case 0n 1n+p:
      match a b:
        case WCon{True{}, +at} WCon{False{}, +bt}: cmp_is_eq_fin_tf(Word.cmp(p, at, bt))
        case WCon{False{}, +at} WCon{True{}, +bt}: cmp_is_eq_fin_ft(Word.cmp(p, at, bt))
        case WCon{True{}, +at} WCon{True{}, +bt}: bool_absurd({Cmp.is_eq(Word.cmp(1n+p, WCon{True{}, at}, WCon{True{}, bt})) == False{} : Bool}, h)
        case WCon{False{}, +at} WCon{False{}, +bt}: bool_absurd({Cmp.is_eq(Word.cmp(1n+p, WCon{False{}, at}, WCon{False{}, bt})) == False{} : Bool}, h)
    case 1n+dp 1n+p:
      match a b:
        case WCon{True{}, +at} WCon{False{}, +bt}: cmp_is_eq_fin_tf(Word.cmp(p, at, bt))
        case WCon{False{}, +at} WCon{True{}, +bt}: cmp_is_eq_fin_ft(Word.cmp(p, at, bt))
        case WCon{True{}, +at} WCon{True{}, +bt}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)), False{},
            cmp_is_eq_fin_same(True{}, Word.cmp(p, at, bt)), word_is_eq_neq_at(dp, p, at, bt, h))
        case WCon{False{}, +at} WCon{False{}, +bt}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)), False{},
            cmp_is_eq_fin_same(False{}, Word.cmp(p, at, bt)), word_is_eq_neq_at(dp, p, at, bt, h))

law u32_neq_at:
  for d: Nat
  for +a: U32
  for +b: U32
  for h: {word_bit_diff(d, 32n, WL.u32_word(a), WL.u32_word(b)) == True{} : Bool}
  {U32.is_eq(a, b) == False{} : Bool}
def u32_neq_at(d, a, b, h):
  match a b:
    case U32{aw} U32{bw}: word_is_eq_neq_at(d, 32n, aw, bw, h)

law u32_bin_neq_at:
  for d: Nat
  for +a: U32
  for +b: U32
  for h: {word_bit_diff(d, 32n, WL.u32_word(a), WL.u32_word(b)) == True{} : Bool}
  {B.bin_is_eq(B.u32_to_bin(a), B.u32_to_bin(b)) == False{} : Bool}
def u32_bin_neq_at(d, a, b, h):
  Equal.trans(Bool, B.bin_is_eq(B.u32_to_bin(a), B.u32_to_bin(b)), U32.is_eq(a, b), False{},
    Equal.sym(Bool, U32.is_eq(a, b), B.bin_is_eq(B.u32_to_bin(a), B.u32_to_bin(b)), UL.u32_is_eq_bin(a, b)),
    u32_neq_at(d, a, b, h))

law str_eq_hd_neq:
  for d: Nat
  for +u: U32
  for +k: U32
  for +r1: String
  for +r2: String
  for h: {word_bit_diff(d, 32n, WL.u32_word(u), WL.u32_word(k)) == True{} : Bool}
  {String.eq(SCon{Chr{B.u32_from_bin(B.u32_to_bin(u))}, r1}, SCon{Chr{k}, r2}) == False{} : Bool}
def str_eq_hd_neq(d, u, k, r1, r2, h):
  %Equal.sym(U32, B.u32_from_bin(B.u32_to_bin(u)), u, UL.u32_from_to_bin(u)) : {String.eq.go(r1, r2, U32.is_eq(_, k)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(u, k), False{}, u32_neq_at(d, u, k, h)) : {String.eq.go(r1, r2, _) == False{} : Bool}
  {==}
`;

// ---------------------------------------------------------------------------
// Table construction, rendering, and meaning proof synthesis.
// ---------------------------------------------------------------------------

function buildTable(catalog: Catalog, sf: SpecFileAst, calledNames: Set<string>, products: ReadonlyMap<string, CatalogFn>,
  fields: ReturnType<typeof links>["adtFields"] | undefined): {
  cycle: FieldCycle | undefined;
  spine: FixedSpine | undefined;
  row: ReturnType<typeof natSpine>;
  tree: BinaryTree | undefined;
  cells: ReturnType<typeof indexedCells>;
  transition: ReturnType<typeof indexedTransition>;
  nested: IndexedMaybe | undefined;
  types: TypeInfo[];
  typeByAnTT: Map<string, TypeInfo>;
  typeByCode: Map<string, TypeInfo>;
  ctors: CtorEntry[];
  fns: FnEntry[];
  lits: LitEntry[];
  chain: NatTable | undefined;
  sizes: SizeEntry[];
  guards: GuardEntry[];
  defsByName: Map<string, DefAst>;
  unpackName: string | null;
  packName: string | null;
} {
  const nested = fields && !products.size ? indexedMaybe(catalog, sf, fields) : undefined;
  containerTypes(catalog, nested?.signatures ?? signatureTypes(catalog));
  if (catalog.generated.size > 0) {
    for (const first of catalog.generated.keys()) {
      const m = catalog.models.get(first);
      if (m) continue;
      if (first.startsWith("resume_") || first.startsWith("start_")) throw new FallbackReason(`IO continuation (${first})`);
      if (first.startsWith("apply_")) throw new FallbackReason(`closure dispatch (${first})`);
      if (!products.has(first)) throw new FallbackReason(`generated helper (${first})`);
    }
  }

  const allDefs = collectDefs(sf);
  const defsByName = new Map(allDefs.map((d) => [d.name, d]));
  const chain = natTable(catalog, defsByName);

  const litDefs: DefAst[] = [];
  const sizeDefs: DefAst[] = [];
  const guardDefs: DefAst[] = [];
  let unpackName: string | null = null;
  let packName: string | null = null;
  for (const d of allDefs) {
    if (isStrHelperDef(d)) continue;
    if (catalog.functions.has(d.name) || products.has(d.name) || chain?.helpers.has(d.name)) continue;
    const model = catalog.models.get(d.name);
    if (model === "unpack") { unpackName = d.name; continue; }
    if (model === "pack") { packName = d.name; continue; }
    if (model === "bits") throw new FallbackReason(TAKEN_APART);
    if (catalog.specs.guards.has(d.name)) {
      guardDefs.push(d);
      continue;
    }
    if (d.name.startsWith("b2r_size_") && d.sig.length === 2 && d.sig[1] === "ℕ") {
      sizeDefs.push(d);
      continue;
    }
    if ((d.name.startsWith("lit_") || d.name.startsWith("b2r_any_")) && d.sig.length === 1 && d.eqs.length === 1) {
      litDefs.push(d);
      continue;
    }
    if (d.name.endsWith("-calls") && !calledNames.has(d.name)) continue;
    if (isLawLimitHelper(d.name) && !calledNames.has(d.name)) continue;
    if (d.name.startsWith("U32_") && (d.name.includes("word") || d.name.includes("Word"))) {
      throw new FallbackReason(`Word helper (${d.name})`);
    }
    throw new FallbackReason(`auxiliary spec definition (${d.name})`);
  }

  const { mentionsExcludedType, isEffectStep } = specTypeScope(catalog);
  let discovered = true;
  while (discovered) {
    discovered = false;
    for (const [anttType, rawBend] of [...catalog.byTarget.entries()]) {
      if (anttType === "Word") continue;
      const bend = normBendType(rawBend);
      if (mentionsExcludedType(bend) || bend === "Empty" || bend.startsWith("&")) continue;
      if (wordWidthOf(bend) !== null) continue;
      const base = typeRoot(bend);
      const key = catalog.byName.get(base);
      const adt = key ? catalog.source.book.tlds[key] : undefined;
      if (adt?.$ === "Def" && !["Pair", "Or", "Set"].includes(base)) continue;
      if (adt?.$ === "ADT" && adt.c.length === 0) continue;
      const probeBend = replaceFirstWordWidth(bend, "0n") ?? bend;
      let vs;
      try { vs = catalog.variants(probeBend, anttType); } catch { continue; }
      const schema = catalog.data.get(anttType);
      if (!schema) continue;
      for (const v of vs) {
        const liveAnTTs = schema.get(v.tag);
        if (!liveAnTTs) continue;
        let idx = 0;
        for (const f of v.fields) {
          if (f.erased || f.proof) continue;
          const ft = liveAnTTs[idx++]!;
          if (ft && ft !== "ℕ" && ft !== "Bool" && !catalog.byTarget.has(ft) && catalog.specs.data.has(ft)) {
            catalog.byTarget.set(ft, normBendType(f.type));
            discovered = true;
          }
        }
      }
    }
  }

  // A closed law may be the only origin of a List and its size helper.
  // Use the checked equality's type, never a quantity guessed from the
  // constructor suffix. The usual variants, signatures and size proofs follow.
  const lawLists = new Map<string, string>();
  for (const [key, decl] of Object.entries(catalog.source.book.tlds)) {
    if (!key.startsWith("L:") || decl.$ !== "Def" || !decl.l) continue;
    const claim = catalog.source.bend.term_lower(decl.T);
    if (claim.$ !== "Eql") continue;
    const ty = catalog.source.show(claim.T);
    if (!ty.startsWith("List<")) continue;
    const name = catalog.label(ty);
    if (catalog.byTarget.has(name) || !catalog.specs.data.has(name)) continue;
    if (lawLists.has(name) && lawLists.get(name) !== ty) throw new FallbackReason(`different Bend types for ${name}`);
    lawLists.set(name, ty);
  }
  for (const [name, ty] of lawLists) catalog.register(ty, name);

  const specTypes = [...catalog.specs.data.keys()].filter((t) => t !== "Bool" && t !== "ℕ");
  const mutualPair = sf.items.some(it => it.k === "IMutData" && it.ds.length === 2);
  const familyFields = products.size || nested ? undefined : fields;
  const spine = mutualPair && familyFields ? fixedSpine(catalog, specTypes, familyFields) : undefined;
  const tree = mutualPair && familyFields && !spine ? binaryTree(catalog, specTypes, familyFields) : undefined;
  const row = mutualPair && familyFields && !spine && !tree ? natSpine(catalog, specTypes, familyFields) : undefined;
  const indexed = spine ?? tree ?? row;
  // The unit fibre occurs only under Row, not in any public signature.
  if (row) catalog.register("Unit", "Unit");
  const cells = familyFields && !mutualPair && !litDefs.length && !sizeDefs.length && !chain
    ? indexedCells(catalog, specTypes, familyFields) : undefined;
  const transition = familyFields && !mutualPair && !litDefs.length && !sizeDefs.length && !chain && !cells
    ? indexedTransition(catalog, specTypes, familyFields) : undefined;
  const twoIndices = cells ?? transition;
  for (const [anttType] of catalog.specs.data.entries()) {
    if (anttType === "Bool" || anttType === "ℕ") continue;
    if (isEffectStep(anttType) || anttType.startsWith("After") || anttType.startsWith("Frames")) {
      throw new FallbackReason(`IO datatype (${anttType})`);
    }
    if (/^Fn\w+To/.test(anttType)) throw new FallbackReason(`closure datatype (${anttType})`);
    if (anttType === "Hidden") throw new FallbackReason("opaque Hidden datatype");
    if (anttType === "Word") {
      catalog.byTarget.set("Word", "Word(0n)");
      continue;
    }
    // The pair is internal to the indexed encoding, not a source signature.
    if (anttType !== indexed?.inner && !catalog.byTarget.has(anttType)) {
      const schema = catalog.data.get(anttType);
      if (anttType === "Empty") {
        catalog.byTarget.set("Empty", "Empty");
      } else if (
        schema &&
        schema.size === 2 &&
        schema.get("SNil")?.length === 0 &&
        schema.get("SCon")?.length === 2 &&
        schema.get("SCon")![0] === "ℕ" &&
        schema.get("SCon")![1] === anttType
      ) {
        catalog.byTarget.set(anttType, "String");
      } else {
        throw new FallbackReason(`unregistered spec datatype (${anttType})`);
      }
    }
  }

  const numInfo: TypeInfo = {
    code: "Num", antt: "ℕ", bend: "Nat", elType: "Nat",
    mirrored: false, canReify: false, canReifyLossy: false, encName: null, decName: null, decEncName: null,
    widthParam: false, bendTemplate: null, lenName: null, toBendName: null, substName: null,
    isData: true, isEmpty: false, variants: [],
  };
  const booInfo: TypeInfo = {
    code: "Boo", antt: "Bool", bend: "Bool", elType: "Bool",
    mirrored: false, canReify: false, canReifyLossy: false, encName: null, decName: null, decEncName: null,
    widthParam: false, bendTemplate: null, lenName: null, toBendName: null, substName: null,
    isData: true, isEmpty: false, variants: [],
  };
  const types: TypeInfo[] = [numInfo, booInfo];
  const typeByAnTT = new Map<string, TypeInfo>([["ℕ", numInfo], ["Bool", booInfo]]);

  if (sf.imports.some((i) => i.k === "ImpUse" && i.alias === "b2r_float")) {
    const f32Info: TypeInfo = { ...numInfo, code: "F32T", antt: F32_TYPE, bend: "F32", elType: "F32" };
    types.push(f32Info);
    typeByAnTT.set(F32_TYPE, f32Info);
  }

  const cycle = mutualPair ? fieldCycle(catalog, specTypes) : undefined;
  const carriers = cycle ?? indexed;
  const rawMeta = new Map<string, {
    readonly cycleCtor?: string;
    bend: string;
    isData: boolean;
    isEmpty: boolean;
    hasHiddenOrProof: boolean;
    hasLossyField: boolean;
    widthParam: boolean;
    bendTemplate: string | null;
    variants: TypeInfo["variants"];
    deps: Set<string>;
  }>();

  for (const anttType of specTypes) {
    if (twoIndices?.target === anttType) {
      // Native target carrier only. Never decode without both indices.
      rawMeta.set(anttType, {
        bend: `M_${anttType}`, isData: true, isEmpty: false, hasHiddenOrProof: false,
        hasLossyField: false, widthParam: false, bendTemplate: null,
        variants: cells ? spineVariants(catalog, anttType) : cycleVariants(catalog, anttType), deps: new Set(),
      });
      continue;
    }
    // Only the pair shares a reciprocal edge. Cmp and the Maybe index stay ordinary ADTs.
    const paired = carriers && (anttType === carriers.outer || anttType === carriers.inner);
    if (paired || (nested && [nested.union, nested.one, nested.two].includes(anttType))) {
      const variants = spine || row ? spineVariants(catalog, anttType, row ? "Nat" : "U32") : cycleVariants(catalog, anttType);
      rawMeta.set(anttType, {
        bend: `M_${anttType}`, isData: true, isEmpty: false, hasHiddenOrProof: false,
        hasLossyField: false, widthParam: false, bendTemplate: null, variants,
        deps: new Set(paired ? [anttType === carriers.outer ? carriers.inner : carriers.outer]
          : variants.flatMap(v => v.liveFieldAnTTs).filter(t => t !== "ℕ")),
      });
      continue;
    }
    if (anttType === "Word") {
      rawMeta.set("Word", {
        bend: "Word(0n)",
        isData: true,
        isEmpty: false,
        hasHiddenOrProof: false,
        hasLossyField: true,
        widthParam: true,
        bendTemplate: "Word($k)",
        variants: [
          { antt: "WNil", bend: "WNil", liveFieldAnTTs: [], liveFieldBends: [], allFields: [] },
          {
            antt: "WCon",
            bend: "WCon",
            liveFieldAnTTs: ["Bool", "Word"],
            liveFieldBends: ["Bool", "Word($p)"],
            allFields: [{ name: "b", type: "Bool" }, { name: "t", type: "Word($p)" }],
          },
        ],
        deps: new Set(),
      });
      continue;
    }

    const bend = normBendType(catalog.byTarget.get(anttType)!);
    const ex = mentionsExcludedType(bend);
    if (ex) throw new FallbackReason(`${ex} in datatype ${anttType}`);
    const schema = catalog.data.get(anttType)!;
    const deps = new Set<string>();
    for (const fields of schema.values()) {
      for (const f of fields) if (f !== anttType && f !== "ℕ" && f !== "Bool") deps.add(f);
    }

    const base = typeRoot(bend);
    const key = catalog.byName.get(base);
    const adt = key ? catalog.source.book.tlds[key] : undefined;
    const cycleCtor = cycleConstructor(catalog, bend, anttType);
    if (bend === "Empty" || (adt?.$ === "ADT" && adt.c.length === 0) || cycleCtor) {
      rawMeta.set(anttType, {
        bend, isData: isBendData(catalog, bend), isEmpty: true, cycleCtor,
        hasHiddenOrProof: true, hasLossyField: false, widthParam: false, bendTemplate: null, variants: [], deps,
      });
      continue;
    }

    const nonDepExists = /^&_:(.+?) -> (.+)$/.exec(bend);
    if ((bend.startsWith("&") && (!nonDepExists || nonDepExists[2]!.startsWith("{"))) ||
        (adt?.$ === "Def" && !["Pair", "Or", "Set"].includes(base))) {
      throw new FallbackReason(`dependent/indexed datatype ${anttType} (${bend})`);
    }

    const tpl = replaceFirstWordWidth(bend, "$k");
    const isWidthContainer = tpl !== null && !/\bWord\b/.test(tpl.replace("Word($k)", ""));
    const probeBend = isWidthContainer ? tpl!.replace("Word($k)", "Word(0n)") : bend;

    let bendVariants;
    // Keep the index symbolic in every field, including recursive tails.
    // The zero-width probe is only for declarations that need a closed type.
    try { bendVariants = catalog.variants(isWidthContainer ? tpl! : bend, anttType); }
    catch (e) { throw new FallbackReason(`unsupported datatype ${anttType} (${message(e)})`); }

    let hasHiddenOrProof = false;
    let hasLossyField = isWidthContainer;
    const variants: TypeInfo["variants"] = [];
    for (const v of bendVariants) {
      const liveAnTTs = schema.get(v.tag)!;
      const liveBends: string[] = [];
      for (const f of v.fields) {
        if (f.erased || f.proof) { hasHiddenOrProof = true; continue; }
        const ft = normBendType(f.type);
        const fex = mentionsExcludedType(ft);
        if (fex) throw new FallbackReason(`${fex} in ${anttType}.${v.tag}`);
        if (ft === "U32" || ft === "Char") hasLossyField = true;
        liveBends.push(ft);
      }
      const allFields = isWidthContainer ? v.fields.map((f) => ({ ...f, type: f.type.replaceAll("$k", "0n") })) : v.fields;
      variants.push({ antt: v.tag, bend: v.key, liveFieldAnTTs: liveAnTTs, liveFieldBends: liveBends, allFields });
    }
    if (probeBend.includes("<")) {
      for (const arg of typeArgs(probeBend)) {
        if (/^[a-z]\w*$/.test(arg)) throw new FallbackReason(`indexed datatype ${anttType} (${bend})`);
      }
    }
    rawMeta.set(anttType, {
      bend: probeBend, isData: isBendData(catalog, probeBend), isEmpty: false,
      hasHiddenOrProof, hasLossyField, widthParam: isWidthContainer, bendTemplate: isWidthContainer ? tpl : null,
      variants, deps,
    });
  }

  // Tarjan SCC ordering: allow mutually recursive SCCs ONLY when every member is a Bend-native non-mirrored Data ADT.
  const sccIndex = new Map<string, number>();
  const sccLow = new Map<string, number>();
  const onStack = new Set<string>();
  const stack: string[] = [];
  let nextIdx = 0;
  const sccs: string[][] = [];
  function strongConnect(v: string) {
    sccIndex.set(v, nextIdx);
    sccLow.set(v, nextIdx);
    nextIdx++;
    stack.push(v);
    onStack.add(v);
    for (const d of rawMeta.get(v)!.deps) {
      if (!rawMeta.has(d)) continue;
      if (!sccIndex.has(d)) {
        strongConnect(d);
        sccLow.set(v, Math.min(sccLow.get(v)!, sccLow.get(d)!));
      } else if (onStack.has(d)) {
        sccLow.set(v, Math.min(sccLow.get(v)!, sccIndex.get(d)!));
      }
    }
    if (sccLow.get(v) === sccIndex.get(v)) {
      const comp: string[] = [];
      while (true) {
        const w = stack.pop()!;
        onStack.delete(w);
        comp.push(w);
        if (w === v) break;
      }
      sccs.push(comp);
    }
  }
  for (const t of specTypes) if (!sccIndex.has(t)) strongConnect(t);

  const ordered: string[] = [];
  for (const comp of sccs) {
    for (const t of comp) ordered.push(t);
  }

  const lossyMap = new Map<string, boolean>();
  const mirroredMap = new Map<string, boolean>();
  for (const t of ordered) {
    const m = rawMeta.get(t)!;
    let lossy = m.hasLossyField;
    for (const d of m.deps) if (lossyMap.get(d)) lossy = true;
    lossyMap.set(t, lossy);
    let mirror = !m.isData || m.isEmpty || m.hasHiddenOrProof || lossy || m.widthParam || m.bend === "Set" || m.bend.includes("<&>");
    for (const d of m.deps) if (mirroredMap.get(d)) mirror = true;
    mirroredMap.set(t, mirror);
  }
  let changed = true;
  while (changed) {
    changed = false;
    for (const t of ordered) {
      for (const d of rawMeta.get(t)!.deps) {
        if (lossyMap.get(d) && !lossyMap.get(t)) { lossyMap.set(t, true); mirroredMap.set(t, true); changed = true; }
        if (mirroredMap.get(d) && !mirroredMap.get(t)) { mirroredMap.set(t, true); changed = true; }
      }
    }
  }
  for (const comp of sccs) {
    if (comp.length > 1 && comp.some((t) => mirroredMap.get(t))) {
      throw new FallbackReason(`mutually recursive datatypes (${comp[0]})`);
    }
  }

  for (const anttType of ordered) {
    const m = rawMeta.get(anttType)!;
    const mirrored = mirroredMap.get(anttType)!;
    const lossy = lossyMap.get(anttType)!;
    const code = "T_" + anttType;
    const elType = mirrored ? "M_" + anttType : m.bend;
    let canDec = mirrored && !m.isEmpty && !m.hasHiddenOrProof;
    if (canDec) {
      for (const d of m.deps) {
        const depInfo = typeByAnTT.get(d);
        if (depInfo && depInfo.mirrored && !depInfo.decName) canDec = false;
      }
    }
    const nonDepEx = /^&_:(.+?) -> (.+)$/.exec(m.bend);
    const bendStr = nonDepEx && !nonDepEx[2]!.startsWith("{") ? `Pair(${nonDepEx[1]!.trim()}, ${nonDepEx[2]!.trim()})` : m.bend;
    const isWord = anttType === "Word";
    const canContainerSubst =
      m.widthParam &&
      !isWord &&
      m.variants.length === 1 &&
      m.variants[0]!.liveFieldAnTTs.filter((ft) => ft === "Word").length === 1 &&
      m.variants[0]!.liveFieldAnTTs.every((ft, i) => {
        const fb = m.variants[0]!.liveFieldBends[i]!;
        return ft === "Word" || fb === "Bool" || fb === "Nat" || fb === "U32" || fb === "Char";
      });
    const indexedResult = anttType === indexed?.outer ? "family" : anttType === twoIndices?.target ? "twoIndices"
      : anttType === nested?.one ? "maybe" : undefined;
    const info: TypeInfo = {
      code, antt: anttType, bend: bendStr, elType, mirrored,
      canReify: canDec && !lossy && !m.widthParam,
      canReifyLossy: canDec && lossy && !m.widthParam,
      indexedResult,
      encName: mirrored || indexedResult ? "enc_" + anttType : null,
      decName: canDec ? "dec_" + anttType : null,
      decEncName: canDec ? "dec_enc_" + anttType : null,
      widthParam: m.widthParam,
      bendTemplate: m.bendTemplate,
      lenName: isWord ? "mword_len" : canContainerSubst ? `len_${anttType}` : null,
      toBendName: isWord ? "mword_to_word" : canContainerSubst ? `to_bend_${anttType}` : null,
      substName: isWord ? "enc_Word_subst" : canContainerSubst ? `enc_${anttType}_subst` : null,
      isData: m.isData, isEmpty: m.isEmpty, cycleCtor: m.cycleCtor, variants: m.variants,
    };
    types.push(info);
    typeByAnTT.set(anttType, info);
  }

  const typeByCode = new Map(types.map((t) => [t.code, t]));
  typeByCode.set("Big", {
    code: "Big", antt: "ℕ", bend: "B.Bin", elType: "B.Bin",
    mirrored: false, canReify: false, canReifyLossy: false, encName: null, decName: null, decEncName: null,
    widthParam: false, bendTemplate: null, lenName: null, toBendName: null, substName: null,
    isData: true, isEmpty: false, variants: [],
  });

  const ctors: CtorEntry[] = [
    { antt: "true", bend: "True", elCtor: "True", args: [], result: "Boo" },
    { antt: "false", bend: "False", elCtor: "False", args: [], result: "Boo" },
    { antt: "zero", bend: "Zero", elCtor: "Zero", args: [], result: "Num" },
    { antt: "suc", bend: "Succ", elCtor: "Succ", args: ["Num"], result: "Num" },
  ];
  for (const info of types) {
    if (["Num", "Boo", "F32T"].includes(info.code)) continue;
    const schema = catalog.data.get(info.antt)!;
    if (info.isEmpty) {
      for (const [tag] of schema.entries()) {
        ctors.push({ antt: tag, bend: tag, elCtor: "M_" + tag, args: [], result: info.code });
      }
      continue;
    }
    for (const v of info.variants) {
      const argCodes = v.liveFieldAnTTs.map((ft, i) => {
        const fb = v.liveFieldBends[i];
        if (fb === "U32" || fb === "Char") return "Big";
        const ti = typeByAnTT.get(ft);
        if (!ti) throw new FallbackReason(`unknown field type ${ft} in ${v.antt}`);
        return ti.code;
      });
      ctors.push({
        antt: v.antt, bend: v.bend, elCtor: info.mirrored ? "M_" + v.antt : v.bend,
        args: argCodes, result: info.code,
      });
    }
  }

  const normAlias = (t: string, bound: string[]) => {
    try { return normBendType(catalog.normalize(t, bound)); } catch { return normBendType(t); }
  };
  const fns: FnEntry[] = [];
  for (const [anttName, original] of [...catalog.functions, ...products]) {
    const fn = nested && anttName === nested.carrier.def.name ? nested.carrier : original;
    const bound = fn.params.map((p) => p.name);
    const liveParams = fn.params.filter((p) => !p.erased && !p.proof && !fn.fixed.has(p.name));
    const liveParamTypes: string[] = [];
    for (const p of liveParams) {
      const pt = twoIndices || typeRoot(p.type) === (tree ?? row)?.family ? p.type : normAlias(p.type, bound);
      const ex = mentionsExcludedType(pt);
      if (ex) throw new FallbackReason(`${ex} parameter in ${anttName}`);
      liveParamTypes.push(pt);
    }
    // Keep the family application so encExpr receives the original indices in order.
    const resBend = indexed || cells ? fn.result : normAlias(fn.result, bound);
    const rex = mentionsExcludedType(resBend);
    if (rex) throw new FallbackReason(`${rex} result in ${anttName}`);
    const argCodes = fn.def.types.slice(0, -1).map((t, i) => {
      const pt = liveParamTypes[i];
      if (pt === "U32" || pt === "Char") return "Big";
      const ti = typeByAnTT.get(t);
      if (!ti) throw new FallbackReason(`unknown arg type ${t} in ${anttName}`);
      return ti.code;
    });
    const resCode =
      resBend === "U32" || resBend === "Char"
        ? "Big"
        : typeByAnTT.get(fn.def.types.at(-1)!)?.code;
    if (!resCode) throw new FallbackReason(`unknown result type ${fn.def.types.at(-1)} in ${anttName}`);
    const resNoWordWidth = replaceFirstWordWidth(resBend, "0n") ?? resBend;
    let uniform: ReturnType<typeof uniformBool>;
    if (!spine && anttName !== tree?.build && fn !== row?.fill && cells?.make !== fn && fn !== nested?.producer &&
        fn.params.some((p) => !p.erased && !p.proof && new RegExp(`\\b${p.name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}\\b`).test(resNoWordWidth))) {
      uniform = uniformBool(catalog, fn, typeByCode.get(argCodes[0]!));
      if (!uniform) throw new FallbackReason(`dependent result type (${resBend}) in ${anttName}`);
    }

    // Check whether free erased params can be recovered from a width-carrying live param (e.g. `-p: Nat` from `Word(p)`).
    let erasedWidthRec: ErasedWidthRec | null = null;
    const freeHidden = fn.params
      .map((p, idx) => ({ p, idx }))
      .filter(({ p }) => (p.erased || p.proof) && !fn.fixed.has(p.name));
    if (freeHidden.length === 1 && freeHidden[0]!.p.erased && normBendType(freeHidden[0]!.p.type) === "Nat") {
      const pName = freeHidden[0]!.p.name;
      for (let li = 0; li < liveParamTypes.length; li++) {
        const ti = typeByCode.get(argCodes[li]!)!;
        if (ti.lenName && extractWidthArg(liveParamTypes[li]!) === pName) {
          erasedWidthRec = { paramName: pName, paramIdx: freeHidden[0]!.idx, liveIdx: li, ti };
          break;
        }
      }
    }

    let phantom: PhantomInput | undefined;
    let bounded: ReturnType<typeof boundedBoolCall>;
    if (calledNames.has(anttName)) {
      for (const ac of argCodes) {
        const ti = typeByCode.get(ac)!;
        if (ti.mirrored && !ti.decName) throw new FallbackReason(`called fn ${anttName} takes non-invertible mirror ${ti.antt}`);
      }
      if (freeHidden.length > 0 && !erasedWidthRec) {
        const input = argCodes.length === 1 && typeByCode.get(argCodes[0]!);
        if (input && !input.mirrored && resCode === "Num") {
          phantom = phantomInput(catalog, fn, input.code, input.bend);
        }
        if (!phantom) bounded = boundedBoolCall(catalog, fn);
        if (!phantom && !bounded) throw new FallbackReason(`called fn ${anttName} has free erased/proof param`);
      }
    }
    fns.push({
      antt: anttName, bend: uniform?.name ?? fn.callee, uniform, prefix: fn.prefix, fixed: fn.fixed,
      params: tree || row ? fn.params : fn.params.map((p) => ({ ...p, type: normAlias(p.type, bound) })),
      liveParamTypes, argCodes, resultBend: uniform ? "Bool" : resBend, resultCode: resCode,
      erasedWidthRec, ...(phantom && { phantom }), ...(bounded && { bounded }),
    });
  }

  const ctorByAnTT = new Map(ctors.map((c) => [c.antt, c]));
  const litVals = new Map<string, string>();
  const lits: LitEntry[] = [];
  const [only] = fns;
  const pool = only && fns.length === 1 && !only.params.length
    ? u32Pool(litDefs, typeByCode.get(only.resultCode))
    : undefined;
  let litChars = 0;
  for (const d of litDefs) {
    const { name } = d;
    const resAnTT = d.sig[0]!;
    const resInfo = typeByAnTT.get(resAnTT);
    if (!resInfo) throw new FallbackReason(`unknown lit type ${resAnTT}`);
    const isBigLit = resInfo.code === "Num" && findLargeNumeral(d.eqs[0]!.r, 9_999n) !== null;
    const resCode = isBigLit ? "Big" : resInfo.code;
    const chunk = pool?.get(name);
    const valExpr = chunk?.valExpr ?? renderLitValue(d.eqs[0]!.r, ctorByAnTT, litVals, resCode);
    litChars += valExpr.length + (chunk?.definition.length ?? 0);
    if (lits.length >= 1 && litChars > 16_000) throw new FallbackReason("large pooled literal");
    litVals.set(name, valExpr);
    lits.push({ antt: name, resAnTT, resCode, valExpr, ...chunk });
  }

  const sizes: SizeEntry[] = [];
  for (const d of sizeDefs) {
    const dataName = d.sig[0]!;
    const ti = typeByAnTT.get(dataName);
    if (!ti) throw new FallbackReason(`unknown b2r_size target ${dataName}`);
    sizes.push({ antt: d.name, dataName, dataCode: ti.code, def: d });
  }

  const fnByAnTT = new Map(fns.map((f) => [f.antt, f]));
  const guards: GuardEntry[] = [];
  for (const d of guardDefs) {
    const m = /^(.+?)_fits(?:_here)*$/.exec(d.name);
    const target = m?.[1];
    if (target && target === packName) {
      guards.push({ antt: d.name, target, argCodes: ["Num", "T_Word"], def: d });
      continue;
    }
    if (!target || !fnByAnTT.has(target)) throw new FallbackReason(`guard ${d.name} target not in core`);
    const fn = fnByAnTT.get(target)!;
    guards.push({ antt: d.name, target, argCodes: fn.argCodes, def: d });
  }

  return { cycle, spine, row, tree, cells, transition, nested, types, typeByAnTT, typeByCode, ctors, fns, lits, chain, sizes, guards, defsByName, unpackName, packName };
}

export function typedConstructors({ bend, variants }: Pick<TypeInfo, "bend" | "variants">): string[] {
  return variants.filter((v) => v.liveFieldAnTTs.includes("ℕ")).map((v) => {
    const names = new Map<string, string>();
    const binders = v.allFields.map((f, i) => {
      const binder = { name: `x${i}`, type: subst(normBendType(f.type), names), erased: f.erased ?? false, proof: f.proof ?? false };
      names.set(f.name, binder.name);
      return binder;
    });
    return typed(v.antt, "rg_fields", binders, bend, `${v.bend}{${binders.map((b) => b.name).join(", ")}}`);
  });
}

/** Limit equations inspect the full AnTT input. The law proof must establish the bound. */
export function lawLimitRange({ name, sig }: DefAst): Range {
  const args = sig.slice(0, -1).map((t) => t === "ℕ" ? WHOLE : t === "Word" ? "Own{}" : FREE);
  return { name, args, ret: sig.at(-1) === "ℕ" ? WHOLE : FREE };
}

/** What the crate table decodes: numbers of 32 bits, and words whose width something else gives. */
function tableRanges(
  { types, typeByAnTT, typeByCode, fns, lits, chain, sizes, guards, unpackName, packName }: ReturnType<typeof buildTable>,
  sf: SpecFileAst,
): Range[] {
  const out: Range[] = [];
  for (const info of types) {
    if (info.antt === "Word") {
      out.push({ name: "WNil", args: [], ret: wide("") }, { name: "WCon", args: [FREE, "Own{}"], fields: [FREE, "Tail{}"], ret: wide("#len1", 1) });
      continue;
    }
    for (const v of info.variants) {
      const first = v.liveFieldBends.findIndex((fb) => fb.includes("$k"));
      // A field like Word(3n) has its own width, independent of the enclosing
      // record. Require it on construction and restore it on pattern matching.
      const fieldRange = (fb: string, i: number) => typeByAnTT.get(v.liveFieldAnTTs[i]!)?.widthParam
        ? widthOf(extractWidthArg(fb) ?? "?", new Map()) : ofType(fb);
      out.push({
        name: v.antt,
        args: v.liveFieldBends.map((fb, i) => (!fb.includes("$k") ? fieldRange(fb, i) : i === first ? "Own{}" : wide(`#len${first}`))),
        fields: v.liveFieldBends.map((fb, i) => (fb.includes("$k") ? wide("#w") : fieldRange(fb, i))),
        ret: !info.widthParam ? FREE : first < 0 ? wide("*") : wide(`#len${first}`),
      });
    }
  }
  const byFn = new Map<string, Range>();
  for (const f of fns) {
    const inputs = new Map<string, string>();
    let live = 0;
    for (const p of f.params) if (!f.fixed.has(p.name) && !p.erased && !p.proof) inputs.set(p.name, `#${live++}`);
    if (f.erasedWidthRec) inputs.set(f.erasedWidthRec.paramName, `#len${f.erasedWidthRec.liveIdx}`);
    const of = (bend: string, code: string) =>
      typeByCode.get(code)!.widthParam ? widthOf(subst(extractWidthArg(bend) ?? "?", f.fixed), inputs)
        : code === "Num" ? WHOLE : ofType(bend);
    const range = {
      name: f.antt,
      args: f.liveParamTypes.map((t, i) => (f.erasedWidthRec?.liveIdx === i ? "Own{}" : of(t, f.argCodes[i]!))),
      ret: of(f.resultBend, f.resultCode),
    };
    byFn.set(f.antt, range);
    out.push(range);
  }
  for (const lit of lits) out.push({ name: lit.antt, args: [], ret: lit.resAnTT === "ℕ" ? WHOLE : FREE });
  for (const name of chain?.helpers ?? []) out.push({ name, args: [WHOLE], ret: WHOLE });
  for (const s of sizes) out.push({ name: s.antt, args: [s.dataName === "Word" ? "Own{}" : FREE], ret: WHOLE });
  for (const g of guards) out.push({ name: g.antt, args: byFn.get(g.target)?.args ?? [WHOLE, "Own{}"], ret: FREE });
  for (const d of collectDefs(sf)) {
    if (isLawLimitHelper(d.name) && !byFn.has(d.name)) {
      out.push(lawLimitRange(d));
      continue;
    }
    if (!d.name.endsWith("-calls") || byFn.has(d.name)) continue;
    const base = byFn.get(d.name.slice(0, -6));
    out.push({ name: d.name, args: base?.args ?? d.sig.slice(0, -1).map((t) => (t === "ℕ" ? WHOLE : FREE)), ret: WHOLE });
  }
  if (unpackName !== null) out.push({ name: unpackName, args: [WHOLE, LOW], ret: wide("#0") });
  if (packName !== null) out.push({ name: packName, args: [WHOLE, "Own{}"], ret: LOW });
  return types.some((t) => t.code === "F32T") ? [...out, ...f32Ranges] : out;
}

function renderTable(
  { cycle, spine, row, tree, cells, transition, nested, types, typeByAnTT, typeByCode, ctors, fns, lits, chain, sizes, guards, unpackName, packName }: ReturnType<typeof buildTable>,
  calledNames: Set<string>,
  schemaMap: Map<string, Map<string, string[]>>,
  usesCharOrU32: boolean,
  usesBin: boolean,
  f32Src: string | null,
  eqsOf: (name: string) => string,
): { tableText: string; mirrorLemmasText: string; guardProofsText: string; sizeProofsText: string; binaryGuards: boolean } {
  const out: string[] = ["", RULE, "# Crate table (constructors, signatures, and bijections proved against spec()).", RULE];
  const mirrorLemmas: string[] = [];
  if (cycle) out.push(cycleTable(cycle));
  if (spine) out.push(spineTable(spine));
  if (row) out.push(rowTable(row));
  if (tree) out.push(treeTable(tree));
  if (cells) out.push(cellTable(cells));
  if (transition) out.push(transitionTable(transition));
  if (nested) out.push(indexedMaybeTable(nested));

  for (const info of types) {
    if (!info.mirrored) continue;
    const schema = schemaMap.get(info.antt)!;
    out.push(`type ${info.elType} is Data:`);
    for (const [tag, fieldAnTTs] of schema.entries()) {
      const v = info.variants.find((x) => x.antt === tag);
      const flds = fieldAnTTs.map((ft, i) => {
        const fb = v?.liveFieldBends[i];
        const elTy = fb === "U32" || fb === "Char" ? "B.Bin" : typeByAnTT.get(ft)!.elType;
        return `f${i}: ${elTy}`;
      }).join(", ");
      out.push(`  M_${tag}{${flds}}`);
    }
    out.push("");

    if (info.antt === "Word") {
      out.push(
`def enc_Word(n: Nat, w: Word(n)) -> M_Word:
  match n:
    case 0n:
      match w:
        case WNil{}: M_WNil{}
    case 1n+p:
      match w:
        case WCon{b, t}: M_WCon{b, enc_Word(p, t)}

def dec_Word(n: Nat, m: M_Word) -> Word(n):
  match n m:
    case 0n _: WNil{}
    case 1n+p M_WNil{}: Word.zero(1n+p)
    case 1n+p M_WCon{b, t}: WCon{b, dec_Word(p, t)}

def mword_len(m: M_Word) -> Nat:
  match m:
    case M_WNil{}: 0n
    case M_WCon{_, t}: 1n+mword_len(t)

def mword_to_word(+m: M_Word) -> Word(mword_len(m)):
  match m:
    case M_WNil{}: WNil{}
    case M_WCon{b, t}: WCon{b, mword_to_word(t)}
`,
      );
      if (unpackName !== null) {
        out.push(
`def spec_m_u32_to_word(+n: Nat, +x: B.Bin) -> M_Word:
  enc_Word(n, WL.spec_u32_to_word(n, x))
`,
        );
      }
      if (packName !== null) {
        out.push(
`def spec_m_u32_of_word(n: Nat, m: M_Word) -> B.Bin:
  match n m:
    case 0n _: B.bin_zero()
    case 1n+p M_WNil{}: B.bin_zero()
    case 1n+p M_WCon{b, t}:
      B.bin_mod(B.bin_add(Bool.pick(B.Bin, b, B.bin_one(), B.bin_zero()), B.bin_mod(B.bin_mul(spec_m_u32_of_word(p, t), B.bin_two()), B.bin_pow2(32n))), B.bin_pow2(32n))
`,
        );
      }
      mirrorLemmas.push(
`law dec_enc_Word:
  for +n: Nat
  for +w: Word(n)
  {dec_Word(n, enc_Word(n, w)) == w : Word(n)}
def dec_enc_Word(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, dec_Word(p, enc_Word(p, t)), t, dec_enc_Word(p, t))

law enc_Word_subst:
  for -R: Type
  for -f: @+k: Nat -> Word(k) -> R
  for +n: Nat
  for +w: Word(n)
  {f(mword_len(enc_Word(n, w)), mword_to_word(enc_Word(n, w))) == f(n, w) : R}
def enc_Word_subst(R, f, n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}: enc_Word_subst(R, k => x => f(1n+k, WCon{b, x}), p, t)

law mword_len_enc:
  for +n: Nat
  for +w: Word(n)
  {mword_len(enc_Word(n, w)) == n : Nat}
def mword_len_enc(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{_, t}: Equal.cong(Nat, Nat, k => 1n+k, mword_len(enc_Word(p, t)), p, mword_len_enc(p, t))

law enc_Word_transport:
  for +a: Nat
  for +b: Nat
  for e: {a == b : Nat}
  for w: Word(a)
  {enc_Word(b, %e : Word(_); w) == enc_Word(a, w) : M_Word}
def enc_Word_transport(a, b, e, w):
  %p@e : {enc_Word(_, %p : Word(_); w) == enc_Word(a, w) : M_Word}
  {==}

law enc_Word_transport_dep:
  for +a: Nat
  for +b: Nat
  for e: {a == b : Nat}
  for w: Word(a)
  {enc_Word(b, %h@e : Word(_); w) == enc_Word(a, w) : M_Word}
def enc_Word_transport_dep(a, b, e, w):
  %p@e : {enc_Word(_, %h@p : Word(_); w) == enc_Word(a, w) : M_Word}
  {==}
`,
      );
      if (unpackName !== null) {
        mirrorLemmas.push(
`law spec_m_u32_to_word_u32:
  for +u: U32
  {spec_m_u32_to_word(32n, B.u32_to_bin(u)) == enc_Word(32n, WL.u32_word(u)) : M_Word}
def spec_m_u32_to_word_u32(u):
  Equal.cong(Word(32n), M_Word, w => enc_Word(32n, w), WL.spec_u32_to_word(32n, B.u32_to_bin(u)), WL.u32_word(u), WL.spec_u32_to_word_u32(u))
`,
        );
      }
      if (packName !== null) {
        mirrorLemmas.push(
`law spec_m_u32_of_word_enc:
  for +n: Nat
  for +w: Word(n)
  {spec_m_u32_of_word(n, enc_Word(n, w)) == WL.spec_u32_of_word(n, w) : B.Bin}
def spec_m_u32_of_word_enc(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Equal.cong(B.Bin, B.Bin, acc => B.bin_mod(B.bin_add(Bool.pick(B.Bin, b, B.bin_one(), B.bin_zero()), B.bin_mod(B.bin_mul(acc, B.bin_two()), B.bin_pow2(32n))), B.bin_pow2(32n)),
            spec_m_u32_of_word(p, enc_Word(p, t)), WL.spec_u32_of_word(p, t), spec_m_u32_of_word_enc(p, t))

law spec_m_u32_of_word_32:
  for +w: Word(32n)
  {spec_m_u32_of_word(32n, enc_Word(32n, w)) == B.word_to_bin(32n, w) : B.Bin}
def spec_m_u32_of_word_32(w):
  Equal.trans(B.Bin, spec_m_u32_of_word(32n, enc_Word(32n, w)), WL.spec_u32_of_word(32n, w), B.word_to_bin(32n, w),
    spec_m_u32_of_word_enc(32n, w), WL.spec_u32_of_word_32(w))
`,
        );
      }
      if (unpackName !== null && packName !== null) {
        mirrorLemmas.push(
`law spec_m_u32_of_to_word:
  for +u: U32
  {spec_m_u32_of_word(32n, spec_m_u32_to_word(32n, B.u32_to_bin(u))) == B.u32_to_bin(u) : B.Bin}
def spec_m_u32_of_to_word(u):
  match u:
    case U32{+w}:
      Equal.trans(B.Bin, spec_m_u32_of_word(32n, spec_m_u32_to_word(32n, B.word_to_bin(32n, w))),
        spec_m_u32_of_word(32n, enc_Word(32n, w)), B.word_to_bin(32n, w),
        Equal.cong(M_Word, B.Bin, m => spec_m_u32_of_word(32n, m), spec_m_u32_to_word(32n, B.word_to_bin(32n, w)), enc_Word(32n, w), spec_m_u32_to_word_u32(U32{w})),
        spec_m_u32_of_word_32(w))
`,
        );
      }
      continue;
    }

    if (info.widthParam && info.bendTemplate) {
      const tyK = info.bendTemplate.replace("$k", "k");
      out.push(`def ${info.encName}(+k: Nat, x: ${tyK}) -> ${info.elType}:\n  match x:`);
      for (const v of info.variants) {
        const patVars = v.allFields.map((_, i) => `a${i}`).join(", ");
        const liveExprs: string[] = [];
        let liveIdx = 0;
        for (let i = 0; i < v.allFields.length; i++) {
          const f = v.allFields[i]!;
          if (f.erased || f.proof) continue;
          const ft = v.liveFieldAnTTs[liveIdx]!;
          const fb = v.liveFieldBends[liveIdx]!.replace("$k", "k");
          liveIdx++;
          liveExprs.push(encExpr(fb, ft, `a${i}`, typeByAnTT));
        }
        out.push(`    case ${v.bend}{${patVars}}:\n      M_${v.antt}{${liveExprs.join(", ")}}`);
      }
      out.push("");

      if (info.decName) {
        out.push(`def ${info.decName}(+k: Nat, x: ${info.elType}) -> ${tyK}:\n  match x:`);
        for (const v of info.variants) {
          const patVars = v.liveFieldAnTTs.map((_, i) => `a${i}`).join(", ");
          const bendExprs = v.liveFieldAnTTs.map((ft, i) => {
            const fb = v.liveFieldBends[i]!.replace("$k", "k");
            return decExpr(fb, ft, `a${i}`, typeByAnTT);
          });
          out.push(`    case M_${v.antt}{${patVars}}:\n      ${v.bend}{${bendExprs.join(", ")}}`);
        }
        out.push("");
      }

      if (info.lenName && info.toBendName && info.substName) {
        const v = info.variants[0]!;
        const wIdx = v.liveFieldAnTTs.indexOf("Word");
        const patVars = v.liveFieldAnTTs.map((_, i) => `a${i}`).join(", ");
        const tyLen = info.bendTemplate.replace("$k", `${info.lenName}(m)`);
        const toBendFields = v.liveFieldAnTTs.map((ft, i) => {
          const fb = v.liveFieldBends[i]!;
          if (i === wIdx) return `mword_to_word(a${i})`;
          if (fb === "U32") return `B.u32_from_bin(a${i})`;
          if (fb === "Char") return `B.char_from_bin(a${i})`;
          return `a${i}`;
        });
        out.push(
          `def ${info.lenName}(m: ${info.elType}) -> Nat:\n  match m:\n    case M_${v.antt}{${patVars}}: mword_len(a${wIdx})\n`,
          `def ${info.toBendName}(+m: ${info.elType}) -> ${tyLen}:\n  match m:\n    case M_${v.antt}{${patVars}}: ${v.bend}{${toBendFields.join(", ")}}\n`,
        );

        // Emit `dec_enc_<antt>` and `enc_<antt>_subst`, duplicating linear 2nd field of `Tuple` via `dup_*`.
        const isPairCtor = v.bend === "Tuple" && v.liveFieldAnTTs.length === 2;
        const fieldPatVars = v.liveFieldAnTTs.map((ft, i) => (isPairCtor && i === 1 ? `a${i}` : `+a${i}`));
        const wrapDupField = (
          idx: number,
          curNames: string[],
          buildMotive: (ns: string[]) => string,
          buildBody: (ns: string[]) => string,
        ): string => {
          if (!isPairCtor || idx !== 1) return buildBody(curNames);
          const fb = v.liveFieldBends[1]!.replace("$k", "k");
          const ft = v.liveFieldAnTTs[1]!;
          const yv = `yb1`;
          const dv = `db1`;
          const mot = `${yv} => ${buildMotive([curNames[0]!, yv])}`;
          const inner = buildBody([curNames[0]!, dv]);
          if (ft === "Word") return `dup_word(k, ${mot}, ${curNames[1]}, +${dv} => (${inner}))`;
          if (fb === "U32") return `dup_u32(${mot}, ${curNames[1]}, +${dv} => (${inner}))`;
          if (fb === "Char") return `dup_char(${mot}, ${curNames[1]}, +${dv} => (${inner}))`;
          if (fb === "Nat") return `dup_nat(${mot}, ${curNames[1]}, +${dv} => (${inner}))`;
          return buildBody(curNames);
        };

        const initNames = v.liveFieldAnTTs.map((_, i) => `a${i}`);
        const decEncBody = wrapDupField(
          1,
          initNames,
          (ns) => `{${info.decName}(k, ${info.encName}(k, ${v.bend}{${ns.join(", ")}})) == ${v.bend}{${ns.join(", ")}} : ${tyK}}`,
          (ns) => {
            const lhsFields = v.liveFieldAnTTs.map((ft, i) => {
              const fb = v.liveFieldBends[i]!.replace("$k", "k");
              return decExpr(fb, ft, encExpr(fb, ft, ns[i]!, typeByAnTT), typeByAnTT);
            });
            const rhsFields = [...ns];
            const lines: string[] = [];
            for (let i = 0; i < v.liveFieldAnTTs.length; i++) {
              const fb = v.liveFieldBends[i]!.replace("$k", "k");
              const de = decEncExpr(fb, v.liveFieldAnTTs[i]!, ns[i]!, typeByAnTT);
              if (!de) continue;
              const motRhs = rhsFields.map((e, j) => (j === i ? "_" : e)).join(", ");
              lines.push(`%${de} : {${v.bend}{${lhsFields.join(", ")}} == ${v.bend}{${motRhs}} : ${tyK}}`);
              rhsFields[i] = lhsFields[i]!;
            }
            lines.push("{==}");
            return lines.join("; ");
          },
        );

        const substBody = wrapDupField(
          1,
          initNames,
          (ns) => `{f(${info.lenName}(${info.encName}(k, ${v.bend}{${ns.join(", ")}})), ${info.toBendName}(${info.encName}(k, ${v.bend}{${ns.join(", ")}}))) == f(k, ${v.bend}{${ns.join(", ")}}) : R}`,
          (ns) => {
            const steps: string[] = [];
            const curToBend = v.liveFieldAnTTs.map((ft, i) => {
              const fb = v.liveFieldBends[i]!;
              if (i === wIdx) return `mword_to_word(enc_Word(k, ${ns[i]}))`;
              if (fb === "U32") return `B.u32_from_bin(B.u32_to_bin(${ns[i]}))`;
              if (fb === "Char") return `B.char_from_bin(B.char_to_bin(${ns[i]}))`;
              return ns[i]!;
            });
            for (let i = 0; i < v.liveFieldAnTTs.length; i++) {
              const fb = v.liveFieldBends[i]!;
              if (fb === "U32") {
                const mot = curToBend.map((e, j) => (j === i ? "_" : e)).join(", ");
                steps.push(`%Equal.sym(U32, B.u32_from_bin(B.u32_to_bin(${ns[i]})), ${ns[i]}, UL.u32_from_to_bin(${ns[i]})) : {f(mword_len(enc_Word(k, ${ns[wIdx]})), ${v.bend}{${mot}}) == f(k, ${v.bend}{${ns.join(", ")}}) : R}`);
                curToBend[i] = ns[i]!;
              } else if (fb === "Char") {
                const mot = curToBend.map((e, j) => (j === i ? "_" : e)).join(", ");
                steps.push(`%Equal.sym(Char, B.char_from_bin(B.char_to_bin(${ns[i]})), ${ns[i]}, UL.char_from_to_bin(${ns[i]})) : {f(mword_len(enc_Word(k, ${ns[wIdx]})), ${v.bend}{${mot}}) == f(k, ${v.bend}{${ns.join(", ")}}) : R}`);
                curToBend[i] = ns[i]!;
              }
            }
            const lamFields = ns.map((n, i) => (i === wIdx ? "b2r_ww" : n)).join(", ");
            steps.push(`enc_Word_subst(R, b2r_k => b2r_ww => f(b2r_k, ${v.bend}{${lamFields}}), k, ${ns[wIdx]})`);
            return steps.join("; ");
          },
        );

        mirrorLemmas.push(
`law ${info.decEncName}:
  for +k: Nat
  for x: ${tyK}
  {${info.decName}(k, ${info.encName}(k, x)) == x : ${tyK}}
def ${info.decEncName}(k, x):
  match x:
    case ${v.bend}{${fieldPatVars.join(", ")}}:
      ${decEncBody}

law ${info.substName}:
  for -R: Type
  for -f: @+kk: Nat -> ${info.bendTemplate.replace("$k", "kk")} -> R
  for +k: Nat
  for x: ${tyK}
  {f(${info.lenName}(${info.encName}(k, x)), ${info.toBendName}(${info.encName}(k, x))) == f(k, x) : R}
def ${info.substName}(R, f, k, x):
  match x:
    case ${v.bend}{${fieldPatVars.join(", ")}}:
      ${substBody}
`,
        );
      }
      continue;
    }

    if (info.cycleCtor) {
      out.push(`def empty_${info.antt}(x: ${info.bend}) -> Empty:
  match x:
    case ${info.cycleCtor}{y}: empty_${info.antt}(y)

def ${info.encName}(x: ${info.bend}) -> ${info.elType}:
  Empty.absurd(${info.elType}, empty_${info.antt}(x))
`);
      continue;
    }
    out.push(`def ${info.encName}(x: ${info.bend}) -> ${info.elType}:\n  match x:`);
    if (!info.isEmpty) {
      for (const v of info.variants) {
        const patVars = v.allFields.map((_, i) => `a${i}`).join(", ");
        const liveExprs: string[] = [];
        let liveIdx = 0;
        for (let i = 0; i < v.allFields.length; i++) {
          const f = v.allFields[i]!;
          if (f.erased || f.proof) continue;
          const ft = v.liveFieldAnTTs[liveIdx]!;
          const fb = v.liveFieldBends[liveIdx]!;
          liveIdx++;
          const fTi = typeByAnTT.get(ft);
          if (fTi?.widthParam) {
            const w = extractWidthArg(fb);
            if (!w || /[A-Za-z_]/.test(w.replace(/\b\d+n\b/g, ""))) {
              throw new FallbackReason(`dependent field ${fb} in ${info.antt}.${v.antt}`);
            }
          }
          liveExprs.push(encExpr(fb, ft, `a${i}`, typeByAnTT));
        }
        out.push(`    case ${v.bend}{${patVars}}:\n      M_${v.antt}{${liveExprs.join(", ")}}`);
      }
    }
    out.push("");

    if (info.decName) {
      out.push(`def ${info.decName}(x: ${info.elType}) -> ${info.bend}:\n  match x:`);
      for (const v of info.variants) {
        const patVars = v.liveFieldAnTTs.map((_, i) => `a${i}`).join(", ");
        const bendExprs = v.liveFieldAnTTs.map((ft, i) => decExpr(v.liveFieldBends[i]!, ft, `a${i}`, typeByAnTT));
        out.push(`    case M_${v.antt}{${patVars}}:\n      ${v.bend}{${bendExprs.join(", ")}}`);
      }
      out.push("");

      const lem: string[] = [];
      if (info.canReify) {
        lem.push(`def reify_${info.antt}(x: ${info.bend}) -> Sigma<&2, &1, ${info.elType}, m => {${info.decName}(m) == x : ${info.bend}}>:\n  match x:`);
        for (const v of info.variants) {
          const patVars = v.liveFieldAnTTs.map((ft, i) => (typeByAnTT.get(ft)!.isData ? `+a${i}` : `a${i}`)).join(", ");
          lem.push(`    case ${v.bend}{${patVars}}:`);
          const fieldRefs = v.liveFieldAnTTs.map((ft, i) => {
            const fInfo = typeByAnTT.get(ft)!;
            return { idx: i, fInfo, mirrored: fInfo.canReify };
          });
          const mirroredFields = fieldRefs.filter((r) => r.mirrored);
          const buildReify = (pos: number, curArgs: string[], mirArgs: string[]): string => {
            if (pos === mirroredFields.length) return `Tuple{M_${v.antt}{${mirArgs.join(", ")}}, {==}}`;
            const { idx, fInfo } = mirroredFields[pos]!;
            const yVar = `ry${idx}`;
            const mVar = `rm${idx}`;
            const motiveArgs = curArgs.map((a, j) => (j === idx ? yVar : a));
            const nextArgs = curArgs.map((a, j) => (j === idx ? `${fInfo.decName}(${mVar})` : a));
            const nextMir = mirArgs.map((a, j) => (j === idx ? mVar : a));
            const motive = `${yVar} => Sigma<&2, &1, ${info.elType}, m => {${info.decName}(m) == ${v.bend}{${motiveArgs.join(", ")}} : ${info.bend}}>`;
            return `use_reify(${fInfo.bend}, ${fInfo.elType}, ${fInfo.decName}, ${motive}, a${idx}, reify_${fInfo.antt}(a${idx}), ${mVar} => ${buildReify(pos + 1, nextArgs, nextMir)})`;
          };
          const init = v.liveFieldAnTTs.map((_, i) => `a${i}`);
          lem.push(`      ${buildReify(0, init, [...init])}`);
        }
        lem.push("");

        lem.push(`law enc_dec_${info.antt}:\n  for +m: ${info.elType}\n  {m == ${info.encName}(${info.decName}(m)) : ${info.elType}}\ndef enc_dec_${info.antt}(m):\n  match m:`);
        for (const v of info.variants) {
          const patVars = v.liveFieldAnTTs.map((_, i) => `+a${i}`).join(", ");
          const plainVars = v.liveFieldAnTTs.map((_, i) => `a${i}`).join(", ");
          lem.push(`    case M_${v.antt}{${patVars}}:`);
          const fieldExprs = v.liveFieldAnTTs.map((ft, i) => {
            const fInfo = typeByAnTT.get(ft)!;
            return fInfo.canReify ? `${fInfo.encName}(${fInfo.decName}(a${i}))` : `a${i}`;
          });
          for (let i = 0; i < v.liveFieldAnTTs.length; i++) {
            const fInfo = typeByAnTT.get(v.liveFieldAnTTs[i]!)!;
            if (!fInfo.canReify) continue;
            const motiveArgs = fieldExprs.map((e, j) => (j === i ? "_" : e)).join(", ");
            lem.push(`      %enc_dec_${fInfo.antt}(a${i}) : {M_${v.antt}{${plainVars}} == M_${v.antt}{${motiveArgs}} : ${info.elType}}`);
            fieldExprs[i] = `a${i}`;
          }
          lem.push("      {==}");
        }
        lem.push("");

        lem.push(
          `law ${info.decEncName}:\n  for x: ${info.bend}\n  {${info.decName}(${info.encName}(x)) == x : ${info.bend}}\ndef ${info.decEncName}(x):\n  use_reify(${info.bend}, ${info.elType}, ${info.decName}, y => {${info.decName}(${info.encName}(y)) == y : ${info.bend}}, x, reify_${info.antt}(x), m => (%enc_dec_${info.antt}(m) : {${info.decName}(_) == ${info.decName}(m) : ${info.bend}}; {==}))\n`,
        );
      } else {
        const mod = info.isData ? "+" : "";
        lem.push(
          `law ${info.decEncName}:\n  for ${mod}x: ${info.bend}\n  {${info.decName}(${info.encName}(x)) == x : ${info.bend}}\ndef ${info.decEncName}(x):\n  match x:`,
        );
        for (const v of info.variants) {
          const patVars = v.liveFieldBends.map((fb, i) => {
            const fInfo = typeByAnTT.get(v.liveFieldAnTTs[i]!)!;
            return fb === "U32" || fb === "Char" || fInfo.isData ? `+a${i}` : `a${i}`;
          }).join(", ");
          lem.push(`    case ${v.bend}{${patVars}}:`);
          const lhsFields = v.liveFieldAnTTs.map((ft, i) => {
            const fb = v.liveFieldBends[i]!;
            return decExpr(fb, ft, encExpr(fb, ft, `a${i}`, typeByAnTT), typeByAnTT);
          });
          const rhsFields = v.liveFieldAnTTs.map((_, i) => `a${i}`);
          for (let i = 0; i < v.liveFieldAnTTs.length; i++) {
            const de = decEncExpr(v.liveFieldBends[i]!, v.liveFieldAnTTs[i]!, `a${i}`, typeByAnTT);
            if (!de) continue;
            const motiveRhs = rhsFields.map((e, j) => (j === i ? "_" : e)).join(", ");
            lem.push(`      %${de} : {${v.bend}{${lhsFields.join(", ")}} == ${v.bend}{${motiveRhs}} : ${info.bend}}`);
            rhsFields[i] = lhsFields[i]!;
          }
          lem.push("      {==}");
        }
        lem.push("");

        if (info.canReifyLossy && !info.isData) {
          lem.push(`def reify_${info.antt}(x: ${info.bend}) -> Reified<${info.bend}, ${info.elType}, ${info.encName}, ${info.decName}, x>:\n  match x:`);
          for (const v of info.variants) {
            const patVars = v.liveFieldBends.map((fb, i) => {
              const fInfo = typeByAnTT.get(v.liveFieldAnTTs[i]!)!;
              return fb === "U32" || fb === "Char" || fInfo.isData ? `+a${i}` : `a${i}`;
            }).join(", ");
            lem.push(`    case ${v.bend}{${patVars}}:`);
            const fieldRefs = v.liveFieldAnTTs.map((ft, i) => {
              const fb = v.liveFieldBends[i]!;
              const fInfo = typeByAnTT.get(ft)!;
              const kind: "reify" | "lossy_reify" | "lossy_data" | "plain" =
                fb === "U32" || fb === "Char"
                  ? "lossy_data"
                  : fInfo.canReify
                    ? "reify"
                    : fInfo.canReifyLossy && !fInfo.isData
                      ? "lossy_reify"
                      : fInfo.canReifyLossy && fInfo.isData
                        ? "lossy_data"
                        : "plain";
              return { idx: i, fb, fInfo, kind };
            });
            const toLift = fieldRefs.filter((r) => r.kind === "reify" || r.kind === "lossy_reify");
            const buildLossyReify = (pos: number, curArgs: string[], mirArgs: string[], eeSteps: { idx: number; expr: string }[]): string => {
              if (pos === toLift.length) {
                const curMir = mirArgs.map((m, j) => {
                  const r = fieldRefs[j]!;
                  if (r.kind === "lossy_data") {
                    const enc = encFor(r.fb, r.fInfo.antt, typeByAnTT)!;
                    return `${enc}(${m})`;
                  }
                  return m;
                });
                const edLhs = curArgs.map((a, j) => {
                  const r = fieldRefs[j]!;
                  if (r.kind === "lossy_data") {
                    const enc = encFor(r.fb, r.fInfo.antt, typeByAnTT)!;
                    const dec = decFor(r.fb, r.fInfo.antt, typeByAnTT)!;
                    return `${dec}(${enc}(${a}))`;
                  }
                  return a;
                });
                const edRhs = [...curArgs];
                const edProofs: string[] = [];
                for (let j = 0; j < fieldRefs.length; j++) {
                  const r = fieldRefs[j]!;
                  if (r.kind !== "lossy_data") continue;
                  const de = decEncFor(r.fb, r.fInfo.antt, typeByAnTT)!;
                  const mot = edRhs.map((e, k) => (k === j ? "_" : e)).join(", ");
                  edProofs.push(`%${de}(${curArgs[j]}) : {${v.bend}{${edLhs.join(", ")}} == ${v.bend}{${mot}} : ${info.bend}}`);
                  edRhs[j] = edLhs[j]!;
                }
                edProofs.push("{==}");

                const eeRhs = curMir.map((m, j) => {
                  const r = fieldRefs[j]!;
                  if (r.kind === "reify" || r.kind === "lossy_reify") return `${r.fInfo.encName}(${r.fInfo.decName}(${m}))`;
                  if (r.kind === "lossy_data") {
                    const enc = encFor(r.fb, r.fInfo.antt, typeByAnTT)!;
                    const dec = decFor(r.fb, r.fInfo.antt, typeByAnTT)!;
                    return `${enc}(${dec}(${m}))`;
                  }
                  return m;
                });
                const eeProofs: string[] = [];
                for (let j = 0; j < fieldRefs.length; j++) {
                  const r = fieldRefs[j]!;
                  if (r.kind === "plain") continue;
                  const mot = eeRhs.map((e, k) => (k === j ? "_" : e)).join(", ");
                  if (r.kind === "reify") {
                    eeProofs.push(`%enc_dec_${r.fInfo.antt}(${curMir[j]}) : {M_${v.antt}{${curMir.join(", ")}} == M_${v.antt}{${mot}} : ${info.elType}}`);
                  } else if (r.kind === "lossy_reify") {
                    const ee = eeSteps.find((s) => s.idx === j)!.expr;
                    eeProofs.push(`%${ee} : {M_${v.antt}{${curMir.join(", ")}} == M_${v.antt}{${mot}} : ${info.elType}}`);
                  } else if (r.kind === "lossy_data") {
                    const enc = encFor(r.fb, r.fInfo.antt, typeByAnTT)!;
                    const dec = decFor(r.fb, r.fInfo.antt, typeByAnTT)!;
                    const de = decEncFor(r.fb, r.fInfo.antt, typeByAnTT)!;
                    const orig = curArgs[j]!;
                    const step = `Equal.sym(${r.fInfo.elType === "Nat" && (r.fb === "U32" || r.fb === "Char") ? "B.Bin" : r.fb === "U32" || r.fb === "Char" ? "B.Bin" : r.fInfo.elType}, ${enc}(${dec}(${enc}(${orig}))), ${enc}(${orig}), Equal.cong(${r.fb}, ${r.fb === "U32" || r.fb === "Char" ? "B.Bin" : r.fInfo.elType}, b2r_v => ${enc}(b2r_v), ${dec}(${enc}(${orig})), ${orig}, ${de}(${orig})))`;
                    eeProofs.push(`%${step} : {M_${v.antt}{${curMir.join(", ")}} == M_${v.antt}{${mot}} : ${info.elType}}`);
                  }
                  eeRhs[j] = curMir[j]!;
                }
                eeProofs.push("{==}");
                const edBlock = edProofs.length === 1 ? "{==}" : `(${edProofs.join("; ")})`;
                const eeBlock = eeProofs.length === 1 ? "{==}" : `(${eeProofs.join("; ")})`;
                return `Reify{M_${v.antt}{${curMir.join(", ")}}, ${edBlock}, ${eeBlock}}`;
              }
              const r = toLift[pos]!;
              const idx = r.idx;
              const fInfo = r.fInfo;
              const yVar = `ry${idx}`;
              const mVar = `rm${idx}`;
              const motiveArgs = curArgs.map((a, j) => (j === idx ? yVar : a));
              const nextArgs = curArgs.map((a, j) => (j === idx ? `${fInfo.decName}(${mVar})` : a));
              const nextMir = mirArgs.map((a, j) => (j === idx ? mVar : a));
              const motive = `${yVar} => Reified<${info.bend}, ${info.elType}, ${info.encName}, ${info.decName}, ${v.bend}{${motiveArgs.join(", ")}}>`;
              if (r.kind === "reify") {
                return `use_reify(${fInfo.bend}, ${fInfo.elType}, ${fInfo.decName}, ${motive}, a${idx}, reify_${fInfo.antt}(a${idx}), ${mVar} => ${buildLossyReify(pos + 1, nextArgs, nextMir, eeSteps)})`;
              }
              const eeVar = `ee${idx}`;
              return `use_reify_lossy(${fInfo.bend}, ${fInfo.elType}, ${fInfo.encName}, ${fInfo.decName}, ${motive}, a${idx}, reify_${fInfo.antt}(a${idx}), ${mVar} => ${eeVar} => ${buildLossyReify(pos + 1, nextArgs, nextMir, [...eeSteps, { idx, expr: eeVar }])})`;
            };
            const init = v.liveFieldAnTTs.map((_, i) => `a${i}`);
            lem.push(`      ${buildLossyReify(0, init, [...init], [])}`);
          }
          lem.push("");
        }
      }
      mirrorLemmas.push(lem.join("\n"));
    }
  }

  // `Bad` is strictly disjoint from `Ty`: `type Val is Data: Ok{t: Ty, v: El(t)} | Bad{}`.
  const origScalarExtra = usesCharOrU32 ? ["U32T", "ChrT"] : [];
  const views = cycle?.views ?? [];
  out.push("type Ty is Data:", "  Big{}", ...types.map((t) => `  ${t.code}{}`), ...origScalarExtra.map((c) => `  ${c}{}`),
    ...views.map(v => `  ${v.code}{}`), "");
  out.push(
    "def El(t: Ty) -> Data:\n  match t:\n    case Big{}: B.Bin",
    ...types.map((t) => `    case ${t.code}{}: ${t.elType}`),
    ...views.map(v => `    case ${v.code}{}: M_${cycle!.outer}`),
    ...(usesCharOrU32 ? ["    case U32T{}: B.Bin", "    case ChrT{}: B.Bin"] : []),
    "",
  );
  out.push(
    "def OrigTy(t: Ty) -> Type:\n  match t:\n    case Big{}: B.Bin",
    ...types.map((t) => `    case ${t.code}{}: ${t.widthParam ? t.elType : t.bend}`),
    ...views.map(v => `    case ${v.code}{}: ${v.type}`),
    ...(usesCharOrU32 ? ["    case U32T{}: U32", "    case ChrT{}: Char"] : []),
    "",
  );
  out.push(
    'def antt_type(t: Ty) -> String:\n  match t:\n    case Big{}: "ℕ"',
    ...types.map((t) => `    case ${t.code}{}: ${quote(t.antt)}`),
    ...views.map(v => `    case ${v.code}{}: ${quote(cycle!.outer)}`),
    ...(usesCharOrU32 ? ['    case U32T{}: "ℕ"', '    case ChrT{}: "ℕ"'] : []),
    "",
  );
  out.push(`type SigTy is Data:
  SigTy{args: List<&2, Ty>, ret: Ty}

def map_antt(ts: List<&2, Ty>) -> List<&2, String>:
  match ts:
    case Nil{}: Nil{}
    case t <> r: antt_type(t) <> map_antt(r)

def antt_sig(s: SigTy) -> List<&2, String>:
  SigTy{args, ret} = s
  List.append(&2, String, map_antt(args), [antt_type(ret)])

def fn_type_go(args: List<&2, Ty>, ret: Ty) -> Type:
  match args:
    case Nil{}: OrigTy(ret)
    case t <> r: OrigTy(t) -> fn_type_go(r, ret)

def fn_type(s: SigTy) -> Type:
  SigTy{args, ret} = s
  fn_type_go(args, ret)

type Val is Data:
  Ok{t: Ty, v: El(t)}
  Bad{}
`);
  if (cells) out.push(cellDispatch(cells));

  // Structural size helpers for `b2r_size_*` (supports mutual sizes via a single tagged SizeKey).
  const sizeProofs: string[] = [];
  const ctorByAnTT = new Map(ctors.map((c) => [c.antt, c]));
  const sizeByData = new Map(sizes.map((s) => [s.dataName, s]));
  // Find SCCs among `sizes` to detect mutually recursive size helpers (e.g. `Rose` / `ListRose`).
  const sizeDeps = new Map<string, Set<string>>();
  for (const s of sizes) {
    const deps = new Set<string>();
    const schema = schemaMap.get(s.dataName)!;
    for (const ftypes of schema.values()) {
      for (const ft of ftypes) if (ft !== s.dataName && sizeByData.has(ft)) deps.add(ft);
    }
    sizeDeps.set(s.dataName, deps);
  }
  const sIdx = new Map<string, number>();
  const sLow = new Map<string, number>();
  const sOn = new Set<string>();
  const sStk: string[] = [];
  let sSeq = 0;
  const sizeSccs: string[][] = [];
  function sizeSc(v: string) {
    sIdx.set(v, sSeq); sLow.set(v, sSeq); sSeq++;
    sStk.push(v); sOn.add(v);
    for (const d of sizeDeps.get(v) ?? []) {
      if (!sIdx.has(d)) { sizeSc(d); sLow.set(v, Math.min(sLow.get(v)!, sLow.get(d)!)); }
      else if (sOn.has(d)) { sLow.set(v, Math.min(sLow.get(v)!, sIdx.get(d)!)); }
    }
    if (sLow.get(v) === sIdx.get(v)) {
      const comp: string[] = [];
      while (true) { const w = sStk.pop()!; sOn.delete(w); comp.push(w); if (w === v) break; }
      sizeSccs.push(comp);
    }
  }
  for (const s of sizes) if (!sIdx.has(s.dataName)) sizeSc(s.dataName);

  for (const comp of sizeSccs) {
    if (comp.length === 1) {
      const s = sizeByData.get(comp[0]!)!;
      const ti = typeByCode.get(s.dataCode)!;
      const schema = schemaMap.get(s.dataName)!;
      const clauses: string[] = [];
      for (const [cname, ftypes] of schema.entries()) {
        const c = ctorByAnTT.get(cname)!;
        const fnames = ftypes.map((_, i) => `f${i}`);
        const recs = ftypes.flatMap((ft, i) => (ft === s.dataName ? [`size_${ft}(${fnames[i]})`] : []));
        let body = "1n";
        for (const rt of recs) body = `Nat.add(${body}, ${rt})`;
        clauses.push(`    case ${c.elCtor}{${fnames.join(", ")}}: ${body}`);
      }
      out.push(`def size_${s.dataName}(x: ${ti.elType}) -> Nat:\n  match x:\n${clauses.join("\n")}\n`);
      const patCases = [...schema.entries()].map(([cname, ftypes]) => {
        const c = ctorByAnTT.get(cname)!;
        const fnames = ftypes.map((_, i) => `a${i}`);
        return `    case ${c.elCtor}{${fnames.join(", ")}}: {==}`;
      }).join("\n");
      sizeProofs.push(
        `law sig_match_${s.antt}:\n  {def_sig(spec(), ${quote(s.antt)}) == Some{[antt_type(${s.dataCode}{}), antt_type(Num{})]} : Maybe<&2, List<&2, String>>}\ndef sig_match_${s.antt}():\n  {==}\n`,
        `law def_eqs_${s.antt}:\n  {def_eqs(spec(), ${quote(s.antt)}) == d_${s.antt}() : List<&2, Eq>}\ndef def_eqs_${s.antt}():\n  {==}\n`,
        `law mean_${s.antt}:\n  for +x: ${ti.elType}\n  {run(d_${s.antt}(), ${quote(s.antt)}, [Ok{${s.dataCode}{}, x}]) == Ok{Num{}, size_${s.dataName}(x)} : Val}\ndef mean_${s.antt}(x):\n  match x:\n${patCases}\n`,
        `law size_${s.dataName}_pos:\n  for +x: ${ti.elType}\n  {Nat.is_lt(0n, size_${s.dataName}(x)) == True{} : Bool}\ndef size_${s.dataName}_pos(x):\n  match x:\n${patCases}\n`,
      );
    } else if (comp.length === 2) {
      // Pick Q with no self-loop (only references P), inline Q's constructors into P so size_P is purely self-recursive!
      const hasSelfLoop = (dn: string) =>
        [...schemaMap.get(dn)!.values()].some((fs) => fs.includes(dn));
      const qName = !hasSelfLoop(comp[0]!) ? comp[0]! : !hasSelfLoop(comp[1]!) ? comp[1]! : null;
      if (!qName) throw new FallbackReason(`mutually recursive size helpers (${comp.join(", ")})`);
      const pName = comp[0] === qName ? comp[1]! : comp[0]!;
      const sP = sizeByData.get(pName)!;
      const sQ = sizeByData.get(qName)!;
      const tiP = typeByCode.get(sP.dataCode)!;
      const tiQ = typeByCode.get(sQ.dataCode)!;
      const schemaP = schemaMap.get(pName)!;
      const schemaQ = schemaMap.get(qName)!;

      // Expand every constructor of P across all combinations of constructors for its Q-typed fields.
      const expandP = (
        cP: CtorEntry,
        ftypes: string[],
        idx: number,
        curPats: string[],
        curTerms: string[],
        outClauses: { pat: string; body: string }[],
      ) => {
        if (idx === ftypes.length) {
          let body = "1n";
          for (const t of curTerms) body = `Nat.add(${body}, ${t})`;
          outClauses.push({ pat: `${cP.elCtor}{${curPats.join(", ")}}`, body });
          return;
        }
        const ft = ftypes[idx]!;
        if (ft === qName) {
          for (const [qCname, qFtypes] of schemaQ.entries()) {
            const cQ = ctorByAnTT.get(qCname)!;
            const qFnames = qFtypes.map((_, j) => `q${idx}_${j}`);
            let qBody = "1n";
            for (let j = 0; j < qFtypes.length; j++) {
              if (qFtypes[j] === pName) qBody = `Nat.add(${qBody}, size_${pName}(${qFnames[j]}))`;
            }
            expandP(cP, ftypes, idx + 1, [...curPats, `${cQ.elCtor}{${qFnames.join(", ")}}`], [...curTerms, qBody], outClauses);
          }
        } else if (ft === pName) {
          expandP(cP, ftypes, idx + 1, [...curPats, `f${idx}`], [...curTerms, `size_${pName}(f${idx})`], outClauses);
        } else {
          expandP(cP, ftypes, idx + 1, [...curPats, `f${idx}`], curTerms, outClauses);
        }
      };

      const pClauses: { pat: string; body: string }[] = [];
      for (const [cname, ftypes] of schemaP.entries()) {
        expandP(ctorByAnTT.get(cname)!, ftypes, 0, [], [], pClauses);
      }
      out.push(`def size_${pName}(x: ${tiP.elType}) -> Nat:\n  match x:\n${pClauses.map((cl) => `    case ${cl.pat}: ${cl.body}`).join("\n")}\n`);

      const qClauses: string[] = [];
      for (const [cname, ftypes] of schemaQ.entries()) {
        const c = ctorByAnTT.get(cname)!;
        const fnames = ftypes.map((_, i) => `f${i}`);
        const recs = ftypes.flatMap((ft, i) => (ft === pName ? [`size_${pName}(${fnames[i]})`] : []));
        let body = "1n";
        for (const rt of recs) body = `Nat.add(${body}, ${rt})`;
        qClauses.push(`    case ${c.elCtor}{${fnames.join(", ")}}: ${body}`);
      }
      out.push(`def size_${qName}(x: ${tiQ.elType}) -> Nat:\n  match x:\n${qClauses.join("\n")}\n`);

      const pPatCases = pClauses.map((cl) => `    case ${cl.pat}: {==}`).join("\n");
      const qPatCases = [...schemaQ.entries()].map(([cname, ftypes]) => {
        const c = ctorByAnTT.get(cname)!;
        const fnames = ftypes.map((_, i) => `a${i}`);
        return `    case ${c.elCtor}{${fnames.join(", ")}}: {==}`;
      }).join("\n");
      sizeProofs.push(
        `law sig_match_${sP.antt}:\n  {def_sig(spec(), ${quote(sP.antt)}) == Some{[antt_type(${sP.dataCode}{}), antt_type(Num{})]} : Maybe<&2, List<&2, String>>}\ndef sig_match_${sP.antt}():\n  {==}\n`,
        `law def_eqs_${sP.antt}:\n  {def_eqs(spec(), ${quote(sP.antt)}) == d_${sP.antt}() : List<&2, Eq>}\ndef def_eqs_${sP.antt}():\n  {==}\n`,
        `law mean_${sP.antt}:\n  for +x: ${tiP.elType}\n  {run(d_${sP.antt}(), ${quote(sP.antt)}, [Ok{${sP.dataCode}{}, x}]) == Ok{Num{}, size_${pName}(x)} : Val}\ndef mean_${sP.antt}(x):\n  match x:\n${pPatCases}\n`,
        `law size_${pName}_pos:\n  for +x: ${tiP.elType}\n  {Nat.is_lt(0n, size_${pName}(x)) == True{} : Bool}\ndef size_${pName}_pos(x):\n  match x:\n${pPatCases}\n`,
        `law sig_match_${sQ.antt}:\n  {def_sig(spec(), ${quote(sQ.antt)}) == Some{[antt_type(${sQ.dataCode}{}), antt_type(Num{})]} : Maybe<&2, List<&2, String>>}\ndef sig_match_${sQ.antt}():\n  {==}\n`,
        `law def_eqs_${sQ.antt}:\n  {def_eqs(spec(), ${quote(sQ.antt)}) == d_${sQ.antt}() : List<&2, Eq>}\ndef def_eqs_${sQ.antt}():\n  {==}\n`,
        `law mean_${sQ.antt}:\n  for +x: ${tiQ.elType}\n  {run(d_${sQ.antt}(), ${quote(sQ.antt)}, [Ok{${sQ.dataCode}{}, x}]) == Ok{Num{}, size_${qName}(x)} : Val}\ndef mean_${sQ.antt}(x):\n  match x:\n${qPatCases}\n`,
        `law size_${qName}_pos:\n  for +x: ${tiQ.elType}\n  {Nat.is_lt(0n, size_${qName}(x)) == True{} : Bool}\ndef size_${qName}_pos(x):\n  match x:\n${qPatCases}\n`,
      );
    } else {
      throw new FallbackReason(`mutually recursive size helpers (${comp.join(", ")})`);
    }
  }

  // Build call templates for program functions (used both in table `f_*` and in `fits_*`).
  const fnCallTemplates = new Map<string, { tpl: string; argCodes: string[]; resCode: string }>();
  if (unpackName !== null) {
    fnCallTemplates.set(unpackName, { tpl: "spec_m_u32_to_word($0, $1)", argCodes: ["Num", "Big"], resCode: "T_Word" });
  }
  if (packName !== null) {
    fnCallTemplates.set(packName, { tpl: "spec_m_u32_of_word($0, $1)", argCodes: ["Num", "T_Word"], resCode: "Big" });
  }
  if (f32Src !== null) for (const [name, call] of f32Calls) fnCallTemplates.set(name, call);
  const fnEmitInfo: { f: FnEntry; canEmit: boolean; body: string }[] = [];
  for (const f of fns) {
    if (transition?.read.def.name === f.antt) {
      fnCallTemplates.set(f.antt, { tpl: "transition_read($0, $1, $2)", argCodes: f.argCodes, resCode: f.resultCode });
      fnEmitInfo.push({ f, canEmit: true, body: "transition_read(a0, a1, a2)" });
      continue;
    }
    if (row?.top.def.name === f.antt) {
      fnCallTemplates.set(f.antt, { tpl: "row_fold($0, $1)", argCodes: f.argCodes, resCode: f.resultCode });
      fnEmitInfo.push({ f, canEmit: true, body: "row_fold(a0, a1)" });
      continue;
    }
    if (tree?.count === f.antt) {
      // Both ordinary and guard calls must use the same total extension.
      fnCallTemplates.set(f.antt, { tpl: "tree_fold($0, $1, $2)", argCodes: f.argCodes, resCode: f.resultCode });
      fnEmitInfo.push({ f, canEmit: true, body: "tree_fold(a0, a1, a2)" });
      continue;
    }
    if (cells?.read.def.name === f.antt) {
      fnEmitInfo.push({ f, canEmit: true, body: "cell_read(a0, a1, a2)" });
      continue;
    }
    if (f.uniform) out.push(f.uniform.proof);
    const freeHidden = f.params.some((p) => (p.erased || p.proof) && !f.fixed.has(p.name));
    const canEmit =
      f.argCodes.every((ac) => {
        const ti = typeByCode.get(ac)!;
        return !ti.mirrored || ti.decName !== null;
      }) && (!freeHidden || f.erasedWidthRec !== null || !!f.phantom || !!f.bounded);
    if (!canEmit && !calledNames.has(f.antt)) {
      fnEmitInfo.push({ f, canEmit: false, body: "" });
      continue;
    }
    const argSubst = new Map<string, string>();
    const tplSubst = new Map<string, string>();
    const rec = f.erasedWidthRec;
    if (rec) {
      argSubst.set(rec.paramName, `${rec.ti.lenName}(a${rec.liveIdx})`);
      tplSubst.set(rec.paramName, `${rec.ti.lenName}($${rec.liveIdx})`);
    }
    const callArgs: string[] = [...f.prefix];
    // The representative belongs only to the table. Never put it in fixed:
    // mean_* and call_index_* must quantify over both erased arguments.
    if (f.bounded) {
      out.push(f.bounded.witness);
      callArgs.push(...f.bounded.args);
    }
    const tplArgs = [...callArgs];
    let liveIdx = 0;
    for (const p of f.params) {
      const fv = f.phantom?.param === p.name ? f.phantom.literal : f.fixed.get(p.name);
      if (fv !== undefined) {
        callArgs.push(fv);
        tplArgs.push(fv);
        argSubst.set(p.name, fv);
        tplSubst.set(p.name, fv);
      } else if (rec && p.name === rec.paramName) {
        callArgs.push(`${rec.ti.lenName}(a${rec.liveIdx})`);
        tplArgs.push(`${rec.ti.lenName}($${rec.liveIdx})`);
      } else if (!p.erased && !p.proof) {
        const ac = f.argCodes[liveIdx]!;
        const ti = typeByCode.get(ac)!;
        if (rec && liveIdx === rec.liveIdx) {
          callArgs.push(`${rec.ti.toBendName}(a${liveIdx})`);
          tplArgs.push(`${rec.ti.toBendName}($${liveIdx})`);
        } else {
          const ptCall = subst(f.liveParamTypes[liveIdx]!, argSubst);
          const ptTpl = subst(f.liveParamTypes[liveIdx]!, tplSubst);
          const view = views.find(v => v.type === ptCall);
          callArgs.push(view ? `dec_${view.code}(a${liveIdx})` : decExpr(ptCall, ti.antt, `a${liveIdx}`, typeByAnTT));
          tplArgs.push(view ? `dec_${view.code}($${liveIdx})` : decExpr(ptTpl, ti.antt, `$${liveIdx}`, typeByAnTT));
        }
        argSubst.set(p.name, `a${liveIdx}`);
        tplSubst.set(p.name, `$${liveIdx}`);
        liveIdx++;
      }
    }
    const resInfo = typeByCode.get(f.resultCode)!;
    const rawCall = `${f.bend}(${callArgs.join(", ")})`;
    const rawTpl = `${f.bend}(${tplArgs.join(", ")})`;
    const resBendCall = subst(f.resultBend, argSubst);
    const resBendTpl = subst(f.resultBend, tplSubst);
    const body = encExpr(resBendCall, resInfo.antt, rawCall, typeByAnTT);
    fnCallTemplates.set(f.antt, {
      tpl: encExpr(resBendTpl, resInfo.antt, rawTpl, typeByAnTT),
      argCodes: f.argCodes,
      resCode: f.resultCode,
    });
    fnEmitInfo.push({ f, canEmit: true, body });
  }

  // Synthesize generic `fits_*` functions before `name` (topological order matches file order).
  const guardMap = new Map(guards.map((g) => [g.antt, g]));
  if (guards.length > 0) {
    out.push("def app_el(-A: Data, -B: Type, x: A, f: A -> B) -> B:\n  f(x)\n");
  }
  const guardProofs: string[] = [];
  let binaryGuards = false;
  if (guards.length) {
    guardProofs.push(
      `law u64_limit_exact:\n  {B.dec_to_bin(${quote(U64_LIMIT)}) == B.bin_pow2(64n) : B.Bin}\ndef u64_limit_exact():\n  {==}\n`,
      "law fits_u64_zero:\n  {B.fits_u64(0n) == True{} : Bool}\ndef fits_u64_zero():\n  {==}\n",
    );
  }
  const phantomCalls = new Set(fns.filter(f => f.phantom).map(f => f.antt));
  for (const g of guards) {
    const { defCode, proofCode, binary } = emitGuardDefAndProof(g, typeByCode, ctorByAnTT, fnCallTemplates, guardMap, eqsOf, phantomCalls, cycle);
    binaryGuards ||= binary;
    out.push(defCode);
    guardProofs.push(proofCode);
  }

  if (usesBin) {
    out.push(
      "def match_nil(xs: List<&2, Val>, v: Val) -> Val:\n  match xs:\n    case Nil{}: v\n    case _: Bad{}\n",
      "def with_Big(xs: List<&2, Val>, k: @+v: B.Bin -> List<&2, Val> -> Val) -> Val:\n  match xs:\n    case Con{Ok{Big{}, +b}, r}: k(b, r)\n    case Con{Ok{Num{}, n}, r}: k(B.nat_to_bin(n), r)\n    case _: Bad{}\n",
      "def with_Num(xs: List<&2, Val>, k: @+v: Nat -> List<&2, Val> -> Val) -> Val:\n  match xs:\n    case Con{Ok{Num{}, +n}, r}: k(n, r)\n    case Con{Ok{Big{}, b}, r}: k(B.bin_to_nat(b), r)\n    case _: Bad{}\n",
      ...types
        .filter((t) => t.code !== "Num")
        .map((t) => `def with_${t.code}(xs: List<&2, Val>, k: @+v: ${t.elType} -> List<&2, Val> -> Val) -> Val:\n  match xs:\n    case Con{Ok{${t.code}{}, +v}, r}: k(v, r)\n    case _: Bad{}\n`),
    );
  }

  const names: [string, string][] = [];
  const entry = (name: string, prefix: string, argCodes: string[], result: string, body: string) => {
    if (usesBin && argCodes.some((c) => c === "Big" || c === "Num")) {
      const value = prefix === "f" && cells?.read.def.name === name ? body : `Ok{${result}{}, ${body}}`;
      let expr = `match_nil(r${argCodes.length}, ${value})`;
      for (let i = argCodes.length - 1; i >= 0; i--) {
        const inList = i === 0 ? "xs" : `r${i}`;
        expr = `with_${argCodes[i]!}(${inList}, +a${i} => r${i + 1} => ${expr})`;
      }
      out.push(`def ${prefix}_${name}(xs: List<&2, Val>) -> Val:\n  ${expr}\n`);
    } else {
      let pattern = "Nil{}";
      for (let i = argCodes.length - 1; i >= 0; i--) {
        pattern = `Con{Ok{${argCodes[i]}{}, +a${i}}, ${pattern}}`;
      }
      out.push(
        `def ${prefix}_${name}(xs: List<&2, Val>) -> Val:\n  match xs:\n    case ${pattern}: Ok{${result}{}, ${body}}\n    case _: Bad{}\n`,
      );
    }
    names.push([name, `${prefix}_${name}`]);
  };
  const fields = (n: number) => Array.from({ length: n }, (_, i) => `a${i}`).join(", ");

  for (const c of ctors) entry(c.antt, "c", c.args, c.result, `${c.elCtor}{${fields(c.args.length)}}`);
  for (const lit of lits) {
    if (lit.definition) out.push(lit.definition);
    entry(lit.antt, "l", [], lit.resCode, lit.valExpr);
  }
  if (chain) {
    out.push(...chain.models);
    for (const name of chain.helpers) entry(name, "l", ["Num"], "Num", `tab_${name}(a0)`);
  }
  for (const s of sizes) entry(s.antt, "s", [s.dataCode], "Num", `size_${s.dataName}(a0)`);
  for (const g of guards) entry(g.antt, "g", g.argCodes, "Boo", `fits_${g.antt}(${fields(g.argCodes.length)})`);
  if (unpackName !== null) entry(unpackName, "h", ["Num", "Big"], "T_Word", "spec_m_u32_to_word(a0, a1)");
  if (packName !== null) entry(packName, "h", ["Num", "T_Word"], "Big", "spec_m_u32_of_word(a0, a1)");
  for (const { f, canEmit, body } of fnEmitInfo) {
    if (canEmit) entry(f.antt, "f", f.argCodes, f.resultCode, body);
  }
  for (const [name, [bend, argCodes, result]] of Object.entries(PRIM_FUNCTIONS)) {
    entry(name, "p", argCodes, result, `${bend}(${fields(argCodes.length)})`);
  }

  for (const [name, [natOp, binOp]] of Object.entries(PRIM_CMP_FUNCTIONS)) {
    out.push(`def p_${name}(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, a0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Boo{}, ${natOp}(a0, a1)}
    case Con{Ok{Num{}, a0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Boo{}, ${binOp}(B.nat_to_bin(a0), b1)}
    case Con{Ok{Big{}, b0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Boo{}, ${binOp}(b0, B.nat_to_bin(a1))}
    case Con{Ok{Big{}, b0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Boo{}, ${binOp}(b0, b1)}
    case _: Bad{}
`);
    names.push([name, `p_${name}`]);
  }
  for (const [name, [natOp, binOp]] of Object.entries(PRIM_BIN_FUNCTIONS)) {
    const nnCase = natOp
      ? `Ok{Num{}, ${natOp}(a0, a1)}`
      : `Ok{Num{}, B.bin_to_nat(${binOp}(B.nat_to_bin(a0), B.nat_to_bin(a1)))}`;
    out.push(`def p_${name}(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, a0}, Con{Ok{Num{}, a1}, Nil{}}}: ${nnCase}
    case Con{Ok{Num{}, a0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Big{}, ${binOp}(B.nat_to_bin(a0), b1)}
    case Con{Ok{Big{}, b0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Big{}, ${binOp}(b0, B.nat_to_bin(a1))}
    case Con{Ok{Big{}, b0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Big{}, ${binOp}(b0, b1)}
    case _: Bad{}
`);
    names.push([name, `p_${name}`]);
  }

  out.push(
    "def p_cond(xs: List<&2, Val>) -> Val:\n  match xs:" +
      types
        .map((t) => `\n    case Con{Ok{Boo{}, c}, Con{Ok{${t.code}{}, x}, Con{Ok{${t.code}{}, y}, Nil{}}}}: Ok{${t.code}{}, Bool.pick(${t.elType}, c, x, y)}`)
        .join("") +
      "\n    case Con{Ok{Boo{}, c}, Con{Ok{Big{}, x}, Con{Ok{Big{}, y}, Nil{}}}}: Ok{Big{}, Bool.pick(B.Bin, c, x, y)}" +
      "\n    case Con{Ok{Boo{}, c}, Con{Ok{Big{}, x}, Con{Ok{Num{}, y}, Nil{}}}}: Ok{Big{}, Bool.pick(B.Bin, c, x, B.nat_to_bin(y))}" +
      "\n    case Con{Ok{Boo{}, c}, Con{Ok{Num{}, x}, Con{Ok{Big{}, y}, Nil{}}}}: Ok{Big{}, Bool.pick(B.Bin, c, B.nat_to_bin(x), y)}" +
      "\n    case _: Bad{}\n",
  );
  names.push(["cond", "p_cond"]);

  out.push(
    "def lazy_val(b: Bool, t: Unit -> Val, f: Unit -> Val) -> Val:\n  match b:\n    case True{}: t(Unit{})\n    case False{}: f(Unit{})\n",
    "def lazy_bool(b: Bool, t: Unit -> Bool, f: Unit -> Bool) -> Bool:\n  match b:\n    case True{}: t(Unit{})\n    case False{}: f(Unit{})\n",
  );
  emitTrieHelper(out, "name_t", "Val", "lazy_val", "+xs: List<&2, Val>", "xs", "Bad{}", names.map(([n, fn]): [string, string] => [n, `${fn}(xs)`]));
  if (f32Src === null) out.push("def name(+s: String, +xs: List<&2, Val>) -> Val:\n  name_t(xs, s)\n");
  else out.push(f32Src, "def name(+s: String, +xs: List<&2, Val>) -> Val:\n  lazy_val(f32_op(s), _ => f32_name(s, xs), _ => name_t(xs, s))\n");

  for (const [sign, [natOp, binOp]] of Object.entries(ARITH_OPERATORS)) {
    const fnName = `o_${natOp.replace(/\./g, "_")}`;
    const nnCase = sign === "^"
      ? "Ok{Big{}, B.bin_pow_nat(B.nat_to_bin(a0), a1)}"
      : `Ok{Num{}, ${natOp}(a0, a1)}`;
    const bnCase = sign === "^"
      ? "Ok{Big{}, B.bin_pow_nat(b0, a1)}"
      : `Ok{Big{}, ${binOp}(b0, B.nat_to_bin(a1))}`;
    out.push(
      `def ${fnName}(x: Val, y: Val) -> Val:\n  match x y:\n    case Ok{Num{}, a0} Ok{Num{}, a1}: ${nnCase}\n    case Ok{Num{}, a0} Ok{Big{}, b1}: Ok{Big{}, ${binOp}(B.nat_to_bin(a0), b1)}\n    case Ok{Big{}, b0} Ok{Num{}, a1}: ${bnCase}\n    case Ok{Big{}, b0} Ok{Big{}, b1}: Ok{Big{}, ${binOp}(b0, b1)}\n    case _ _: Bad{}\n`,
    );
  }
  for (const bend of Object.values(BOOL_OPERATORS)) {
    out.push(
      `def o_${bend.replace(/\./g, "_")}(x: Val, y: Val) -> Val:\n  match x y:\n    case Ok{Boo{}, a0} Ok{Boo{}, a1}: Ok{Boo{}, ${bend}(a0, a1)}\n    case _ _: Bad{}\n`,
    );
  }
  let opChain = "Bad{}";
  for (const [sign, [bend]] of Object.entries(OPERATORS).reverse()) {
    opChain = `Bool.pick(Val, String.eq(o, ${quote(sign)}), o_${bend.replace(/\./g, "_")}(x, y), ${opChain})`;
  }
  out.push(`def op(+o: String, +x: Val, +y: Val) -> Val:\n  ${opChain}\n`);

  out.push("type Open is Data:\n  Open{c: String, fs: List<&2, Val>}\n\ndef open(v: Val) -> Maybe<&2, Open>:\n  match v:");
  for (const c of ctors) {
    const vals = c.args.map((a, i) => `Ok{${a}{}, a${i}}`).join(", ");
    out.push(`    case Ok{${c.result}{}, ${c.elCtor}{${fields(c.args.length)}}}: Some{Open{${quote(c.antt)}, [${vals}]}}`);
  }
  out.push("    case _: None{}\n");

  emitTrieHelper(out, "is_constructor", "Bool", "lazy_bool", "", "", "False{}", ctors.map((c): [string, string] => [c.antt, "True{}"]));

  return {
    tableText: out.join("\n"),
    mirrorLemmasText: mirrorLemmas.join("\n"),
    guardProofsText: guardProofs.join("\n"),
    sizeProofsText: sizeProofs.join("\n"),
    binaryGuards,
  };
}

function expandEncPattern(
  bendType: string,
  code: string,
  pat: string,
  typeByCode: Map<string, TypeInfo>,
  typeByAnTT: Map<string, TypeInfo>,
): string {
  const trimmed = pat.trim();
  if (bendType === "U32") return `B.u32_to_bin(${trimmed})`;
  if (bendType === "Char") {
    if (trimmed.startsWith("Chr{") && trimmed.endsWith("}")) return `B.u32_to_bin(${trimmed.slice(4, -1).trim()})`;
    return `B.char_to_bin(${trimmed})`;
  }
  const ti = typeByCode.get(code)!;
  if (!ti.encName) return trimmed;
  // Guard patterns already bind native target carriers, including recursive children.
  if (ti.indexedResult && bendType === ti.elType) return trimmed;
  const width = ti.widthParam ? extractWidthArg(bendType) : null;
  for (const v of ti.variants) {
    if (trimmed.startsWith(v.bend + "{") && trimmed.endsWith("}")) {
      const inner = trimmed.slice(v.bend.length + 1, -1).trim();
      const rawFields = inner ? splitCommas(inner) : [];
      if (rawFields.length !== v.allFields.length) continue;
      const outFields: string[] = [];
      let liveIdx = 0;
      for (let i = 0; i < v.allFields.length; i++) {
        if (v.allFields[i]!.erased || v.allFields[i]!.proof) continue;
        const ft = v.liveFieldAnTTs[liveIdx]!;
        let fb = v.liveFieldBends[liveIdx]!;
        liveIdx++;
        if (fb.includes("$p") && width) {
          const peeled = peelSuccWidth(width);
          if (!peeled) return encExpr(bendType, ti.antt, trimmed, typeByAnTT);
          fb = fb.replace("$p", peeled);
        } else if (fb.includes("$k") && width) {
          fb = fb.replace("$k", width);
        }
        const fc = fb === "U32" || fb === "Char" ? "Big" : typeByAnTT.get(ft)!.code;
        outFields.push(expandEncPattern(fb, fc, rawFields[i]!, typeByCode, typeByAnTT));
      }
      return `M_${v.antt}{${outFields.join(", ")}}`;
    }
  }
  return encExpr(bendType, ti.antt, trimmed, typeByAnTT);
}

type PatternSlot = {
  readonly bendPat: string;
  readonly code: string;
  readonly bendType: string;
};

type ClauseBinding = PatternSlot & {
  readonly name: string;
  readonly valExpr: string;
};

type PatternCall = {
  readonly name: string;
  readonly args: readonly PatternSlot[];
};

type PatternTable = {
  readonly ctorByAnTT: ReadonlyMap<string, CtorEntry>;
  readonly typeByCode: Map<string, TypeInfo>;
  readonly typeByAnTT: Map<string, TypeInfo>;
};

/** A matching environment, a variable that blocks `fit`, or a definite mismatch. */
function fitClauseEnv(lTree: Tree, call: PatternCall, table: PatternTable): ClauseBinding[] | PatternSlot | null {
  const { ctorByAnTT, typeByCode, typeByAnTT } = table;
  const lhs = unwindApp(lTree, "pattern");
  if (!lhs || lhs.head !== call.name || lhs.args.length !== call.args.length) return null;

  const binds: ClauseBinding[] = [];
  function fitOne(patTree: Tree, slot: PatternSlot): true | PatternSlot | null {
    const pat = unwindApp(patTree, "pattern");
    if (!pat) return null;
    const { bendPat, bendType, code } = slot;
    const c = ctorByAnTT.get(pat.head);
    if (!c) {
      if (pat.args.length) return null;
      if (pat.head !== "_") {
        const val = expandEncPattern(bendType, code, bendPat, typeByCode, typeByAnTT);
        binds.push({ ...slot, name: pat.head, valExpr: `Ok{${code}{}, ${val}}` });
      }
      return true;
    }
    if (c.args.length !== pat.args.length) return null;
    if (/^[a-zA-Z_]\w*$/.test(bendPat)) return slot;
    if (!pat.args.length) {
      const zero = c.bend === "Zero" && bendPat === "0n";
      return zero || bendPat === `${c.bend}{}` ? true : null;
    }
    if (c.antt === "suc" && code === "Num" && pat.args[0]) {
      const hit = findSucc(bendPat);
      return hit && !hit[0] && !hit[2] ? fitOne(pat.args[0], { ...slot, bendPat: hit[1] }) : null;
    }

    // In meaning.bend, `last` consumes the actual fields from the right.
    // Even a different constructor tag is only compared *after* its fields.
    const ti = typeByCode.get(code);
    const v = ti?.variants.find((x) => bendPat.startsWith(`${x.bend}{`));
    if (!ti || !v || !bendPat.endsWith("}")) return null;
    const fields = splitCommas(bendPat.slice(v.bend.length + 1, -1));
    if (fields.length !== v.allFields.length) return null;
    const live = fields.filter((_, i) => !v.allFields[i]?.erased && !v.allFields[i]?.proof);
    const actual = ctorByAnTT.get(v.antt);
    const width = ti.widthParam ? extractWidthArg(bendType) : null;
    for (const [i, sub] of pat.args.toReversed().entries()) {
      const pos = live.length - 1 - i;
      const raw = live[pos];
      const fc = actual?.args[pos];
      let fb = v.liveFieldBends[pos];
      if (raw === undefined || !fc || !fb) return null;
      if (fb.includes("$p") && width) {
        const peeled = peelSuccWidth(width);
        if (peeled) fb = fb.replace("$p", peeled);
      } else if (fb.includes("$k") && width) fb = fb.replace("$k", width);
      const fit = fitOne(sub, { bendPat: raw, code: fc, bendType: fb });
      if (fit !== true) return fit;
    }
    return v.antt === c.antt && live.length === pat.args.length ? true : null;
  }

  for (const [i, arg] of lhs.args.toReversed().entries()) {
    const slot = call.args.at(-1 - i);
    if (!slot) return null;
    const fit = fitOne(arg, slot);
    if (fit !== true) return fit;
  }
  return binds;
}

function findContextSlot(parentRight: string, subs: BackLaw[]): { prefix: string; scrut: string; suffix: string; pats: string[] } | null {
  if (!subs.length) return null;
  let pre = 0;
  const minLen = Math.min(parentRight.length, ...subs.map((s) => s.left.length));
  while (pre < minLen && subs.every((s) => s.left[pre] === parentRight[pre])) pre++;
  let suf = 0;
  while (
    suf < minLen - pre &&
    subs.every((s) => s.left[s.left.length - 1 - suf] === parentRight[parentRight.length - 1 - suf])
  ) suf++;
  const prefix = parentRight.slice(0, pre);
  const suffix = suf > 0 ? parentRight.slice(parentRight.length - suf) : "";
  const scrut = parentRight.slice(pre, parentRight.length - suf);
  const pats = subs.map((s) => s.left.slice(pre, s.left.length - suf));
  if (!scrut || pats.some((p) => !p)) return null;
  return { prefix, scrut, suffix, pats };
}

/**
 * Recursively rewrite an argument expression `arg` passed to a mirrored/U32/Char parameter
 * of a called function: if `arg` is a direct constructor like `MLeaf{v1, v2}` or
 * `MNode{v0, MTip{}, MLeaf{v1, v2}}`, recurse into its fields so nested `String`/`U32`/`Char`
 * values get rewritten via `%dec_enc_Text` / `%u32_from_to` / `%char_from_to`.
 */
function rewriteNestedDecArg(
  arg: string,
  bt: string,
  ti: TypeInfo,
  prefix: string,
  suffix: string,
  makeMotive: (mid: string) => string,
  typeByAnTT: Map<string, TypeInfo>,
  steps: string[],
): string | null {
  const trimmed = arg.trim();
  const isLiteral =
    /^\d+$/.test(trimmed) ||
    (bt === "Char" && /^Chr\{\d+\}$/.test(trimmed)) ||
    (bt === "String" && (/^".*"$/.test(trimmed) || trimmed === "SNil{}"));
  if (isLiteral) return null;

  const dec = decFor(bt, ti.antt, typeByAnTT);
  const enc = encFor(bt, ti.antt, typeByAnTT);
  const de = decEncFor(bt, ti.antt, typeByAnTT);
  if (dec && trimmed.startsWith(`${dec}(`)) return null;

  const width = ti.widthParam ? extractWidthArg(bt) : null;
  if (bt !== "Char") {
    for (const v of ti.variants) {
      if (trimmed.startsWith(v.bend + "{") && trimmed.endsWith("}")) {
        const inner = trimmed.slice(v.bend.length + 1, -1).trim();
        const rawFields = inner ? splitCommas(inner) : [];
        if (rawFields.length !== v.allFields.length) continue;
        let liveIdx = 0;
        for (let i = 0; i < v.allFields.length; i++) {
          if (v.allFields[i]!.erased || v.allFields[i]!.proof) continue;
          const ft = v.liveFieldAnTTs[liveIdx]!;
          let fb = v.liveFieldBends[liveIdx]!;
          if (fb.includes("$p") && width) {
            const peeled = peelSuccWidth(width);
            if (peeled) fb = fb.replace("$p", peeled);
          } else if (fb.includes("$k") && width) {
            fb = fb.replace("$k", width);
          }
          liveIdx++;
          const fTi = typeByAnTT.get(ft)!;
          const beforeF = rawFields.slice(0, i).join(", ");
          const afterF = rawFields.slice(i + 1).join(", ");
          const fPre = `${prefix}${v.bend}{${beforeF}${beforeF ? ", " : ""}`;
          const fSuf = `${afterF ? ", " : ""}${afterF}}${suffix}`;
          const rewritten = rewriteNestedDecArg(rawFields[i]!, fb, fTi, fPre, fSuf, makeMotive, typeByAnTT, steps);
          if (rewritten !== null) return rewritten;
        }
        return null;
      }
    }
  }

  if (dec && enc && de) {
    const deCall = decEncExpr(bt, ti.antt, trimmed, typeByAnTT);
    if (!deCall) return null;
    const wrapped = decExpr(bt, ti.antt, encExpr(bt, ti.antt, trimmed, typeByAnTT), typeByAnTT);
    steps.push(`%${deCall} : ${makeMotive(`${prefix}_${suffix}`)}`);
    return `${prefix}${wrapped}${suffix}`;
  }
  return null;
}

function treeHasPlusOne(t: Tree): boolean {
  const cur = peelPa(t);
  if (cur.k === "Op") {
    if (cur.o === "+" && peelPa(cur.y).k === "Nu" && (peelPa(cur.y) as { k: "Nu"; s: string }).s === "1") return true;
    return treeHasPlusOne(cur.x) || treeHasPlusOne(cur.y);
  }
  if (cur.k === "Ap" || cur.k === "ApNl") return treeHasPlusOne(cur.f) || treeHasPlusOne(cur.x);
  if (cur.k === "Le") return treeHasPlusOne(cur.x) || treeHasPlusOne(cur.t);
  if (cur.k === "El") return treeHasPlusOne(cur.x) || cur.arms.some((a) => treeHasPlusOne(a.body));
  return false;
}

function collectSucArgNames(t: Tree, out: Set<string>): void {
  const cur = peelPa(t);
  if (cur.k === "Ap" || cur.k === "ApNl") {
    const app = unwindApp(cur);
    if (app && app.head === "suc" && app.args.length === 1) {
      const arg = peelPa(app.args[0]!);
      if (arg.k === "Nm") out.add(arg.s);
    }
    collectSucArgNames(cur.f, out);
    collectSucArgNames(cur.x, out);
  } else if (cur.k === "Op") {
    collectSucArgNames(cur.x, out);
    collectSucArgNames(cur.y, out);
  } else if (cur.k === "Le") {
    collectSucArgNames(cur.x, out);
    collectSucArgNames(cur.t, out);
  } else if (cur.k === "El") {
    collectSucArgNames(cur.x, out);
    for (const a of cur.arms) collectSucArgNames(a.body, out);
  }
}

/** Template arguments precede the ordinary parameters and can change their types. */
function instance(entries: readonly FnEntry[], callArgs: readonly string[]): FnEntry {
  const candidates = entries.filter((f) => f.prefix.every((arg, i) => callArgs[i] === arg));
  const names = (f: FnEntry) => f.params.every((p, i) => !f.fixed.has(p.name) || callArgs[f.prefix.length + i]?.trim() === f.fixed.get(p.name));
  return candidates.find(names) ?? candidates[0] ?? reject("no matching template instance");
}

function rewriteRhsSteps(
  rhsStart: string,
  makeMotive: (mid: string) => string,
  toReify: { binder: BackLaw["binders"][number]; ti: TypeInfo; mVar: string; yVar: string; eeVar: string | null }[],
  fnSpecNames: Set<string>,
  fnHasSucApp: boolean,
  typeByCode: Map<string, TypeInfo>,
  typeByAnTT: Map<string, TypeInfo>,
  fnByBend: Map<string, FnEntry[]>,
  steps: string[],
  unpackName: string | null = null,
  packName: string | null = null,
  u32ParamWordVars: ReadonlySet<string> = new Set(),
  unpackedU32Pats: ReadonlySet<string> = new Set(),
  sucSkipVars: ReadonlySet<string> | null = null,
): string {
  let rhs = rhsStart;
  const isCalledCrateFn = (bendOp: string) => {
    const entries = fnByBend.get(bendOp);
    return entries !== undefined && entries.some((e) => fnSpecNames.has(e.antt));
  };

  if (!isCalledCrateFn("Nat.divmod")) {
    while (true) {
      const hit = findCall(rhs, "Nat.divmod");
      if (!hit || hit[1].length !== 2) break;
      const [before, [a, bArg], after] = hit;
      const expanded = `Bool.pick(Pair(Nat, Nat), Nat.is_eq(${bArg}, 0n), Tuple{0n, ${a}}, Tuple{Nat.div(${a}, ${bArg}), Nat.mod(${a}, ${bArg})})`;
      steps.push(`%nat_divmod_eq(${a}, ${bArg}) : ${makeMotive(`${before}_${after}`)}`);
      rhs = `${before}${expanded}${after}`;
    }
  }

  const liftEncs: [string, string, string, string | null, boolean][] = [];
  for (const ti of typeByCode.values()) {
    if (ti.encName) liftEncs.push([ti.encName, ti.bend, ti.elType, ti.code, ti.widthParam]);
  }
  liftEncs.push(["B.u32_to_bin", "U32", "B.Bin", null, false]);
  liftEncs.push(["B.char_to_bin", "Char", "B.Bin", null, false]);
  liftEncs.push(["B.nat_to_bin", "Nat", "B.Bin", null, false]);
  liftEncs.push(["B.bin_to_nat", "B.Bin", "Nat", null, false]);

  // All rules below rewrite `B.u32_to_bin(op(...))` -> expanded `B.Bin` term.
  // `direct = true` means lemma already has type `{expanded == orig : B.Bin}`;
  // `direct = false` means lemma in `u32_lemmas.bend` has type `{orig == expanded : B.Bin}`.
  const u32OpRules: [string, number, string, boolean, (args: string[]) => string][] = [
    ["U32.add", 2, "UL.u32_add_bin", false, ([a, bArg]) => `B.bin_mod(B.bin_add(B.u32_to_bin(${a}), B.u32_to_bin(${bArg})), B.bin_pow2(32n))`],
    ["U32.sub", 2, "UL.u32_sub_bin", false, ([a, bArg]) => `B.bin_mod(B.bin_sub(B.bin_add(B.u32_to_bin(${a}), B.bin_pow2(32n)), B.u32_to_bin(${bArg})), B.bin_pow2(32n))`],
    ["U32.mul", 2, "UL.u32_mul_bin", false, ([a, bArg]) => `B.bin_mod(B.bin_mul(B.u32_to_bin(${a}), B.u32_to_bin(${bArg})), B.bin_pow2(32n))`],
    ["U32.inc", 1, "UL.u32_inc_bin", false, ([a]) => `B.bin_mod(B.bin_add(B.u32_to_bin(${a}), B.bin_one()), B.bin_pow2(32n))`],
    ["U32.not", 1, "UL.u32_not_bin", false, ([a]) => `B.bin_sub(B.bin_ones(32n), B.u32_to_bin(${a}))`],
    ["U32.and", 2, "UL.u32_and_bin", false, ([a, bArg]) => `B.bin_and(B.u32_to_bin(${a}), B.u32_to_bin(${bArg}))`],
    ["U32.or", 2, "UL.u32_or_bin", false, ([a, bArg]) => `B.bin_or(B.u32_to_bin(${a}), B.u32_to_bin(${bArg}))`],
    ["U32.xor", 2, "UL.u32_xor_bin", false, ([a, bArg]) => `B.bin_xor(B.u32_to_bin(${a}), B.u32_to_bin(${bArg}))`],
    ["U32.shl", 1, "UL.u32_shl_bin", false, ([a]) => `B.bin_mod(B.bin_mul(B.u32_to_bin(${a}), B.bin_two()), B.bin_pow2(32n))`],
    ["U32.shr", 1, "UL.u32_shr_bin", false, ([a]) => `B.bin_div(B.u32_to_bin(${a}), B.bin_two())`],
    ["U32.shln", 2, "UL.u32_shln_bin_nat", false, ([a, n]) => `Bool.pick(B.Bin, Nat.is_lt(${n}, 32n), B.bin_mod(B.bin_mul(B.u32_to_bin(${a}), B.bin_pow_nat(B.bin_two(), ${n})), B.bin_pow2(32n)), B.bin_zero())`],
    ["U32.shrn", 2, "UL.u32_shrn_bin_nat", false, ([a, n]) => `Bool.pick(B.Bin, Nat.is_lt(${n}, 32n), B.bin_div(B.u32_to_bin(${a}), B.bin_pow_nat(B.bin_two(), ${n})), B.bin_zero())`],
    ["U32.div", 2, "UL.u32_div_bin", false, ([a, bArg]) => `Bool.pick(B.Bin, B.bin_is_eq(B.u32_to_bin(${bArg}), B.bin_zero()), B.bin_zero(), B.bin_div(B.u32_to_bin(${a}), B.u32_to_bin(${bArg})))`],
    ["U32.mod", 2, "UL.u32_mod_bin", false, ([a, bArg]) => `Bool.pick(B.Bin, B.bin_is_eq(B.u32_to_bin(${bArg}), B.bin_zero()), B.u32_to_bin(${a}), B.bin_mod(B.u32_to_bin(${a}), B.u32_to_bin(${bArg})))`],
    ["U32.from_nat", 1, "UL.u32_from_nat_bin", false, ([n]) => `B.bin_mod(B.nat_to_bin(${n}), B.bin_pow2(32n))`],
    ["Char.to_u32", 1, "UL.char_to_u32_bin", false, ([c]) => `B.char_to_bin(${c})`],
  ];

  const u32CmpRules: [string, number, string, string, (args: string[]) => string][] = [
    ["U32.is_eq", 2, "Bool", "UL.u32_is_eq_bin", ([a, bArg]) => `B.bin_is_eq(B.u32_to_bin(${a}), B.u32_to_bin(${bArg}))`],
    ["U32.is_lt", 2, "Bool", "UL.u32_is_lt_bin", ([a, bArg]) => `B.bin_is_lt(B.u32_to_bin(${a}), B.u32_to_bin(${bArg}))`],
    ["U32.is_le", 2, "Bool", "UL.u32_is_le_bin", ([a, bArg]) => `B.bin_is_le(B.u32_to_bin(${a}), B.u32_to_bin(${bArg}))`],
    ["U32.is_gt", 2, "Bool", "UL.u32_is_gt_lt_bin", ([a, bArg]) => `B.bin_is_lt(B.u32_to_bin(${bArg}), B.u32_to_bin(${a}))`],
    ["U32.is_ge", 2, "Bool", "UL.u32_is_ge_le_bin", ([a, bArg]) => `B.bin_is_le(B.u32_to_bin(${bArg}), B.u32_to_bin(${a}))`],
    ["U32.is_zero", 1, "Bool", "UL.u32_is_zero_bin", ([a]) => `B.bin_is_eq(B.u32_to_bin(${a}), B.bin_zero())`],
    ["U32.cmp", 2, "Cmp", "UL.u32_cmp_cond_bin", ([a, bArg]) => `Bool.pick(Cmp, B.bin_is_lt(B.u32_to_bin(${a}), B.u32_to_bin(${bArg})), LT{}, Bool.pick(Cmp, B.bin_is_eq(B.u32_to_bin(${a}), B.u32_to_bin(${bArg})), EQ{}, GT{}))`],
    ["Char.is_eq", 2, "Bool", "UL.char_is_eq_bin", ([a, bArg]) => `B.bin_is_eq(B.char_to_bin(${a}), B.char_to_bin(${bArg}))`],
  ];

  const natBinArith: [string, string, string, string, string, string][] = [
    ["Nat.add", "B.bin_add", "nat_add_bin_l", "nat_add_bin_r", "BL.bin_to_nat_add", "nat_add_to_bin"],
    ["Nat.sub", "B.bin_sub", "nat_sub_bin_l", "nat_sub_bin_r", "BL.bin_to_nat_sub", "nat_sub_to_bin"],
    ["Nat.mul", "B.bin_mul", "nat_mul_bin_l", "nat_mul_bin_r", "BL.bin_to_nat_mul", "nat_mul_to_bin"],
    ["Nat.div", "B.bin_div", "nat_div_bin_l", "nat_div_bin_r", "BL.bin_to_nat_div", "nat_div_to_bin"],
    ["Nat.mod", "B.bin_mod", "nat_mod_bin_l", "nat_mod_bin_r", "BL.bin_to_nat_mod", "nat_mod_to_bin"],
  ];

  const natBinCmp: [string, string, string, string, string, string][] = [
    ["Nat.is_eq", "B.bin_is_eq", "nat_is_eq_bin_l", "nat_is_eq_bin_r", "nat_is_eq_bin_bb", "nat_is_eq_to_bin"],
    ["Nat.is_lt", "B.bin_is_lt", "nat_is_lt_bin_l", "nat_is_lt_bin_r", "nat_is_lt_bin_bb", "nat_is_lt_to_bin"],
    ["Nat.is_le", "B.bin_is_le", "nat_is_le_bin_l", "nat_is_le_bin_r", "nat_is_le_bin_bb", "nat_is_le_to_bin"],
  ];

  const unwrapBinToNat = (s: string): string | null => {
    const hit = findCall(s.trim(), "B.bin_to_nat");
    return hit && hit[0] === "" && hit[2] === "" && hit[1].length === 1 ? hit[1][0]! : null;
  };

  let outerChanged = true;
  let outerGuard = 0;
  while (outerChanged && outerGuard++ < 24) {
    outerChanged = false;
    const prevRhs = rhs;

    // Definitional reductions (zero proof steps): `B.char_to_bin(Chr{u})` -> `B.u32_to_bin(u)`
    // and `B.char_to_bin(Char.from_u32(u))` -> `B.u32_to_bin(u)`.
    while (true) {
      const idx = rhs.indexOf("B.char_to_bin(Chr{");
      if (idx < 0) break;
      let depth = 0;
      let endBrace = -1;
      for (let j = idx + "B.char_to_bin(Chr".length; j < rhs.length; j++) {
        if (rhs[j] === "{") depth++;
        else if (rhs[j] === "}") { depth--; if (depth === 0) { endBrace = j; break; } }
      }
      if (endBrace < 0 || rhs[endBrace + 1] !== ")") break;
      const inner = rhs.slice(idx + "B.char_to_bin(Chr{".length, endBrace).trim();
      rhs = `${rhs.slice(0, idx)}B.u32_to_bin(${inner})${rhs.slice(endBrace + 2)}`;
    }
    if (!isCalledCrateFn("Char.from_u32")) {
      while (true) {
        const idx = rhs.indexOf("B.char_to_bin(Char.from_u32(");
        if (idx < 0) break;
        const inner = findCall(rhs.slice(idx + "B.char_to_bin(".length), "Char.from_u32");
        if (!inner || inner[1].length !== 1 || !inner[2].startsWith(")")) break;
        rhs = `${rhs.slice(0, idx)}B.u32_to_bin(${inner[1][0]})${inner[2].slice(1)}`;
      }
    }

    let pickGuard = 0;
    let pickMoved = true;
    while (pickMoved && pickGuard++ < 16) {
      pickMoved = false;
      for (const [encFn, bendTy, elTy, tyCode, isWP] of liftEncs) {
        if (isWP) {
          const hit = findCall(rhs, encFn);
          if (!hit || hit[1].length !== 2) continue;
          const [before, [wArg, valArg], after] = hit;
          if (!valArg!.trim().startsWith("Bool.pick(")) continue;
          const pickCall = findCall(valArg!.trim(), "Bool.pick");
          if (!pickCall || pickCall[0] !== "" || pickCall[2] !== "" || pickCall[1].length !== 4) continue;
          const [, [pickA, pickC, pickT, pickF]] = pickCall;
          steps.push(`%pick(${pickA}, ${elTy}, ${pickC}, b2r_x => ${encFn}(${wArg}, b2r_x), ${pickT}, ${pickF}) : ${makeMotive(`${before}_${after}`)}`);
          const tyAtW = typeByCode.get(tyCode!)!.bendTemplate!.replace("$k", wArg!);
          const tExp = expandEncPattern(tyAtW, tyCode!, pickT!, typeByCode, typeByAnTT);
          const fExp = expandEncPattern(tyAtW, tyCode!, pickF!, typeByCode, typeByAnTT);
          rhs = `${before}Bool.pick(${elTy}, ${pickC}, ${tExp}, ${fExp})${after}`;
          pickMoved = true;
          break;
        }
        const idx = rhs.indexOf(`${encFn}(Bool.pick(`);
        if (idx < 0) continue;
        const before = rhs.slice(0, idx);
        const pickCall = findCall(rhs.slice(idx + encFn.length + 1), "Bool.pick");
        if (!pickCall || pickCall[1].length !== 4 || !pickCall[2].startsWith(")")) continue;
        const [, [pickA, pickC, pickT, pickF], afterPick] = pickCall;
        // p_cond chooses in Nat when both branch values are Num. A binary
        // comparison in the condition alone does not change that choice.
        if (encFn === "B.nat_to_bin" && !binaryResult(pickT ?? "", isCalledCrateFn) && !binaryResult(pickF ?? "", isCalledCrateFn)) continue;
        const after = afterPick.slice(1);
        steps.push(`%pick(${pickA}, ${elTy}, ${pickC}, ${encFn}, ${pickT}, ${pickF}) : ${makeMotive(`${before}_${after}`)}`);
        const tExp = tyCode ? expandEncPattern(bendTy, tyCode, pickT!, typeByCode, typeByAnTT) : `${encFn}(${pickT})`;
        const fExp = tyCode ? expandEncPattern(bendTy, tyCode, pickF!, typeByCode, typeByAnTT) : `${encFn}(${pickF})`;
        rhs = `${before}Bool.pick(${elTy}, ${pickC}, ${tExp}, ${fExp})${after}`;
        pickMoved = true;
        break;
      }
    }

    for (const r of toReify) {
      const needle = `${r.ti.encName}(${r.ti.decName}(${r.mVar}))`;
      while (rhs.includes(needle)) {
        const idx = rhs.indexOf(needle);
        const step = r.eeVar ? `%${r.eeVar}` : `%enc_dec_${r.ti.antt}(${r.mVar})`;
        steps.push(`${step} : ${makeMotive(`${rhs.slice(0, idx)}_${rhs.slice(idx + needle.length)}`)}`);
        rhs = `${rhs.slice(0, idx)}${r.mVar}${rhs.slice(idx + needle.length)}`;
      }
    }

    // Rewrite `B.nat_to_bin(Nat.op(a, b))` -> `B.bin_op(B.nat_to_bin(a), B.nat_to_bin(b))` when an operand contains `U32.to_nat`.
    const natToBinHoms: [string, string, string][] = [
      ["Nat.add", "B.bin_add", "BL.bin_add_nat"],
      ["Nat.sub", "B.bin_sub", "BL.bin_sub_nat"],
      ["Nat.mul", "B.bin_mul", "BL.bin_mul_nat"],
      ["Nat.div", "B.bin_div", "BL.bin_div_nat"],
      ["Nat.mod", "B.bin_mod", "BL.bin_mod_nat"],
      ["Nat.min", "B.bin_min", "BL.bin_min_nat"],
      ["Nat.max", "B.bin_max", "BL.bin_max_nat"],
    ];
    for (const [natOp, binOp, lemName] of natToBinHoms) {
      if (isCalledCrateFn(natOp)) continue;
      let pos = 0;
      while (true) {
        const idx = rhs.indexOf(`B.nat_to_bin(${natOp}(`, pos);
        if (idx < 0) break;
        const inner = findCall(rhs.slice(idx + "B.nat_to_bin(".length), natOp);
        if (!inner || inner[1].length !== 2 || !inner[2].startsWith(")")) { pos = idx + 1; continue; }
        const [a, bArg] = inner[1] as [string, string];
        if (!binaryResult(a, isCalledCrateFn) && !binaryResult(bArg, isCalledCrateFn)) { pos = idx + 1; continue; }
        const before = rhs.slice(0, idx);
        const after = inner[2].slice(1);
        const orig = `B.nat_to_bin(${natOp}(${a}, ${bArg}))`;
        const expanded = `${binOp}(B.nat_to_bin(${a}), B.nat_to_bin(${bArg}))`;
        steps.push(`%sym(B.Bin, ${orig}, ${expanded}, ${lemName}(${a}, ${bArg})) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}${expanded}${after}`;
        pos = 0;
      }
    }

    // Rewrite `B.nat_to_bin(U32.to_nat(x))` -> `B.u32_to_bin(x)` directly.
    while (true) {
      const idx = rhs.indexOf("B.nat_to_bin(U32.to_nat(");
      if (idx < 0) break;
      const inner = findCall(rhs.slice(idx + "B.nat_to_bin(".length), "U32.to_nat");
      if (!inner || inner[1].length !== 1 || !inner[2].startsWith(")")) break;
      const [a] = inner[1];
      const before = rhs.slice(0, idx);
      const after = inner[2].slice(1);
      steps.push(`%UL.u32_to_bin_nat(${a}) : ${makeMotive(`${before}_${after}`)}`);
      rhs = `${before}B.u32_to_bin(${a})${after}`;
    }

    // For `U32.shln`/`U32.shrn` whose shift count mentions `U32.to_nat` or `B.bin_to_nat`, use `UL.u32_shln_bin`/`UL.u32_shrn_bin`
    // BEFORE standalone `U32.to_nat` expands it!
    for (const [shiftOp, lemName, expand] of [
      ["U32.shln", "UL.u32_shln_bin", ([a, n]: string[]) => `Bool.pick(B.Bin, B.bin_is_lt(B.nat_to_bin(${n}), B.nat_to_bin(32n)), B.bin_mod(B.bin_mul(B.u32_to_bin(${a}), B.bin_pow(B.bin_two(), B.nat_to_bin(${n}))), B.bin_pow2(32n)), B.bin_zero())`],
      ["U32.shrn", "UL.u32_shrn_bin", ([a, n]: string[]) => `Bool.pick(B.Bin, B.bin_is_lt(B.nat_to_bin(${n}), B.nat_to_bin(32n)), B.bin_div(B.u32_to_bin(${a}), B.bin_pow(B.bin_two(), B.nat_to_bin(${n}))), B.bin_zero())`],
    ] as const) {
      if (isCalledCrateFn(shiftOp)) continue;
      let pos = 0;
      while (true) {
        const idx = rhs.indexOf(`B.u32_to_bin(${shiftOp}(`, pos);
        if (idx < 0) break;
        const innerCall = findCall(rhs.slice(idx + "B.u32_to_bin(".length), shiftOp);
        if (!innerCall || innerCall[1].length !== 2 || !innerCall[2].startsWith(")")) { pos = idx + 1; continue; }
        const [, callArgs, afterInner] = innerCall;
        if (!callArgs[1]!.includes("U32.to_nat(") && !callArgs[1]!.includes("B.bin_to_nat(")) { pos = idx + 1; continue; }
        const before = rhs.slice(0, idx);
        const after = afterInner.slice(1);
        const orig = `B.u32_to_bin(${shiftOp}(${callArgs.join(", ")}))`;
        const expanded = expand(callArgs);
        steps.push(`%sym(B.Bin, ${orig}, ${expanded}, ${lemName}(${callArgs.join(", ")})) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}${expanded}${after}`;
        pos = 0;
      }
    }

    let u32OpChanged = true;
    let u32OpGuard = 0;
    while (u32OpChanged && u32OpGuard++ < 48) {
      u32OpChanged = false;
      for (const [opName, arity, lemName, direct, expand] of u32OpRules) {
        if (isCalledCrateFn(opName)) continue;
        const idx = rhs.indexOf(`B.u32_to_bin(${opName}(`);
        if (idx < 0) continue;
        const before = rhs.slice(0, idx);
        const innerCall = findCall(rhs.slice(idx + "B.u32_to_bin(".length), opName);
        if (!innerCall || innerCall[1].length !== arity || !innerCall[2].startsWith(")")) continue;
        const [, callArgs, afterInner] = innerCall;
        const after = afterInner.slice(1);
        const orig = `B.u32_to_bin(${opName}(${callArgs.join(", ")}))`;
        const expanded = expand(callArgs);
        const proofExpr = direct
          ? `${lemName}(${callArgs.join(", ")})`
          : `sym(B.Bin, ${orig}, ${expanded}, ${lemName}(${callArgs.join(", ")}))`;
        steps.push(`%${proofExpr} : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}${expanded}${after}`;
        u32OpChanged = true;
        break;
      }
    }

    if (!fnHasSucApp || sucSkipVars !== null) {
      let pos = 0;
      while (true) {
        const hit = findSucc(rhs.slice(pos));
        if (!hit) break;
        const [relBefore, x, after] = hit;
        const absBefore = rhs.slice(0, pos) + relBefore;
        if (
          (sucSkipVars !== null && sucSkipVars.has(x.trim())) ||
          (/(?:enc_|dec_|dec_enc_|Word\.|mword_)\w*\([^()]*$/.test(absBefore) && after.trimStart().startsWith(","))
        ) {
          pos = absBefore.length + 4;
          continue;
        }
        steps.push(`%succ(${x}) : ${makeMotive(`${absBefore}_${after}`)}`);
        rhs = `${absBefore}Nat.add(${x}, 1n)${after}`;
        pos = 0;
      }
    }
    if (!isCalledCrateFn("Nat.double")) {
      while (true) {
        const hit = findCall(rhs, "Nat.double");
        if (!hit || hit[1].length !== 1) break;
        const [before, [x], after] = hit;
        steps.push(`%nat_double(${x}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Nat.mul(${x}, 2n)${after}`;
      }
    }
    if (!isCalledCrateFn("Nat.is_gt")) {
      while (true) {
        const hit = findCall(rhs, "Nat.is_gt");
        if (!hit || hit[1].length !== 2) break;
        const [before, [a, bArg], after] = hit;
        steps.push(`%nat_gt(${a}, ${bArg}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Nat.is_lt(${bArg}, ${a})${after}`;
      }
    }
    if (!isCalledCrateFn("Nat.is_ge")) {
      while (true) {
        const hit = findCall(rhs, "Nat.is_ge");
        if (!hit || hit[1].length !== 2) break;
        const [before, [a, bArg], after] = hit;
        steps.push(`%nat_ge(${a}, ${bArg}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Nat.is_le(${bArg}, ${a})${after}`;
      }
    }
    if (!isCalledCrateFn("Nat.cmp")) {
      while (true) {
        const hit = findCall(rhs, "Nat.cmp");
        if (!hit || hit[1].length !== 2) break;
        const [before, [a, bArg], after] = hit;
        const expanded = `Bool.pick(Cmp, Nat.is_lt(${a}, ${bArg}), LT{}, Bool.pick(Cmp, Nat.is_eq(${a}, ${bArg}), EQ{}, GT{}))`;
        steps.push(`%nat_cmp_cond(${a}, ${bArg}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}${expanded}${after}`;
      }
    }
    for (const [opName, arity, resTy, lemName, expand] of u32CmpRules) {
      if (isCalledCrateFn(opName)) continue;
      while (true) {
        const hit = findCall(rhs, opName);
        if (!hit || hit[1].length !== arity) break;
        const [before, callArgs, after] = hit;
        const orig = `${opName}(${callArgs.join(", ")})`;
        const expanded = expand(callArgs);
        steps.push(`%sym(${resTy}, ${orig}, ${expanded}, ${lemName}(${callArgs.join(", ")})) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}${expanded}${after}`;
      }
    }

    while (true) {
      const hit = findCall(rhs, "U32.to_f32");
      if (!hit || hit[1].length !== 1) break;
      const [before, [a], after] = hit;
      steps.push(`%f32_of_u32(${a}) : ${makeMotive(`${before}_${after}`)}`);
      rhs = `${before}f32_of_bin(B.u32_to_bin(${a}))${after}`;
    }

    // Lift `B.bin_to_nat` (and five-digit Nat literals parsed as `Big`) out of `Nat` arithmetic & comparisons.
    for (const op of ["min", "max"]) {
      const head = `Nat.${op}`;
      if (isCalledCrateFn(head)) continue;
      let pos = 0;
      while (true) {
        const hit = findCall(rhs.slice(pos), head);
        if (!hit || hit[1].length !== 2) break;
        const [prefix, [a, b], after] = hit;
        const before = rhs.slice(0, pos) + prefix;
        if (a && b && (/^\d{5,}n$/.test(a) || /^\d{5,}n$/.test(b))) {
          steps.push(`%nat_${op}_to_bin(${a}, ${b}) : ${makeMotive(`${before}_${after}`)}`);
          rhs = `${before}B.bin_to_nat(B.bin_${op}(B.nat_to_bin(${a}), B.nat_to_bin(${b})))${after}`;
          pos = 0;
        } else pos = before.length + head.length + 1;
      }
    }
    for (const [natOp, binOp, lemL, lemR, lemBB, lemNN] of natBinArith) {
      if (isCalledCrateFn(natOp)) continue;
      let pos = 0;
      while (true) {
        const hit = findCall(rhs.slice(pos), natOp);
        if (!hit || hit[1].length !== 2) break;
        const [relBefore, [a, bArg], after] = hit;
        const absBefore = rhs.slice(0, pos) + relBefore;
        const ua = unwrapBinToNat(a!);
        const ub = unwrapBinToNat(bArg!);
        if (ua && ub) {
          const expanded = `B.bin_to_nat(${binOp}(${ua}, ${ub}))`;
          steps.push(`%${lemBB}(${ua}, ${ub}) : ${makeMotive(`${absBefore}_${after}`)}`);
          rhs = `${absBefore}${expanded}${after}`;
          pos = 0;
          continue;
        }
        if (ua && !ub) {
          const expanded = `B.bin_to_nat(${binOp}(${ua}, B.nat_to_bin(${bArg})))`;
          steps.push(`%${lemL}(${ua}, ${bArg}) : ${makeMotive(`${absBefore}_${after}`)}`);
          rhs = `${absBefore}${expanded}${after}`;
          pos = 0;
          continue;
        }
        if (!ua && ub) {
          const expanded = `B.bin_to_nat(${binOp}(B.nat_to_bin(${a}), ${ub}))`;
          steps.push(`%${lemR}(${a}, ${ub}) : ${makeMotive(`${absBefore}_${after}`)}`);
          rhs = `${absBefore}${expanded}${after}`;
          pos = 0;
          continue;
        }
        if (!ua && !ub && (/^\d{5,}n$/.test(a!.trim()) || /^\d{5,}n$/.test(bArg!.trim()))) {
          const expanded = `B.bin_to_nat(${binOp}(B.nat_to_bin(${a}), B.nat_to_bin(${bArg})))`;
          steps.push(`%${lemNN}(${a}, ${bArg}) : ${makeMotive(`${absBefore}_${after}`)}`);
          rhs = `${absBefore}${expanded}${after}`;
          pos = 0;
          continue;
        }
        pos = absBefore.length + natOp.length + 1;
      }
    }
    for (const [natOp, binOp, lemL, lemR, lemBB, lemNN] of natBinCmp) {
      let pos = 0;
      while (true) {
        const hit = findCall(rhs.slice(pos), natOp);
        if (!hit || hit[1].length !== 2) break;
        const [relBefore, [a, bArg], after] = hit;
        const absBefore = rhs.slice(0, pos) + relBefore;
        const ua = unwrapBinToNat(a!);
        const ub = unwrapBinToNat(bArg!);
        if (ua && ub) {
          const expanded = `${binOp}(${ua}, ${ub})`;
          steps.push(`%${lemBB}(${ua}, ${ub}) : ${makeMotive(`${absBefore}_${after}`)}`);
          rhs = `${absBefore}${expanded}${after}`;
          pos = 0;
          continue;
        }
        if (ua && !ub) {
          const expanded = `${binOp}(${ua}, B.nat_to_bin(${bArg}))`;
          steps.push(`%${lemL}(${ua}, ${bArg}) : ${makeMotive(`${absBefore}_${after}`)}`);
          rhs = `${absBefore}${expanded}${after}`;
          pos = 0;
          continue;
        }
        if (!ua && ub) {
          const expanded = `${binOp}(B.nat_to_bin(${a}), ${ub})`;
          steps.push(`%${lemR}(${a}, ${ub}) : ${makeMotive(`${absBefore}_${after}`)}`);
          rhs = `${absBefore}${expanded}${after}`;
          pos = 0;
          continue;
        }
        if (!ua && !ub && (/^\d{5,}n$/.test(a!.trim()) || /^\d{5,}n$/.test(bArg!.trim()))) {
          const expanded = `${binOp}(B.nat_to_bin(${a}), B.nat_to_bin(${bArg}))`;
          steps.push(`%${lemNN}(${a}, ${bArg}) : ${makeMotive(`${absBefore}_${after}`)}`);
          rhs = `${absBefore}${expanded}${after}`;
          pos = 0;
          continue;
        }
        pos = absBefore.length + natOp.length + 1;
      }
    }

    // Rewrite arguments of called functions (including nested inside constructor args like MLeaf{v1, v2}!).
    // Never rewrite inside erased/fixed `~(...)` arguments (which may contain bound lambda variables!).
    let changedDec = true;
    let decGuard = 0;
    while (changedDec && decGuard++ < 64) {
      changedDec = false;
      for (const [calleeName, entries] of fnByBend.entries()) {
        let searchPos = 0;
        while (true) {
          const hit = findCall(rhs.slice(searchPos), calleeName);
          if (!hit) break;
          const [relBefore, callArgs, after] = hit;
          const absBefore = rhs.slice(0, searchPos) + relBefore;
          if (insideTilde(rhs, absBefore.length)) {
            searchPos = absBefore.length + calleeName.length + 1;
            continue;
          }
          const entry = instance(entries, callArgs);
          const callSubst = new Map<string, string>();
          {
            let ci = entry.prefix.length;
            for (const p of entry.params) {
              if (callArgs[ci] !== undefined) callSubst.set(p.name, callArgs[ci]!);
              ci++;
            }
          }
          let argIdx = entry.prefix.length;
          let liveIdx = 0;
          let wrappedOne = false;
          for (const p of entry.params) {
            if (entry.fixed.has(p.name) || p.erased || p.proof) { argIdx++; continue; }
            const ac = entry.argCodes[liveIdx]!;
            const bt = subst(entry.liveParamTypes[liveIdx]!, callSubst);
            const isRecArg = entry.erasedWidthRec?.liveIdx === liveIdx;
            liveIdx++;
            if (isRecArg) { argIdx++; continue; }
            const ti = typeByCode.get(ac)!;
            const arg = callArgs[argIdx];
            if (arg) {
              const beforeArgs = callArgs.slice(0, argIdx).join(", ");
              const afterArgs = callArgs.slice(argIdx + 1).join(", ");
              const midPrefix = `${absBefore}${calleeName}(${beforeArgs}${beforeArgs ? ", " : ""}`;
              const midSuffix = `${afterArgs ? ", " : ""}${afterArgs})${after}`;
              const rewritten = rewriteNestedDecArg(arg, bt, ti, midPrefix, midSuffix, makeMotive, typeByAnTT, steps);
              if (rewritten !== null) {
                rhs = rewritten;
                changedDec = true;
                wrappedOne = true;
                break;
              }
            }
            argIdx++;
          }
          if (wrappedOne) break;
          searchPos = absBefore.length + calleeName.length + 1;
        }
        if (changedDec) break;
      }
    }

    // After inner arguments are rewritten to fixpoint, apply `%enc_<T>_subst` for called functions
    // that recover an erased `-p: Nat` width from a live `Word(p)` / width-container argument.
    let changedSubst = true;
    let substGuard = 0;
    while (changedSubst && substGuard++ < 32) {
      changedSubst = false;
      for (const [calleeName, entries] of fnByBend.entries()) {
        const entry = entries[0]!;
        if (!entry.erasedWidthRec) continue;
        const rec = entry.erasedWidthRec;
        let searchPos = 0;
        while (true) {
          const hit = findCall(rhs.slice(searchPos), calleeName);
          if (!hit) break;
          const [relBefore, callArgs, after] = hit;
          const absBefore = rhs.slice(0, searchPos) + relBefore;
          const callSubst = new Map<string, string>();
          {
            let ci = entry.prefix.length;
            for (const p of entry.params) {
              if (callArgs[ci] !== undefined) callSubst.set(p.name, callArgs[ci]!);
              ci++;
            }
          }
          const pArgIdx = entry.prefix.length + rec.paramIdx;
          let recArgIdx = entry.prefix.length;
          {
            let li = 0;
            for (const p of entry.params) {
              if (!entry.fixed.has(p.name) && !p.erased && !p.proof) {
                if (li === rec.liveIdx) break;
                li++;
              }
              recArgIdx++;
            }
          }
          const wArg = callArgs[pArgIdx]?.trim();
          const recArg = callArgs[recArgIdx]?.trim();
          if (wArg && recArg && !recArg.startsWith(`${rec.ti.toBendName}(`)) {
            const resTi = typeByCode.get(entry.resultCode)!;
            const encFn = resTi.widthParam ? resTi.encName : null;
            if (encFn && absBefore.endsWith(", ") && after.startsWith(")")) {
              const callPrefix = `${encFn}(`;
              const encPos = absBefore.lastIndexOf(callPrefix);
              if (encPos >= 0) {
                const stripP = (s: string) => {
                  let t = s.trim();
                  while (t.startsWith("(") && t.endsWith(")")) {
                    let d = 0, ok = true;
                    for (let i = 0; i < t.length - 1; i++) {
                      if (t[i] === "(") d++;
                      else if (t[i] === ")") { d--; if (d === 0) { ok = false; break; } }
                    }
                    if (!ok) break;
                    t = t.slice(1, -1).trim();
                  }
                  return t;
                };
                const resW = stripP(absBefore.slice(encPos + callPrefix.length, -2));
                const expectedResW = extractWidthArg(subst(entry.resultBend, callSubst))?.trim();
                const expStripped = expectedResW !== undefined ? stripP(expectedResW) : undefined;
                const widthMatch =
                  expStripped !== undefined &&
                  (resW === expStripped ||
                    (evalSmallNat(resW) !== null && evalSmallNat(resW) === evalSmallNat(expStripped)));
                if (widthMatch) {
                  const outerBefore = absBefore.slice(0, encPos);
                  const outerAfter = after.slice(1);
                  const resWWithK = extractWidthArg(subst(entry.resultBend, new Map([...callSubst, [rec.paramName, "b2r_k"]])))!;
                  const kwArgs = callArgs.map((a, i) => (i === pArgIdx ? "b2r_k" : i === recArgIdx ? "b2r_w" : a));
                  const lamBody = `${encFn}(${resWWithK}, ${calleeName}(${kwArgs.join(", ")}))`;
                  const lenExpr = `${rec.ti.lenName}(${rec.ti.encName}(${wArg}, ${recArg}))`;
                  const toBendExpr = `${rec.ti.toBendName}(${rec.ti.encName}(${wArg}, ${recArg}))`;
                  const resWSubst = extractWidthArg(subst(entry.resultBend, new Map([...callSubst, [rec.paramName, lenExpr]])))!;
                  const newArgs = callArgs.map((a, i) => (i === pArgIdx ? lenExpr : i === recArgIdx ? toBendExpr : a));
                  const expanded = `${encFn}(${resWSubst}, ${calleeName}(${newArgs.join(", ")}))`;
                  steps.push(`%${rec.ti.substName}(${resTi.elType}, b2r_k => b2r_w => ${lamBody}, ${wArg}, ${recArg}) : ${makeMotive(`${outerBefore}_${outerAfter}`)}`);
                  rhs = `${outerBefore}${expanded}${outerAfter}`;
                  changedSubst = true;
                  break;
                }
              }
            }
          }
          searchPos = absBefore.length + calleeName.length + 1;
        }
        if (changedSubst) break;
      }
    }

    // Bridge `B.u32_to_bin(U32{w})` -> `spec_m_u32_of_word(32n, enc_Word(32n, w))` when the spec calls `U32_of_word`.
    if (packName && fnSpecNames.has(packName)) {
      let pos = 0;
      while (true) {
        const hit = findCall(rhs.slice(pos), "B.u32_to_bin");
        if (!hit || hit[1].length !== 1) break;
        const [relBefore, [uArg], after] = hit;
        const absBefore = rhs.slice(0, pos) + relBefore;
        const t = uArg!.trim();
        if (t.startsWith("U32{") && t.endsWith("}") && !absBefore.endsWith("spec_m_u32_to_word(32n, ")) {
          const wInner = t.slice(4, -1).trim();
          if (!u32ParamWordVars.has(wInner) || unpackedU32Pats.has(t)) {
            const expanded = `spec_m_u32_of_word(32n, enc_Word(32n, ${wInner}))`;
            steps.push(`%spec_m_u32_of_word_32(${wInner}) : ${makeMotive(`${absBefore}_${after}`)}`);
            rhs = `${absBefore}${expanded}${after}`;
            pos = 0;
            continue;
          }
        }
        pos = absBefore.length + "B.u32_to_bin(".length;
      }
    }

    // Bridge `enc_Word(32n, w)` -> `spec_m_u32_to_word(32n, B.u32_to_bin(U32{w}))` when the spec calls `U32_to_word`
    // (unless the LHS already rewrote `U32_to_word 32 U32{w}` to `enc_Word(32n, w)`!).
    if (unpackName && fnSpecNames.has(unpackName)) {
      let pos = 0;
      while (true) {
        const hit = findCall(rhs.slice(pos), "enc_Word");
        if (!hit || hit[1].length !== 2) break;
        const [relBefore, [wLen, wVal], after] = hit;
        const absBefore = rhs.slice(0, pos) + relBefore;
        const wTrim = wVal!.trim();
        if (
          wLen!.trim() === "32n" &&
          !wTrim.startsWith("WL.spec_u32_to_word(") &&
          !absBefore.endsWith("mword_len(") &&
          !absBefore.endsWith("mword_to_word(") &&
          !unpackedU32Pats.has(`U32{${wTrim}}`)
        ) {
          const expanded = `spec_m_u32_to_word(32n, B.u32_to_bin(U32{${wTrim}}))`;
          steps.push(`%spec_m_u32_to_word_u32(U32{${wTrim}}) : ${makeMotive(`${absBefore}_${after}`)}`);
          rhs = `${absBefore}${expanded}${after}`;
          pos = 0;
          continue;
        }
        pos = absBefore.length + "enc_Word(".length;
      }
    }

    // Bridge bare `B.u32_to_bin(u)` -> `spec_m_u32_of_word(32n, spec_m_u32_to_word(32n, B.u32_to_bin(u)))`
    // when the spec calls BOTH `U32_to_word` and `U32_of_word` and `u` wasn't peeled on LHS.
    if (unpackName && packName && fnSpecNames.has(unpackName) && fnSpecNames.has(packName)) {
      let pos = 0;
      while (true) {
        const hit = findCall(rhs.slice(pos), "B.u32_to_bin");
        if (!hit || hit[1].length !== 1) break;
        const [relBefore, [uArg], after] = hit;
        const absBefore = rhs.slice(0, pos) + relBefore;
        const t = uArg!.trim();
        if (
          !t.startsWith("U32{") &&
          !/^\d+$/.test(t) &&
          !absBefore.endsWith("spec_m_u32_to_word(32n, ") &&
          !unpackedU32Pats.has(t)
        ) {
          const expanded = `spec_m_u32_of_word(32n, spec_m_u32_to_word(32n, B.u32_to_bin(${t})))`;
          steps.push(`%spec_m_u32_of_to_word(${t}) : ${makeMotive(`${absBefore}_${after}`)}`);
          rhs = `${absBefore}${expanded}${after}`;
          pos = absBefore.length + expanded.length;
          continue;
        }
        pos = absBefore.length + "B.u32_to_bin(".length;
      }
    }

    // Only rewrite standalone `U32.to_nat(x)` -> `B.bin_to_nat(B.u32_to_bin(x))` AFTER all `B.u32_to_bin` /
    // `B.nat_to_bin` / `rewriteNestedDecArg` rewrites have reached fixpoint (prevents `B.nat_to_bin(B.bin_to_nat(...))`).
    if (rhs === prevRhs && !isCalledCrateFn("U32.to_nat")) {
      const hit = findCall(rhs, "U32.to_nat");
      if (hit && hit[1].length === 1) {
        const [before, [a], after] = hit;
        const orig = `U32.to_nat(${a})`;
        const expanded = `B.bin_to_nat(B.u32_to_bin(${a}))`;
        steps.push(`%sym(Nat, ${orig}, ${expanded}, UL.u32_to_nat_bin(${a})) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}${expanded}${after}`;
      }
    }

    if (rhs !== prevRhs) outerChanged = true;
  }

  const rewrite = (proof: string, context: string) => steps.push(`%${proof} : ${makeMotive(context)}`);
  return rewriteLiterals(smallChoices(rhs, findCall, rewrite), rewrite);
}

function extractLivePatterns(f: FnEntry, allPats: string[]): string[] {
  const out: string[] = [];
  let idx = f.prefix.length;
  for (const p of f.params) {
    if (f.fixed.has(p.name) || p.erased || p.proof) idx++;
    else {
      const pat = allPats[idx++];
      if (pat === undefined) reject(`missing pattern at arg ${idx - 1} for ${f.antt}`);
      out.push(pat);
    }
  }
  return out;
}

type U32BitPat =
  | { kind: "exact"; n: number }
  | { kind: "prefix"; bits: number[]; u32Expr: string };

function parseU32BitPat(raw: string): U32BitPat | null {
  let s = raw.trim();
  if (s.startsWith("Chr{") && s.endsWith("}")) s = s.slice(4, -1).trim();
  if (/^\d+$/.test(s)) return { kind: "exact", n: Number(s) };
  if (!s.startsWith("U32{") || !s.endsWith("}")) return null;
  let cur = s.slice(4, -1).trim();
  const bits: number[] = [];
  while (cur.startsWith("WCon{") && cur.endsWith("}")) {
    const inner = cur.slice(5, -1).trim();
    const parts = splitCommas(inner);
    if (parts.length !== 2) return null;
    if (parts[0] === "True{}") bits.push(1);
    else if (parts[0] === "False{}") bits.push(0);
    else return null;
    cur = parts[1]!.trim();
  }
  if (cur === "WNil{}") {
    let n = 0;
    for (let i = 0; i < bits.length; i++) n += bits[i]! * 2 ** i;
    return { kind: "exact", n };
  }
  return bits.length > 0 ? { kind: "prefix", bits, u32Expr: s } : null;
}

type StringPatChar = U32BitPat & { tailExpr: string };

function parseStringPat(raw: string): { chars: StringPatChar[]; openTail: boolean } | null {
  let s = raw.trim();
  const chars: StringPatChar[] = [];
  while (true) {
    if (s === "SNil{}") return { chars, openTail: false };
    if (s.startsWith('"') && s.endsWith('"')) {
      const inner = s.slice(1, -1);
      const cps: number[] = [];
      for (let i = 0; i < inner.length; i++) {
        if (inner[i] === "\\") {
          const nxt = inner[++i];
          if (nxt === "n") cps.push(10);
          else if (nxt === "r") cps.push(13);
          else if (nxt === "t") cps.push(9);
          else if (nxt === '"' || nxt === "\\") cps.push(nxt.codePointAt(0)!);
          else if (nxt === "u" && inner[i + 1] === "{") {
            const end = inner.indexOf("}", i + 2);
            if (end < 0) return null;
            cps.push(parseInt(inner.slice(i + 2, end), 16));
            i = end;
          } else return null;
        } else {
          const cp = inner.codePointAt(i)!;
          cps.push(cp);
          if (cp > 0xffff) i++;
        }
      }
      for (let i = 0; i < cps.length; i++) {
        const rest = cps.slice(i + 1).reduceRight((acc, cp) => `SCon{Chr{${cp}}, ${acc}}`, "SNil{}");
        chars.push({ kind: "exact", n: cps[i]!, tailExpr: rest });
      }
      return { chars, openTail: false };
    }
    if (s.startsWith("SCon{") && s.endsWith("}")) {
      const parts = splitCommas(s.slice(5, -1).trim());
      if (parts.length !== 2) return null;
      const ch = parts[0]!.trim();
      const tailExpr = parts[1]!.trim();
      const bp = parseU32BitPat(ch);
      if (!bp) return null;
      chars.push({ ...bp, tailExpr });
      s = tailExpr;
      continue;
    }
    return { chars, openTail: true };
  }
}

function extractTreeStringLit(t: Tree, defsByName: Map<string, DefAst>): number[] | null {
  const cur = peelPa(t);
  if (cur.k === "Nm") {
    if (cur.s === "SNil") return [];
    const d = defsByName.get(cur.s);
    if (d && d.sig.length === 1 && d.eqs.length === 1) return extractTreeStringLit(d.eqs[0]!.r, defsByName);
    return null;
  }
  if (cur.k === "Ap" || cur.k === "ApNl") {
    const xs: Tree[] = [];
    let h: Tree = cur;
    while (h.k === "Ap" || h.k === "ApNl" || h.k === "Pa") {
      if (h.k === "Pa") h = h.t;
      else { xs.unshift(h.x); h = h.f; }
    }
    if (h.k === "Nm" && h.s === "SCon" && xs.length === 2) {
      const ch = peelPa(xs[0]!);
      if (ch.k !== "Nu") return null;
      const rest = extractTreeStringLit(xs[1]!, defsByName);
      return rest ? [Number(ch.s), ...rest] : null;
    }
  }
  return null;
}

function unwindApp(t: Tree, mode: "expression" | "pattern" = "expression"): { head: string; args: Tree[] } | null {
  const xs: Tree[] = [];
  let cur: Tree = t;
  while (cur.k === "Ap" || (mode === "expression" && cur.k === "ApNl") || cur.k === "Pa") {
    if (cur.k === "Pa") cur = cur.t;
    else { xs.unshift(cur.x); cur = cur.f; }
  }
  return cur.k === "Nm" ? { head: cur.s, args: xs } : null;
}

function buildBitSplitProof(
  matchedR: Tree,
  matchedEnv: ClauseBinding[],
  toReify: { ti: TypeInfo; mVar: string }[],
  rhsVal: string,
  useValToBin: boolean,
  typeByCode: Map<string, TypeInfo>,
  typeByAnTT: Map<string, TypeInfo>,
  defsByName: Map<string, DefAst>,
): { proof: string; misses: CharMiss[] } | null {
  const varPats = new Map<string, { bendPat: string; code: string; bendType: string }>();
  const curEnv: string[] = [];
  for (let i = matchedEnv.length - 1; i >= 0; i--) {
    const e = matchedEnv[i]!;
    varPats.set(e.name, { bendPat: e.bendPat, code: e.code, bendType: e.bendType });
    let ve = e.valExpr;
    for (const r of toReify) ve = ve.replaceAll(`${r.ti.encName}(${r.ti.decName}(${r.mVar}))`, r.mVar);
    curEnv.push(`Bind{${quote(e.name)}, ${ve}}`);
  }
  const wrapVal = (e: string) => (useValToBin ? `val_to_bin(${e})` : e);
  const bendStrFromCps = (cps: number[]) =>
    cps.reduceRight((acc, cp) => `SCon{Chr{${cp}}, ${acc}}`, "SNil{}");

  const rewrites: string[] = [];
  const misses: CharMiss[] = [];

  function walk(t: Tree, env: string[]): boolean {
    const node = peelPa(t);
    let testTree: Tree | undefined;
    let thenTree: Tree | undefined;
    let elseTree: Tree | undefined;
    let makeMotive: ((envStr: string) => string) | undefined;
    if (node.k === "El") {
      const sx = peelPa(node.x);
      if (sx.k === "Nm") {
        const vp = varPats.get(sx.s);
        if (!vp) return false;
        const ti = typeByCode.get(vp.code)!;
        const trimmed = vp.bendPat.trim();
        for (const arm of node.arms) {
          const v = ti.variants.find((x) => x.antt === arm.c);
          if (!v) continue;
          if (!trimmed.startsWith(v.bend + "{") || !trimmed.endsWith("}")) continue;
          const rawFields = trimmed.slice(v.bend.length + 1, -1).trim();
          const fields = rawFields ? splitCommas(rawFields) : [];
          if (fields.length !== v.allFields.length) continue;
          let liveIdx = 0;
          const added: string[] = [];
          for (let i = 0; i < v.allFields.length; i++) {
            if (v.allFields[i]!.erased || v.allFields[i]!.proof) continue;
            const ft = v.liveFieldAnTTs[liveIdx]!;
            const fb = v.liveFieldBends[liveIdx]!;
            const fc = fb === "U32" || fb === "Char" ? "Big" : typeByAnTT.get(ft)!.code;
            const anttVar = arm.vs[liveIdx]!;
            liveIdx++;
            if (anttVar !== "_") {
              const fp = fields[i]!.trim();
              varPats.set(anttVar, { bendPat: fp, code: fc, bendType: fb });
              let ve = `Ok{${fc}{}, ${expandEncPattern(fb, fc, fp, typeByCode, typeByAnTT)}}`;
              for (const r of toReify) ve = ve.replaceAll(`${r.ti.encName}(${r.ti.decName}(${r.mVar}))`, r.mVar);
              added.push(`Bind{${quote(anttVar)}, ${ve}}`);
            }
          }
          return walk(arm.body, [...added, ...env]);
        }
        return false;
      }
      const trueArm = node.arms.find((a) => a.c === "true" && a.vs.length === 0);
      const falseArm = node.arms.find((a) => a.c === "false" && a.vs.length === 0);
      if (!trueArm || !falseArm || node.arms.length !== 2) return false;
      testTree = node.x;
      thenTree = trueArm.body;
      elseTree = falseArm.body;
      let armsStr = "No{}";
      for (let i = node.arms.length - 1; i >= 0; i--) {
        const a = node.arms[i]!;
        armsStr = `Ar{${quote(a.c)}, ${bendList(a.vs.map(quote))}, ${renderTree(a.body)}, ${armsStr}}`;
      }
      makeMotive = (envStr) => `{${wrapVal(`eval_m(${armsStr}, ${envStr}, EvArms{open(Ok{Boo{}, _})})`)} == ${rhsVal} : Val}`;
    } else {
      const app = unwindApp(node);
      if (!app || app.head !== "cond" || app.args.length !== 3) return true;
      [testTree, thenTree, elseTree] = app.args as [Tree, Tree, Tree];
      makeMotive = (envStr) => `{${wrapVal(`p_cond([Ok{Boo{}, _}, eval(${renderTree(thenTree!)}, ${envStr}, Nil{}), eval(${renderTree(elseTree!)}, ${envStr}, Nil{})])`)} == ${rhsVal} : Val}`;
    }

    const testApp = unwindApp(testTree);
    if (!testApp || testApp.args.length !== 2) return true;

    const envStr = `[${env.join(", ")}]`;
    const condMotive = makeMotive(envStr);

    if (testApp.head === "eqb") {
      const subj = peelPa(testApp.args[0]!);
      const key = peelPa(testApp.args[1]!);
      if (subj.k !== "Nm" || key.k !== "Nu") return true;
      const vp = varPats.get(subj.s);
      if (!vp) return true;
      const bp = parseU32BitPat(vp.bendPat);
      if (!bp) return true;
      const k = Number(key.s);
      if (bp.kind === "exact") {
        return walk(bp.n === k ? thenTree : elseTree, env);
      }
      let diffBit = -1;
      for (let d = 0; d < bp.bits.length; d++) {
        if (bp.bits[d] !== ((k >>> d) & 1)) { diffBit = d; break; }
      }
      if (diffBit < 0) return false;
      const cExpr = `B.bin_is_eq(B.u32_to_bin(${bp.u32Expr}), B.u32_to_bin(${k}))`;
      const neq = `u32_bin_neq_at(${diffBit}n, ${bp.u32Expr}, ${k}, {==})`;
      if (vp.bendType === "Char") misses.push({ code: bp.u32Expr, comparison: cExpr, witness: neq });
      rewrites.push(`%Equal.sym(Bool, ${cExpr}, False{}, ${neq}) : ${condMotive}`);
      return walk(elseTree, env);
    }

    if (testApp.head === "String_eq") {
      const subj = peelPa(testApp.args[0]!);
      if (subj.k !== "Nm") return true;
      const vp = varPats.get(subj.s);
      if (!vp) return true;
      const sp = parseStringPat(vp.bendPat);
      const litChars = extractTreeStringLit(testApp.args[1]!, defsByName);
      if (!sp || !litChars) return true;
      for (let j = 0; j < Math.max(sp.chars.length, litChars.length); j++) {
        if (j >= sp.chars.length) {
          if (!sp.openTail) return walk(elseTree, env);
          return false;
        }
        if (j >= litChars.length) return walk(elseTree, env);
        const ch = sp.chars[j]!;
        const kc = litChars[j]!;
        if (ch.kind === "exact") {
          if (ch.n !== kc) return walk(elseTree, env);
          continue;
        }
        let diffBit = -1;
        for (let d = 0; d < ch.bits.length; d++) {
          if (ch.bits[d] !== ((kc >>> d) & 1)) { diffBit = d; break; }
        }
        if (diffBit < 0) return false;
        const strDec = typeByCode.get(vp.code)!.decName ?? "dec_Text";
        const r1 = `${strDec}(${expandEncPattern("String", vp.code, ch.tailExpr, typeByCode, typeByAnTT)})`;
        const r2 = bendStrFromCps(litChars.slice(j + 1));
        const cExpr = `String.eq(SCon{Chr{B.u32_from_bin(B.u32_to_bin(${ch.u32Expr}))}, ${r1}}, SCon{Chr{${kc}}, ${r2}})`;
        const neq = `str_eq_hd_neq(${diffBit}n, ${ch.u32Expr}, ${kc}, ${r1}, ${r2}, {==})`;
        rewrites.push(`%Equal.sym(Bool, ${cExpr}, False{}, ${neq}) : ${condMotive}`);
        return walk(elseTree, env);
      }
      if (!sp.openTail) return walk(thenTree, env);
      return false;
    }

    return true;
  }

  if (!walk(matchedR, curEnv) || rewrites.length === 0) return null;
  return { proof: `(${rewrites.join("; ")}; {==})`, misses: misses.length === rewrites.length ? misses : [] };
}

function buildCaseProof(
  catalog: Catalog,
  f: FnEntry,
  resInfo: TypeInfo,
  b: BackLaw,
  subLawsByBase: Map<string, BackLaw[]>,
  eqTrees: { l: Tree; r: Tree }[],
  ctorByAnTT: Map<string, CtorEntry>,
  fnSpecNames: Set<string>,
  typeByCode: Map<string, TypeInfo>,
  typeByBend: Map<string, TypeInfo>,
  fnByBend: Map<string, FnEntry[]>,
  livePats: string[],
  runExpr: (xs: string[]) => string,
  meanParams: { name: string; type: string; erased: boolean; proof: boolean; liveIdx: number; code: string | null }[],
  helpers: CaseHelpers,
  useValToBin: boolean,
  defsByName: Map<string, DefAst>,
  fnResCodes: Map<string, string>,
  litResCodes: Map<string, string>,
  unpackName: string | null = null,
  packName: string | null = null,
): string {
  const typeByAnTT = new Map<string, TypeInfo>();
  for (const ti of typeByCode.values()) if (ti.code !== "Big") typeByAnTT.set(ti.antt, ti);
  const patternTable = { ctorByAnTT, typeByCode, typeByAnTT };
  const wrapVal = (e: string) => (useValToBin ? `val_to_bin(${e})` : e);
  const outResCode = useValToBin && f.resultCode === "Num" ? "Big" : f.resultCode;

  let initLeft = b.left;
  let initRight = b.right;
  let initVars = [...b.variables];
  const hiddenPatSubst = new Map<string, string>();
  const hiddenRename = new Map<string, string>();
  {
    let idx = f.prefix.length;
    let mpIdx = 0;
    for (const p of f.params) {
      if (f.fixed.has(p.name)) {
        hiddenPatSubst.set(p.name, f.fixed.get(p.name)!);
        idx++;
        continue;
      }
      const mp = meanParams[mpIdx++]!;
      const pat = b.patterns[idx++];
      if (mp.erased || mp.proof) {
        hiddenPatSubst.set(p.name, mp.name);
        if (pat && pat !== mp.name) {
          hiddenRename.set(pat, mp.name);
          initLeft = substVar(initLeft, pat, mp.name);
          initRight = substVar(initRight, pat, mp.name);
          initVars = initVars.map((v) => (v === pat ? mp.name : v));
        }
      }
    }
  }

  const patSubstFor = (pats: string[]): Map<string, string> => {
    const m = new Map(hiddenPatSubst);
    let li = 0;
    for (const p of f.params) {
      if (!f.fixed.has(p.name) && !p.erased && !p.proof) {
        m.set(p.name, pats[li++]!);
      }
    }
    return m;
  };
  const liveTypesFor = (pats: string[]): string[] => {
    const pm = patSubstFor(pats);
    return f.liveParamTypes.map((pt) => subst(pt, pm));
  };
  const resultBendFor = (pats: string[]): string => subst(f.resultBend, patSubstFor(pats));
  const wrapResFor = (pats: string[], e: string): string => {
    const rb = resultBendFor(pats);
    if (outResCode === "Big" && rb === "Nat") return `B.nat_to_bin(${e})`;
    return encExpr(rb, resInfo.antt, e, typeByAnTT);
  };

  if (b.cycleArg) {
    if (typeByBend.get(b.cycleArg.type)?.cycleCtor !== b.cycleArg.ctor) {
      throw new FallbackReason(`unmatched recursive empty type in ${f.antt}`);
    }
    const goal = `{${runExpr(livePats)} == Ok{${outResCode}{}, ${wrapResFor(livePats, initLeft)}} : Val}`;
    return `bool_absurd(${goal}, Equal.sym(Bool, True{}, False{}, ${b.law}(${b.cycleArg.name})))`;
  }

  const toReify: { binder: BackLaw["binders"][number]; ti: TypeInfo; mVar: string; yVar: string; eeVar: string | null }[] = [];
  for (const binder of b.binders) {
    if (binder.erased) continue;
    const rawBt = normBendType(binder.type);
    const nonDepEx = /^&_:(.+?) -> (.+)$/.exec(rawBt);
    const bt = nonDepEx && !nonDepEx[2]!.startsWith("{") ? `Pair(${nonDepEx[1]!.trim()}, ${nonDepEx[2]!.trim()})` : rawBt;
    const ti = typeByBend.get(bt);
    if (ti && ti.canReify) {
      toReify.push({ binder, ti, mVar: `rm_${binder.name}`, yVar: `ry_${binder.name}`, eeVar: null });
    } else if (ti && ti.canReifyLossy && !ti.isData) {
      toReify.push({ binder, ti, mVar: `rm_${binder.name}`, yVar: `ry_${binder.name}`, eeVar: `ee_${binder.name}` });
    }
  }

  const rawRunExpr = runExpr(f.argCodes.map(() => "x"));
  const runFn = rawRunExpr.includes("run_fast(") ? "run_fast" : "run";
  const makeExpandedRun = (pats: string[]) => {
    // A native phantom wrapper is not a mirror. expandEncPattern would
    // leave an open Box<i> in the concrete table instead of reindexing it.
    if (f.phantom) return runExpr(pats);
    const lts = liveTypesFor(pats);
    const revArgs = f.argCodes
      .map((c, i) => `Ok{${c}{}, ${expandEncPattern(lts[i]!, c, pats[i]!, typeByCode, typeByAnTT)}}`)
      .reverse()
      .join(", ");
    return wrapVal(`${runFn}(d_${f.antt}(), ${quote(f.antt)}, [${revArgs}])`);
  };

  const buildInner = (
    curPats: string[], curLeft: string, curRight: string, curVars: string[],
    indent = "      ", openedSuccessors: readonly string[] = [],
  ): string => {
    const curLiveTypes = liveTypesFor(curPats);
    const curResultBend = resultBendFor(curPats);
    const wrapRes = (e: string) => wrapResFor(curPats, e);

    const call: PatternCall = {
      name: f.antt,
      args: curPats.map((p, i) => ({
        bendPat: p.trim(),
        code: f.argCodes[i] ?? reject(`missing argument code for ${f.antt} at ${i}`),
        bendType: curLiveTypes[i] ?? reject(`missing argument type for ${f.antt} at ${i}`),
      })),
    };
    let waits: PatternSlot | null = null;
    let matchedEnv: ClauseBinding[] | null = null;
    let matchedR: Tree | null = null;
    for (const { l, r } of eqTrees) {
      const fit = fitClauseEnv(l, call, patternTable);
      if (Array.isArray(fit)) {
        matchedEnv = fit;
        matchedR = r;
        break;
      }
      waits ??= fit;
    }
    const topSubs = subLawsByBase.get(b.suffix) ?? [];

    // First let `fit` rule out earlier equations. Strict evaluation may also
    // need to open an `elim` scrutinee even in an untaken `cond` branch.
    if (topSubs.length === 0 && matchedEnv && matchedR) {
      const elimNames = new Set<string>();
      collectElimScrutineeNames(matchedR, elimNames);
      const candidates: PatternSlot[] = matchedEnv.filter((e) => elimNames.has(e.name));
      if (waits) candidates.unshift(waits);
      for (const { bendPat: vName, code } of candidates) {
        const ti = typeByCode.get(code);
        if (!ti || ti.widthParam || !/^\w+$/.test(vName) || toReify.some((r) => r.binder.name === vName)) continue;
        const variants = vName === waits?.bendPat && (code === "Boo" || code === "Num")
          ? catalog.variants(ti.bend, ti.antt).map(({ key, fields }) => ({ bend: key, allFields: fields }))
          : ti.variants;
        if (!variants.length) continue;
        const branches: string[] = [];
        for (const v of variants) {
          const fNames = v.allFields.map((_, i) => `es_${vName}_${i}`);
          const patF = v.allFields.map((fld, i) => (fld.erased || fld.proof ? fNames[i]! : isBendData(catalog, fld.type) ? `+${fNames[i]}` : fNames[i]!));
          const bendCtor = ctor(v.bend, fNames);
          const bendPat = `${v.bend}{${patF.join(", ")}}`;
          const subPats = curPats.map((p) => substVar(p, vName, bendCtor));
          const subLeft = substVar(curLeft, vName, bendCtor);
          const subRight = substVar(curRight, vName, bendCtor);
          const subVars = curVars.map((x) => substVar(x, vName, bendCtor));
          // Opening a parameter for `fit` also substitutes its constructor
          // into unchanged uses on the right. That successor is the matched
          // value, not a source addition that the spec evaluates via Nat.add.
          const opened = code === "Num" && v.bend === "Succ"
            ? [...openedSuccessors, ...fNames] : openedSuccessors;
          const body = buildInner(subPats, subLeft, subRight, subVars, indent + "    ", opened);
          branches.push(`${indent}  case ${bendPat}:\n${indent}    ${body}`);
        }
        return `match ${vName}:\n${branches.join("\n")}`;
      }
    }

    if (decodedArguments(b.right, WRAPPING).some((a) => a.bound.some((v) => new RegExp(`\\w: \\(*${v} =>`).test(b.right)))) {
      throw new FallbackReason(`arithmetic on what a match gives in ${f.antt}`);
    }
    const steps: string[] = [];
    // Keep the outer trans conclusion syntactically identical to mean_*.
    // Expanding the constructor encoder there forces conversion of *both*
    // endpoints, including the large unary result we just proved by heads.
    let lhsRun = b.body !== "{==}" && curRight.startsWith("U32.to_nat(U32{")
      ? runExpr(curPats) : makeExpandedRun(curPats);
    const rhsOrig = `Ok{${outResCode}{}, ${wrapRes(curLeft)}}`;
    const clauseHasSucApp = matchedR ? treeHasSucApp(matchedR) : eqTrees.some(({ r }) => treeHasSucApp(r));

    for (const r of toReify) {
      const needle = `${r.ti.encName}(${r.ti.decName}(${r.mVar}))`;
      while (lhsRun.includes(needle)) {
        const idx = lhsRun.indexOf(needle);
        const step = r.eeVar ? `%${r.eeVar}` : `%enc_dec_${r.ti.antt}(${r.mVar})`;
        steps.push(`${step} : {${lhsRun.slice(0, idx)}_${lhsRun.slice(idx + needle.length)} == ${rhsOrig} : Val}`);
        lhsRun = `${lhsRun.slice(0, idx)}${r.mVar}${lhsRun.slice(idx + needle.length)}`;
      }
    }

    const rhsSteps: string[] = [];
    if (curLeft && (b.body !== "{==}" || /\b\d{5,}n\b/.test(curRight))) {
      rhsSteps.push(
        `%sym(${curResultBend}, ${curLeft}, ${curRight}, ${b.law}(${curVars.join(", ")})) : {__LHS__ == Ok{${outResCode}{}, ${wrapRes("_")}} : Val}`,
      );
    }

    const emitSplit = (
      parentSuffix: string,
      parentRight: string,
      parentLhs: string,
      treeNode: Tree,
      curEnvEntries: string[],
      outerParams: { name: string; type: string; mod: string }[],
      outerCallArgs: string[],
      outSteps: string[],
    ): void => {
      const curSubs = subLawsByBase.get(parentSuffix) ?? [];
      let node: Tree = treeNode;
      const letVars: { v: string; x: Tree }[] = [];
      while (node.k === "Pa" || node.k === "Le") {
        if (node.k === "Pa") node = node.t;
        else { letVars.push({ v: node.v, x: node.x }); node = node.t; }
      }
      if (node.k !== "El" || !node.arms.length) throw new FallbackReason(`stuck elim in ${f.antt} (${parentSuffix})`);
      const firstArmCtor = ctorByAnTT.get(node.arms[0]!.c);
      if (!firstArmCtor) throw new FallbackReason(`unknown arm ctor ${node.arms[0]!.c}`);
      const domCode = firstArmCtor.result;
      const domInfo = typeByCode.get(domCode)!;
      const domBend = domInfo.bend;
      const wrapDom = (s: string) => encExpr(domBend, domInfo.antt, s, typeByAnTT);

      const mappedSubs = curSubs.map((s) => {
        let sl = s.left;
        let sr = s.right;
        let sv = [...s.variables];
        for (const r of toReify) {
          const decExpr = `${r.ti.decName}(${r.mVar})`;
          sl = substVar(sl, r.binder.name, decExpr);
          sr = substVar(sr, r.binder.name, decExpr);
          sv = sv.map((v) => (v === r.binder.name ? decExpr : v));
        }
        return { orig: s, left: sl, right: sr, vars: sv };
      });
      const slot = findContextSlot(parentRight, mappedSubs.map((x) => ({ ...x.orig, left: x.left })));
      if (!slot) throw new FallbackReason(`cannot isolate scrutinee in ${f.antt} (${parentSuffix})`);

      let armsStr = "No{}";
      for (let i = node.arms.length - 1; i >= 0; i--) {
        const a = node.arms[i]!;
        armsStr = `Ar{${quote(a.c)}, ${bendList(a.vs.map(quote))}, ${renderTree(a.body)}, ${armsStr}}`;
      }
      const scrutName = node.x.k === "Pa" && node.x.t.k === "Nm" ? node.x.t.s : node.x.k === "Nm" ? node.x.s : null;
      const makeEnvExpr = (sVal: string) => {
        let envList = [...curEnvEntries];
        for (const lv of letVars) {
          if (lv.v === scrutName) envList = [`Bind{${quote(lv.v)}, ${sVal}}`, ...envList];
          else envList = [`Bind{${quote(lv.v)}, eval(${renderTree(lv.x)}, [${envList.join(", ")}], Nil{})}`, ...envList];
        }
        return `[${envList.join(", ")}]`;
      };

      const scrutSteps: string[] = [];
      const newScrut = rewriteRhsSteps(
        slot.scrut,
        (mid) => `{${parentLhs} == Ok{${outResCode}{}, ${wrapRes(`${slot.prefix}${mid}${slot.suffix}`)}} : Val}`,
        toReify,
        fnSpecNames,
        clauseHasSucApp,
        typeByCode,
        typeByAnTT,
        fnByBend,
        scrutSteps,
        unpackName,
        packName,
      );
      outSteps.push(...scrutSteps);

      const helperName = `split_${f.antt}_${parentSuffix}`;
      const sMod = isBendData(catalog, domBend) ? "+" : "";
      const helperParamList = [...outerParams.map((p) => `${p.mod}${p.name}: ${p.type}`), `${sMod}b2r_s: ${domBend}`].join(", ");
      const sWrap = `Ok{${domCode}{}, ${wrapDom("b2r_s")}}`;
      const helperLhs = wrapVal(`eval_m(${armsStr}, ${makeEnvExpr(sWrap)}, EvArms{open(${sWrap})})`);
      const helperRhs = `Ok{${outResCode}{}, ${wrapRes(`${slot.prefix}b2r_s${slot.suffix}`)}}`;

      const helperCases: string[] = [];
      for (let i = 0; i < mappedSubs.length; i++) {
        const ms = mappedSubs[i]!;
        const pat = slot.pats[i]!;
        const subDataVars = new Set(ms.orig.binders.filter((v) => !v.erased && isBendData(catalog, v.type)).map((v) => v.name));
        const patStr = convertPattern(pat, subDataVars);
        const sVal = `Ok{${domCode}{}, ${expandEncPattern(domBend, domCode, pat, typeByCode, typeByAnTT)}}`;
        const caseLhs = wrapVal(`eval_m(${armsStr}, ${makeEnvExpr(sVal)}, EvArms{open(${sVal})})`);
        const cSteps: string[] = [];
        cSteps.push(
          `%sym(${curResultBend}, ${ms.left}, ${ms.right}, ${ms.orig.law}(${ms.vars.join(", ")})) : {${caseLhs} == Ok{${outResCode}{}, ${wrapRes("_")}} : Val}`,
        );
        const nestedSubs = subLawsByBase.get(ms.orig.suffix);
        if (nestedSubs && nestedSubs.length > 0) {
          const arm = node.arms.find((a) => {
            const c = ctorByAnTT.get(a.c);
            return c && (pat.trim() === `${c.bend}{}` || pat.trim().startsWith(`${c.bend}{`));
          });
          if (!arm) throw new FallbackReason(`nested elim arm mismatch in ${f.antt} (${ms.orig.suffix})`);
          const armEnv = makeEnvExpr(sVal).slice(1, -1);
          const armEnvArr = armEnv ? splitCommas(armEnv) : [];
          const nextOuterParams = [...outerParams];
          const nextOuterCallArgs = [...outerCallArgs];
          for (const sb of ms.orig.binders) {
            if (!nextOuterParams.some((p) => p.name === sb.name) && !toReify.some((r) => r.binder.name === sb.name)) {
              const mod = sb.erased ? "-" : isBendData(catalog, sb.type) ? "+" : "";
              nextOuterParams.push({ name: sb.name, type: normBendType(sb.type), mod });
              nextOuterCallArgs.push(sb.name);
            }
          }
          emitSplit(ms.orig.suffix, ms.right, caseLhs, arm.body, armEnvArr, nextOuterParams, nextOuterCallArgs, cSteps);
        } else {
          const subRhsExp =
            outResCode === "Big" && curResultBend === "Nat"
              ? `B.nat_to_bin(${ms.right})`
              : expandEncPattern(curResultBend, f.resultCode, ms.right, typeByCode, typeByAnTT);
          rewriteRhsSteps(
            subRhsExp,
            (mid) => `{${caseLhs} == Ok{${outResCode}{}, ${mid}} : Val}`,
            toReify,
            fnSpecNames,
            clauseHasSucApp,
            typeByCode,
            typeByAnTT,
            fnByBend,
            cSteps,
            unpackName,
            packName,
          );
          cSteps.push("{==}");
        }
        helperCases.push(`    case ${patStr}:\n      ${cSteps.join("\n      ")}`);
      }

      helpers.definitions.push(`def ${helperName}(${helperParamList}) -> {${helperLhs} == ${helperRhs} : Val}:\n  match b2r_s:\n${helperCases.join("\n")}\n`);
      outSteps.push(`${helperName}(${[...outerCallArgs, newScrut].join(", ")})`);
    };

    if (topSubs.length > 0) {
      for (const rs of rhsSteps) steps.push(rs.replaceAll("__LHS__", lhsRun));
      if (!matchedEnv || !matchedR) throw new FallbackReason(`stuck elim clause mismatch in ${f.antt} (${b.law})`);
      const envEntries = matchedEnv.map((e) => {
        let ve = e.valExpr;
        for (const r of toReify) ve = ve.replaceAll(`${r.ti.encName}(${r.ti.decName}(${r.mVar}))`, r.mVar);
        return `Bind{${quote(e.name)}, ${ve}}`;
      }).reverse();
      const outerParams: { name: string; type: string; mod: string }[] = [];
      const outerCallArgs: string[] = [];
      for (const binder of b.binders) {
        const reif = toReify.find((r) => r.binder.name === binder.name);
        if (reif) {
          outerParams.push({ name: reif.mVar, type: reif.ti.elType, mod: "+" });
          outerCallArgs.push(reif.mVar);
          if (reif.eeVar) {
            outerParams.push({
              name: reif.eeVar,
              type: `{${reif.mVar} == ${reif.ti.encName}(${reif.ti.decName}(${reif.mVar})) : ${reif.ti.elType}}`,
              mod: "+",
            });
            outerCallArgs.push(reif.eeVar);
          }
        } else {
          const mod = binder.erased ? "-" : isBendData(catalog, binder.type) ? "+" : "";
          outerParams.push({ name: binder.name, type: normBendType(binder.type), mod });
          outerCallArgs.push(binder.name);
        }
      }
      emitSplit(b.suffix, curRight, lhsRun, matchedR, envEntries, outerParams, outerCallArgs, steps);
      return steps.join("; ");
    }

    // Detect leading `let v = U32_to_word 32 u in ...` chains on LHS so we rewrite each to `enc_Word(32n, WL.u32_word(u))`
    // before running `rewriteRhsSteps` (avoids unrolling 32 iterations of `spec_m_u32_to_word`).
    const u32ParamWordVars = new Set<string>();
    for (let i = 0; i < curPats.length; i++) {
      if (curLiveTypes[i] === "U32") {
        const p = curPats[i]!.trim();
        if (p.startsWith("U32{") && p.endsWith("}")) u32ParamWordVars.add(p.slice(4, -1).trim());
      }
    }
    const unpackedU32Pats = new Set<string>();
    const lhsUnpackSteps: { v: string; uExpr: string; body: Tree; envBefore: string[] }[] = [];
    if (unpackName && matchedR && matchedEnv) {
      let curNode = peelPa(matchedR);
      let envList = matchedEnv.map((e) => `Bind{${quote(e.name)}, ${e.valExpr}}`).reverse();
      while (curNode.k === "Le") {
        const letApp = unwindApp(curNode.x);
        if (!letApp || letApp.head !== unpackName || letApp.args.length !== 2) break;
        const wLit = peelPa(letApp.args[0]!);
        const uNm = peelPa(letApp.args[1]!);
        if (wLit.k !== "Nu" || wLit.s !== "32" || uNm.k !== "Nm") break;
        const bound = matchedEnv.find((e) => e.name === uNm.s);
        if (!bound || bound.bendType !== "U32") break;
        const uExpr = bound.bendPat;
        unpackedU32Pats.add(uExpr);
        lhsUnpackSteps.push({ v: curNode.v, uExpr, body: curNode.t, envBefore: [...envList] });
        envList = [`Bind{${quote(curNode.v)}, Ok{T_Word{}, enc_Word(32n, WL.u32_word(${uExpr}))}}`, ...envList];
        curNode = peelPa(curNode.t);
      }
    }

    const sucSkipVars: Set<string> | null = (() => {
      if (!clauseHasSucApp) return openedSuccessors.length ? new Set(openedSuccessors) : null;
      if (!matchedR || !matchedEnv || !treeHasPlusOne(matchedR)) return null;
      const anttSucArgs = new Set<string>();
      collectSucArgNames(matchedR, anttSucArgs);
      if (anttSucArgs.size === 0) return null;
      const bendVars = new Set(openedSuccessors);
      for (const e of matchedEnv) {
        if (anttSucArgs.has(e.name)) bendVars.add(e.bendPat.trim());
      }
      return bendVars;
    })();
    const rhsStart =
      outResCode === "Big" && curResultBend === "Nat"
        ? `B.nat_to_bin(${curRight})`
        : expandEncPattern(curResultBend, f.resultCode, curRight, typeByCode, typeByAnTT);
    const rhsFinal = rewriteRhsSteps(
      rhsStart,
      (mid) => `{__LHS__ == Ok{${outResCode}{}, ${mid}} : Val}`,
      toReify,
      fnSpecNames,
      clauseHasSucApp,
      typeByCode,
      typeByAnTT,
      fnByBend,
      rhsSteps,
      unpackName,
      packName,
      u32ParamWordVars,
      unpackedU32Pats,
      sucSkipVars,
    );
    const hasWordBitSplit = b.binders.some((v) => wordWidthOf(v.type) !== null);
    const rhsFinalVal = `Ok{${outResCode}{}, ${rhsFinal}}`;
    const targetVal = rhsSteps.length > 0 ? rhsFinalVal : rhsOrig;
    let lhsToFinal = "{==}";
    if (lhsUnpackSteps.length > 0) {
      const rwLines = lhsUnpackSteps.map((st) => {
        const envStr = `[${st.envBefore.join(", ")}]`;
        const motive = `{${wrapVal(`eval(${renderTree(st.body)}, Bind{${quote(st.v)}, Ok{T_Word{}, _}} <> ${envStr}, Nil{})`)} == ${targetVal} : Val}`;
        return `%Equal.sym(M_Word, spec_m_u32_to_word(32n, B.u32_to_bin(${st.uExpr})), enc_Word(32n, WL.u32_word(${st.uExpr})), spec_m_u32_to_word_u32(${st.uExpr})) : ${motive}`;
      });
      lhsToFinal = `(${rwLines.join("; ")}; {==})`;
    }
    if (lhsToFinal === "{==}" && outResCode === "T_Word") {
      const trM = /^\(%(\w+@)?([^;]+) : Word\(_\);\s*(.+)\)$/.exec(curRight.trim());
      if (trM) {
        const isDep = Boolean(trM[1]);
        const proofExpr = trM[2]!.trim();
        const innerWord = trM[3]!.trim();
        const srcBinder = b.binders.find((bd) => bd.name === innerWord);
        let srcW = srcBinder ? wordWidthOf(normBendType(srcBinder.type)) : null;
        let dstW = wordWidthOf(curResultBend);
        if (srcW && dstW) {
          for (const [oldN, newN] of hiddenRename.entries()) {
            srcW = substVar(srcW, oldN, newN);
            dstW = substVar(dstW, oldN, newN);
          }
          const fnName = isDep ? "enc_Word_transport_dep" : "enc_Word_transport";
          lhsToFinal = `Equal.cong(M_Word, Val, x => Ok{T_Word{}, x}, enc_Word(${srcW}, ${innerWord}), enc_Word(${dstW}, ${curRight}), Equal.sym(M_Word, enc_Word(${dstW}, ${curRight}), enc_Word(${srcW}, ${innerWord}), ${fnName}(${srcW}, ${dstW}, ${proofExpr}, ${innerWord})))`;
        }
      }
    }
    let misses: readonly CharMiss[] = [];
    if (lhsToFinal === "{==}" && hasWordBitSplit && matchedR && matchedEnv) {
      const bitProof = buildBitSplitProof(
        matchedR, matchedEnv, toReify, targetVal, useValToBin,
        typeByCode, typeByAnTT, defsByName,
      );
      if (bitProof) {
        lhsToFinal = bitProof.proof;
        misses = bitProof.misses;
      }
    }
    if (rhsSteps.length > 0) {
      const rhsProof = [...rhsSteps.map((s) => s.replaceAll("__LHS__", rhsFinalVal)), "{==}"].join("; ");
      const trans = (end: string) => `trans(Val, ${lhsRun}, ${rhsFinalVal}, ${end}, ${lhsToFinal}, (${rhsProof}))`;
      if (misses.length && curPats === livePats && !steps.length && !toReify.length &&
          curPats.some(p => p.startsWith(`SCon{Chr{${misses[0]?.code}},`)) && !/\b\d{5,}n\b/.test(curRight)) {
        const result = `Ok{${outResCode}{}, ${wrapRes(curRight)}}`;
        const shared = helpers.charDefault(b, { run: lhsRun, result, proof: trans(result), misses });
        if (shared) return shared;
      }
      steps.push(trans(rhsOrig));
      return steps.join("; ");
    }
    steps.push(lhsToFinal);
    return steps.join("; ");
  };

  const wrapReify = (pos: number, curPats: string[], curLeft: string, curRight: string, curVars: string[]): string => {
    if (pos === toReify.length) return buildInner(curPats, curLeft, curRight, curVars);
    const r = toReify[pos]!;
    const vName = r.binder.name;
    const motivePats = curPats.map((p) => substVar(p, vName, r.yVar));
    const motiveLeft = substVar(curLeft, vName, r.yVar);
    const motive = `${r.yVar} => {${runExpr(motivePats)} == Ok{${outResCode}{}, ${wrapResFor(motivePats, motiveLeft)}} : Val}`;
    const decExpr = `${r.ti.decName}(${r.mVar})`;
    const nextPats = curPats.map((p) => substVar(p, vName, decExpr));
    const nextLeft = substVar(curLeft, vName, decExpr);
    const nextRight = substVar(curRight, vName, decExpr);
    const nextVars = curVars.map((v) => (v === vName ? decExpr : v));
    if (r.eeVar) {
      return `use_reify_lossy(${r.ti.bend}, ${r.ti.elType}, ${r.ti.encName}, ${r.ti.decName}, ${motive}, ${vName}, reify_${r.ti.antt}(${vName}), ${r.mVar} => ${r.eeVar} => (${wrapReify(pos + 1, nextPats, nextLeft, nextRight, nextVars)}))`;
    }
    return `use_reify(${r.ti.bend}, ${r.ti.elType}, ${r.ti.decName}, ${motive}, ${vName}, reify_${r.ti.antt}(${vName}), ${r.mVar} => (${wrapReify(pos + 1, nextPats, nextLeft, nextRight, nextVars)}))`;
  };

  const toDup: { name: string; dupFn: string; widthArg?: string }[] = [];
  {
    const patJoined = livePats.join(" ");
    for (const binder of b.binders) {
      if (binder.erased) continue;
      const bt = normBendType(binder.type);
      const ww = wordWidthOf(bt);
      const dupFn = bt === "U32" ? "dup_u32" : bt === "Char" ? "dup_char" : bt === "Nat" ? "dup_nat" : ww ? "dup_word" : null;
      if (!dupFn) continue;
      if (new RegExp(`Tuple\\{[^}]*,\\s*${binder.name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}\\b`).test(patJoined)) {
        let wArg = ww ?? undefined;
        if (wArg) {
          for (const [oldN, newN] of hiddenRename.entries()) wArg = substVar(wArg, oldN, newN);
        }
        toDup.push({ name: binder.name, dupFn, widthArg: wArg });
      }
    }
  }

  const wrapDup = (pos: number, curPats: string[], curLeft: string, curRight: string, curVars: string[]): string => {
    if (pos === toDup.length) return wrapReify(0, curPats, curLeft, curRight, curVars);
    const d = toDup[pos]!;
    const yVar = `dy_${d.name}`;
    const dVar = `dp_${d.name}`;
    const motivePats = curPats.map((p) => substVar(p, d.name, yVar));
    const motiveLeft = substVar(curLeft, d.name, yVar);
    const motive = `${yVar} => {${runExpr(motivePats)} == Ok{${outResCode}{}, ${wrapResFor(motivePats, motiveLeft)}} : Val}`;
    const nextPats = curPats.map((p) => substVar(p, d.name, dVar));
    const nextLeft = substVar(curLeft, d.name, dVar);
    const nextRight = substVar(curRight, d.name, dVar);
    const nextVars = curVars.map((v) => (v === d.name ? dVar : v));
    if (d.widthArg) {
      return `dup_word(${d.widthArg}, ${motive}, ${d.name}, +${dVar} => (${wrapDup(pos + 1, nextPats, nextLeft, nextRight, nextVars)}))`;
    }
    return `${d.dupFn}(${motive}, ${d.name}, ${dVar} => (${wrapDup(pos + 1, nextPats, nextLeft, nextRight, nextVars)}))`;
  };

  return wrapDup(0, livePats, initLeft, initRight, initVars);
}

/** Under a lambda a proof cannot turn these into arithmetic modulo 2^32. */
const WRAPPING = new Map<string, Callee[]>(["add", "sub", "mul", "div", "mod", "inc"].map((op) => {
  const u32 = { bend: "U32", antt: "ℕ" };
  return [`U32.${op}`, [[u32], [u32, u32]]];
}));

/**
 * Bend matches its parameters in order. So if a proof splits a parameter and the row has a pattern
 * for a later one, the split has to be part of the row.
 */
function hoistSplit(row: { pats: string[]; body: string }): { pats: string[]; body: string }[] {
  const name = /^match (\w+):\n/.exec(row.body)?.[1];
  if (!name) return [row];
  const binder = new RegExp(`(?<![\\w.])\\+?${name}\\b(?!\\{)`);
  const col = row.pats.findIndex((p) => binder.test(p));
  const target = row.pats[col];
  // A later match may bind an earlier column or a sibling field. Put
  // nested splits back into the pattern so Bend sees them in binder order.
  if (!target || (row.pats.slice(col).every((p) => /^\+?\w+$/.test(p)) && !/\n +match \w+:/.test(row.body))) return [row];
  const lines = row.body.split("\n").slice(1);
  const pad = /^ */.exec(lines[0]!)![0];
  const out: { pats: string[]; body: string }[] = [];
  for (const line of lines) {
    const pat = line.startsWith(`${pad}case `) ? line.slice(pad.length + 5, -1) : null;
    if (pat) out.push({ pats: row.pats.with(col, target.replace(binder, pat)), body: "" });
    else out.at(-1)!.body += out.at(-1)!.body ? `\n${line}` : line.trim();
  }
  return out.flatMap(hoistSplit);
}

function renderNestedMatch(
  scrutinees: { name: string; type: string }[],
  rows: { pats: string[]; body: string }[],
  indent = "  ",
): string {
  // Check if any later scrutinee's type mentions an earlier scrutinee's name (e.g. `a1: Word(a0)`).
  let depCol = -1;
  for (let i = 0; i < scrutinees.length; i++) {
    const re = new RegExp(`\\b${scrutinees[i]!.name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}\\b`);
    if (scrutinees.slice(i + 1).some((s) => re.test(s.type))) {
      depCol = i;
      break;
    }
  }
  if (depCol < 0) {
    const cases = rows.map((r) => `${indent}  case ${r.pats.join(" ")}:\n${indent}    ${r.body}`).join("\n");
    return `${indent}match ${scrutinees.map((s) => s.name).join(" ")}:\n${cases}`;
  }

  // Group rows by structural head at `depCol` (renaming pattern vars within each group to match the first row).
  const headKey = (pat: string) => pat.replace(/\+\w+/g, "+_");
  const extractVars = (pat: string) => [...pat.matchAll(/\+(\w+)/g)].map((m) => m[1]!);
  const groups = new Map<string, { canonPat: string; canonVars: string[]; subRows: { pats: string[]; body: string }[] }>();
  for (const r of rows) {
    const pat = r.pats[depCol]!;
    const key = headKey(pat);
    let grp = groups.get(key);
    if (!grp) {
      grp = { canonPat: pat, canonVars: extractVars(pat), subRows: [] };
      groups.set(key, grp);
    }
    const rowVars = extractVars(pat);
    let body = r.body;
    const remPats = r.pats.filter((_, idx) => idx !== depCol);
    for (let vi = 0; vi < rowVars.length; vi++) {
      if (rowVars[vi] !== grp.canonVars[vi]) {
        body = substVar(body, rowVars[vi]!, grp.canonVars[vi]!);
      }
    }
    grp.subRows.push({ pats: remPats, body });
  }

  const remScrutinees = scrutinees.filter((_, idx) => idx !== depCol);
  const branches: string[] = [];
  for (const grp of groups.values()) {
    const inner = remScrutinees.length === 0
      ? `${indent}    ${grp.subRows[0]!.body}`
      : renderNestedMatch(remScrutinees, grp.subRows, indent + "    ");
    branches.push(`${indent}  case ${grp.canonPat}:\n${inner}`);
  }
  return `${indent}match ${scrutinees[depCol]!.name}:\n${branches.join("\n")}`;
}

// ---------------------------------------------------------------------------
// Public entry point: checkSpecCore
// ---------------------------------------------------------------------------

function checkAccountOmitted(catalog: Catalog, checkedKeys: Set<string>): { name: string; reason: string }[] {
  const errs: { name: string; reason: string }[] = [];
  const translated = new Set([...catalog.functions.values()].map((fn) => fn.key));
  for (const [key, generic] of catalog.omitted) {
    const name = catalog.source.name(key);
    const seen = new Set([key]);
    const roots = new Set<string>();
    for (const k of seen) {
      for (const caller of catalog.callers.get(k) ?? []) {
        if (catalog.omitted.has(caller)) seen.add(caller);
        else if (caller.startsWith("K:") || translated.has(caller)) roots.add(caller);
      }
    }
    const callers = [...roots];
    if ((!generic && !callers.length) || callers.some((k) => !checkedKeys.has(k))) {
      errs.push({ name, reason: "no matching definition or complete caller proof" });
    }
  }
  return errs;
}

export async function checkSpecCore(
  engine: Engine,
  kernelPath: string,
  crateDir: string,
  opts?: { lawsPath?: string; workDir?: string; deferWholeFile?: boolean; preloaded?: CoreSpecPreloaded },
): Promise<CoreSpecResult> {
  const checked: string[] = [];
  const fallback: { name: string; reason: string }[] = [];
  const outside: { name: string; reason: string }[] = [];
  const errors: { name: string; reason: string }[] = [];

  const ownedTmp = !opts?.workDir;
  const workDir = opts?.workDir
    ? (mkdirSync(opts.workDir, { recursive: true }), realpathSync(opts.workDir))
    : realpathSync(mkdtempSync(join(tmpdir(), "b2r-core-spec-")));
  const proofFile = join(workDir, "CoreSpec.bend");

  const cleanup = () => {
    if (ownedTmp) rmSync(workDir, { recursive: true, force: true });
  };

  try {
    let rows: ReturnType<typeof links>;
    let specText: string;
    let kernelText: string;
    let spec: Specs;
    let source: Source;
    let catalog: Catalog;
    if (opts?.preloaded) {
      ({ rows, specText, spec, source, catalog } = opts.preloaded);
      kernelText = opts.preloaded.read("src/kernel.rt");
    } else {
      const absCrate = realpathSync(crateDir);
      const read = (p: string) => file(join(absCrate, p)).toString("utf8");
      const manifest = read("bend2rattle.manifest.json");
      crateName(manifest, read);
      kernelText = read("src/kernel.rt");
      rows = links(manifest, kernelText);
      specText = read("specs/Lib.antt");
      if (specText.length > 5_000_000) reject("specification exceeds core limit");
      spec = parseSpecs(specText, new Set(rows.rows.map((r) => r.antt_name)));
      rows.check(spec.data);
      source = new Source(engine, kernelPath, opts?.lawsPath);
      await source.load(proofFile);
      catalog = new Catalog(source, spec, rows);
    }

    if (catalog.errors.length) {
      errors.push(...catalog.errors);
      return { wholeFileChecked: false, checked, fallback, outside, errors };
    }

    const tooLarge = (): CoreSpecResult => {
      for (const r of rows.rows) fallback.push({ name: r.antt_name, reason: "the specification is too large for the core" });
      return { wholeFileChecked: false, checked: [], fallback, outside, errors };
    };
    // --read-back exports every file in workDir on reader success. A stack
    // refusal is not a checked proof. Discard only the candidate just written.
    const overflow = (): CoreSpecResult => {
      rmSync(proofFile);
      return tooLarge();
    };
    // 1. Parse whole specs/Lib.antt into the SpecFile AST.
    const sf = parseSpecFile(specText);
    const bytes = Buffer.byteLength(specText);
    const part = segment(sf, catalog, bytes);
    if (!part && bytes > MAX_CORE_SPEC_BYTES) return tooLarge();
    const selected = part?.file ?? sf;
    const unread = unreadName(sf);
    if (unread) {
      for (const r of rows.rows) fallback.push({ name: r.antt_name, reason: unread });
      return { wholeFileChecked: false, checked, fallback, outside, errors };
    }

    const syntaxSrc = readFileSync(join(CORE_DIR, "syntax.bend"), "utf8");
    const meaningSrc = readFileSync(join(CORE_DIR, "meaning.bend"), "utf8");
    let f32: F32Spec | undefined;
    const eqsOf = (name: string) => (f32?.has(name) ? `f32_eqs(d_${name}())` : `d_${name}()`);

    const runWholeFileOnly = async (reason?: string): Promise<CoreSpecResult> => {
      if (reason && opts?.deferWholeFile) {
        for (const r of rows.rows) fallback.push({ name: r.antt_name, reason });
        return { wholeFileChecked: false, checked, fallback, outside, errors };
      }
      const textOnly = [
        "import Base\n",
        stripLeadingImportBase(syntaxSrc),
        ...emitWholeFileProofs(sf, specText),
      ].join("\n");
      writeFileSync(proofFile, textOnly, "utf8");
      try {
        await source.checkFile(proofFile);
      } catch (e) {
        if (message(e) === TOO_LARGE) return overflow();
        errors.push({ name: "whole-file", reason: message(e) });
        return { wholeFileChecked: false, checked, fallback, outside, errors, proofFile: ownedTmp ? undefined : proofFile };
      }
      if (reason) {
        for (const r of rows.rows) fallback.push({ name: r.antt_name, reason });
      }
      return { wholeFileChecked: true, checked, fallback, outside, errors, proofFile: ownedTmp ? undefined : proofFile };
    };

    if (catalog.outside.length) {
      outside.push(...catalog.outside);
      return await runWholeFileOnly();
    }

    const taken = source.nameOfBase();
    if (taken) return await runWholeFileOnly(`${taken} has another meaning in Base`);

    // `EmptyNever` is a value only in AnTT, so the table has nothing for it.
    const absurd = collectDefs(sf).find((d) => d.sig.length === 1 && d.sig[0] === "Empty");
    if (absurd) return await runWholeFileOnly(`${absurd.name} is a proof of Empty`);

    // 3. Collect names referenced in equations and check semantic eligibility.
    try {
      f32 = F32Spec.read(selected);
    } catch (e) {
      if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
      throw e;
    }
    const read = f32?.file ?? selected;
    const allDefs = collectDefs(read);
    const calledNames = new Set<string>();
    for (const d of allDefs) {
      if (isStrHelperDef(d) || d.name.endsWith("-calls") || isLawLimitHelper(d.name)) continue;
      for (const eq of d.eqs) collectTreeNames(eq.r, calledNames);
    }

    // Keep the reader's catalog unchanged: it still expands the generated
    // call in the caller's back law. Only the core proves a separate meaning.
    const products = f32?.productParts(catalog) ?? new Map<string, CatalogFn>();
    const fold = f32 || part?.omitted.size ? undefined : recursiveProduct(catalog, rows);
    if (fold) products.set(fold.producer.def.name, fold.producer);
    let tableData: ReturnType<typeof buildTable>;
    try {
      if (!part?.omitted.size) bindWideAdds(catalog, rows);
      tableData = buildTable(catalog, read, calledNames, products, part?.omitted.size || f32 ? undefined : rows.adtFields);
    } catch (e) {
      if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
      throw e;
    }

    const { cycle, spine, row, tree, cells, transition, nested, types, typeByAnTT, typeByCode, ctors, lits, chain, sizes, guards, defsByName, unpackName, packName } = tableData;
    const fns = tableData.fns.filter(f => !part?.omitted.has(f.antt));

    // 4. Discover Bend equations in-memory for each function.
    // bind() splits even opaque F32 inputs when the crate contains an unpack
    // model. Don't suggest a bit pattern to a component that never unpacks.
    // Leave the real model, its meaning proof and the reader catalog intact.
    let hints = catalog;
    if (part?.omitted.size && f32 && unpackName && !allDefs.some(d => {
      if (d.name === unpackName) return false;
      const names = new Set<string>();
      for (const e of d.eqs) collectTreeNames(e.r, names);
      return names.has(unpackName);
    })) {
      hints = new Catalog(source, spec, rows);
      hints.models.delete(unpackName);
    }
    const literals = new LiteralProofs();
    const known = new Map<string, BackLaw[]>();
    const predecessors = new Set<string>();
    let columns: ReturnType<typeof wordColumns>;
    let largeWordTable: ReturnType<typeof wordTable>;
    for (const f of fns) {
      // The two product meanings share a single induction. Neither the
      // generated auxiliary nor its observer is a direct source equation.
      if (fold) continue;
      const catFn = nested && f.antt === nested.generic.def.name ? nested.generic : catalog.functions.get(f.antt) ?? products.get(f.antt)!;
      let blame = f.antt;
      try {
        // Preserve the failing source equation for indexed specializations.
        const laws = discoverFnLaws(hints, f.antt, catFn, nested ? law => { blame = law; } : undefined);
        if (!laws.length) {
          errors.push({ name: f.antt, reason: "no reachable equation proved" });
          return { wholeFileChecked: false, checked, fallback, outside, errors };
        }
        if (f32) {
          const text = laws.map((bl) => bl.rawText).join("\n");
          if (/F32\{|\{F32:/.test(text)) return await runWholeFileOnly(TAKEN_APART);
          f32.choose(f.antt, laws.map((bl) => bl.right).join("\n"));
        }
        if (laws.length > 300 && laws.some((bl) => bl.binders.some((v) => wordWidthOf(v.type) !== null))) {
          // Budget one two-column split or a standalone unary table, never a component cut.
          if (!columns && !part?.omitted.size && !f32) {
            columns = wordColumns(catFn, laws.length);
            if (fns.length === 1 && f.params.length === 1 && !f.prefix.length &&
                f.liveParamTypes[0] === "U32" && f.resultBend === "U32") {
              largeWordTable = wordTable(catFn.def);
            }
          }
          if (columns?.name !== f.antt && !largeWordTable) {
            return await runWholeFileOnly(`large Word bit-split table (${laws.length} cases in ${f.antt})`);
          }
        }
        for (const law of laws) literals.include(law.right, f.antt);
        const defAst = defsByName.get(f.antt);
        if (defAst && !part?.omitted.size && !f32 && f.liveParamTypes.length === 2 && f.liveParamTypes.every(t => t === "Nat") && f.resultBend === "Nat" &&
            defsByName.has(`${f.antt}-calls`) && predecessor(defAst)) {
          predecessors.add(f.antt);
        } else if (defAst && f.argCodes.length >= 2 && mixedNat(defAst)) {
          return await runWholeFileOnly(`mixed nested Nat pattern in ${f.antt}`);
        }
        if (laws.some((bl) => bl.right.includes("U32.to_nat(Bool.pick("))) {
          return await runWholeFileOnly(`U32.to_nat over Bool.pick in ${f.antt}`);
        }
        known.set(f.antt, laws);
      } catch (e) {
        if (e instanceof NaNPayload) return await runWholeFileOnly(TAKEN_APART);
        if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
        const msg = source.explain(e);
        if (/- expected : %/.test(msg)) return await runWholeFileOnly(`rewrite transport in ${f.antt}`);
        if (f32 && /F32\{/.test(msg)) return await runWholeFileOnly(TAKEN_APART);
        errors.push({ name: blame, reason: msg });
        return { wholeFileChecked: false, checked, fallback, outside, errors };
      }
    }

    // Account for omitted kernel functions.
    // A mixed file still goes through the complete reader, including account().
    const checkedKeys = new Set([...catalog.functions.values()].map((fn) => fn.key));
    const omitErrors = checkAccountOmitted(catalog, checkedKeys);
    if (omitErrors.length) {
      errors.push(...omitErrors);
      return { wholeFileChecked: false, checked, fallback, outside, errors };
    }

    // 5. Assemble the unified single-tree proof file (All.bend / CoreSpec.bend).
    const allBackLawText = [...known].flatMap(([name, laws]) => columns?.name === name ? [] : laws.map(b => b.rawText)).join("\n\n");
    const usesU32 =
      fns.some((f) => f.resultBend === "U32" || f.liveParamTypes.includes("U32")) ||
      types.some((t) => t.variants.some((v) => v.liveFieldBends.includes("U32"))) ||
      /\bU32\b/.test(allBackLawText);
    const usesChar =
      fns.some((f) => f.resultBend === "Char" || f.liveParamTypes.includes("Char") || f.resultBend === "String" || f.liveParamTypes.includes("String")) ||
      types.some((t) => t.bend === "String" || t.variants.some((v) => v.liveFieldBends.includes("Char"))) ||
      /\bChar\b|\bChr\{|\bString\b/.test(allBackLawText);
    const hasLargeNum =
      fns.some((f) => (defsByName.get(f.antt)?.eqs ?? []).some((eq) => findLargeNumeral(eq.r, 9_999n) !== null)) ||
      lits.some((l) => l.resCode === "Big");
    const usesWordHelper = unpackName !== null || packName !== null;
    let literalProofs: string;
    try {
      literalProofs = literals.emit();
    } catch (e) {
      if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
      throw e;
    }
    const usesBin = usesU32 || usesChar || hasLargeNum || usesWordHelper || f32 !== undefined || !!literalProofs;
    const needU32Lemmas = usesBin;

    let tableRendered: ReturnType<typeof renderTable>;
    try {
      tableRendered = renderTable(
        { ...tableData, fns }, calledNames, catalog.data, usesU32 || usesChar, usesBin,
        f32 ? readFileSync(join(CORE_DIR, "f32.bend"), "utf8") : null, eqsOf,
      );
    } catch (e) {
      if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
      throw e;
    }
    const { tableText, mirrorLemmasText, guardProofsText, sizeProofsText, binaryGuards } = tableRendered;

    // Copy core Bend modules directly into `workDir` (never symlink; Bend refuses symlinks).
    copyFileSync(join(CORE_DIR, "bin.bend"), join(workDir, "bin.bend"));
    const coreImports = ["import ./bin.bend as B"];
    if (needU32Lemmas || binaryGuards) {
      copyFileSync(join(CORE_DIR, "bin_lemmas.bend"), join(workDir, "bin_lemmas.bend"));
      coreImports.push("import ./bin_lemmas.bend as BL");
    }
    if (needU32Lemmas) {
      copyFileSync(join(CORE_DIR, "word_lemmas.bend"), join(workDir, "word_lemmas.bend"));
      copyFileSync(join(CORE_DIR, "u32_lemmas.bend"), join(workDir, "u32_lemmas.bend"));
      coreImports.push(
        "import ./word_lemmas.bend as WL",
        "import ./u32_lemmas.bend as UL",
      );
    }

    const eqRefs = new Set<string>([
      ...fns.map((f) => f.antt),
      ...allDefs.filter((d) => isLawLimitHelper(d.name)).map((d) => d.name),
      ...lits.map((l) => l.antt),
      ...(chain?.helpers ?? []),
      ...sizes.map((s) => s.antt),
      ...guards.map((g) => g.antt),
      ...(unpackName ? [unpackName] : []),
      ...(packName ? [packName] : []),
    ]);
    const imports = [
      ...(source.imports.includes("import Base") ? source.imports : ["import Base", ...source.imports]),
      ...coreImports,
    ];
    const out: string[] = [
      imports.join("\n") + "\n",
      ...(fold ? [fold.text] : []),
      stripLeadingImportBase(syntaxSrc),
      tableText,
      meaningSrc,
      RULE,
      "# Proved untrusted lemmas (checked by Bend, zero axioms).",
      RULE,
      CORE_LEMMAS,
      needU32Lemmas ? CORE_BIN_LEMMAS : "",
      literalProofs,
      f32 ? F32_LEMMAS : "",
      ...(fns.some(f => f.bend === "F32.square") ? [SQUARE_LEMMA] : []),
      mirrorLemmasText,
      allBackLawText,
      ...emitWholeFileProofs(sf, specText, eqRefs, read, eqsOf),
      f32 ? F32_FILE_PROOF : "",
      `def file_constructors_ok() -> {constructors_known(List.append(&2, String, ["true", "false", "zero", "suc"], all_ctor_names(file_datas(spec())))) == True{} : Bool}:\n  {==}\n`,
    ];

    const rangeNames = f32 ? [...eqRefs, ...allDefs.filter((d) => d.name.endsWith("-calls")).map((d) => d.name)] : undefined;
    const scope = part?.omitted.size ? "segment()" : "spec()";
    if (part) out.push(...segmentProofs(part));
    const ranges = tableRanges(tableData, sf);
    // kernel_ok still checks the private model's Rust signature. It has
    // no semantic entry: segment_closed forbids even indirect uses of it.
    for (const [name, model] of catalog.models) {
      if (model === "bits" && part?.omitted.has(name)) ranges.push({ name, args: [FREE], ret: LOW });
    }
    out.push(...rangeProofs(readFileSync(join(CORE_DIR, "ranges.bend"), "utf8"), ranges, rangeNames, scope));
    const guarded = new Guards(selected, rows.rows.map((r) => r.antt_name), predecessors);
    out.push(readFileSync(join(CORE_DIR, "guards.bend"), "utf8"));

    // Datatype bijection & exhaustiveness proofs for every `pub data`.
    const datas = collectDatas(sf);
    if (cycle) out.push(cycleField(cycle));
    if (spine) out.push(spineFields(spine));
    if (tree) out.push(treeField(tree));
    if (cells) out.push(cellProofs(cells));
    if (datas.length) out.push(RULE, "# Datatype & constructor bijections against spec().", RULE);
    const ctorByAnTT = new Map(ctors.map((c) => [c.antt, c]));
    for (const d of datas) {
      const ti = typeByAnTT.get(d.name)!;
      if (transition?.target === d.name) out.push(transitionFields(transition));
      else if (!spine && !cells && d.name !== tree?.outer) out.push(...typedConstructors(ti));
      out.push(
        `law data_count_${d.name}:\n  {data_ctor_count(spec(), ${quote(d.name)}) == Some{${d.ctors.length}n} : Maybe<&2, Nat>}\ndef data_count_${d.name}():\n  {==}\n`,
      );
      for (const c of d.ctors) {
        const ce = ctorByAnTT.get(c.name)!;
        const fcodeList = bendList(ce.args.map((a) => `${a}{}`));
        out.push(
          `law ctor_sig_${c.name}:\n  {find_ctor(spec(), ${quote(d.name)}, ${quote(c.name)}) == Some{CtorDecl{${quote(c.name)}, map_antt(${fcodeList}), antt_type(${ti.code}{})}} : Maybe<&2, CtorDecl>}\ndef ctor_sig_${c.name}():\n  {==}\n`,
        );
        const fvars = ce.args.map((_, i) => `a${i}`);
        const binders = ce.args.map((a, i) => `  for +a${i}: ${typeByCode.get(a)!.elType}\n`).join("");
        const valList = bendList(ce.args.map((a, i) => `Ok{${a}{}, a${i}}`));
        out.push(
          `law ctor_open_${c.name}:\n${binders}  {open(name(${quote(c.name)}, ${valList})) == Some{Open{${quote(c.name)}, ${valList}}} : Maybe<&2, Open>}\ndef ctor_open_${c.name}(${fvars.join(", ")}):\n  {==}\n`,
        );
      }
      const matchCases = d.ctors.map((c) => {
        const ce = ctorByAnTT.get(c.name)!;
        const fvars = ce.args.map((_, i) => `a${i}`);
        return `    case ${ce.elCtor}{${fvars.join(", ")}}: {==}`;
      }).join("\n");
      out.push(
        `law data_roundtrip_${d.name}:\n  for +x: ${ti.elType}\n  {apply_open(open(Ok{${ti.code}{}, x})) == Ok{${ti.code}{}, x} : Val}\ndef data_roundtrip_${d.name}(x):\n  match x:\n${matchCases}\n`,
        `law data_closed_${d.name}:\n  for +x: ${ti.elType}\n  {ctor_in_data(spec(), ${quote(d.name)}, open_name(open(Ok{${ti.code}{}, x}))) == True{} : Bool}\ndef data_closed_${d.name}(x):\n  match x:\n${matchCases}\n`,
      );
    }

    // Helper proofs: `lit_*` and `b2r_size_*`.
    for (const name of chain?.helpers ?? []) {
      out.push(suffixProofs(name));
      checked.push(name);
    }
    for (const lit of lits) {
      const litRun = lit.resCode === "Big" ? `val_to_bin(run(d_${lit.antt}(), ${quote(lit.antt)}, Nil{}))` : `run(d_${lit.antt}(), ${quote(lit.antt)}, Nil{})`;
      out.push(
        `law sig_match_${lit.antt}:\n  {def_sig(spec(), ${quote(lit.antt)}) == Some{[antt_type(${lit.resCode}{})]} : Maybe<&2, List<&2, String>>}\ndef sig_match_${lit.antt}():\n  {==}\n`,
        `law def_eqs_${lit.antt}:\n  {def_eqs(spec(), ${quote(lit.antt)}) == ${eqsOf(lit.antt)} : List<&2, Eq>}\ndef def_eqs_${lit.antt}():\n  {==}\n`,
        `law mean_${lit.antt}:\n  {${litRun} == Ok{${lit.resCode}{}, ${lit.valExpr}} : Val}\ndef mean_${lit.antt}():\n  {==}\n`,
      );
      if (lit.definition) out.push(poolLink(lit.antt));
      checked.push(lit.antt);
    }
    if (sizeProofsText) {
      out.push(sizeProofsText);
      for (const s of sizes) checked.push(s.antt);
    }
    if (unpackName !== null) {
      out.push(
        `law sig_match_${unpackName}:\n  {def_sig(spec(), ${quote(unpackName)}) == Some{[antt_type(Num{}), antt_type(Big{}), antt_type(T_Word{})]} : Maybe<&2, List<&2, String>>}\ndef sig_match_${unpackName}():\n  {==}\n`,
        `law def_eqs_${unpackName}:\n  {def_eqs(spec(), ${quote(unpackName)}) == d_${unpackName}() : List<&2, Eq>}\ndef def_eqs_${unpackName}():\n  {==}\n`,
        `law mean_${unpackName}:\n  for +n: Nat\n  for +x: B.Bin\n  {run(d_${unpackName}(), ${quote(unpackName)}, [Ok{Big{}, x}, Ok{Num{}, n}]) == Ok{T_Word{}, spec_m_u32_to_word(n, x)} : Val}\ndef mean_${unpackName}(n, x):\n  match n:\n    case 0n: {==}\n    case 1n+p: {==}\n`,
      );
      checked.push(unpackName);
    }
    if (packName !== null) {
      out.push(
        `law sig_match_${packName}:\n  {def_sig(spec(), ${quote(packName)}) == Some{[antt_type(Num{}), antt_type(T_Word{}), antt_type(Big{})]} : Maybe<&2, List<&2, String>>}\ndef sig_match_${packName}():\n  {==}\n`,
        `law def_eqs_${packName}:\n  {def_eqs(spec(), ${quote(packName)}) == d_${packName}() : List<&2, Eq>}\ndef def_eqs_${packName}():\n  {==}\n`,
        `law mean_${packName}:\n  for +n: Nat\n  for +m: M_Word\n  {val_to_bin(run(d_${packName}(), ${quote(packName)}, [Ok{T_Word{}, m}, Ok{Num{}, n}])) == Ok{Big{}, spec_m_u32_of_word(n, m)} : Val}\ndef mean_${packName}(n, m):\n  match n m:\n    case 0n _: {==}\n    case 1n+p M_WNil{}: {==}\n    case 1n+p M_WCon{True{}, t}: {==}\n    case 1n+p M_WCon{False{}, t}: {==}\n`,
      );
      if (guarded.of(packName)) {
        out.push(guarded.show(packName, "  for +n: Nat\n  for +w: Word(n)\n", ["n", "w"], "Ok{T_Word{}, enc_Word(n, w)}, Ok{Num{}, n}",
          "  match n w:\n    case 0n WNil{}: {==}\n    case 1n+p WCon{b, t}: {==}"));
      }
      checked.push(packName);
    }

    // Signature & meaning proofs for every program function.
    const typeByBend = new Map(types.map((t) => [t.bend, t]));
    const fnByBend = new Map<string, FnEntry[]>();
    for (const fn of fns) {
      const list = fnByBend.get(fn.bend) ?? [];
      list.push(fn);
      fnByBend.set(fn.bend, list);
    }
    const fnResCodes = new Map(fns.map((fn) => [fn.antt, fn.resultCode]));
    const litResCodes = new Map(lits.map((lit) => [lit.antt, lit.resCode]));
    let foldEquations = 0;

    out.push(RULE, "# Signature ties and meaning proofs for every function, read from spec().", RULE);
    for (const f of fns) {
      const def = defsByName.get(f.antt)!;
      const eqTrees = def.eqs.map((e) => ({ l: e.l, r: e.r }));

      // Signature tie against `spec()` (and against `K.f`/`L.f` when no free erased/proof params).
      const origCode = (bt: string, ac: string) => (bt === "U32" ? "U32T" : bt === "Char" ? "ChrT" : ac);
      const view = cycle?.views.find(v => v.type === f.liveParamTypes[0]);
      const sigArgCodes = f.argCodes.map((ac, i) => view?.code ?? origCode(f.liveParamTypes[i]!, ac));
      const sigRetCode = origCode(f.resultBend, f.resultCode);
      out.push(
        `def sig_${f.antt}() -> SigTy:\n  SigTy{${bendList(sigArgCodes.map((c) => `${c}{}`))}, ${sigRetCode}{}}\n`,
        `law sig_match_${f.antt}:\n  {def_sig(spec(), ${quote(f.antt)}) == Some{antt_sig(sig_${f.antt}())} : Maybe<&2, List<&2, String>>}\ndef sig_match_${f.antt}():\n  {==}\n`,
        `law def_eqs_${f.antt}:\n  {def_eqs(spec(), ${quote(f.antt)}) == ${eqsOf(f.antt)} : List<&2, Eq>}\ndef def_eqs_${f.antt}():\n  {==}\n`,
      );
      const hasFreeHidden = f.params.some((p) => (p.erased || p.proof) && !f.fixed.has(p.name));
      const hasWidthParam =
        f.argCodes.some((ac) => typeByCode.get(ac)!.widthParam) || typeByCode.get(f.resultCode)!.widthParam;
      if (cells) {
        out.push(`def sig_type_${f.antt}() -> cell_fn_type(sig_${f.antt}()):\n  r => c => x => ${f.bend}(r, c, x)\n`);
      } else if (transition?.read.def.name === f.antt) {
        out.push(`def sig_type_${f.antt}() -> fn_type(sig_${f.antt}()):\n  a => b => m => transition_read(a, b, m)\n`);
      } else if (nested && f.antt === nested.producer.def.name) {
        out.push(indexedMaybeSignature(nested));
      } else if (spine) {
        out.push(spineSignature(spine, f.antt, f.bend));
      } else if (row && (f.antt === row.fill.def.name || f.antt === row.top.def.name)) {
        out.push(rowSignature(row, f.antt));
      } else if (tree && (f.antt === tree.build || f.antt === tree.count)) {
        out.push(treeSignature(tree, f.antt));
      } else if (!hasFreeHidden && !hasWidthParam) {
        const pnames = f.argCodes.map((_, i) => `a${i}`);
        const lamHead = pnames.map((p) => `${p} => `).join("");
        const callAll: string[] = [...f.prefix];
        let li = 0;
        for (const p of f.params) {
          if (f.fixed.has(p.name)) callAll.push(f.fixed.get(p.name)!);
          else if (!p.erased && !p.proof) callAll.push(pnames[li++]!);
        }
        out.push(`def sig_type_${f.antt}() -> fn_type(sig_${f.antt}()):\n  ${lamHead}${f.bend}(${callAll.join(", ")})\n`);
      }

      // Meaning proof for `f`.
      const meanParams: { name: string; type: string; erased: boolean; proof: boolean; liveIdx: number; code: string | null }[] = [];
      const paramSubst = new Map<string, string>();
      let liveIdx = 0;
      for (let i = 0; i < f.params.length; i++) {
        const p = f.params[i]!;
        if (f.fixed.has(p.name)) {
          paramSubst.set(p.name, f.fixed.get(p.name)!);
          continue;
        }
        if (!p.erased && !p.proof) {
          const pName = `a${liveIdx}`;
          meanParams.push({ name: pName, type: subst(f.liveParamTypes[liveIdx]!, paramSubst), erased: false, proof: false, liveIdx, code: f.argCodes[liveIdx]! });
          paramSubst.set(p.name, pName);
          liveIdx++;
        } else {
          const pName = `e${i}`;
          meanParams.push({ name: pName, type: subst(p.type, paramSubst), erased: p.erased, proof: p.proof, liveIdx: -1, code: null });
          paramSubst.set(p.name, pName);
        }
      }
      const liveMeanParams = meanParams.filter((p) => p.liveIdx >= 0);

      if (f.phantom) out.push(f.phantom.proof);
      const wrapArg = (idx: number, e: string, xs: string[]) => {
        if (f.phantom) return `${f.phantom.encode}(${paramSubst.get(f.phantom.param)!}, ${e})`;
        const sm = new Map(paramSubst);
        let li = 0;
        for (const p of f.params) {
          if (!f.fixed.has(p.name) && !p.erased && !p.proof) sm.set(p.name, xs[li++]!);
        }
        const pt = subst(f.liveParamTypes[idx]!, sm);
        if (view) return `enc_${view.code}(${e})`;
        return encExpr(pt, typeByCode.get(f.argCodes[idx]!)!.antt, e, typeByAnTT);
      };
      const nonDataLive = liveMeanParams.filter((p) => !isBendData(catalog, p.type));
      const canUnpackSingleCtor = (ti: TypeInfo) =>
        !ti.widthParam &&
        ti.variants.length === 1 &&
        ti.variants[0]!.allFields.every((fld) => !fld.erased && !fld.proof) &&
        ti.variants[0]!.liveFieldBends.every((fb) => isBendData(catalog, fb));
      const canFastRun =
        eqTrees.length >= 4 &&
        liveMeanParams.length > 0 &&
        nonDataLive.every((p) => {
          const ti = typeByCode.get(p.code!)!;
          return ti.canReify || canUnpackSingleCtor(ti);
        });
      const useFastRun = canFastRun;
      const fnHasLargeNum = def.eqs.some((eq) => findLargeNumeral(eq.r, 9_999n) !== null);
      const fnAllLaws = fold ? [] : known.get(f.antt)!;
      const fnLawText = columns?.name === f.antt ? "" : fnAllLaws.map((b) => b.rawText).join("\n");
      const useValToBin =
        f.resultCode === "Big" ||
        (f.resultCode === "Num" && (fnHasLargeNum || f.argCodes.includes("Big") || /\bU32\b|\bChar\b/.test(fnLawText)));
      const outResCode = useValToBin && f.resultCode === "Num" ? "Big" : f.resultCode;
      const wrapVal = (e: string) => (useValToBin ? `val_to_bin(${e})` : e);
      const revArgsExpr = (xs: string[]) =>
        f.argCodes.map((c, i) => `Ok{${c}{}, ${wrapArg(i, xs[i]!, xs)}}`).reverse().join(", ");
      const rawRunExpr = (xs: string[]) => `run(d_${f.antt}(), ${quote(f.antt)}, [${revArgsExpr(xs)}])`;
      const rawRunFastExpr = (xs: string[]) => `run_fast(d_${f.antt}(), ${quote(f.antt)}, [${revArgsExpr(xs)}])`;
      const runExpr = (xs: string[]) => wrapVal(rawRunExpr(xs));
      const runFastExpr = (xs: string[]) => wrapVal(rawRunFastExpr(xs));
      const caseRunExpr = useFastRun ? runFastExpr : runExpr;

      const fullCallArgs: string[] = [...f.prefix];
      let mpIdx = 0;
      for (const p of f.params) {
        if (f.fixed.has(p.name)) fullCallArgs.push(f.fixed.get(p.name)!);
        else fullCallArgs.push(meanParams[mpIdx++]!.name);
      }

      const resInfo = typeByCode.get(f.resultCode)!;
      const resBendSub = subst(f.resultBend, paramSubst);
      if (def.sig.includes("ℕ")) out.push(typed(f.antt, "rg_needs", meanParams, resBendSub, `${f.bend}(${fullCallArgs.join(", ")})`));
      const wrapRes = (e: string) =>
        outResCode === "Big" && resBendSub === "Nat"
          ? `B.nat_to_bin(${e})`
          : encExpr(resBendSub, resInfo.antt, e, typeByAnTT);

      const binderLines = meanParams
        .map((p) => {
          const liveErasedWidth = p.erased && p.type === "Nat" && hasWidthParam;
          const treeArg = tree && typeRoot(p.type) === tree.family;
          const mod = p.erased && !liveErasedWidth ? "-" : !p.proof && (treeArg || isBendData(catalog, p.type)) ? "+" : "";
          return `  for ${mod}${p.name}: ${p.type}\n`;
        })
        .join("");
      const rhsValExpr = `Ok{${outResCode}{}, ${wrapRes(`${f.bend}(${fullCallArgs.join(", ")})`)}}`;
      const meanHeader = `law mean_${f.antt}:\n${binderLines}  {${runExpr(liveMeanParams.map((p) => p.name))} == ${rhsValExpr} : Val}`;

      if (f.bounded) {
        // eval_m builds name's arguments in application order, unlike run's
        // reversed pattern spine. Check the actual dispatch on open inputs.
        const args = liveMeanParams.map(p => `Ok{${p.code}{}, ${p.name}}`);
        out.push(`law call_index_${f.antt}:
${binderLines}  {name(${quote(f.antt)}, ${bendList(args)}) == ${rhsValExpr} : Val}
def call_index_${f.antt}(${meanParams.map(p => p.name).join(", ")}):
  {==}
`);
      }

      if (fold) {
        if (guarded.of(f.antt)) return await runWholeFileOnly(`the guard of ${f.antt} rules out an input`);
        out.push(fold.meaning(def, meanHeader));
        foldEquations += def.eqs.length;
        checked.push(f.antt);
        continue;
      }
      if (row) {
        out.push(rowMeaning(row, f.antt, meanHeader));
        if (guarded.of(f.antt)) {
          if (f.antt !== row.top.def.name) return await runWholeFileOnly(`the guard of ${f.antt} rules out an input`);
          const xs = liveMeanParams.map(p => p.name);
          out.push(guarded.show(f.antt, binderLines, xs, revArgsExpr(xs),
            "  match a0:\n    case 0n: {==}\n    case 1n+p:\n      match a1:\n        case Tuple{h, t}: {==}"));
        }
        checked.push(f.antt);
        continue;
      }
      if (tree && (f.antt === tree.build || f.antt === tree.count || f.antt === tree.entry)) {
        out.push(treeMeaning(tree, f.antt, meanHeader));
        if (guarded.of(f.antt)) {
          if (f.antt !== tree.count) return await runWholeFileOnly(`the guard of ${f.antt} rules out an input`);
          const xs = liveMeanParams.map(p => p.name);
          out.push(guarded.show(f.antt, binderLines, xs, revArgsExpr(xs),
            "  match a0:\n    case 0n: {==}\n    case 1n+p:\n      match a2:\n        case Tuple{x, y}: {==}"));
        }
        checked.push(f.antt);
        continue;
      }
      if (transition) {
        const consumer = f.antt === transition.read.def.name;
        const args = liveMeanParams.map(p => p.name);
        const proof = consumer ? transitionCases(transition) : "  {==}";
        if (guarded.of(f.antt)) {
          if (!consumer) return await runWholeFileOnly(`the guard of ${f.antt} rules out an input`);
          out.push(guarded.show(f.antt, binderLines, args, revArgsExpr(args), proof));
        }
        out.push(meanHeader, `def mean_${f.antt}(${args.join(", ")}):\n${proof}\n`);
        if (consumer) out.push(transitionProofs(transition));
        checked.push(f.antt);
        continue;
      }
      if (cells) {
        if (guarded.of(f.antt)) {
          if (f.antt !== cells.read.def.name) return await runWholeFileOnly(`the guard of ${f.antt} rules out an input`);
          const args = liveMeanParams.map(p => p.name);
          out.push(guarded.show(f.antt, binderLines, args, revArgsExpr(args), cellCases(cells, "{==}", "{==}")));
        }
        out.push(meanHeader, cellMeaning(cells, f.antt));
        checked.push(f.antt);
        continue;
      }
      const indexedMeaning = nested ? indexedMaybeMeaning(nested, f.antt) : spine ? spineMeaning(spine, f.antt, f.bend) : undefined;
      if (indexedMeaning) {
        if (guarded.of(f.antt)) return await runWholeFileOnly(`the guard of ${f.antt} rules out an input`);
        out.push(meanHeader, indexedMeaning);
        checked.push(f.antt);
        continue;
      }
      if (columns?.name === f.antt) {
        if (guarded.of(f.antt)) return await runWholeFileOnly(`the guard of ${f.antt} rules out an input`);
        out.push(columns.helpers, meanHeader, `def mean_${f.antt}(a0, a1):\n  ${columns.proof}\n`);
        checked.push(f.antt);
        continue;
      }
      if (cycle && view) {
        out.push(cycleMeaning(cycle, view, f.antt, f.bend, meanHeader));
        if (guarded.of(f.antt)) {
          out.push(guarded.show(f.antt, binderLines, ["a0"], revArgsExpr(["a0"]),
            `  match a0:\n    case ${cycle.empty}{}: {==}\n    case ${cycle.link}{x}: {==}`));
        }
        checked.push(f.antt);
        continue;
      }

      const allLaws = fnAllLaws;
      const topLaws = allLaws.filter((b) => /^\d+(?:_row\d+)?$/.test(b.suffix));
      const subLawsByBase = new Map<string, BackLaw[]>();
      for (const b of allLaws) {
        const m = /^(.+)_case\d+$/.exec(b.suffix);
        if (m) {
          const list = subLawsByBase.get(m[1]!) ?? [];
          list.push(b);
          subLawsByBase.set(m[1]!, list);
        }
      }

      const helpers = new CaseHelpers();
      const splitHelpers = helpers.definitions;
      const fnSpecNames = new Set<string>();
      for (const { r } of eqTrees) collectTreeNames(r, fnSpecNames);

      try {
        if (liveMeanParams.length === 0) {
          const proof = buildCaseProof(catalog, f, resInfo, topLaws[0]!, subLawsByBase, eqTrees, ctorByAnTT, fnSpecNames, typeByCode, typeByBend, fnByBend, [], runExpr, meanParams, helpers, useValToBin, defsByName, fnResCodes, litResCodes, unpackName, packName);
          if (splitHelpers.length) out.push(splitHelpers.join("\n"));
          out.push(meanHeader, `def mean_${f.antt}(${meanParams.map((p) => p.name).join(", ")}):\n  ${proof}\n`);
        } else {
          const scrutinees = meanParams.filter((p) => !p.erased && !p.proof);
          const natRoot = chain?.root === f.antt;
          const matchRows: { pats: string[]; body: string }[] = [];
          // Even a forwarding equation with a neutral index must prove
          // run(...) == Ok{Boo{}, uniform_f(i)} at every source constructor.
          if (f.uniform) {
            for (const pat of f.uniform.patterns) matchRows.push({ pats: [pat], body: "{==}" });
          } else for (const b of topLaws) {
            const livePats = extractLivePatterns(f, b.patterns);
            const dataVars = new Set(b.binders.filter((v) => !v.erased && isBendData(catalog, v.type)).map((v) => v.name));
            const casePats = livePats.map((p) => convertPattern(p, dataVars));
            const emptyVar = b.binders.find((v) => {
              const k = catalog.byName.get(typeRoot(v.type));
              const d = k ? catalog.source.book.tlds[k] : null;
              return v.type === "Empty" || (d?.$ === "ADT" && d.c.length === 0);
            });
            if (emptyVar) {
              matchRows.push({ pats: casePats, body: `match ${emptyVar.name}:` });
              continue;
            }
            // Table cases prove model = source (including the first mismatching
            // bit for wt_hit). The separate run = model proof below is mandatory.
            const proof = largeWordTable || natRoot ? "{==}" : buildCaseProof(catalog, f, resInfo, b, subLawsByBase, eqTrees, ctorByAnTT, fnSpecNames, typeByCode, typeByBend, fnByBend, livePats, caseRunExpr, meanParams, helpers, useValToBin, defsByName, fnResCodes, litResCodes, unpackName, packName);
            matchRows.push(...hoistSplit({ pats: casePats, body: proof }));
          }
          const matchBlock = renderNestedMatch(scrutinees, matchRows, "  ");
          if (guarded.of(f.antt) && f.resultBend !== "Empty") {
            const rows = matchRows.map((r) => ({ pats: r.pats, body: /^match \w+:$/.test(r.body) ? r.body : "{==}" }));
            const byBits = unpackName && scrutinees.length === 1 ? guarded.showBits(f.antt, unpackName, rows.map((r) => r.pats[0]!)) : null;
            out.push(byBits ?? guarded.show(f.antt, binderLines, meanParams.map((p) => p.name), revArgsExpr(liveMeanParams.map((p) => p.name)), renderNestedMatch(scrutinees, rows, "  ")));
          }
          if (splitHelpers.length) out.push(splitHelpers.join("\n"));
          if (largeWordTable || natRoot) {
            const goal = { header: meanHeader, run: (largeWordTable ? rawRunExpr : runExpr)(["a0"]), rhs: rhsValExpr, cases: matchBlock };
            out.push(largeWordTable ? wordTableProof(largeWordTable, f.antt, goal) : tableMeaning(f.antt, goal));
          } else if (useFastRun) {
            const liveNames = liveMeanParams.map((p) => p.name);
            const allNames = meanParams.map((p) => p.name);
            const wrapBridge = (idx: number, curLive: string[], curFull: string[], curAll: string[], indent: number): string => {
              const pad = " ".repeat(indent);
              if (idx === nonDataLive.length) {
                const curRhs = `Ok{${outResCode}{}, ${wrapRes(`${f.bend}(${curFull.join(", ")})`)}}`;
                const stepDec = `run_of_decided(d_${f.antt}(), ${quote(f.antt)}, [${revArgsExpr(curLive)}], decided_${f.antt}())`;
                const decBridge = useValToBin
                  ? `Equal.cong(Val, Val, v => val_to_bin(v), ${rawRunExpr(curLive)}, ${rawRunFastExpr(curLive)}, ${stepDec})`
                  : stepDec;
                return `${pad}trans(Val, ${runExpr(curLive)}, ${runFastExpr(curLive)}, ${curRhs}, ${decBridge}, mean_fast_${f.antt}(${curAll.join(", ")}))`;
              }
              const p = nonDataLive[idx]!;
              const ti = typeByCode.get(p.code!)!;
              const subList = (arr: string[], rep: string) => arr.map((x) => (x === p.name ? rep : x));
              if (canUnpackSingleCtor(ti)) {
                const v = ti.variants[0]!;
                const fvs = v.liveFieldBends.map((_, fi) => `b2r_uf_${idx}_${fi}`);
                const rebuilt = `${v.bend}{${fvs.join(", ")}}`;
                const pat = `${v.bend}{${fvs.map((fv) => `+${fv}`).join(", ")}}`;
                const inner = wrapBridge(idx + 1, subList(curLive, rebuilt), subList(curFull, rebuilt), subList(curAll, rebuilt), indent + 4);
                return `${pad}match ${p.name}:\n${pad}  case ${pat}:\n${inner}`;
              }
              const mVar = `b2r_fm_${idx}`;
              const yVar = `b2r_fy_${idx}`;
              const decM = `${ti.decName}(${mVar})`;
              const mLive = subList(curLive, yVar);
              const mFull = subList(curFull, yVar);
              const mRhs = `Ok{${outResCode}{}, ${wrapRes(`${f.bend}(${mFull.join(", ")})`)}}`;
              const motive = `${yVar} => {${runExpr(mLive)} == ${mRhs} : Val}`;
              const inner = wrapBridge(idx + 1, subList(curLive, decM), subList(curFull, decM), subList(curAll, decM), 0).trim();
              return `${pad}use_reify(${ti.bend}, ${ti.elType}, ${ti.decName}, ${motive}, ${p.name}, reify_${ti.antt}(${p.name}), ${mVar} => (${inner}))`;
            };
            const bridgeBody = wrapBridge(0, liveNames, fullCallArgs, allNames, 2);
            out.push(
              `def decided_${f.antt}() -> {all_decided(d_${f.antt}()) == True{} : Bool}:\n  {==}\n`,
              `law mean_fast_${f.antt}:\n${binderLines}  {${runFastExpr(liveNames)} == ${rhsValExpr} : Val}`,
              `def mean_fast_${f.antt}(${allNames.join(", ")}):\n${matchBlock}\n`,
              meanHeader,
              `def mean_${f.antt}(${allNames.join(", ")}):\n${bridgeBody}\n`,
            );
          } else {
            out.push(meanHeader, `def mean_${f.antt}(${meanParams.map((p) => p.name).join(", ")}):\n${matchBlock}\n`);
          }
        }
      } catch (e) {
        if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
        throw e;
      }
      if (guarded.of(f.antt) && f.resultBend === "Empty") {
        const args = revArgsExpr(liveMeanParams.map((p) => p.name));
        out.push(guarded.show(f.antt, binderLines, meanParams.map((p) => p.name), args, `  Empty.absurd(${guarded.goal(f.antt, args)}, ${f.bend}(${fullCallArgs.join(", ")}))`));
      }
      if (products.has(f.antt)) out.push(productDispatch(f.antt));
      checked.push(f.antt);
    }

    if (guardProofsText) {
      const guardCong = `law guard_and_cong:
  for -a: Val
  for -b: Val
  for -c: Bool
  for -d: Bool
  for pa: {a == Ok{Boo{}, c} : Val}
  for pb: {b == Ok{Boo{}, d} : Val}
  {op("&&", a, b) == Ok{Boo{}, Bool.and(c, d)} : Val}
def guard_and_cong(a, b, c, d, pa, pb):
  %sym(Val, a, Ok{Boo{}, c}, pa) : {op("&&", _, b) == Ok{Boo{}, Bool.and(c, d)} : Val}
  %sym(Val, b, Ok{Boo{}, d}, pb) : {op("&&", Ok{Boo{}, c}, _) == Ok{Boo{}, Bool.and(c, d)} : Val}
  {==}

law guard_or_cong:
  for -a: Val
  for -b: Val
  for -c: Bool
  for -d: Bool
  for pa: {a == Ok{Boo{}, c} : Val}
  for pb: {b == Ok{Boo{}, d} : Val}
  {op("||", a, b) == Ok{Boo{}, Bool.or(c, d)} : Val}
def guard_or_cong(a, b, c, d, pa, pb):
  %sym(Val, a, Ok{Boo{}, c}, pa) : {op("||", _, b) == Ok{Boo{}, Bool.or(c, d)} : Val}
  %sym(Val, b, Ok{Boo{}, d}, pb) : {op("||", Ok{Boo{}, c}, _) == Ok{Boo{}, Bool.or(c, d)} : Val}
  {==}
`;
      out.push(RULE, "# `_fits` guard proofs read directly from spec() using exact fits_u64.", RULE, guardCong, binaryGuards ? GUARD_LEMMAS : "", guardProofsText);
      if (row) out.push(rowGuards(row));
      for (const g of guards) if (tree && g.target === tree.count) out.push(treeGuard(tree, g.antt));
      for (const g of guards) checked.push(g.antt);
    }

    try {
      out.push(...kernelProofs(readFileSync(join(CORE_DIR, "contracts.bend"), "utf8"), kernelText, new Set(rows.rows.map((r) => r.antt_name))));
      out.push(...cycleModels(types.filter(t => t.cycleCtor).map(t => t.antt)));
      out.push(...guarded.proofs(scope));
      if (part) out.push(...segmentCoverage(part, kernelText, checked));
    } catch (e) {
      if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
      throw e;
    }
    writeFileSync(proofFile, out.join("\n"), "utf8");
    try {
      const book = await source.checkFile(proofFile);
      const attribution = part?.omitted.size ? verifiedSegment(part, catalog, { book, names: checked }) : { fallback };
      const equations = [...known.values()].reduce((n, ls) => n + ls.length, foldEquations);
      return { wholeFileChecked: true, checked, ...attribution, outside, errors, equations, proofFile: ownedTmp ? undefined : proofFile };
    } catch (e) {
      if (message(e) === TOO_LARGE) return overflow();
      throw e;
    }
  } catch (e) {
    errors.push({ name: "core", reason: message(e) });
    return { wholeFileChecked: false, checked: [], fallback, outside, errors };
  } finally {
    cleanup();
  }
}
