import { copyFileSync, mkdirSync } from "node:fs";
import { dirname, join } from "node:path";
import { cover, typeHead, type Claim, type Clause, type Definition, type Expr } from "./antt.ts";
import type { Book, Source, Term } from "./book.ts";
import type { Catalog } from "./catalog.ts";
import { isBendData } from "./core/spec.ts";
import { isLawLimitHelper } from "./core/spec_common.ts";
import { checkScopedCap, needsCap } from "./scoped_limits.ts";
import { reject } from "./source.ts";

const CORE_DIR = join(dirname(import.meta.path), "core");
const LIMIT_FILES = ["bin.bend", "bin_lemmas.bend", "word_lemmas.bend", "law_limit_lemmas.bend"] as const;
export const LIMIT_IMPORTS = [
  "import ./bin.bend as B",
  "import ./bin_lemmas.bend as BL",
  "import ./law_limit_lemmas.bend as LL",
] as const;

// Unlike lowered terms, an open Bend binder takes its argument as a function.
// Check just the fields needed to inspect laws and the types of their fields.
type Binder = { $: "All"; k: string; q: { $: string }; A: unknown; B: (v: unknown) => unknown };
export type Open =
  | Binder
  | { $: "ADT"; k: string; x: readonly unknown[] }
  | { $: "Eql"; T: unknown }
  | { $: "Lam"; f: (v: unknown) => unknown }
  | { $: Exclude<Term["$"], "All" | "ADT" | "Eql" | "Lam"> };

function isOpen(t: unknown): t is Open {
  if (!t || typeof t !== "object" || !("$" in t)) return false;
  switch (t.$) {
    case "All":
      return "k" in t && typeof t.k === "string" && "A" in t && "B" in t && typeof t.B === "function" &&
        "q" in t && !!t.q && typeof t.q === "object" && "$" in t.q && typeof t.q.$ === "string";
    case "ADT": return "k" in t && typeof t.k === "string" && "x" in t && Array.isArray(t.x);
    case "Eql": return "T" in t;
    case "Lam": return "f" in t && typeof t.f === "function";
    case "App": case "Ref": case "Var": case "Typ": case "Qnt": case "Qua":
    case "Lit": case "Mat": case "Ctr": case "Let": case "Ann":
    case "Rwt": case "Rfl": case "Efq": case "Min": return true;
    default: return false;
  }
}

export function lawTerms({ bend, book }: Source) {
  const open = (raw: unknown): Open => {
    const term = bend.term_wnf(book, raw);
    return isOpen(term) ? term : reject("invalid Bend term in law");
  };
  const binder = (raw: unknown): Binder => {
    const t = open(raw);
    return t.$ === "All" ? t : reject("expected a Bend binder in law");
  };
  const apply = (type: unknown, args: readonly unknown[]) =>
    open(args.reduce<unknown>((t, x) => binder(t).B(x), type));
  return { open, binder, apply };
}

export interface BoundVar {
  readonly name: string;
  readonly bendType: string;
  readonly anttType: string;
}

type StaticParam = { readonly name: string; readonly type: string };

// Both members of a recursive pair must be registered under the same keys
// that ordinary helper lookup will use when it visits their fields again.
function adtHelperKey(name: string, type: string, params: readonly StaticParam[]): string {
  return JSON.stringify(["adt", name, type, params]);
}

interface LimVarInfo {
  readonly bendName: string;
  readonly bendType: string;
  readonly anttType: string;
  readonly kind: "u32" | "char" | "nat" | "bool" | "adt";
  readonly binExpr?: string;
}

interface EmittedHelper {
  readonly limName: string;
  readonly domName: string;
  readonly kind: "pred" | "len";
  readonly idxArity: number;
  readonly targetBend: string;
}

interface TranslatedExpr {
  readonly bend: string;
  readonly kind: "bool" | "bin";
  readonly proof?: string;
  /** Exact Nat term corresponding to a Bin expression, when provably equal to B.nat_to_bin(natTerm). */
  readonly natTerm?: string;
  readonly binEqNatProof?: string;
}

const stripSpecs = (s: string) => (s.startsWith("specs.") ? s.slice(6) : s);

function forkBook(book: Book): Book {
  return {
    ...book,
    order: [...book.order],
    ctrs: { ...book.ctrs },
    tlds: { ...book.tlds },
    tmps: Object.fromEntries(Object.entries(book.tmps).map(([k, v]) => [k, new Map(v)])),
  };
}

/** Extract `arg` from `Word(arg)` or `F(arg)` (matching balanced parens). */
function familyCallOf(bendType: string): { readonly fn: string; readonly arg: string } | undefined {
  const m = /^([A-Za-z_][\w.]*)\(([\s\S]+)\)$/.exec(bendType.trim());
  if (!m) return;
  let depth = 0;
  const body = m[2]!;
  for (let i = 0; i < body.length; i++) {
    const ch = body[i]!;
    if (ch === "(") depth++;
    else if (ch === ")") {
      depth--;
      if (depth < 0) return;
    } else if (ch === "," && depth === 0) return;
  }
  return depth === 0 ? { fn: m[1]!, arg: body.trim() } : undefined;
}

function collectExprHeads(e: Expr, out: Set<string>): void {
  out.add(stripSpecs(e.head));
  for (const a of e.args) collectExprHeads(a, out);
}

/**
 * Verifies translator-added law domain limits in Bend for the fallback reader (`checker/laws.ts`).
 * Every `b2r_word_len`, `b2r_len_*`, and `b2r_in_*` equation is translated verbatim from
 * `specs/Lib.antt` into Bend `Bin`/`Bool` functions, proved true for every value of the Bend
 * type by Bend's own checker, and used to discharge each added limit in `law_<name>_1`.
 */
export class LawLimitVerifier {
  private readonly helpers = new Map<string, EmittedHelper>();
  private readonly helperBlocks: string[] = [];
  private readonly emittedNames = new Set<string>();
  private readonly scopedChecks = new Set<string>();
  private staticParams: readonly StaticParam[] = [];
  readonly used = new Set<string>();
  private checkBook?: Book;
  private checkAliases?: Record<string, string>;
  private copiedDir?: string;
  private seq = 0;

  constructor(private readonly c: Catalog) {}

  get hasDefinitions(): boolean {
    return this.helperBlocks.length > 0;
  }

  definitionsText(): string {
    return this.helperBlocks.join("\n\n");
  }

  copyFilesTo(dir: string): void {
    if (this.copiedDir === dir) return;
    mkdirSync(dir, { recursive: true });
    for (const f of LIMIT_FILES) copyFileSync(join(CORE_DIR, f), join(dir, f));
    this.copiedDir = dir;
  }

  /** Load bin.bend + lemma libraries into a private fork of source.book for Bend verification. */
  async ensureCheckBook(): Promise<{ book: Book; aliases: Record<string, string> }> {
    if (this.checkBook && this.checkAliases) return { book: this.checkBook, aliases: this.checkAliases };
    const { engine, book: srcBook, aliases: srcAliases } = this.c.source;
    const b = forkBook(srcBook);
    const seen = new Map(engine.seen);
    const before = b.order.length;
    await engine.bend.book_load(b, join(CORE_DIR, "law_limit_lemmas.bend"), "LL", seen);
    engine.bend.book_valid(b, before);
    this.checkBook = b;
    this.checkAliases = { ...srcAliases, B: "bin", BL: "bin_lemmas", WL: "word_lemmas", LL: "LL" };
    return { book: b, aliases: this.checkAliases };
  }

  /** Verify all emitted helper defs + law_1 + law_2 directly in Bend's typechecker. */
  async verifyLawProofs(
    one: string,
    two: string,
    checkOne: (T: unknown) => string | undefined,
    checkTwo: (T: unknown) => string | undefined,
  ): Promise<string | undefined> {
    const { book: baseBook, aliases } = await this.ensureCheckBook();
    const { bend } = this.c.source;
    const b = forkBook(baseBook);
    const done = b.order.length;
    try {
      const prefix = this.definitionsText();
      if (prefix) bend.parse_book(b, "", `${prefix}\n`, "", aliases);
      const beforeOne = b.order.length;
      bend.parse_book(b, "", `${one}\n`, "", aliases);
      const oneName = b.order[beforeOne]!;
      const beforeTwo = b.order.length;
      bend.parse_book(b, "", `${two}\n`, "", aliases);
      const twoName = b.order[beforeTwo]!;
      bend.book_valid(b, done);
      if (b.hols !== baseBook.hols) return "incomplete law limit proof";
      for (const name of b.order.slice(done)) {
        const d = b.tlds[name];
        if (d?.$ === "Def" && d.u) return `unsafe definition in law limit proof: ${name}`;
      }
      return checkOne(b.tlds[oneName]!.T) ?? checkTwo(b.tlds[twoName]!.T);
    } catch (e) {
      if (e instanceof RangeError) reject(this.c.source.explain(e));
      return this.c.source.explain(e);
    }
  }

  /**
   * Translate a leading added limit claim verbatim from `src/laws.rt` into Bend
   * and synthesize a Bend proof discharging it for every value of the bound types.
   */
  verifyClaim(claim: Claim, vars: ReadonlyMap<string, BoundVar>, params: readonly StaticParam[] = []): { prop: string; proof: string } {
    this.staticParams = params;
    if (claim.op !== "≡") reject(`added law limit must be an equality, got ${claim.op}`);
    const [lhs, rhs] = claim.sides;
    const env = new Map<string, LimVarInfo>();
    for (const [k, v] of vars) env.set(`law.${k}`, this.toLimVar(v.name, v.bendType, v.anttType));
    if (!this.mentionsBound(lhs, env)) reject("added law limit does not mention any bound variable");

    const L = this.translateExpr(lhs, env);
    const R = this.translateExpr(rhs, env);
    if (L.kind !== R.kind) reject(`added law limit type mismatch (${L.kind} vs ${R.kind})`);

    const ty = L.kind === "bool" ? "Bool" : "B.Bin";
    const prop = `{${L.bend} == ${R.bend} : ${ty}}`;

    let proof: string;
    if (L.kind === "bool" && R.bend === "True{}") {
      proof = L.proof ?? "{==}";
    } else if (L.kind === "bin" && L.proof && L.natTerm && R.natTerm && R.binEqNatProof) {
      // L.proof : {L.bend == B.nat_to_bin(L.natTerm) : B.Bin}
      // R.binEqNatProof : {B.nat_to_bin(R.natTerm) == R.bend : B.Bin}
      proof = R.binEqNatProof === "{==}"
        ? L.proof
        : `Equal.trans(B.Bin, ${L.bend}, B.nat_to_bin(${L.natTerm}), ${R.bend}, ${L.proof}, ${R.binEqNatProof})`;
    } else {
      proof = "{==}";
    }
    return { prop, proof };
  }

  /** Discharge the domain inside a quantifier, not as a premise of the outer law.
   * In particular, an existential over all naturals would admit spurious witnesses.
   * Check the exact cap as well as proving that every Bend value satisfies it. */
  scopedBody(claim: Extract<Claim, { binder: unknown }>, bendType: string, params: readonly StaticParam[]): Claim {
    const { name, type } = claim.binder;
    const { body } = claim;
    if (!needsCap(this.c, bendType)) return body;
    const fail = () => reject(`wrong or missing ${bendType} domain for ${name}`);
    if (!("parts" in body) || body.op !== (claim.op === "∃" ? "×" : "→")) return fail();
    const [limit, rest] = body.parts;
    if (limit.op !== "≡") return fail();
    const [lhs, rhs] = limit.sides;
    if (rhs.head !== "true" || rhs.args.length) return fail();
    checkScopedCap(this.c, bendType, name, lhs);
    const { prop, proof } = this.verifyClaim(limit, new Map([[name, { name: "x", bendType, anttType: type }]]), params);
    if (!this.scopedChecks.has(prop)) {
      const id = this.freshName("dom_scoped");
      const binders = params.map((p) => `  for -${p.name}: ${p.type}\n`).join("");
      const args = [...params.map((p) => p.name), "x"].join(", ");
      this.helperBlocks.push(`law ${id}:\n${binders}  for ${this.sharePrefix(bendType)}x: ${bendType}\n  ${prop}\ndef ${id}(${args}):\n  ${proof}`);
      this.scopedChecks.add(prop);
    }
    return rest;
  }

  private toLimVar(bendName: string, bendType: string, anttType: string): LimVarInfo {
    if (bendType === "U32") return { bendName, bendType, anttType, kind: "u32", binExpr: `B.u32_to_bin(${bendName})` };
    if (bendType === "Char") return { bendName, bendType, anttType, kind: "char", binExpr: `B.char_to_bin(${bendName})` };
    if (bendType === "Nat") return { bendName, bendType, anttType, kind: "nat", binExpr: `B.nat_to_bin(${bendName})` };
    if (bendType === "Bool") return { bendName, bendType, anttType, kind: "bool" };
    return { bendName, bendType, anttType, kind: "adt" };
  }

  private mentionsBound(e: Expr, env: ReadonlyMap<string, LimVarInfo>): boolean {
    if (!e.args.length && env.has(e.head)) return true;
    return e.args.some((a) => this.mentionsBound(a, env));
  }

  private sharePrefix(bendType: string): string {
    return isBendData(this.c, bendType) ? "+" : "";
  }

  private freshName(base: string): string {
    let cand = base.replace(/\W/g, "_");
    while (this.emittedNames.has(cand)) cand = `${base.replace(/\W/g, "_")}_${++this.seq}`;
    this.emittedNames.add(cand);
    return cand;
  }

  /** Translate a pure limit expression verbatim into Bend (`B.*` / `Bool.*` / `lim_*`). */
  private translateExpr(
    e: Expr,
    env: ReadonlyMap<string, LimVarInfo>,
    selfCall?: { readonly anttName: string; readonly limName: string; readonly domName: string; readonly kind: "pred" | "len"; readonly fixedIdxArgs?: readonly string[]; readonly recNat?: string },
  ): TranslatedExpr {
    const h = stripSpecs(e.head);
    const xs = e.args;

    if (!xs.length) {
      if (h === "true") return { bend: "True{}", kind: "bool", proof: "{==}" };
      if (h === "false") return { bend: "False{}", kind: "bool" };
      if (/^\d+$/.test(h)) {
        const isSmallNat = BigInt(h) <= 4000n;
        return {
          bend: `B.dec_to_bin("${h}")`,
          kind: "bin",
          ...(isSmallNat ? { natTerm: `${h}n`, binEqNatProof: "{==}" } : {}),
        };
      }
      const v = env.get(h);
      if (!v) reject(`unknown name ${h} in law limit`);
      if (v.kind === "bool") return { bend: v.bendName, kind: "bool" };
      if (v.binExpr) {
        return {
          bend: v.binExpr,
          kind: "bin",
          ...(v.kind === "nat" ? { natTerm: v.bendName, binEqNatProof: "{==}" } : {}),
        };
      }
      reject(`unexpected ADT value ${h} in scalar limit position`);
    }

    if (h === "not" && xs.length === 1) {
      const a = this.translateExpr(xs[0]!, env, selfCall);
      if (a.kind !== "bool") reject("not expects Bool in law limit");
      return { bend: `Bool.not(${a.bend})`, kind: "bool" };
    }

    if ((h === "&&" || h === "||") && xs.length === 2) {
      const a = this.translateExpr(xs[0]!, env, selfCall);
      const b = this.translateExpr(xs[1]!, env, selfCall);
      if (a.kind !== "bool" || b.kind !== "bool") reject(`${h} expects Bool in law limit`);
      const op = h === "&&" ? "Bool.and" : "Bool.or";
      const proof = h === "&&" && a.proof && b.proof
        ? `LL.lim_and_true(${a.bend}, ${b.bend}, ${a.proof}, ${b.proof})`
        : undefined;
      return { bend: `${op}(${a.bend}, ${b.bend})`, kind: "bool", proof };
    }

    if ((h === "+" || h === "-" || h === "*") && xs.length === 2) {
      const a = this.translateExpr(xs[0]!, env, selfCall);
      const b = this.translateExpr(xs[1]!, env, selfCall);
      if (a.kind !== "bin" || b.kind !== "bin") reject(`${h} expects Nat in law limit`);
      const op = h === "+" ? "B.bin_add" : h === "-" ? "B.bin_sub" : "B.bin_mul";
      const natOp = h === "+" ? "Nat.add" : h === "-" ? "Nat.sub" : "Nat.mul";
      const hom = h === "+" ? "BL.bin_add_nat" : h === "-" ? "BL.bin_sub_nat" : "BL.bin_mul_nat";
      let natTerm: string | undefined;
      let binEqNatProof: string | undefined;
      if (a.natTerm && b.natTerm && a.binEqNatProof && b.binEqNatProof) {
        natTerm = `${natOp}(${a.natTerm}, ${b.natTerm})`;
        // Produces proof of `{B.nat_to_bin(natTerm) == op(a.bend, b.bend) : B.Bin}`.
        const p1 = a.binEqNatProof === "{==}" && b.binEqNatProof === "{==}"
          ? `${hom}(${a.natTerm}, ${b.natTerm})`
          : `Equal.trans(B.Bin, B.nat_to_bin(${natTerm}), ${op}(B.nat_to_bin(${a.natTerm}), B.nat_to_bin(${b.natTerm})), ${op}(${a.bend}, ${b.bend}), ${hom}(${a.natTerm}, ${b.natTerm}), Equal.trans(B.Bin, ${op}(B.nat_to_bin(${a.natTerm}), B.nat_to_bin(${b.natTerm})), ${op}(${a.bend}, B.nat_to_bin(${b.natTerm})), ${op}(${a.bend}, ${b.bend}), Equal.cong(B.Bin, B.Bin, z => ${op}(z, B.nat_to_bin(${b.natTerm})), B.nat_to_bin(${a.natTerm}), ${a.bend}, ${a.binEqNatProof}), Equal.cong(B.Bin, B.Bin, z => ${op}(${a.bend}, z), B.nat_to_bin(${b.natTerm}), ${b.bend}, ${b.binEqNatProof})))`;
        binEqNatProof = p1;
      }
      // Special case: `1 + selfLen(...)` inside length helper recursion.
      let proof: string | undefined;
      if (h === "+" && a.bend === 'B.dec_to_bin("1")' && b.proof && b.natTerm) {
        proof = `LL.lim_bin_step(${b.bend}, ${b.natTerm}, ${b.proof})`;
        natTerm = `1n+${b.natTerm}`;
      }
      return { bend: `${op}(${a.bend}, ${b.bend})`, kind: "bin", proof, natTerm, binEqNatProof };
    }

    if ((h === "leb" || h === "ltb" || h === "eqb") && xs.length === 2) {
      const a = this.translateExpr(xs[0]!, env, selfCall);
      const b = this.translateExpr(xs[1]!, env, selfCall);
      if (a.kind !== "bin" || b.kind !== "bin") reject(`${h} expects Nat in law limit`);
      const op = h === "leb" ? "B.bin_is_le" : h === "ltb" ? "B.bin_is_lt" : "B.bin_is_eq";
      let proof: string | undefined;
      if (h === "leb" && !xs[0]!.args.length) {
        const v = env.get(xs[0]!.head);
        if (v?.kind === "u32") proof = `LL.lim_u32_le_max(${v.bendName})`;
        else if (v?.kind === "char") proof = `LL.lim_char_le_max(${v.bendName})`;
      } else if (h === "eqb" && a.proof && a.natTerm && b.natTerm && b.binEqNatProof) {
        const eqProof = b.binEqNatProof === "{==}"
          ? a.proof
          : `Equal.trans(B.Bin, ${a.bend}, B.nat_to_bin(${a.natTerm}), ${b.bend}, ${a.proof}, ${b.binEqNatProof})`;
        proof = `LL.lim_bin_eq_of_eq(${a.bend}, ${b.bend}, ${eqProof})`;
      }
      return { bend: `${op}(${a.bend}, ${b.bend})`, kind: "bool", proof };
    }

    // Call to a verified limit helper (`b2r_word_len`, `b2r_len_*`, `b2r_in_*`).
    if (isLawLimitHelper(h) && this.c.specs.defs.has(h)) {
      const def = this.c.specs.defs.get(h)!;
      const tps = def.typeParams ?? [];
      if (xs.length !== tps.length + def.types.length - 1) reject(`wrong arity for ${h} in law limit`);
      if (tps.some((tp, i) => xs[i]?.head !== tp || xs[i]?.args.length ||
        !this.staticParams.some((p) => p.name === tp && p.type !== "Quant"))) {
        reject(`wrong type argument for ${h} in law limit`);
      }
      const params = tps.length ? this.staticParams : [];
      const staticArgs = params.map((p) => p.name);
      const idxExprs = xs.slice(tps.length, -1);
      const targetExpr = xs[xs.length - 1]!;
      if (targetExpr.args.length) reject(`limit helper ${h} must apply to a variable`);
      const targetVar = env.get(targetExpr.head);
      if (!targetVar || targetVar.kind !== "adt") reject(`limit helper ${h} expects ADT variable, got ${targetExpr.head}`);
      const length = h === "b2r_word_len" || h.startsWith("b2r_len_");
      if (def.types.at(-2) !== targetVar.anttType || def.types.at(-1) !== (length ? "ℕ" : "Bool") ||
          (length && xs.length !== 1)) reject(`law limit signature mismatch for ${h} on ${targetVar.anttType}`);
      if (!this.used.has(h)) cover(this.c.specs.data, def.types.slice(0, -1), def.clauses.map((cl) => cl.patterns), h);

      // Self-recursive call inside the helper currently being emitted.
      if (selfCall && selfCall.anttName === h) {
        // The proof reuses the enclosing indices. The actual call must do so too.
        if (idxExprs.some((arg, i) => arg.args.length || env.get(arg.head)?.bendName !== selfCall.fixedIdxArgs?.[i])) {
          reject(`recursive law limit ${h} changes its index`);
        }
        if (selfCall.kind === "len") {
          const nArg = selfCall.recNat!;
          return {
            bend: `${selfCall.limName}(${nArg}, ${targetVar.bendName})`,
            kind: "bin",
            proof: `${selfCall.domName}(${nArg}, ${targetVar.bendName})`,
            natTerm: nArg,
          };
        }
        const idxArgs = selfCall.recNat ? [selfCall.recNat] : (selfCall.fixedIdxArgs ?? []);
        const allArgs = [...staticArgs, ...idxArgs, targetVar.bendName].join(", ");
        return {
          bend: `${selfCall.limName}(${allArgs})`,
          kind: "bool",
          proof: `${selfCall.domName}(${allArgs})`,
        };
      }

      // Lower any index arguments before the target ADT argument.
      const idxBend: string[] = [];
      const idxTypes: string[] = [];
      for (let i = 0; i < idxExprs.length; i++) {
        const it = def.types[i]!;
        if (it === "Bool") {
          const t = this.translateExpr(idxExprs[i]!, env, selfCall);
          if (t.kind !== "bool") reject(`expected Bool index in ${h}`);
          idxBend.push(t.bend);
          idxTypes.push("Bool");
        } else if (it === "ℕ") {
          const t = this.translateExpr(idxExprs[i]!, env, selfCall);
          if (t.kind !== "bin" || !t.natTerm) reject(`expected Nat index in ${h}`);
          idxBend.push(t.natTerm);
          idxTypes.push("Nat");
        } else {
          reject(`unsupported index type ${it} in ${h}`);
        }
      }

      // Recognize Word(e) or custom Nat-indexed family F(e) for b2r_word_len / b2r_len_* / b2r_in_*.
      const famCall = familyCallOf(targetVar.bendType);
      if (length) {
        const lenArg = famCall?.arg ?? this.wordWidthArg(targetVar.bendType);
        if (!lenArg) reject(`cannot find Nat index for ${targetVar.bendType} in ${h}`);
        const helper = this.ensureNatFamilyHelper(h, famCall?.fn ?? "Word", targetVar.anttType, "len");
        return {
          bend: `${helper.limName}(${lenArg}, ${targetVar.bendName})`,
          kind: "bin",
          proof: `${helper.domName}(${lenArg}, ${targetVar.bendName})`,
          natTerm: lenArg,
        };
      }

      if (famCall && idxExprs.length === 0 && this.isNatFamilyDef(famCall.fn)) {
        const helper = this.ensureNatFamilyHelper(h, famCall.fn, targetVar.anttType, "pred");
        return {
          bend: `${helper.limName}(${famCall.arg}, ${targetVar.bendName})`,
          kind: "bool",
          proof: `${helper.domName}(${famCall.arg}, ${targetVar.bendName})`,
        };
      }

      if (famCall && idxExprs.length === 1 && idxTypes[0] === "Bool" && this.isBoolFamilyDef(famCall.fn)) {
        const helper = this.ensureBoolFamilyHelper(h, famCall.fn, targetVar.anttType);
        return {
          bend: `${helper.limName}(${idxBend[0]!}, ${targetVar.bendName})`,
          kind: "bool",
          proof: `${helper.domName}(${idxBend[0]!}, ${targetVar.bendName})`,
        };
      }

      const helper = this.ensureAdtHelper(h, targetVar.bendType, targetVar.anttType, idxBend, idxTypes, params);
      const callArgs = [...staticArgs, ...idxBend, targetVar.bendName].join(", ");
      return {
        bend: `${helper.limName}(${callArgs})`,
        kind: "bool",
        proof: `${helper.domName}(${callArgs})`,
      };
    }

    reject(`disallowed function ${h} in added law limit`);
  }

  private wordWidthArg(bendType: string): string | undefined {
    const t = bendType.trim();
    if (t === "Word.Nil") return "0n";
    if (t.startsWith("Word.Con<") && t.endsWith(">")) {
      const inner = this.wordWidthArg(t.slice(9, -1));
      if (inner && /^\d+n$/.test(inner)) return `${Number(inner.slice(0, -1)) + 1}n`;
    }
    return undefined;
  }

  private lookupDef(bendName: string): { key: string; def: Extract<Book["tlds"][string], { $: "Def" }> } | undefined {
    const key = this.c.byName.get(bendName) ?? bendName;
    const d = this.c.source.book.tlds[key];
    return d?.$ === "Def" && d.v ? { key, def: d } : undefined;
  }

  private isNatFamilyDef(bendName: string): boolean {
    if (bendName === "Word") return true;
    const found = this.lookupDef(bendName);
    if (!found) return false;
    const sig = this.c.source.signature(found.def.T);
    return sig.params.length === 1 && sig.params[0]!.type === "Nat";
  }

  private isBoolFamilyDef(bendName: string): boolean {
    const found = this.lookupDef(bendName);
    if (!found) return false;
    const sig = this.c.source.signature(found.def.T);
    return sig.params.length === 1 && sig.params[0]!.type === "Bool";
  }

  /** Extract zero/succ branch Bend ADT types of a Nat-indexed family `def F(n: Nat) -> Data`. */
  private natFamilyBranches(bendFn: string): { zeroAdt: string; succAdt: string; zeroBend: string; succBend: string } {
    if (bendFn === "Word") {
      return { zeroAdt: "Word.Nil", succAdt: "Word.Con", zeroBend: "Word.Nil", succBend: "Word.Con<Word(m)>" };
    }
    const found = this.lookupDef(bendFn) ?? reject(`unknown Nat family ${bendFn}`);
    const { bend } = this.c.source;
    const { open } = lawTerms(this.c.source);
    const zeroT = open({ $: "App", f: found.def.v, x: { $: "Ctr", k: "Zero", x: [] } });
    const mVar = { $: "Var", k: "m", i: 0 };
    const succT = open({ $: "App", f: found.def.v, x: { $: "Ctr", k: "Succ", x: [mVar] } });
    if (zeroT.$ !== "ADT" || succT.$ !== "ADT") reject(`family ${bendFn} does not reduce to ADTs`);
    return {
      zeroAdt: zeroT.k,
      succAdt: succT.k,
      zeroBend: this.c.source.show(bend.term_lower(zeroT, 0), []),
      succBend: this.c.source.show(bend.term_lower(succT, 1), ["m"]),
    };
  }

  /** Unwrap a union wrapper clause `h (Wrap v0) = inner_h v0` verbatim from specs/Lib.antt. */
  private unwrapUnionClause(cl: Clause): { ctor: string; binds: string[]; body: Expr; innerHelper?: string } {
    const pat = cl.patterns[cl.patterns.length - 1]!;
    if (cl.body.args.length === 1 && !cl.body.args[0]!.args.length && pat.args.length === 1 && !pat.args[0]!.args.length &&
        cl.body.args[0]!.head === pat.args[0]!.head && isLawLimitHelper(stripSpecs(cl.body.head))) {
      const innerName = stripSpecs(cl.body.head);
      const innerDef = this.c.specs.defs.get(innerName);
      if (innerDef && innerDef.clauses.length === 1) {
        const icl = innerDef.clauses[0]!;
        const ipat = icl.patterns[icl.patterns.length - 1]!;
        return {
          ctor: ipat.head,
          binds: ipat.args.map((a) => a.head),
          body: icl.body,
          innerHelper: innerName,
        };
      }
    }
    return { ctor: pat.head, binds: pat.args.map((a) => a.head), body: cl.body };
  }

  /** Emit verbatim Bend helper + domain proof for `b2r_word_len`, `b2r_len_<F>`, or `b2r_in_<F>` on Nat family `F(n)`. */
  private ensureNatFamilyHelper(
    helperName: string,
    bendFn: string,
    anttType: string,
    kind: "len" | "pred",
  ): EmittedHelper {
    const key = `natfam:${kind}:${helperName}:${bendFn}`;
    const existing = this.helpers.get(key);
    if (existing) return existing;

    const def = this.c.specs.defs.get(helperName) ?? reject(`missing spec def ${helperName}`);
    const limName = this.freshName(`lim_${helperName}`);
    const domName = this.freshName(`dom_${helperName}`);
    const entry: EmittedHelper = { limName, domName, kind, idxArity: 1, targetBend: `${bendFn}(n)` };
    this.helpers.set(key, entry);
    this.used.add(helperName);

    const { zeroAdt, succAdt, zeroBend, succBend } = this.natFamilyBranches(bendFn);
    const { bend, book } = this.c.source;
    const zeroDecl = book.tlds[zeroAdt];
    const succDecl = book.tlds[succAdt];
    if (zeroDecl?.$ !== "ADT" || succDecl?.$ !== "ADT") reject(`invalid Nat family ADTs for ${bendFn}`);
    const zeroCtorNames = new Set(zeroDecl.c.map((c) => c.k));
    const zeroBendCtor = this.c.source.name(zeroDecl.c[0]!.k);
    const succBendCtor = this.c.source.name(succDecl.c[0]!.k);

    const schema = this.c.specs.data.get(anttType);
    if (!schema || schema.size !== 2 || zeroDecl.c.length !== 1 || succDecl.c.length !== 1) {
      reject(`unsupported constructor layout in ${helperName} for ${bendFn}`);
    }
    if (bendFn === "Word") this.c.variants("Word(1n)", anttType);
    const isUnion = schema && [...schema.values()].every((fs) => fs.length === 1 && fs[0] !== "ℕ" && fs[0] !== "Bool" && this.c.specs.data.has(fs[0]!));

    let nilClause: { binds: string[]; body: Expr } | undefined;
    let conClause: { binds: string[]; body: Expr; fieldAnTTs: string[] } | undefined;
    for (const cl of def.clauses) {
      const pat = cl.patterns[cl.patterns.length - 1]!;
      if (!schema.has(pat.head)) reject(`unknown constructor ${pat.head} in ${helperName}`);
      if (isUnion) {
        const un = this.unwrapUnionClause(cl);
        const innerAdt = schema.get(pat.head)?.[0];
        const innerSchema = innerAdt ? this.c.specs.data.get(innerAdt) : undefined;
        const innerCtorName = innerSchema ? [...innerSchema.keys()][0] : undefined;
        if (innerSchema?.size !== 1 || pat.args.length !== 1) reject(`invalid wrapper in ${helperName}`);
        if (un.innerHelper) {
          const inner = this.c.specs.defs.get(un.innerHelper);
          if (!inner || inner.types.length !== 2 || inner.types[0] !== innerAdt ||
              inner.types[1] !== def.types[1] || un.ctor !== innerCtorName) reject(`invalid wrapper helper ${un.innerHelper}`);
          this.used.add(un.innerHelper);
        }
        const innerFields = innerCtorName ? innerSchema!.get(innerCtorName)! : [];
        const isZero = innerFields.every((ft) => ft !== anttType);
        if (isZero) nilClause = { binds: [], body: un.body };
        else conClause = { binds: un.binds, body: un.body, fieldAnTTs: innerFields };
      } else {
        const matchZero = zeroCtorNames.has(pat.head) || [...zeroCtorNames].some((k) => this.c.source.name(k) === pat.head || k.endsWith(`:${pat.head}`));
        if (matchZero) nilClause = { binds: pat.args.map((a) => a.head), body: cl.body };
        else conClause = { binds: pat.args.map((a) => a.head), body: cl.body, fieldAnTTs: schema?.get(pat.head) ?? [] };
      }
    }
    if (!nilClause || !conClause) reject(`incomplete clauses in ${helperName} for ${bendFn}`);

    // Determine live Bend field types for the succ constructor (e.g. Word.Con: bit: Bool, tail: Word(m); Vec.Con: head: U32, tail: Vec(m)).
    const { open, apply } = lawTerms(this.c.source);
    const succT = bendFn === "Word"
      ? open({ $: "ADT", k: "Word.Con", x: [{ $: "App", f: { $: "Ref", k: "Word" }, x: { $: "Var", k: "m", i: 0 } }], r: [] })
      : open({ $: "App", f: this.lookupDef(bendFn)!.def.v, x: { $: "Ctr", k: "Succ", x: [{ $: "Var", k: "m", i: 0 }] } });
    if (succT.$ !== "ADT" || succT.k !== succAdt) reject(`invalid successor type for ${bendFn}`);
    const succFields: { type: string }[] = [];
    let fCur = apply(succDecl.c[0]!.T, succT.x);
    while (fCur.$ === "All") {
      const fTy = this.c.source.show(bend.term_lower(fCur.A, 1), ["m"]);
      if (fCur.q.$ !== "None") succFields.push({ type: fTy });
      fCur = open(fCur.B({ $: "Var", k: fCur.k, i: 1 }));
    }
    if (succFields.length !== conClause.binds.length) reject(`field count mismatch in ${helperName} for ${bendFn}`);

    const selfCall = { anttName: helperName, limName, domName, kind, recNat: "m" };
    const nilRes = this.translateExpr(nilClause.body, new Map(), selfCall);

    const conEnv = new Map<string, LimVarInfo>();
    const conPats: string[] = [];
    for (let i = 0; i < conClause.binds.length; i++) {
      const bn = conClause.binds[i]!;
      const bt = succFields[i]!.type;
      const at = conClause.fieldAnTTs[i] ?? anttType;
      conEnv.set(bn, this.toLimVar(bn, bt, at));
      conPats.push(`${this.sharePrefix(bt)}${bn}`);
    }
    const conRes = this.translateExpr(conClause.body, conEnv, selfCall);

    const retTy = kind === "len" ? "B.Bin" : "Bool";
    const goalTy = kind === "len" ? `{${limName}(n, v) == B.nat_to_bin(n) : B.Bin}` : `{${limName}(n, v) == True{} : Bool}`;
    const nilProof = nilRes.proof ?? "{==}";
    const conProof = conRes.proof ?? "{==}";
    const shV = this.sharePrefix(`${bendFn}(n)`);
    void zeroBend; void succBend;

    this.helperBlocks.push(
      `def ${limName}(n: Nat, v: ${bendFn}(n)) -> ${retTy}:\n` +
      `  match n v:\n` +
      `    case 0n ${zeroBendCtor}{}: ${nilRes.bend}\n` +
      `    case 1n+m ${succBendCtor}{${conPats.join(", ")}}: ${conRes.bend}`,
      `law ${domName}:\n  for +n: Nat\n  for ${shV}v: ${bendFn}(n)\n  ${goalTy}\n` +
      `def ${domName}(n, v):\n` +
      `  match n v:\n` +
      `    case 0n ${zeroBendCtor}{}: ${nilProof}\n` +
      `    case 1n+m ${succBendCtor}{${conPats.join(", ")}}: ${conProof}`,
    );
    return entry;
  }

  /** Emit verbatim Bend helper + domain proof for a Bool-indexed family `F(b)` (e.g. Choice(b)). */
  private ensureBoolFamilyHelper(helperName: string, bendFn: string, anttType: string): EmittedHelper {
    const key = `boolfam:${helperName}:${bendFn}`;
    const existing = this.helpers.get(key);
    if (existing) return existing;

    const def = this.c.specs.defs.get(helperName) ?? reject(`missing spec def ${helperName}`);
    const limName = this.freshName(`lim_${helperName}`);
    const domName = this.freshName(`dom_${helperName}`);
    const entry: EmittedHelper = { limName, domName, kind: "pred", idxArity: 1, targetBend: `${bendFn}(b)` };
    this.helpers.set(key, entry);
    this.used.add(helperName);

    const found = this.lookupDef(bendFn) ?? reject(`unknown Bool family ${bendFn}`);
    const { bend, book } = this.c.source;
    const { open } = lawTerms(this.c.source);
    const branchInfo = (flag: boolean) => {
      const t = open({ $: "App", f: found.def.v, x: { $: "Ctr", k: flag ? "True" : "False", x: [] } });
      if (t.$ !== "ADT") reject(`Bool family ${bendFn} branch is not an ADT`);
      const bt = this.c.source.show(bend.term_lower(t, 0), []);
      return { adtKey: t.k, bendType: bt, targetAnTT: this.c.target(bt) };
    };
    const tBranch = branchInfo(true);
    const fBranch = branchInfo(false);
    const schema = this.c.specs.data.get(anttType);
    const isUnion = schema && [...schema.values()].every((fs) => fs.length === 1 && fs[0] !== "ℕ" && fs[0] !== "Bool" && this.c.specs.data.has(fs[0]!));

    const emitBranch = (flag: boolean, br: { adtKey: string; bendType: string; targetAnTT: string }) => {
      const flagStr = flag ? "true" : "false";
      // Expand either 2-pattern clauses `(true, Ctor ...)` or 1-pattern + `elim (x) [ Ctor ... ↦ ... ]`.
      const rawClauses = def.clauses.filter((cl) => cl.patterns.length === 2 && cl.patterns[0]!.head === flagStr);
      const branchArms: { pat: Expr; body: Expr }[] = [];
      for (const cl of rawClauses) {
        if (cl.body.head === "elim" && cl.body.args.length >= 2 && !cl.patterns[1]!.args.length) {
          for (const arm of cl.body.args.slice(1)) {
            if (arm.head === "arm" && arm.args.length === 2) {
              branchArms.push({ pat: arm.args[0]!, body: arm.args[1]! });
            }
          }
        } else {
          branchArms.push({ pat: cl.patterns[1]!, body: cl.body });
        }
      }
      if (isUnion) {
        const hit = branchArms.find((a) => schema.get(a.pat.head)?.[0] === br.targetAnTT);
        if (!hit) reject(`missing ${flagStr} branch in ${helperName}`);
        const bn = hit.pat.args[0]!.head;
        const env = new Map<string, LimVarInfo>([[bn, this.toLimVar(bn, br.bendType, br.targetAnTT)]]);
        const res = this.translateExpr(hit.body, env);
        return { varName: bn, bend: res.bend, proof: res.proof ?? "{==}" };
      }
      // Flat family (non-union): match constructors directly from the branch ADT declaration.
      const decl = book.tlds[br.adtKey];
      if (decl?.$ !== "ADT") reject(`missing ADT ${br.adtKey} for Bool family ${bendFn}`);
      const clauses: string[] = [];
      const proofs: string[] = [];
      for (const ctor of decl.c) {
        const bendCtor = this.c.source.name(ctor.k);
        const shortCtor = bendCtor.replace(/^[KL]\./, "");
        const hit = branchArms.find((a) => a.pat.head === shortCtor || a.pat.head === `Mk${shortCtor}`);
        if (!hit) reject(`missing ${flagStr}/${shortCtor} branch in ${helperName}`);
        const sig = this.c.source.signature(ctor.T);
        const liveFs = sig.params.slice(decl.n).filter((f) => !f.erased && !f.proof);
        const anttFs = schema?.get(hit.pat.head) ?? [];
        const binds = hit.pat.args.map((a) => a.head);
        const env = new Map<string, LimVarInfo>();
        const pats: string[] = [];
        for (let i = 0; i < liveFs.length; i++) {
          const bn = binds[i]!;
          env.set(bn, this.toLimVar(bn, liveFs[i]!.type, anttFs[i] ?? "ℕ"));
          pats.push(`${this.sharePrefix(liveFs[i]!.type)}${bn}`);
        }
        const res = this.translateExpr(hit.body, env);
        clauses.push(`      case ${bendCtor}{${pats.join(", ")}}: ${res.bend}`);
        proofs.push(`      case ${bendCtor}{${pats.join(", ")}}: ${res.proof ?? "{==}"}`);
      }
      return {
        varName: "x",
        bend: `\n    match x:\n${clauses.join("\n")}`,
        proof: `\n    match x:\n${proofs.join("\n")}`,
      };
    };

    const tb = emitBranch(true, tBranch);
    const fb = emitBranch(false, fBranch);
    const shX = this.sharePrefix(`${bendFn}(b)`);
    this.helperBlocks.push(
      `def ${limName}(b: Bool, x: ${bendFn}(b)) -> Bool:\n` +
      `  match b x:\n` +
      `    case True{} ${tb.varName}: ${tb.bend}\n` +
      `    case False{} ${fb.varName}: ${fb.bend}`,
      `law ${domName}:\n  for +b: Bool\n  for ${shX}x: ${bendFn}(b)\n  {${limName}(b, x) == True{} : Bool}\n` +
      `def ${domName}(b, x):\n` +
      `  match b x:\n` +
      `    case True{} ${tb.varName}: ${tb.proof}\n` +
      `    case False{} ${fb.varName}: ${fb.proof}`,
    );
    return entry;
  }

  /** Detect whether `helperName` is part of a 2-node mutually recursive limit helper cycle (e.g. Expr / ListExpr). */
  private mutualPartner(helperName: string): string | undefined {
    const def = this.c.specs.defs.get(helperName);
    if (!def || def.types.length !== 2) return undefined;
    const callees = new Set<string>();
    for (const cl of def.clauses) collectExprHeads(cl.body, callees);
    for (const other of callees) {
      if (other === helperName || !isLawLimitHelper(other)) continue;
      const odef = this.c.specs.defs.get(other);
      if (!odef || odef.types.length !== 2) continue;
      const back = new Set<string>();
      for (const cl of odef.clauses) collectExprHeads(cl.body, back);
      if (back.has(helperName)) return other;
    }
    return undefined;
  }

  private hasSelfCall(def: Definition): boolean {
    const refs = new Set<string>();
    for (const cl of def.clauses) collectExprHeads(cl.body, refs);
    return refs.has(def.name);
  }

  /** Replace free occurrences of index arguments in a Bend type with synthetic parameter names `i0, i1, ...`. */
  private abstractBendType(bendType: string, idxActuals: readonly string[], idxNames: readonly string[]): string {
    let out = bendType;
    // Replace longest expressions first so e.g. `Nat.add(n, m)` is replaced before `n` or `m`.
    const pairs = idxActuals.map((actual, i) => [actual, idxNames[i]!] as const)
      .sort((a, b) => b[0].length - a[0].length);
    for (const [actual, param] of pairs) {
      if (/^[A-Za-z_]\w*$/.test(actual)) {
        out = out.replace(new RegExp(`\\b${actual}\\b`, "g"), param);
      } else {
        out = out.replaceAll(actual, param);
      }
    }
    return out;
  }

  /** Emit verbatim Bend helper + domain proof for a general ADT `b2r_in_<Adt>(idx..., x)`. */
  private ensureAdtHelper(
    helperName: string,
    concreteBendType: string,
    anttType: string,
    idxActuals: readonly string[],
    idxTypes: readonly string[],
    params: readonly StaticParam[],
  ): EmittedHelper {
    const idxNames = idxTypes.map((_, i) => `i${i}`);
    const absBendType = idxActuals.length
      ? this.abstractBendType(concreteBendType, idxActuals, idxNames)
      : concreteBendType;
    const key = adtHelperKey(helperName, absBendType, params);
    const existing = this.helpers.get(key);
    if (existing) return existing;

    // Handle 2-node mutual recursion (e.g. b2r_in_Expr <-> b2r_in_ListExpr) by inlining the non-self-recursive partner.
    const partner = this.mutualPartner(helperName);
    if (partner && idxTypes.length === 0) {
      return this.ensureMutualAdtHelpers(helperName, partner, absBendType, anttType, params);
    }

    const def = this.c.specs.defs.get(helperName) ?? reject(`missing spec def ${helperName}`);
    const limName = this.freshName(`lim_${helperName}`);
    const domName = this.freshName(`dom_${helperName}`);
    const entry: EmittedHelper = { limName, domName, kind: "pred", idxArity: idxTypes.length, targetBend: absBendType };
    this.helpers.set(key, entry);
    this.used.add(helperName);

    const variants = this.adtVariants(absBendType, anttType, idxNames, idxTypes);
    const variantByTag = new Map(variants.map((v) => [v.tag, v]));
    const schema = this.c.specs.data.get(typeHead(anttType)) ?? reject(`unknown datatype ${anttType}`);
    const selfCall = { anttName: helperName, limName, domName, kind: "pred" as const, fixedIdxArgs: idxNames };

    const fnClauses: string[] = [];
    const domClauses: string[] = [];
    for (const cl of def.clauses) {
      if (cl.patterns.length !== idxTypes.length + 1) reject(`arity mismatch in ${helperName}`);
      const pat = cl.patterns[idxTypes.length]!;
      const v = variantByTag.get(pat.head) ?? reject(`unknown constructor ${pat.head} in ${helperName}`);
      const liveFs = v.fields.filter((f) => !f.erased && !f.proof);
      const anttFs = schema.get(pat.head) ?? [];
      if (pat.args.length !== liveFs.length) reject(`constructor arity mismatch for ${pat.head} in ${helperName}`);

      const env = new Map<string, LimVarInfo>();
      for (let i = 0; i < idxTypes.length; i++) {
        const ip = cl.patterns[i]!.head;
        env.set(ip, this.toLimVar(idxNames[i]!, idxTypes[i]!, idxTypes[i] === "Bool" ? "Bool" : "ℕ"));
      }
      // Map Bend field names to pattern variable names so dependent fields (e.g. Sized{n, Word(n)}) use the exact bound name.
      const fieldRename = new Map<string, string>();
      const bendPats: string[] = [];
      for (let i = 0; i < liveFs.length; i++) {
        const bn = pat.args[i]!.head;
        let fType = liveFs[i]!.type;
        for (const [oldN, newN] of fieldRename) fType = fType.replace(new RegExp(`\\b${oldN}\\b`, "g"), newN);
        fieldRename.set(liveFs[i]!.name, bn);
        if (anttType === "Text" && pat.head === "SCon" && i === 0) {
          bendPats.push(`Chr{+${bn}}`);
          env.set(bn, this.toLimVar(bn, "U32", "ℕ"));
        } else {
          bendPats.push(`${this.sharePrefix(fType)}${bn}`);
          env.set(bn, this.toLimVar(bn, fType, params.length ? this.c.target(fType) : anttFs[i] ?? "ℕ"));
        }
      }
      const res = this.translateExpr(cl.body, env, selfCall);
      if (res.kind !== "bool") reject(`${helperName} clause must return Bool`);
      fnClauses.push(`    case ${this.c.source.name(v.key)}{${bendPats.join(", ")}}: ${res.bend}`);
      domClauses.push(`    case ${this.c.source.name(v.key)}{${bendPats.join(", ")}}: ${res.proof ?? "{==}"}`);
    }

    const idxParamsDef = [...params.map((p) => `-${p.name}: ${p.type}`), ...idxTypes.map((t, i) => `+${idxNames[i]}: ${t}`)];
    const idxParamsLaw = idxParamsDef.map((p) => `  for ${p}\n`).join("");
    const shX = this.sharePrefix(absBendType);
    const defParams = [...idxParamsDef, `x: ${absBendType}`].join(", ");
    const callArgs = [...params.map((p) => p.name), ...idxNames, "x"].join(", ");

    this.helperBlocks.push(
      `def ${limName}(${defParams}) -> Bool:\n  match x:\n${fnClauses.join("\n")}`,
      `law ${domName}:\n${idxParamsLaw}  for ${shX}x: ${absBendType}\n  {${limName}(${callArgs}) == True{} : Bool}\n` +
      `def ${domName}(${callArgs}):\n  match x:\n${domClauses.join("\n")}`,
    );
    return entry;
  }

  /** Handle 2-node mutually recursive ADT limit helpers (e.g. b2r_in_Expr <-> b2r_in_ListExpr) by inlining the non-self-recursive one. */
  private ensureMutualAdtHelpers(
    requested: string,
    partner: string,
    reqBendType: string,
    reqAnttType: string,
    params: readonly StaticParam[],
  ): EmittedHelper {
    const defA = this.c.specs.defs.get(requested)!;
    const defB = this.c.specs.defs.get(partner)!;
    const selfA = this.hasSelfCall(defA);
    const selfB = this.hasSelfCall(defB);
    // Q has no self-loop; P has the self-loop (e.g. Q = b2r_in_Expr, P = b2r_in_ListExpr).
    const qAntt = !selfA ? requested : !selfB ? partner : reject(`both ${requested} and ${partner} are self-recursive`);
    const pAntt = qAntt === requested ? partner : requested;
    const qDef = this.c.specs.defs.get(qAntt)!;
    const pDef = this.c.specs.defs.get(pAntt)!;
    const qAnttTy = qDef.types[0]!;
    const pAnttTy = pDef.types[0]!;

    // Discover both Bend types from the requested type's variants.
    let qBendTy: string;
    let pBendTy: string;
    if (requested === qAntt) {
      qBendTy = reqBendType;
      const vs = this.adtVariants(qBendTy, qAnttTy, [], []);
      const found = vs.flatMap((v) => v.fields).find((f) => !f.erased && !f.proof && this.c.target(f.type) === pAnttTy);
      if (!found) reject(`cannot infer Bend type for mutual partner ${pAnttTy}`);
      pBendTy = found.type;
    } else {
      pBendTy = reqBendType;
      const vs = this.adtVariants(pBendTy, pAnttTy, [], []);
      const found = vs.flatMap((v) => v.fields).find((f) => !f.erased && !f.proof && this.c.target(f.type) === qAnttTy);
      if (!found) reject(`cannot infer Bend type for mutual partner ${qAnttTy}`);
      qBendTy = found.type;
    }

    const pKey = adtHelperKey(pAntt, pBendTy, pDef.typeParams?.length ? params : []);
    const qKey = adtHelperKey(qAntt, qBendTy, qDef.typeParams?.length ? params : []);
    const limP = this.freshName(`lim_${pAntt}`);
    const domP = this.freshName(`dom_${pAntt}`);
    const limQ = this.freshName(`lim_${qAntt}`);
    const domQ = this.freshName(`dom_${qAntt}`);
    const entryP: EmittedHelper = { limName: limP, domName: domP, kind: "pred", idxArity: 0, targetBend: pBendTy };
    const entryQ: EmittedHelper = { limName: limQ, domName: domQ, kind: "pred", idxArity: 0, targetBend: qBendTy };
    this.helpers.set(pKey, entryP);
    this.helpers.set(qKey, entryQ);
    this.used.add(pAntt);
    this.used.add(qAntt);

    const pVars = this.adtVariants(pBendTy, pAnttTy, [], []);
    const qVars = this.adtVariants(qBendTy, qAnttTy, [], []);
    const pVarByTag = new Map(pVars.map((v) => [v.tag, v]));
    const qVarByTag = new Map(qVars.map((v) => [v.tag, v]));
    const pSchema = this.c.specs.data.get(pAnttTy)!;
    const qSchema = this.c.specs.data.get(qAnttTy)!;
    const selfP = { anttName: pAntt, limName: limP, domName: domP, kind: "pred" as const, fixedIdxArgs: [] };

    // Inline Q's verbatim equations into P's constructors that hold a Q field!
    const pFnClauses: string[] = [];
    const pDomClauses: string[] = [];

    const expandQCall = (
      qVarExpr: Expr,
      qClause: Clause,
      prefix: string,
    ): { pat: string; body: Expr; envEntries: [string, LimVarInfo][] } => {
      const qPat = qClause.patterns[0]!;
      const qv = qVarByTag.get(qPat.head) ?? reject(`unknown ctor ${qPat.head} in ${qAntt}`);
      const qLive = qv.fields.filter((f) => !f.erased && !f.proof);
      const qAnTTs = qSchema.get(qPat.head) ?? [];
      const rename = new Map<string, string>();
      const envEntries: [string, LimVarInfo][] = [];
      const pats: string[] = [];
      for (let j = 0; j < qLive.length; j++) {
        const oldBn = qPat.args[j]!.head;
        const freshBn = `${prefix}_${j}`;
        rename.set(oldBn, freshBn);
        pats.push(`${this.sharePrefix(qLive[j]!.type)}${freshBn}`);
        envEntries.push([freshBn, this.toLimVar(freshBn, qLive[j]!.type, qAnTTs[j] ?? "ℕ")]);
      }
      const substExpr = (e: Expr): Expr => {
        if (!e.args.length && rename.has(e.head)) return { head: rename.get(e.head)!, args: [] };
        return { head: e.head, args: e.args.map(substExpr) };
      };
      void qVarExpr;
      return { pat: `${this.c.source.name(qv.key)}{${pats.join(", ")}}`, body: substExpr(qClause.body), envEntries };
    };

    const replaceQCalls = (e: Expr, replacements: ReadonlyMap<string, Expr>): Expr => {
      if (stripSpecs(e.head) === qAntt && e.args.length === 1 && !e.args[0]!.args.length && replacements.has(e.args[0]!.head)) {
        return replacements.get(e.args[0]!.head)!;
      }
      return { head: e.head, args: e.args.map((a) => replaceQCalls(a, replacements)) };
    };

    for (const pcl of pDef.clauses) {
      const pPat = pcl.patterns[0]!;
      const pv = pVarByTag.get(pPat.head) ?? reject(`unknown ctor ${pPat.head} in ${pAntt}`);
      const pLive = pv.fields.filter((f) => !f.erased && !f.proof);
      const pAnTTs = pSchema.get(pPat.head) ?? [];
      const qFieldIndices = pAnTTs.flatMap((t, i) => (t === qAnttTy ? [i] : []));

      const emitExpanded = (idx: number, pats: string[], env: Map<string, LimVarInfo>, reps: Map<string, Expr>) => {
        if (idx === pLive.length) {
          const expandedBody = replaceQCalls(pcl.body, reps);
          const res = this.translateExpr(expandedBody, env, selfP);
          pFnClauses.push(`    case ${this.c.source.name(pv.key)}{${pats.join(", ")}}: ${res.bend}`);
          pDomClauses.push(`    case ${this.c.source.name(pv.key)}{${pats.join(", ")}}: ${res.proof ?? "{==}"}`);
          return;
        }
        const bn = pPat.args[idx]!.head;
        if (qFieldIndices.includes(idx)) {
          for (const qcl of qDef.clauses) {
            const ex = expandQCall({ head: bn, args: [] }, qcl, `${bn}_q`);
            const nextEnv = new Map(env);
            for (const [k, v] of ex.envEntries) nextEnv.set(k, v);
            const nextReps = new Map(reps);
            nextReps.set(bn, ex.body);
            emitExpanded(idx + 1, [...pats, ex.pat], nextEnv, nextReps);
          }
        } else {
          const nextEnv = new Map(env);
          nextEnv.set(bn, this.toLimVar(bn, pLive[idx]!.type, pAnTTs[idx] ?? "ℕ"));
          emitExpanded(idx + 1, [...pats, `${this.sharePrefix(pLive[idx]!.type)}${bn}`], nextEnv, reps);
        }
      };
      emitExpanded(0, [], new Map(), new Map());
    }

    const shP = this.sharePrefix(pBendTy);
    this.helperBlocks.push(
      `def ${limP}(x: ${pBendTy}) -> Bool:\n  match x:\n${pFnClauses.join("\n")}`,
      `law ${domP}:\n  for ${shP}x: ${pBendTy}\n  {${limP}(x) == True{} : Bool}\n` +
      `def ${domP}(x):\n  match x:\n${pDomClauses.join("\n")}`,
    );

    // Now emit Q non-recursively calling P!
    const qFnClauses: string[] = [];
    const qDomClauses: string[] = [];
    for (const qcl of qDef.clauses) {
      const qPat = qcl.patterns[0]!;
      const qv = qVarByTag.get(qPat.head)!;
      const qLive = qv.fields.filter((f) => !f.erased && !f.proof);
      const qAnTTs = qSchema.get(qPat.head) ?? [];
      const env = new Map<string, LimVarInfo>();
      const pats: string[] = [];
      for (let i = 0; i < qLive.length; i++) {
        const bn = qPat.args[i]!.head;
        env.set(bn, this.toLimVar(bn, qLive[i]!.type, qAnTTs[i] ?? "ℕ"));
        pats.push(`${this.sharePrefix(qLive[i]!.type)}${bn}`);
      }
      const res = this.translateExpr(qcl.body, env);
      qFnClauses.push(`    case ${this.c.source.name(qv.key)}{${pats.join(", ")}}: ${res.bend}`);
      qDomClauses.push(`    case ${this.c.source.name(qv.key)}{${pats.join(", ")}}: ${res.proof ?? "{==}"}`);
    }
    const shQ = this.sharePrefix(qBendTy);
    this.helperBlocks.push(
      `def ${limQ}(x: ${qBendTy}) -> Bool:\n  match x:\n${qFnClauses.join("\n")}`,
      `law ${domQ}:\n  for ${shQ}x: ${qBendTy}\n  {${limQ}(x) == True{} : Bool}\n` +
      `def ${domQ}(x):\n  match x:\n${qDomClauses.join("\n")}`,
    );

    return requested === pAntt ? entryP : entryQ;
  }

  /** Get variants of `bendType` even when `bendType` has free index variables `idxNames` (e.g. `List<&2, Word(i0)>`). */
  private adtVariants(bendType: string, anttType: string, idxNames: readonly string[], idxTypes: readonly string[]) {
    if (!idxNames.length) return this.c.variants(bendType, anttType);
    const { bend, book } = this.c.source;
    const { open, binder, apply } = lawTerms(this.c.source);
    const vars = idxNames.map((k, i) => ({ $: "Var", k, i }));
    const lawSrc = [
      "law _lim_probe:",
      ...idxNames.map((k, i) => `  for ${k}: ${idxTypes[i]!}`),
      `  for _x: ${bendType}`,
      "  {True{} == True{} : Bool}",
      "",
    ].join("\n");
    const t = binder(this.c.source.states(lawSrc, vars));
    const adtTerm = open(t.A);
    if (adtTerm.$ !== "ADT") reject(`cannot inspect indexed ADT ${bendType}`);
    const decl = book.tlds[adtTerm.k];
    if (decl?.$ !== "ADT") reject(`missing ADT decl for ${adtTerm.k}`);
    const schema = this.c.specs.data.get(anttType)!;
    const tags = [...schema.keys()];
    return decl.c.map((ctor, ci) => {
      const fields: { name: string; type: string; erased: boolean; proof: boolean }[] = [];
      const scopeNames = [...idxNames];
      let f = apply(ctor.T, adtTerm.x);
      while (f.$ === "All") {
        const fTy = this.c.source.show(bend.term_lower(f.A, scopeNames.length), scopeNames);
        const fa = open(f.A);
        const erased = f.q.$ === "None";
        const proof = fa.$ === "Eql" || fa.$ === "Typ" || fa.$ === "Qnt";
        fields.push({ name: f.k, type: fTy, erased, proof });
        const i = scopeNames.push(f.k) - 1;
        f = open(f.B({ $: "Var", k: f.k, i }));
      }
      return { key: ctor.k, tag: tags[ci]!, fields };
    });
  }
}
