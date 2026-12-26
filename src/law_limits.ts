import { components } from "./graph.ts";
import { instantiateType, typeMap, typeVarsInType, type IrAdt, type IrDef, type IrExpr, type IrPattern, type IrLimit, type IrType } from "./ir.ts";
import type { LoadedBendBundle, LTerm } from "./loader.ts";
import { mentions } from "./mentions.ts";
import { Names } from "./names.ts";
import { freeVariables, isStatic, mentions as mentionsLevel, type StructuralTypes, telescope, unapply } from "./structural.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

const U32_MAX: IrExpr = { kind: "U32Lit", value: 0xffffffff };
const TRUE: IrExpr = { kind: "BoolLit", value: true };
const FALSE: IrExpr = { kind: "BoolLit", value: false };
const ZERO: IrExpr = { kind: "NatLit", value: 0n };
const ONE: IrExpr = { kind: "NatLit", value: 1n };

const u32Limit = (x: IrExpr): IrExpr => ({ kind: "Prim", op: "U32.is_le", args: [x, U32_MAX] });
const natEq = (a: IrExpr, b: IrExpr): IrExpr => ({ kind: "Prim", op: "Nat.is_eq", args: [a, b] });
const andAll = (xs: readonly IrExpr[]): IrExpr =>
  xs.length === 0 ? TRUE : xs.reduceRight((rest, part) => ({ kind: "Prim", op: "Bool.and", args: [part, rest] }));

type LowerIndex = (term: LTerm, localEnv: ReadonlyMap<number, IrExpr>, expectedType?: IrType) => IrExpr | undefined;

interface Abstracted {
  readonly term: LTerm;
  readonly indices: readonly { readonly level: number; readonly type: IrType; readonly actual: LTerm }[];
}

interface PendingDef {
  readonly key: string;
  readonly baseName: string;
  readonly placeholder: string;
  readonly params: { name: string; rustName: string; quant: "Many"; type: IrType }[];
  readonly returnType: IrType;
  body: IrExpr;
  readonly calls: Set<string>;
  readonly recursive: boolean;
  readonly isLength: boolean;
  readonly checksIndex?: string;
}

type RecBranch = number | { readonly wrapAdt: IrAdt; readonly wrapRecField: ReadonlyMap<string, number> };

interface NatIndexedShape {
  readonly adt: IrAdt;
  readonly indexPos?: number;
  readonly nilCtors: ReadonlySet<string>;
  readonly conRecField: ReadonlyMap<string, RecBranch>;
}

/**
 * Derive exact AnTT domain limits for law binders of type U32, Char, Word(n),
 * sized families / indexed ADTs, and any records, constructors, lists, trees,
 * arrays, options, pairs or strings containing them at any depth.
 */
export class LawLimitBuilder {
  private readonly defs = new Map<string, PendingDef>();
  private readonly pendingByPlaceholder = new Map<string, PendingDef>();
  private readonly lengthDefs = new Map<string, PendingDef>();
  private readonly natIndexedCache = new Map<string, NatIndexedShape | null>();
  private readonly activePayloadFamily = new Map<string, string>();
  private readonly activePayloadFamilyNames = new Set<string>();
  private nextId = 0;

  constructor(
    private readonly bundle: LoadedBendBundle,
    private readonly structural: StructuralTypes,
  ) {}

  /** Build top-level limit propositions for one law binder. */
  binderLimits(
    bendType: LTerm,
    varName: string,
    irType: IrType,
    lowerIndex: LowerIndex,
    ctx: string,
  ): IrLimit[] {
    const val: IrExpr = { kind: "Var", name: varName };
    const norm = this.structural.normalize(bendType);

    if (irType.kind === "U32" || irType.kind === "Char") {
      return [{ kind: "Eq", lhs: u32Limit(val), rhs: TRUE, eqType: { kind: "Bool" } }];
    }
    if (irType.kind !== "Adt") return [];

    // Direct Word(n) / Word.Nil / Word.Con<p> or Nat-indexed family / indexed ADT
    const word = this.wordLengthTerm(norm);
    if (word) {
      const lenExpr = lowerIndex(word, new Map());
      if (!lenExpr) return [];
      const lenFn = this.ensureWordLength(irType.name);
      return [{ kind: "Eq", lhs: { kind: "Call", fn: lenFn.placeholder, args: [val] }, rhs: lenExpr, eqType: { kind: "Nat" } }];
    }

    const fam = this.familyNatShape(norm, irType.name, ctx);
    if (fam) {
      const lenExpr = lowerIndex(fam.lenTerm, new Map());
      if (!lenExpr) return [];
      const lenFn = this.ensureNatLength(fam.shape, `b2r_len_${irType.name}`);
      const out: IrLimit[] = [
        { kind: "Eq", lhs: { kind: "Call", fn: lenFn.placeholder, args: [val] }, rhs: lenExpr, eqType: { kind: "Nat" } },
      ];
      const payload = this.ensureFamilyPayloads(fam, irType.name, ctx);
      if (payload) {
        out.push({ kind: "Eq", lhs: { kind: "Call", fn: payload.placeholder, args: [val] }, rhs: TRUE, eqType: { kind: "Bool" } });
      }
      return out;
    }

    const idxAdt = this.natIndexedAdtShape(norm, irType.name);
    if (idxAdt) {
      const lenExpr = lowerIndex(idxAdt.lenTerm, new Map());
      if (!lenExpr) return [];
      const lenFn = this.ensureNatLength(idxAdt.shape, `b2r_len_${irType.name}`);
      const out: IrLimit[] = [
        { kind: "Eq", lhs: { kind: "Call", fn: lenFn.placeholder, args: [val] }, rhs: lenExpr, eqType: { kind: "Nat" } },
      ];
      const payload = this.ensureAdtPredicate(norm, irType, new Map(), lowerIndex, ctx, true, val);
      if (payload) out.push({ kind: "Eq", lhs: payload, rhs: TRUE, eqType: { kind: "Bool" } });
      return out;
    }

    const expr = this.limitExpr(norm, val, irType, new Map(), lowerIndex, ctx);
    if (!expr || (expr.kind === "BoolLit" && expr.value)) return [];
    return [{ kind: "Eq", lhs: expr, rhs: TRUE, eqType: { kind: "Bool" } }];
  }

  /** Only index checks reachable from this binder count. A payload cap is not a length check. */
  checkedIndices(limits: readonly IrLimit[]): ReadonlySet<string> {
    const checked = new Set<string>();
    const seen = new Set<string>();
    const visit = (expr: IrExpr): boolean => {
      if (expr.kind !== "Call" || seen.has(expr.fn)) return false;
      seen.add(expr.fn);
      const helper = this.pendingByPlaceholder.get(expr.fn);
      if (helper?.checksIndex) checked.add(helper.checksIndex);
      if (helper) mentions(helper.body, visit);
      return false;
    };
    for (const limit of limits) if (limit.kind === "Eq") mentions(limit.lhs, visit);
    return checked;
  }

  /** Prune trivial helpers, assign non-colliding AnTT names, and simplify all laws. */
  finalize(
    laws: readonly { limits?: IrLimit[] }[],
    specs: Names,
    reserved: Iterable<string>,
  ): { readonly defs: IrDef[]; readonly byName: Map<string, IrDef> } {
    // Reachability: a helper is non-trivial iff it is a length fn, or contains
    // a primitive other than Bool.and, or BoolLit(false), or calls a non-trivial helper.
    const nonTrivial = new Set<string>();
    const hasSubstance = (e: IrExpr): boolean => {
      switch (e.kind) {
        case "BoolLit": return !e.value;
        case "Prim": return e.op !== "Bool.and" || e.args.some(hasSubstance);
        case "Call": return nonTrivial.has(e.fn) || e.args.some(hasSubstance);
        case "Match": return hasSubstance(e.scrutinee) || e.arms.some((a) => hasSubstance(a.body));
        case "If": return hasSubstance(e.cond) || hasSubstance(e.thenBranch) || hasSubstance(e.elseBranch);
        case "Let": return e.bindings.some((b) => hasSubstance(b.value)) || hasSubstance(e.body);
        case "Ctor": return e.args.some(hasSubstance);
        default: return false;
      }
    };
    for (const d of this.pendingByPlaceholder.values()) {
      if (d.isLength) nonTrivial.add(d.placeholder);
    }
    for (let before = -1; before !== nonTrivial.size;) {
      before = nonTrivial.size;
      for (const d of this.pendingByPlaceholder.values()) {
        if (!nonTrivial.has(d.placeholder) && hasSubstance(d.body)) nonTrivial.add(d.placeholder);
      }
    }

    // Simplify bodies by replacing trivial helper calls with true.
    const simplify = (e: IrExpr): IrExpr => {
      switch (e.kind) {
        case "Call":
          if (this.pendingByPlaceholder.has(e.fn) && !nonTrivial.has(e.fn)) return TRUE;
          return { ...e, args: e.args.map(simplify) };
        case "Prim": {
          const args = e.args.map(simplify);
          if (e.op === "Bool.and" && args.length === 2) {
            if (args[0]!.kind === "BoolLit" && args[0]!.value) return args[1]!;
            if (args[1]!.kind === "BoolLit" && args[1]!.value) return args[0]!;
            if ((args[0]!.kind === "BoolLit" && !args[0]!.value) || (args[1]!.kind === "BoolLit" && !args[1]!.value)) return FALSE;
          }
          return { ...e, args };
        }
        case "Match":
          return { ...e, scrutinee: simplify(e.scrutinee), arms: e.arms.map((a) => ({ ...a, body: simplify(a.body) })) };
        default:
          return e;
      }
    };

    const simplifyProp = (p: IrLimit): IrLimit | null => {
      const lhs = simplify(p.lhs);
      const rhs = simplify(p.rhs);
      if (lhs.kind === "BoolLit" && lhs.value && rhs.kind === "BoolLit" && rhs.value && !p.differs) return null;
      return { ...p, lhs, rhs };
    };

    // Keep only helpers reachable from the surviving law limits.
    const used = new Set<string>();
    const markExpr = (e: IrExpr): void => {
      switch (e.kind) {
        case "Call":
          if (nonTrivial.has(e.fn) && !used.has(e.fn)) {
            used.add(e.fn);
            const d = this.pendingByPlaceholder.get(e.fn);
            if (d) {
              d.body = simplify(d.body);
              markExpr(d.body);
            }
          }
          e.args.forEach(markExpr);
          return;
        case "Prim":
        case "Ctor":
          e.args.forEach(markExpr);
          return;
        case "Match":
          markExpr(e.scrutinee);
          e.arms.forEach((a) => markExpr(a.body));
          return;
        case "If":
          markExpr(e.cond);
          markExpr(e.thenBranch);
          markExpr(e.elseBranch);
          return;
        case "Let":
          e.bindings.forEach((b) => markExpr(b.value));
          markExpr(e.body);
          return;
      }
    };
    const markProp = (p: IrLimit): void => {
      markExpr(p.lhs);
      markExpr(p.rhs);
    };

    for (const law of laws) {
      if (!law.limits?.length) continue;
      const keptLimits = law.limits.map(simplifyProp).filter((p): p is IrLimit => p !== null);
      if (keptLimits.length > 0) {
        law.limits = keptLimits;
        keptLimits.forEach(markProp);
      } else {
        delete law.limits;
      }
    }

    const kept = [...this.pendingByPlaceholder.values()].filter((d) => used.has(d.placeholder));
    if (kept.length === 0) return { defs: [], byName: new Map() };

    // A Bend function may have the helper's printed name as its source key.
    // Use a space, which no source identifier contains, for the private IR key.
    const named = kept.map((d) => {
      const anttName = specs.claim(d.baseName);
      const vars = new Set<string>();
      for (const p of d.params) typeVarsInType(p.type, vars);
      return { d, anttName, shortName: `${anttName} limit`, typeParams: [...vars] };
    });
    const rename = new Map(named.map((entry) => [entry.d.placeholder, entry]));

    // Reserve all taken names (including newly claimed limit def names) before
    // renaming local pattern/parameter variables so scoped() in checker/antt.ts
    // never sees a local variable shadowing a top-level name.
    const allTaken = new Set<string>([...specs.taken, ...reserved]);
    const rewriteExpr = (e: IrExpr, varMap: ReadonlyMap<string, string>): IrExpr => {
      switch (e.kind) {
        case "Var": return { kind: "Var", name: varMap.get(e.name) ?? e.name };
        case "Call": {
          const target = rename.get(e.fn);
          const args = e.args.map((a) => rewriteExpr(a, varMap));
          if (!target) return { ...e, args };
          const typeArgs = target.typeParams.map((name): IrType => ({ kind: "TypeVar", name }));
          return { ...e, fn: target.shortName, ...(typeArgs.length && { typeArgs }), args };
        }
        case "Prim": return { ...e, args: e.args.map((a) => rewriteExpr(a, varMap)) };
        case "Ctor": return { ...e, args: e.args.map((a) => rewriteExpr(a, varMap)) };
        case "Match": {
          const scrutinee = rewriteExpr(e.scrutinee, varMap);
          const arms = e.arms.map((arm) => {
            const inner = new Map(varMap);
            const scope = new Names([...allTaken, ...inner.values()]);
            let pattern: IrPattern = arm.pattern;
            if (arm.pattern.kind === "Ctor") {
              const binds = arm.pattern.binds.map((b, idx) => {
                const fresh = scope.claim(`v${idx}`);
                inner.set(b, fresh);
                return fresh;
              });
              pattern = { ...arm.pattern, binds };
            } else if (arm.pattern.kind === "NatSucc") {
              const fresh = scope.claim("p");
              inner.set(arm.pattern.bind, fresh);
              pattern = { kind: "NatSucc", bind: fresh };
            } else if (arm.pattern.kind === "Wildcard" && arm.pattern.bind) {
              const fresh = scope.claim("w");
              inner.set(arm.pattern.bind, fresh);
              pattern = { kind: "Wildcard", bind: fresh };
            }
            return { pattern, body: rewriteExpr(arm.body, inner) };
          });
          return { kind: "Match", scrutinee, arms };
        }
        default: return e;
      }
    };
    const rewriteProp = (p: IrLimit): IrLimit => {
      return { ...p, lhs: rewriteExpr(p.lhs, new Map()), rhs: rewriteExpr(p.rhs, new Map()) };
    };

    for (const law of laws) {
      if (law.limits?.length) law.limits = law.limits.map(rewriteProp);
    }

    const irDefs: IrDef[] = [];
    const byName = new Map<string, IrDef>();
    for (const { d, anttName, shortName, typeParams } of named) {
      const pScope = new Names(allTaken);
      const varMap = new Map<string, string>();
      const params = d.params.map((p, idx) => {
        const fresh = pScope.claim(idx === d.params.length - 1 ? "x" : `i${idx}`);
        varMap.set(p.name, fresh);
        return { ...p, name: fresh, rustName: fresh };
      });
      const body = rewriteExpr(d.body, varMap);
      const calls = new Set<string>();
      const collect = (e: IrExpr): void => {
        if (e.kind === "Call") { calls.add(e.fn); e.args.forEach(collect); }
        else if (e.kind === "Prim" || e.kind === "Ctor") e.args.forEach(collect);
        else if (e.kind === "Match") { collect(e.scrutinee); e.arms.forEach((a) => collect(a.body)); }
      };
      collect(body);
      const def: IrDef = {
        fullName: anttName,
        shortName,
        rustName: anttName,
        anttName,
        ...(typeParams.length && { typeParams }),
        params,
        returnType: d.returnType,
        body,
        calls,
        recursive: true, // Emit via pattern clauses (`recursiveClauses`) cleanly!
      };
      irDefs.push(def);
      byName.set(shortName, def);
    }

    // Order definitions in topological SCC order (dependencies before callers).
    const sccs = components(irDefs.map((d) => d.shortName), (n) => [...(byName.get(n)?.calls ?? [])].filter((c) => byName.has(c)));
    const ordered = sccs.flat().map((n) => byName.get(n)!);
    return { defs: ordered, byName };
  }

  // ---- Internal helpers ----

  private wordLengthTerm(norm: LTerm): LTerm | undefined {
    if (norm.$ === "ADT" && norm.k === "Word.Nil") return { $: "Ctr", k: "Zero", x: [] };
    if (norm.$ === "ADT" && norm.k === "Word.Con" && norm.x.length === 1) return { $: "Ctr", k: "Succ", x: [norm.x[0]!] };
    const { head, args } = unapply(norm);
    if (head.$ === "Ref" && head.k === "Word" && args.length === 1) return args[0]!;
    return undefined;
  }

  private ensureWordLength(adtName: string): PendingDef {
    const existing = this.lengthDefs.get(adtName);
    if (existing) return existing;
    const adt = this.structural.adtByName.get(adtName)!;
    const nilCtor = adt.ctors.find((c) => c.fullName === "WNil") ?? adt.ctors[0]!;
    const conCtor = adt.ctors.find((c) => c.fullName === "WCon") ?? adt.ctors[1]!;
    const shape: NatIndexedShape = {
      adt,
      nilCtors: new Set([nilCtor.shortName]),
      conRecField: new Map([[conCtor.shortName, 1]]),
    };
    const base = adtName === "Word" ? "b2r_word_len" : `b2r_len_${adtName}`;
    return this.ensureNatLength(shape, base);
  }

  private ensureNatLength(shape: NatIndexedShape, baseName: string): PendingDef {
    const existing = this.lengthDefs.get(shape.adt.shortName);
    if (existing) return existing;
    const placeholder = `#limit_len_${this.nextId++}`;
    const def: PendingDef = {
      key: `len:${shape.adt.shortName}`,
      checksIndex: shape.adt.shortName,
      baseName,
      placeholder,
      params: [{ name: "x", rustName: "x", quant: "Many", type: { kind: "Adt", name: shape.adt.shortName } }],
      returnType: { kind: "Nat" },
      body: ZERO,
      calls: new Set(),
      recursive: true,
      isLength: true,
    };
    this.lengthDefs.set(shape.adt.shortName, def);
    this.pendingByPlaceholder.set(placeholder, def);
    def.body = {
      kind: "Match",
      scrutinee: { kind: "Var", name: "x" },
      arms: shape.adt.ctors.map((ctor) => {
        const binds = ctor.fields.map((_, i) => `f_${i}`);
        const rec = shape.conRecField.get(ctor.shortName);
        if (typeof rec === "number") {
          def.calls.add(placeholder);
          return {
            pattern: { kind: "Ctor", adt: shape.adt.shortName, ctor: ctor.shortName, binds },
            body: { kind: "Prim", op: "Nat.add", args: [ONE, { kind: "Call", fn: placeholder, args: [{ kind: "Var", name: binds[rec]! }] }] },
          };
        }
        if (rec !== undefined) {
          const wrapPlaceholder = `#limit_len_${this.nextId++}`;
          const wrapDef: PendingDef = {
            key: `len:${rec.wrapAdt.shortName}`,
            baseName: `b2r_len_${rec.wrapAdt.shortName}`,
            placeholder: wrapPlaceholder,
            params: [{ name: "x", rustName: "x", quant: "Many", type: { kind: "Adt", name: rec.wrapAdt.shortName } }],
            returnType: { kind: "Nat" },
            body: ZERO,
            calls: new Set([placeholder]),
            recursive: true,
            isLength: true,
          };
          this.lengthDefs.set(rec.wrapAdt.shortName, wrapDef);
          this.pendingByPlaceholder.set(wrapPlaceholder, wrapDef);
          wrapDef.body = {
            kind: "Match",
            scrutinee: { kind: "Var", name: "x" },
            arms: rec.wrapAdt.ctors.map((wc) => {
              const wbinds = wc.fields.map((_, i) => `f_${i}`);
              const wrec = rec.wrapRecField.get(wc.shortName);
              return {
                pattern: { kind: "Ctor", adt: rec.wrapAdt.shortName, ctor: wc.shortName, binds: wbinds },
                body: wrec !== undefined
                  ? { kind: "Prim", op: "Nat.add", args: [ONE, { kind: "Call", fn: placeholder, args: [{ kind: "Var", name: wbinds[wrec]! }] }] }
                  : ZERO,
              };
            }),
          };
          def.calls.add(wrapPlaceholder);
          return {
            pattern: { kind: "Ctor", adt: shape.adt.shortName, ctor: ctor.shortName, binds },
            body: { kind: "Call", fn: wrapPlaceholder, args: [{ kind: "Var", name: binds[0]! }] },
          };
        }
        return {
          pattern: { kind: "Ctor", adt: shape.adt.shortName, ctor: ctor.shortName, binds },
          body: ZERO,
        };
      }),
    };
    return def;
  }

  /** Detect a user-defined Word-like Nat-indexed recursive family F(n) (flat family or union ADT). */
  private familyNatShape(
    norm: LTerm,
    adtName: string,
    ctx: string,
  ): { familyName: string; lenTerm: LTerm; zeroType: LTerm; succType: LTerm; shape: NatIndexedShape } | undefined {
    const { head, args } = unapply(norm);
    if (head.$ !== "Ref" || head.k === "Word" || args.length !== 1) return;
    const def = this.bundle.book.tlds[head.k];
    if (def?.$ !== "Def" || !def.v) return;
    const { binders } = telescope(this.bundle.bend.term_lower(def.T, 0));
    if (binders.length !== 1) return;
    const idxTy = this.structural.normalize(binders[0]!.A);
    if (idxTy.$ !== "ADT" || idxTy.k !== "Nat") return;
    const body = this.bundle.bend.term_lower(def.v, 0);
    const matHead = body.$ === "Lam" ? unapply(body.f).head : body;
    if (matHead.$ !== "Mat") return;
    let zeroType: LTerm | undefined;
    let succType: LTerm | undefined;
    let cur: LTerm = matHead;
    while (cur.$ === "Mat") {
      if (cur.k === "Zero") {
        const t = this.structural.normalize(cur.h);
        if (t.$ === "ADT") zeroType = t;
      } else if (cur.k === "Succ" && cur.h.$ === "Lam") {
        const t = this.structural.normalize(cur.h.f);
        if (t.$ === "ADT") succType = t;
      }
      cur = cur.m;
    }
    if (!zeroType || !succType || zeroType.$ !== "ADT" || succType.$ !== "ADT" || zeroType.k === succType.k) return;
    const adt = this.structural.adtByName.get(adtName);
    const zeroDecl = this.bundle.book.tlds[zeroType.k];
    const succDecl = this.bundle.book.tlds[succType.k];
    if (!adt || zeroDecl?.$ !== "ADT" || succDecl?.$ !== "ADT") return;
    const nilCtors = new Set<string>();
    const conRecField = new Map<string, RecBranch>();
    if (adt.union) {
      for (const c of adt.ctors) {
        if (c.fields.length !== 1 || c.fields[0]!.type.kind !== "Adt") return;
        const inner = this.structural.adtByName.get(c.fields[0]!.type.name);
        if (!inner) return;
        if (inner.fullName === zeroType.k) {
          nilCtors.add(c.shortName);
        } else if (inner.fullName === succType.k) {
          const wrapRecField = new Map<string, number>();
          for (const ic of inner.ctors) {
            const recFields = ic.fields.flatMap((f, i) => (f.type.kind === "Adt" && f.type.name === adtName ? [i] : []));
            if (recFields.length !== 1) return;
            wrapRecField.set(ic.shortName, recFields[0]!);
          }
          conRecField.set(c.shortName, { wrapAdt: inner, wrapRecField });
        } else {
          return;
        }
      }
    } else {
      const nilCtorFull = new Set(zeroDecl.c.map((c) => c.k));
      for (const c of adt.ctors) {
        if (nilCtorFull.has(c.fullName)) {
          nilCtors.add(c.shortName);
        } else {
          const recFields = c.fields.flatMap((f, i) => (f.type.kind === "Adt" && f.type.name === adtName ? [i] : []));
          if (recFields.length !== 1) return;
          conRecField.set(c.shortName, recFields[0]!);
        }
      }
    }
    if (nilCtors.size === 0 || conRecField.size === 0) return;
    void ctx;
    return { familyName: head.k, lenTerm: args[0]!, zeroType, succType, shape: { adt, nilCtors, conRecField } };
  }

  /** Payload limits for a Nat-indexed recursive family F(n) (e.g. U32 elements in Vec(n)). */
  private ensureFamilyPayloads(
    fam: { familyName: string; zeroType: LTerm; succType: LTerm; shape: NatIndexedShape },
    adtName: string,
    ctx: string,
  ): PendingDef | undefined {
    const key = `fampay:${fam.familyName}:${adtName}`;
    const existing = this.defs.get(key);
    if (existing) return existing;
    const adt = this.structural.adtByName.get(adtName)!;
    const placeholder = `#limit_fam_${this.nextId++}`;
    const def: PendingDef = {
      key,
      baseName: `b2r_in_${adtName}`,
      placeholder,
      params: [{ name: "x", rustName: "x", quant: "Many", type: { kind: "Adt", name: adtName } }],
      returnType: { kind: "Bool" },
      body: TRUE,
      calls: new Set(),
      recursive: true,
      isLength: false,
    };
    this.defs.set(key, def);
    this.pendingByPlaceholder.set(placeholder, def);
    this.activePayloadFamily.set(adtName, placeholder);
    this.activePayloadFamilyNames.add(fam.familyName);
    try {
      if (adt.union) {
        def.body = {
          kind: "Match",
          scrutinee: { kind: "Var", name: "x" },
          arms: adt.ctors.map((ctor) => {
            const binds = ctor.fields.map((_, i) => `f_${i}`);
            const ft = ctor.fields[0]!.type;
            const branchType = fam.shape.nilCtors.has(ctor.shortName) ? fam.zeroType : fam.succType;
            const sub = this.limitExpr(branchType, { kind: "Var", name: binds[0]! }, ft, new Map(), () => undefined, ctx);
            if (sub?.kind === "Call") def.calls.add(sub.fn);
            return { pattern: { kind: "Ctor", adt: adtName, ctor: ctor.shortName, binds }, body: sub ?? TRUE };
          }),
        };
      } else {
        const members = this.structural.families.get(fam.familyName) ?? [];
        const ctorDecls = new Map(members.flatMap((m) => {
          const d = this.bundle.book.tlds[m];
          return d?.$ === "ADT" ? d.c.map((c) => [c.k, c] as const) : [];
        }));
        def.body = {
          kind: "Match",
          scrutinee: { kind: "Var", name: "x" },
          arms: adt.ctors.map((ctor) => {
            const binds = ctor.fields.map((_, i) => `f_${i}`);
            const decl = ctorDecls.get(ctor.fullName);
            if (!decl) return { pattern: { kind: "Ctor", adt: adtName, ctor: ctor.shortName, binds }, body: TRUE };
            const bendFields = this.structural.fields(decl, []).filter((b) => b.q.$ !== "None" && !isStatic(b.A) && !this.structural.isProof(b.A));
            const checks: IrExpr[] = [];
            for (let i = 0; i < ctor.fields.length; i++) {
              const ft = ctor.fields[i]!.type;
              const v: IrExpr = { kind: "Var", name: binds[i]! };
              if (ft.kind === "Adt" && ft.name === adtName) {
                def.calls.add(placeholder);
                checks.push({ kind: "Call", fn: placeholder, args: [v] });
              } else if (bendFields[i]) {
                const sub = this.limitExpr(this.structural.normalize(bendFields[i]!.A), v, ft, new Map(), () => undefined, ctx);
                if (sub && !(sub.kind === "BoolLit" && sub.value)) {
                  if (sub.kind === "Call") def.calls.add(sub.fn);
                  checks.push(sub);
                }
              }
            }
            return { pattern: { kind: "Ctor", adt: adtName, ctor: ctor.shortName, binds }, body: andAll(checks) };
          }),
        };
      }
    } finally {
      this.activePayloadFamily.delete(adtName);
      this.activePayloadFamilyNames.delete(fam.familyName);
    }
    return def;
  }

  /** Detect multi-constructor Nat-indexed ADT with equality proofs (e.g. Vec<n>). */
  private natIndexedAdtShape(norm: LTerm, adtName: string): { lenTerm: LTerm; shape: NatIndexedShape } | undefined {
    if (norm.$ !== "ADT") return;
    const adt = this.structural.adtByName.get(adtName);
    const decl = this.bundle.book.tlds[norm.k];
    if (!adt || decl?.$ !== "ADT" || decl.n === 0 || adt.ctors.length < 2) return;

    let cached = this.natIndexedCache.get(norm.k);
    if (cached === undefined) {
      cached = null;
      const { binders } = telescope(this.bundle.bend.term_lower(decl.T, 0));
      for (let pos = 0; pos < binders.length; pos++) {
        const pt = this.structural.normalize(binders[pos]!.A);
        if (pt.$ !== "ADT" || pt.k !== "Nat") continue;
        const nilCtors = new Set<string>();
        const conRecField = new Map<string, number>();
        let ok = true;
        for (let ci = 0; ci < decl.c.length; ci++) {
          const srcCtor = decl.c[ci]!;
          const irCtor = adt.ctors[ci]!;
          const { binders: cBinders } = telescope(this.bundle.bend.term_lower(srcCtor.T, 0));
          const idxVar = cBinders[pos]!.i;
          const fields = cBinders.slice(decl.n);
          const eqs = fields
            .map((f) => this.structural.normalize(f.A))
            .filter((t): t is Extract<LTerm, { $: "Eql" }> => t.$ === "Eql");
          const isZeroEq = eqs.some((eq) =>
            (eq.a.$ === "Var" && eq.a.i === idxVar && eq.b.$ === "Ctr" && eq.b.k === "Zero") ||
            (eq.b.$ === "Var" && eq.b.i === idxVar && eq.a.$ === "Ctr" && eq.a.k === "Zero"),
          );
          if (isZeroEq) {
            nilCtors.add(irCtor.shortName);
            continue;
          }
          const succTarget = eqs.flatMap((eq) => {
            if (eq.a.$ === "Var" && eq.a.i === idxVar && eq.b.$ === "Ctr" && eq.b.k === "Succ" && eq.b.x[0]?.$ === "Var") return [eq.b.x[0]!.i];
            if (eq.b.$ === "Var" && eq.b.i === idxVar && eq.a.$ === "Ctr" && eq.a.k === "Succ" && eq.a.x[0]?.$ === "Var") return [eq.a.x[0]!.i];
            return [];
          })[0];
          if (succTarget === undefined) { ok = false; break; }
          let liveIdx = 0;
          let recLiveIdx = -1;
          for (const f of fields) {
            const noData = isStatic(f.A) || this.structural.isProof(f.A);
            if (f.q.$ === "None" || noData) continue;
            const fa = this.structural.normalize(f.A);
            if (fa.$ === "ADT" && fa.k === norm.k) {
              const idxArg = fa.x[pos];
              if (idxArg?.$ === "Var" && idxArg.i === succTarget) {
                if (recLiveIdx >= 0) { ok = false; break; }
                recLiveIdx = liveIdx;
              }
            }
            liveIdx++;
          }
          if (!ok || recLiveIdx < 0) { ok = false; break; }
          conRecField.set(irCtor.shortName, recLiveIdx);
        }
        if (ok && nilCtors.size > 0 && conRecField.size > 0) {
          cached = { adt, indexPos: pos, nilCtors, conRecField };
          break;
        }
      }
      this.natIndexedCache.set(norm.k, cached);
    }
    if (!cached || cached.indexPos === undefined) return;
    const lenTerm = norm.x[cached.indexPos];
    if (!lenTerm) return;
    return { lenTerm, shape: cached };
  }

  /** Build a Bool-valued limit IrExpr for `val` of normalized Bend type `norm`, or undefined if trivial. */
  private limitExpr(
    norm: LTerm,
    val: IrExpr,
    irType: IrType,
    localEnv: ReadonlyMap<number, IrExpr>,
    lowerIndex: LowerIndex,
    ctx: string,
  ): IrExpr | undefined {
    if (irType.kind === "U32" || irType.kind === "Char") return u32Limit(val);
    if (irType.kind !== "Adt") return undefined;

    const activePayload = this.activePayloadFamily.get(irType.name);
    if (activePayload) return { kind: "Call", fn: activePayload, args: [val] };

    const word = this.wordLengthTerm(norm);
    if (word) {
      const lenExpr = lowerIndex(word, localEnv);
      if (!lenExpr) throw new Bend2RattleUnsupportedError(ctx, "cannot check the indexed family Word at this length");
      const lenFn = this.ensureWordLength(irType.name);
      return natEq({ kind: "Call", fn: lenFn.placeholder, args: [val] }, lenExpr);
    }

    const fam = this.familyNatShape(norm, irType.name, ctx);
    if (fam) {
      const lenExpr = lowerIndex(fam.lenTerm, localEnv);
      if (!lenExpr) throw new Bend2RattleUnsupportedError(ctx, `cannot check the indexed family ${fam.familyName} at this length`);
      const lenFn = this.ensureNatLength(fam.shape, `b2r_len_${irType.name}`);
      const lenCheck = natEq({ kind: "Call", fn: lenFn.placeholder, args: [val] }, lenExpr);
      const payload = this.ensureFamilyPayloads(fam, irType.name, ctx);
      return payload ? andAll([lenCheck, { kind: "Call", fn: payload.placeholder, args: [val] }]) : lenCheck;
    }

    // Non-recursive value-indexed family (e.g. Bool-indexed Tag(b))
    const famPred = this.ensureGeneralFamilyPredicate(norm, val, irType.name, localEnv, lowerIndex, ctx);
    if (famPred) return famPred;

    const idxAdt = this.natIndexedAdtShape(norm, irType.name);
    if (idxAdt) {
      const lenExpr = lowerIndex(idxAdt.lenTerm, localEnv);
      if (!lenExpr) return undefined;
      const lenFn = this.ensureNatLength(idxAdt.shape, `b2r_len_${irType.name}`);
      const lenCheck = natEq({ kind: "Call", fn: lenFn.placeholder, args: [val] }, lenExpr);
      const payload = this.ensureAdtPredicate(norm, irType, localEnv, lowerIndex, ctx, true, val);
      return payload ? andAll([lenCheck, payload]) : lenCheck;
    }

    return this.ensureAdtPredicate(norm, irType, localEnv, lowerIndex, ctx, false, val);
  }

  /** Non-recursive value-indexed family (e.g. Bool-indexed Choice(b) choosing between ADTs). */
  private ensureGeneralFamilyPredicate(
    norm: LTerm,
    val: IrExpr,
    adtName: string,
    localEnv: ReadonlyMap<number, IrExpr>,
    lowerIndex: LowerIndex,
    ctx: string,
  ): IrExpr | undefined {
    const { head, args } = unapply(norm);
    if (head.$ !== "Ref" || head.k === "Word" || args.length !== 1) return;
    // Only a constructor family identifies the branch by its constructors.
    // A union of native values has no such discriminator in the source.
    if (!this.structural.families.has(head.k)) return;
    const famDef = this.bundle.book.tlds[head.k];
    if (famDef?.$ !== "Def" || !famDef.v) return;
    const { binders } = telescope(this.bundle.bend.term_lower(famDef.T, 0));
    if (binders.length !== 1) return;
    const idxIrType = this.structural.resolve(binders[0]!.A, ctx);
    if (idxIrType.kind !== "Bool") return;
    const idxExpr = lowerIndex(args[0]!, localEnv, idxIrType);
    if (!idxExpr) return;

    const key = `famgen:${head.k}:${adtName}`;
    let def = this.defs.get(key);
    if (!def) {
      const adt = this.structural.adtByName.get(adtName)!;
      const body = this.bundle.bend.term_lower(famDef.v, 0);
      const matHead = body.$ === "Lam" ? unapply(body.f).head : body;
      if (matHead.$ !== "Mat") return;
      const branchTypes = new Map<boolean, LTerm>();
      for (let cur: LTerm = matHead; cur.$ === "Mat"; cur = cur.m) {
        const target = this.structural.normalize(cur.h);
        if (target.$ !== "ADT") return;
        if (cur.k === "True") branchTypes.set(true, target);
        else if (cur.k === "False") branchTypes.set(false, target);
      }
      if (branchTypes.size !== 2) return;

      const placeholder = `#limit_famg_${this.nextId++}`;
      def = {
        key,
        checksIndex: adtName,
        baseName: `b2r_in_${adtName}`,
        placeholder,
        params: [
          { name: "idx", rustName: "idx", quant: "Many", type: idxIrType },
          { name: "x", rustName: "x", quant: "Many", type: { kind: "Adt", name: adtName } },
        ],
        returnType: { kind: "Bool" },
        body: TRUE,
        calls: new Set(),
        recursive: true,
        isLength: false,
      };
      this.defs.set(key, def);
      this.pendingByPlaceholder.set(placeholder, def);
      def.body = {
        kind: "Match",
        scrutinee: { kind: "Var", name: "idx" },
        arms: ([true, false] as const).map((flag) => {
          const target = branchTypes.get(flag)!;
          const targetName = target.$ === "ADT" ? target.k : "";
          const allowedAdt = this.bundle.book.tlds[targetName];
          const allowedCtors = new Map(allowedAdt?.$ === "ADT" ? allowedAdt.c.map((c) => [c.k, c] as const) : []);
          return {
            pattern: { kind: "Bool", value: flag } satisfies IrPattern,
            body: {
              kind: "Match",
              scrutinee: { kind: "Var", name: "x" },
              arms: adt.ctors.map((ctor) => {
                const binds = ctor.fields.map((_, i) => `f_${i}`);
                if (adt.union) {
                  const ft = ctor.fields[0]?.type;
                  const innerAdt = ft?.kind === "Adt" ? this.structural.adtByName.get(ft.name) : undefined;
                  if (!innerAdt || innerAdt.fullName !== targetName) {
                    return { pattern: { kind: "Ctor", adt: adtName, ctor: ctor.shortName, binds }, body: FALSE };
                  }
                  const sub = this.limitExpr(target, { kind: "Var", name: binds[0]! }, ft!, new Map(), () => undefined, ctx);
                  if (sub?.kind === "Call") def!.calls.add(sub.fn);
                  return { pattern: { kind: "Ctor", adt: adtName, ctor: ctor.shortName, binds }, body: sub ?? TRUE };
                }
                const decl = allowedCtors.get(ctor.fullName);
                if (!decl) return { pattern: { kind: "Ctor", adt: adtName, ctor: ctor.shortName, binds }, body: FALSE };
                const bendFields = this.structural.fields(decl, []).filter((b) => b.q.$ !== "None" && !isStatic(b.A) && !this.structural.isProof(b.A));
                const checks: IrExpr[] = [];
                for (let i = 0; i < ctor.fields.length; i++) {
                  if (!bendFields[i]) continue;
                  const sub = this.limitExpr(this.structural.normalize(bendFields[i]!.A), { kind: "Var", name: binds[i]! }, ctor.fields[i]!.type, new Map(), () => undefined, ctx);
                  if (sub && !(sub.kind === "BoolLit" && sub.value)) {
                    if (sub.kind === "Call") def!.calls.add(sub.fn);
                    checks.push(sub);
                  }
                }
                return { pattern: { kind: "Ctor", adt: adtName, ctor: ctor.shortName, binds }, body: andAll(checks) };
              }),
            },
          };
        }),
      };
    }
    return { kind: "Call", fn: def.placeholder, args: [idxExpr, val] };
  }

  /** Abstract free value-index terms inside ADT type arguments into synthetic parameters. */
  private abstractType(term: LTerm, skipNatIndexPos?: number): Abstracted {
    const indices: { level: number; type: IrType; actual: LTerm }[] = [];
    const baseLevel = -10_000;
    const walk = (t: LTerm, bound: ReadonlySet<number>, isRoot: boolean): LTerm => {
      const n = this.structural.normalize(t);
      // Normalize quantities so List<&1, U32> and List<&2, U32> share one helper.
      if (n.$ === "Qua") return { $: "Qua", q: { $: "Many" } };
      if (n.$ === "Lam") {
        const inner = new Set(bound);
        inner.add(n.i);
        return { ...n, f: walk(n.f, inner, false) };
      }
      const abstractMixed = (expr: LTerm, bound: ReadonlySet<number>, ty: IrType): LTerm => {
        const ne = this.structural.normalize(expr);
        if (!this.usesAny(ne, bound)) {
          if (!this.hasAnyVar(ne)) return ne;
          const level = baseLevel - indices.length;
          indices.push({ level, type: ty, actual: ne });
          return { $: "Var", k: `#idx_${indices.length - 1}`, i: level };
        }
        if (ne.$ === "App") return { ...ne, f: abstractMixed(ne.f, bound, ty), x: abstractMixed(ne.x, bound, ty) };
        if (ne.$ === "Ctr") return { ...ne, x: ne.x.map((a) => abstractMixed(a, bound, ty)) };
        return ne;
      };
      const w = this.wordLengthTerm(n);
      if (w) {
        if (this.usesAny(w, bound)) {
          return { $: "App", f: { $: "Ref", k: "Word" }, x: abstractMixed(w, bound, { kind: "Nat" }) };
        }
        const level = baseLevel - indices.length;
        indices.push({ level, type: { kind: "Nat" }, actual: w });
        return { $: "App", f: { $: "Ref", k: "Word" }, x: { $: "Var", k: `#idx_${indices.length - 1}`, i: level } };
      }
      const { head, args } = unapply(n);
      if (head.$ === "Ref" && args.length === 1 && !this.activePayloadFamilyNames.has(head.k) && (this.structural.families.has(head.k) || this.isNatFamily(head.k))) {
        if (this.usesAny(args[0]!, bound)) return n;
        const famDef = this.bundle.book.tlds[head.k];
        const idxTy = famDef?.$ === "Def" ? this.structural.resolve(telescope(this.bundle.bend.term_lower(famDef.T, 0)).binders[0]!.A, head.k) : { kind: "Nat" as const };
        const level = baseLevel - indices.length;
        indices.push({ level, type: idxTy, actual: args[0]! });
        return { $: "App", f: head, x: { $: "Var", k: `#idx_${indices.length - 1}`, i: level } };
      }
      if (n.$ === "ADT") {
        const decl = this.bundle.book.tlds[n.k];
        const params = decl?.$ === "ADT" ? telescope(this.bundle.bend.term_lower(decl.T, 0)).binders : [];
        const newX = n.x.map((arg, idx): LTerm => {
          if (isRoot && skipNatIndexPos === idx) return { $: "Var", k: "#skip", i: -99999 };
          const p = params[idx];
          if (p && !isStatic(p.A)) {
            if (this.usesAny(arg, bound)) return arg;
            const pIr = this.structural.resolve(p.A, n.k);
            const level = baseLevel - indices.length;
            indices.push({ level, type: pIr, actual: arg });
            return { $: "Var", k: `#idx_${indices.length - 1}`, i: level };
          }
          return walk(arg, bound, false);
        });
        return { ...n, x: newX };
      }
      return n;
    };
    return { term: walk(term, new Set(), true), indices };
  }

  private hasAnyVar(term: LTerm): boolean {
    switch (term.$) {
      case "Var": return true;
      case "App": return this.hasAnyVar(term.f) || this.hasAnyVar(term.x);
      case "Ctr":
      case "ADT": return term.x.some((a) => this.hasAnyVar(a));
      case "Lam": return this.hasAnyVar(term.f);
      case "All": return this.hasAnyVar(term.A) || this.hasAnyVar(term.B);
      case "Ann": return this.hasAnyVar(term.x);
      default: return false;
    }
  }

  private usesAny(term: LTerm, bound: ReadonlySet<number>): boolean {
    for (const i of bound) if (mentionsLevel(term, i)) return true;
    return false;
  }

  private isNatFamily(name: string): boolean {
    if (name === "Word") return false;
    const def = this.bundle.book.tlds[name];
    if (def?.$ !== "Def" || !def.v) return false;
    const { binders, result } = telescope(this.bundle.bend.term_lower(def.T, 0));
    if (binders.length !== 1 || result.$ !== "Typ") return false;
    const idxTy = this.structural.normalize(binders[0]!.A);
    return idxTy.$ === "ADT" && idxTy.k === "Nat";
  }

  private shapeKey(term: LTerm): string {
    const canon = (t: LTerm, env: ReadonlyMap<number, number>, depth: number): unknown => {
      switch (t.$) {
        case "Qua": return "Q";
        case "Var": return env.has(t.i) ? ["B", env.get(t.i)] : ["V", t.i];
        case "Ref": return ["R", t.k];
        case "Lam": {
          const next = new Map(env);
          next.set(t.i, depth);
          return ["L", canon(t.f, next, depth + 1)];
        }
        case "All": {
          const next = new Map(env);
          next.set(t.i, depth);
          return ["P", canon(t.A, env, depth), canon(t.B, next, depth + 1)];
        }
        case "App": return ["A", canon(t.f, env, depth), canon(t.x, env, depth)];
        case "ADT": return ["D", t.k, t.x.map((x) => canon(x, env, depth))];
        case "Ctr": return ["C", t.k, t.x.map((x) => canon(x, env, depth))];
        default: return t.$;
      }
    };
    return JSON.stringify(canon(term, new Map(), 0));
  }

  private ensureAdtPredicate(
    norm: LTerm,
    irType: Extract<IrType, { kind: "Adt" }>,
    localEnv: ReadonlyMap<number, IrExpr>,
    lowerIndex: LowerIndex,
    ctx: string,
    payloadOnly: boolean,
    val: IrExpr,
  ): IrExpr | undefined {
    const adtName = irType.name;
    const adt = this.structural.adtByName.get(adtName);
    if (!adt || adt.handle || adt.empty || adt.union || adt.fullName === "equality proof") return undefined;
    if (norm.$ !== "ADT") return undefined;
    const source = this.bundle.book.tlds[norm.k];
    if (source?.$ !== "ADT") return undefined;

    const skipPos = payloadOnly ? this.natIndexedCache.get(norm.k)?.indexPos : undefined;
    const abs = this.abstractType(norm, skipPos);
    const loweredIdxArgs: IrExpr[] = [];
    for (const idx of abs.indices) {
      const e = lowerIndex(idx.actual, localEnv, idx.type);
      if (!e) return undefined;
      loweredIdxArgs.push(e);
    }

    const key = `${payloadOnly ? "pay:" : "adt:"}${adtName}:${this.shapeKey(abs.term)}`;
    let def = this.defs.get(key);
    if (!def) {
      const placeholder = `#limit_adt_${this.nextId++}`;
      const idxParams = abs.indices.map((idx, i) => ({
        name: `idx_${i}`,
        rustName: `idx_${i}`,
        quant: "Many" as const,
        type: idx.type,
      }));
      def = {
        key,
        baseName: `b2r_in_${adtName}`,
        placeholder,
        params: [...idxParams, { name: "x", rustName: "x", quant: "Many", type: irType }],
        returnType: { kind: "Bool" },
        body: TRUE,
        calls: new Set(),
        recursive: true,
        isLength: false,
      };
      this.defs.set(key, def);
      this.pendingByPlaceholder.set(placeholder, def);

      const paramEnv = new Map<number, IrExpr>();
      abs.indices.forEach((idx, i) => paramEnv.set(idx.level, { kind: "Var", name: `idx_${i}` }));
      const innerLower: LowerIndex = (t, env) => this.lowerSimpleTerm(t, env);

      const absArgs = abs.term.$ === "ADT" ? abs.term.x : [];
      const typeArgs = typeMap(adt.typeParams, irType.typeArgs);
      const arms = adt.ctors.map((irCtor, ci) => {
        const srcCtor = source.c[ci]!;
        const binds = irCtor.fields.map((_, i) => `f_${i}`);
        const { binders } = telescope(this.bundle.bend.term_lower(srcCtor.T, 0));
        const offset = binders.length - srcCtor.n;
        const paramSub = new Map<number, LTerm>();
        for (let p = 0; p < offset; p++) {
          if (absArgs[p] !== undefined) paramSub.set(binders[p]!.i, absArgs[p]!);
        }
        const rawFields = binders.slice(offset);
        const fieldEnv = new Map<number, IrExpr>(paramEnv);
        const checks: IrExpr[] = [];
        let liveIdx = 0;
        for (const f of rawFields) {
          const fType = freeVariables(f.A, (i) => paramSub.get(i));
          const noData = isStatic(fType) || this.structural.isProof(fType);
          if (f.q.$ === "None" || noData) continue;
          const vName = binds[liveIdx]!;
          const irFieldType = instantiateType(irCtor.fields[liveIdx]!.type, typeArgs);
          const vExpr: IrExpr = { kind: "Var", name: vName };
          const normField = this.structural.normalize(fType);
          if (payloadOnly && normField.$ === "ADT" && normField.k === norm.k && irFieldType.kind === "Adt" && irFieldType.name === adtName) {
            def!.calls.add(placeholder);
            checks.push({ kind: "Call", fn: placeholder, args: [...idxParams.map((p) => ({ kind: "Var" as const, name: p.name })), vExpr] });
          } else {
            const sub = this.limitExpr(normField, vExpr, irFieldType, fieldEnv, innerLower, ctx);
            if (sub && !(sub.kind === "BoolLit" && sub.value)) {
              if (sub.kind === "Call") def!.calls.add(sub.fn);
              checks.push(sub);
            }
          }
          // Make this live field available to later dependent fields (e.g. Sized{n: Nat, w: Word(n)}).
          fieldEnv.set(f.i, vExpr);
          liveIdx++;
        }
        return { pattern: { kind: "Ctor", adt: adtName, ctor: irCtor.shortName, binds } satisfies IrPattern, body: andAll(checks) };
      });
      def.body = { kind: "Match", scrutinee: { kind: "Var", name: "x" }, arms };
    }

    return { kind: "Call", fn: def.placeholder, args: [...loweredIdxArgs, val] };
  }

  /** Lower a closed/local Nat or Bool term occurring inside a constructor field type (e.g. Word(8n), Word(n), Word(1n+n)). */
  private lowerSimpleTerm(term: LTerm, env: ReadonlyMap<number, IrExpr>): IrExpr | undefined {
    const t = this.structural.normalize(term);
    if (t.$ === "Var") return env.get(t.i);
    if (t.$ === "Ctr" && t.k === "True" && t.x.length === 0) return TRUE;
    if (t.$ === "Ctr" && t.k === "False" && t.x.length === 0) return FALSE;
    if (t.$ === "Ctr" && t.k === "Zero" && t.x.length === 0) return ZERO;
    if (t.$ === "Ctr" && t.k === "Succ" && t.x.length === 1) {
      const inner = this.lowerSimpleTerm(t.x[0]!, env);
      if (!inner) return undefined;
      if (inner.kind === "NatLit") return { kind: "NatLit", value: inner.value + 1n };
      return { kind: "Prim", op: "Nat.add", args: [ONE, inner] };
    }
    const { head, args } = unapply(t);
    if (head.$ === "Ref" && head.k === "Nat.add" && args.length === 2) {
      const a = this.lowerSimpleTerm(args[0]!, env);
      const b = this.lowerSimpleTerm(args[1]!, env);
      if (a && b) return { kind: "Prim", op: "Nat.add", args: [a, b] };
    }
    if (head.$ === "Ref" && head.k === "Nat.mul" && args.length === 2) {
      const a = this.lowerSimpleTerm(args[0]!, env);
      const b = this.lowerSimpleTerm(args[1]!, env);
      if (a && b) return { kind: "Prim", op: "Nat.mul", args: [a, b] };
    }
    if (head.$ === "Ref" && head.k === "Nat.sub" && args.length === 2) {
      const a = this.lowerSimpleTerm(args[0]!, env);
      const b = this.lowerSimpleTerm(args[1]!, env);
      if (a && b) return { kind: "Prim", op: "Nat.sub", args: [a, b] };
    }
    return undefined;
  }
}
