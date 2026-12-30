#!/usr/bin/env bun
// not Bend: b2r's own reader proposes equations from AnTT; pinned Bend checks each proposal.
import { mkdirSync, readFileSync, renameSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { parseArgs } from "node:util";
import { cover, expr, parseSpecs, type Clause, type Expr } from "./antt.ts";
import { compiler, Source, TOO_LARGE, type Engine, type Term } from "./book.ts";
import { Catalog, message, type Function, type Problem } from "./catalog.ts";
import { file } from "./pins.ts";
import { app, arms, bind, cases, floatWord, obligation, possible, reduce, replace, select, type Scope } from "./clauses.ts";
import { lawStatements, links } from "./contracts.ts";
import { crateName, isCustomPropLaw } from "./crate.ts";
import { checkEffectsCore, type EffectsCoreResult } from "./core/effects_core.ts";
import { checkLawsCore, type CoreLawsResult } from "./core/laws.ts";
import { checkSpecCore } from "./core/spec.ts";
import { MAX_CORE_SPEC_BYTES, readerStringHelpersOk } from "./core/spec_common.ts";
import { checkGuards } from "./guards.ts";
import { readerInstance } from "./indexed_instance.ts";
import { LawLimitVerifier, LIMIT_IMPORTS } from "./law_limits.ts";
import { checkPredicate, readLaw } from "./laws.ts";
import { Reader, readingMasks } from "./reader.ts";
import { productProof } from "./product.ts";
import { NAN_PAYLOAD_REASON, NaNPayload, table } from "./tables.ts";
import { infer } from "./primitives.ts";
import { reject } from "./source.ts";
import { checkerCommand, deepen } from "./stack.ts";
import { args, arrow, io, label, split } from "./types.ts";
import { checkReadbackBaseUnsafe, refuseBaseUnsafeReason } from "../src/policy/base_unsafe_policy.ts";

export type CheckedBy = "core" | "reader";
export type Report = {
  functions: number;
  equations: number;
  confirmed: number;
  laws?: number;
  unread: Problem[];
  outside: Problem[];
  skippedLaws?: Problem[];
  expanded?: Problem[];
  checkedBy?: Record<string, CheckedBy>;
  lawsCheckedBy?: Record<string, CheckedBy>;
  fallback?: Problem[];
};
export function summary(r: Report) {
  const fns = Object.values(r.checkedBy ?? {});
  const core = fns.filter((k) => k === "core").length;
  const reader = fns.filter((k) => k === "reader").length;
  const lws = Object.values(r.lawsCheckedBy ?? {});
  const coreLaws = lws.filter((k) => k === "core").length;
  const readerLaws = lws.filter((k) => k === "reader").length;
  const fnPart = fns.length ? ` core=${core} reader=${reader}` : "";
  const lawPart = r.laws === undefined ? "" : ` laws=${r.laws}${lws.length ? ` core_laws=${coreLaws} reader_laws=${readerLaws}` : ""}`;
  const skippedPart = r.skippedLaws?.length ? ` skipped_laws=${r.skippedLaws.length}` : "";
  return `ROUNDTRIP functions=${r.functions} equations=${r.equations} confirmed=${r.confirmed}${fnPart}${lawPart}${skippedPart} outside=${r.outside.length} unread=${r.unread.length}`;
}
export function formatAttribution(r: Report): string[] {
  const out: string[] = [];
  const reasons = new Map((r.fallback ?? []).map((p) => [p.name, p.reason]));
  const general = [...new Set((r.fallback ?? []).filter((p) => !p.name.startsWith("law ")).map((p) => p.reason))].join("; ");
  for (const [name, by] of Object.entries(r.checkedBy ?? {})) {
    const why = by === "reader" ? (reasons.get(name) ?? (general || undefined)) : undefined;
    out.push(`CHECKED ${name}: ${by}${why ? ` (${why})` : ""}`);
  }
  const lws = Object.entries(r.lawsCheckedBy ?? {});
  if (lws.length) {
    const core = lws.filter(([, b]) => b === "core").length;
    const reader = lws.length - core;
    out.push(`CHECKED laws: core=${core} reader=${reader}`);
    for (const [name, by] of lws) {
      if (by === "reader") {
        const why = reasons.get(`law ${name}`);
        out.push(`CHECKED law ${name}: reader${why ? ` (${why})` : ""}`);
      }
    }
  }
  for (const skipped of r.skippedLaws ?? []) {
    out.push(`SKIPPED ${skipped.name}: ${skipped.reason}`);
  }
  return out;
}

// An inlined function has no independent contract. Follow every use back to
// a proved caller, without mistaking a recursive cycle for a caller.
function account(c: Catalog, report: Report, checked: Set<string>) {
  const translated = new Set([...c.functions.values()].map((fn) => fn.key));
  for (const [key, generic] of c.omitted) {
    const name = c.source.name(key);
    const seen = new Set([key]);
    const roots = new Set<string>();
    for (const k of seen) {
      for (const caller of c.callers.get(k) ?? []) {
        if (c.omitted.has(caller)) seen.add(caller);
        // A function of LAWS.bend is there only if a law uses it.
        else if (caller.startsWith("K:") || translated.has(caller)) roots.add(caller);
      }
    }
    const callers = [...roots];
    if ((!generic && !callers.length) || callers.some((k) => !checked.has(k))) {
      report.unread.push({ name, reason: "no matching definition or complete caller proof" });
    } else {
      const reason = callers.length ? `uses covered by ${callers.map((k) => c.source.name(k)).join(", ")}` : "unused generic";
      (report.expanded ??= []).push({ name, reason });
    }
  }
}

type Proof = { text: string; used: Set<string>; count: number };
function stopOnRefusal(error: unknown) {
  if (error instanceof NaNPayload || error instanceof RangeError || message(error) === TOO_LARGE) throw error;
}

function prove(c: Catalog, goal: ReturnType<typeof obligation>, row: Clause, name: string): Proof {
  try {
    return direct(c, goal, row, name);
  } catch (error) {
    const tbl = table(c, goal, row.body, name, (g, b, n) => direct(c, g, { patterns: [], body: b }, n, 1));
    if (!tbl) throw error;
    return tbl;
  }
}

function leaves(e: Expr): string[] {
  return e.args.length ? e.args.flatMap(leaves) : [e.head];
}

function stripQuoted(text: string): string {
  return text.replace(/"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'/g, '""');
}

function substVar(text: string, name: string, value: string): string {
  return text.replace(/"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|[\w.]+/g, (tok) => tok === name ? value : tok);
}

function freeElim(c: Catalog, goal: ReturnType<typeof obligation>, row: Clause) {
  if (row.body.head !== "elim") return;
  const test = row.body.args[0]!;
  const fbits = floatWord(c, test);
  const x = fbits?.x ?? test;
  const v = !x.args.length ? goal.scope.get(x.head) : undefined;
  if (!v || (fbits ? v.wrapped !== "F32" : v.wrapped) || v.inline || v.erased || v.empty || v.cycle || !/^\w+$/.test(v.text)) return;
  const code = stripQuoted(goal.lhs);
  const ref = new RegExp(`\\b${v.text}\\b`);
  const shadowed = new RegExp(`(?:^|[^\\w.])[-+]?${v.text}\\s*=>|\\blet\\s+${v.text}\\s*=|@?\\b${v.text}\\s*:`).test(code);
  const dep = ref.test(goal.type) || [...goal.scope.entries()].some(([k, u]) => k !== x.head && (ref.test(u.type) || (u.inline && ref.test(stripQuoted(u.text)))));
  if (shadowed || dep || !ref.test(code)) return;
  const elimBody = fbits ? expr("elim", x, ...row.body.args.slice(1)) : row.body;
  const models = fbits?.models ?? [];
  return { x, v, code, parts: cases(c, { patterns: [x], body: elimBody }), models };
}

const forbiddenCache = new WeakMap<Source, Set<string>>();
function forbiddenNames(source: Source): Set<string> {
  let bad = forbiddenCache.get(source);
  if (!bad) {
    bad = new Set<string>();
    for (const k of [...Object.keys(source.book.tlds), ...Object.keys(source.book.ctrs)]) {
      const n = source.name(k);
      if (/^\w+$/.test(n)) bad.add(n);
    }
    forbiddenCache.set(source, bad);
  }
  return bad;
}

function freshenLTerm(term: Term, bound: string[], bad: ReadonlySet<string>): Term {
  const bnd = [...bound];
  const pick = (k: string) => {
    if (!k || k === "_" || (!bnd.includes(k) && !bad.has(k))) return k;
    let n = bnd.length;
    while (bnd.includes(`${k}_${n}`) || bad.has(`${k}_${n}`)) n++;
    return `${k}_${n}`;
  };
  const go = (tm: Term): Term => {
    switch (tm.$) {
      case "Var": return { ...tm, k: bnd[tm.i] ?? tm.k };
      case "Lam": { const k = pick(tm.k); bnd.push(k); const f = go(tm.f); bnd.pop(); return { ...tm, k, f }; }
      case "All": { const A = go(tm.A); const k = pick(tm.k); bnd.push(k); const B = go(tm.B); bnd.pop(); return { ...tm, k, A, B }; }
      case "Let": {
        const v = tm.v.map(go);
        const ks = tm.k.map((k: string) => { const nk = pick(k); bnd.push(nk); return nk; });
        const f = go(tm.f);
        bnd.length -= ks.length;
        return { ...tm, k: ks, v, f };
      }
      case "App": return { ...tm, f: go(tm.f), x: go(tm.x) };
      case "Ctr": case "ADT": return { ...tm, x: tm.x.map(go) };
      case "Mat": return { ...tm, h: go(tm.h), m: go(tm.m) };
      case "Eql": return { ...tm, a: go(tm.a), b: go(tm.b), T: go(tm.T) };
      case "Ann": return { ...tm, x: go(tm.x), T: go(tm.T) };
      case "Min": return { ...tm, a: go(tm.a), b: go(tm.b) };
      case "Typ": return { ...tm, g: go(tm.g) };
      case "Rwt": return { ...tm, e: go(tm.e), p: go(tm.p), f: go(tm.f) };
      default: return tm;
    }
  };
  return go(term);
}

function cleanContinuation(source: Source, law: string, name: string, opaque?: string): string | undefined {
  const { term, bound } = source.left(law, opaque);
  if (!term || typeof term !== "object" || !("$" in term) || term.$ !== "App" || !("x" in term)) return;
  const k = source.bend.term_force(term.x);
  if (!k || typeof k !== "object" || !("$" in k) || k.$ !== "Lam" || !("f" in k) || typeof k.f !== "function") return;
  const value = k.f({ $: "Var", k: name, i: bound.length });
  const env = [...bound, name];
  const lowered = source.bend.term_lower(value, env.length);
  const raw = source.show(lowered, env);
  return raw.includes("^") ? source.show(freshenLTerm(lowered, env, forbiddenNames(source)), env) : raw;
}

function opaqueContinuation(source: Source, law: string, name: string, call: string): string | undefined {
  const head = /^([\w.]+)\(/.exec(call)?.[1];
  if (!head) return;
  const key = Object.keys(source.book.tlds).find((k) => source.name(k) === head);
  if (!key) return;
  return cleanContinuation(source, law, name, key);
}

function cleanStuck(source: Source, law: string): ((x: string) => string)[] {
  const raw = source.stuck(law);
  if (!raw.length || !raw.some((ctx) => ctx("_").includes("^"))) return raw;
  const { term, bound } = source.left(law);
  let head = source.bend.term_lower(term, bound.length);
  const xs: string[] = [];
  const bad = forbiddenNames(source);
  while (head.$ === "App") {
    xs.unshift(source.show(freshenLTerm(head.x, bound, bad), bound));
    head = head.f;
  }
  if (head.$ !== "Ref" || !xs.length) return [];
  const callee = source.name(head.k);
  return xs.map((_, i) => (x: string) => `${callee}(${xs.with(i, x).join(", ")})`).reverse();
}

type Suspended = { answer: string; result: string; k: string };

function spawnActionLHS(source: Source, law: string): string | undefined {
  const { term, bound } = source.left(law);
  const t = source.bend.term_lower(term, bound.length);
  if (t.$ !== "App" || t.f.$ !== "App" || t.f.f.$ !== "App" || t.f.f.f.$ !== "App" ||
      t.f.f.f.f.$ !== "Ref" || t.f.f.f.f.k !== "IO.spawn") return;
  return source.show(freshenLTerm(t.f.f.x, bound, forbiddenNames(source)), bound);
}

function rewriteWrap(source: Source, law: string): ((rhs: string) => string) | undefined {
  try {
    const { term, bound } = source.left(law);
    if (!term || typeof term !== "object" || !("$" in term) || term.$ !== "Rwt") return;
    const lowered = freshenLTerm(source.bend.term_lower(term, bound.length), bound, forbiddenNames(source));
    if (lowered?.$ !== "Rwt") return;
    const tag = "__B2R_PAYLOAD__";
    const strip = (tm: Term): Term => tm.$ === "Rwt" ? { ...tm, f: strip(tm.f) } : { $: "Ref", k: tag };
    const template = source.show(strip(lowered), bound);
    if (!template.includes(tag)) return;
    return (rhs: string) => `(${template.replace(tag, rhs)})`;
  } catch (e) { stopOnRefusal(e); return; }
}

function freshenClause(c: Catalog, raw: Clause, scope: Scope, code: string, prefix: string): Clause {
  const rename = new Map<string, Expr>();
  const taken = new Set([...scope.keys(), ...[...scope.values()].map((u) => u.text)]);
  let idx = 0;
  for (const leaf of new Set(leaves(raw.patterns[0]!))) {
    if (leaf === "_" || c.byCtor.has(leaf)) continue;
    if (taken.has(leaf) || /^b2r_local\d+$/.test(leaf) || new RegExp(`\\b${leaf}\\b`).test(code)) {
      let fresh = `${prefix}_${idx++}`;
      while (taken.has(fresh) || new RegExp(`\\b${fresh}\\b`).test(code)) fresh = `${prefix}_${idx++}`;
      rename.set(leaf, expr(fresh));
      taken.add(fresh);
    }
  }
  return rename.size
    ? { patterns: [replace(raw.patterns[0]!, rename, c.byCtor)], body: replace(raw.body, rename, c.byCtor) }
    : raw;
}

function numeral(e: Expr, locals?: ReadonlyMap<string, string>) {
  if (e.args.length) return;
  return /^\d+$/.test(e.head) ? e.head : locals?.get(e.head);
}

function constantArm(e: Expr, locals?: ReadonlyMap<string, string>) {
  let test: Expr | undefined, other: Expr | undefined, trueIdx = 1, falseIdx = 2;
  if (e.head === "cond" && e.args.length === 3) {
    [test, , other] = e.args;
  } else if (e.head === "elim" && e.args.length === 3) {
    const a1 = e.args[1]!, a2 = e.args[2]!;
    if (a1.head !== "arm" || a1.args.length !== 2 || a2.head !== "arm" || a2.args.length !== 2 ||
        a1.args[0]!.args.length || a2.args[0]!.args.length) return;
    test = e.args[0];
    if (a1.args[0]!.head === "true" && a2.args[0]!.head === "false") { other = a2.args[1]; trueIdx = 1; falseIdx = 2; }
    else if (a1.args[0]!.head === "false" && a2.args[0]!.head === "true") { other = a1.args[1]; trueIdx = 2; falseIdx = 1; }
    else return;
  } else return;
  if (test?.head !== "eqb" || test.args.length !== 2) return;
  // Keep division models intact, including the test and both occurrences
  // of the divisor. Only primitive() can recognize the complete model.
  if (["/", "%", "TupleNatNat"].includes(other!.head)) return;
  const a = numeral(test.args[0]!, locals), b = numeral(test.args[1]!, locals);
  if (a !== undefined && b !== undefined) return BigInt(a) === BigInt(b) ? trueIdx : falseIdx;
}

// Count constructor uses in the original expressions, never a substituted
// copy of one call site. A single possible live use vetoes the exclusion.
function deadContinuations(c: Catalog) {
  const dead = new Set<string>(), live = new Set<string>();
  function visit(e: Expr, locals: ReadonlyMap<string, string>, unreachable: boolean) {
    if (e.head === "arm") {
      visit(e.args[1]!, locals, unreachable);
      return;
    }
    if (e.head === "let") {
      const [key, value, body] = e.args;
      visit(value!, locals, unreachable);
      const n = numeral(value!, locals);
      const inner = new Map(locals);
      if (n === undefined) inner.delete(key!.head);
      else inner.set(key!.head, n);
      visit(body!, inner, unreachable);
      return;
    }
    if (/^(?:After|Frames)/.test(c.byCtor.get(e.head) ?? "")) (unreachable ? dead : live).add(e.head);
    const chosen = constantArm(e, locals);
    e.args.forEach((a, i) => visit(a, locals, unreachable || (chosen !== undefined && i !== 0 && i !== chosen)));
  }
  for (const d of c.specs.defs.values()) {
    for (const row of d.clauses) visit(row.body, new Map(), false);
  }
  for (const tag of live) dead.delete(tag);
  return dead;
}

function proveSplit(c: Catalog, goal: ReturnType<typeof obligation>, split: NonNullable<ReturnType<typeof freeElim>>,
  name: string, depth: number, suspended?: Suspended): Proof {
  const { x, v, code, parts, models } = split;
  const proofs: string[] = [];
  const used = new Set<string>(models);
  let count = 0;
  for (const [i, raw] of parts.entries()) {
    const scope = new Map(goal.scope);
    scope.delete(x.head);
    const part = freshenClause(c, raw, scope, code, `sp_${depth}_${i}`);
    const a = possible(() => bind(c, part.patterns[0]!, v.type, scope));
    if (a === undefined) continue;
    const captured = [...scope.entries()].some(([k, u]) => !goal.scope.has(k) &&
      new RegExp(`(?:^|[^\\w.])[-+]?${u.text}\\s*=>|\\blet\\s+${u.text}\\s*=|@?\\b${u.text}\\s*:`).test(code));
    if (captured) reject(`Bend rejected ${name}: captured binder`);
    const left = substVar(goal.lhs, v.text, a);
    const branch = direct(c, { ...goal, scope, lhs: left, law: (n, rhs, lhs = left, env = scope) => goal.law(n, rhs, lhs, env) },
      part, `${name}_case${i}`, depth + 1, suspended);
    proofs.push(branch.text);
    count += branch.count;
    for (const h of branch.used) used.add(h);
  }
  if (!count) reject(`Bend rejected ${name}: no reachable case`);
  return { text: proofs.join("\n"), used, count };
}

function direct(c: Catalog, goal: ReturnType<typeof obligation>, row: Clause, name: string, depth = 0, suspended?: Suspended): Proof {
  if (depth > 48) reject("continuation expansion limit");
  row = { ...row, body: reduce(c, row.body) };
  while (depth > 0) {
    const chosen = constantArm(row.body);
    if (chosen === undefined) break;
    const picked = row.body.args[chosen]!;
    row = { ...row, body: reduce(c, row.body.head === "elim" ? picked.args[1]! : picked) };
  }
  if (/\.then(?: |$)/.test(c.generated.get(row.body.head) ?? "")) {
    const def = c.specs.defs.get(row.body.head) ?? reject("missing continuation");
    const body = select(c, def, row.body.args);
    const proof = direct(c, goal, { ...row, body }, name, depth + 1, suspended);
    proof.used.add(def.name);
    return proof;
  }
  // A call with a neutral argument may not unfold in Bend. Prove
  // f(xs) = helper(..., scrutinee), then check helper on every constructor.
  if (row.body.head === "elim") {
    const x = row.body.args[0]!;
    if (floatWord(c, x)) {
      // Never identify a source payload with a target payload. Prove the
      // result for every source head/tail and independently every target
      // head/tail. A live observation (even of one bit) cannot pass this.
      const split = freeElim(c, goal, row);
      const cons = split?.parts.find((p) => p.patterns[0]?.head === "WCon");
      if (split && cons && split.parts.length === 2 && split.parts.some((p) => p.patterns[0]?.head === "WNil")) {
        const scope = new Map(goal.scope);
        scope.delete(split.x.head);
        const part = freshenClause(c, cons, scope, split.code, `target_${depth}`);
        bind(c, part.patterns[0]!, split.v.type, scope);
        const sourcePart = freshenClause(c, cons, scope, split.code, `source_${depth}`);
        const sourceWord = bind(c, sourcePart.patterns[0]!, split.v.type, scope);
        const lhs = substVar(goal.lhs, split.v.text, sourceWord);
        const reader = new Reader(c, 0, suspended);
        const rhs = reader.read(part.body, goal.type, scope);
        const text = goal.law(name, rhs, lhs, scope);
        if (!c.source.tryLaw(text)) return { text, used: new Set([...split.models, ...reader.used]), count: 1 };
      }
      throw new NaNPayload(NAN_PAYLOAD_REASON);
    }
    const { type } = arms(c.specs, row.body);
    const domain = infer(c, x, goal.scope) ?? c.byTarget.get(type);
    const contexts = domain ? cleanStuck(c.source, goal.law(name, "0n")) : [];
    const attempts = [0];
    if (domain && contexts.length) for (const attempt of attempts) {
      const reader = new Reader(c, attempt, suspended);
      const test = reader.read(x, domain, goal.scope);
      // A later predicate can capture n + 1 as Succ(n), not Nat.add(n, 1).
      // Try the ordinary bounded readings of just the test, in this scope.
      if (attempt === 0 && depth > 0 && domain === "Bool" && type === "Bool" && goal.type.startsWith("IO.OP<")) {
        attempts.push(...readingMasks(reader.choices, reader.directOrder));
      }
      for (const context of contexts) {
        const link = goal.law(name, context(test));
        if (c.source.tryLaw(link)) continue;
        const v = expr("back_case");
        const parts = cases(c, { patterns: [v], body: expr("elim", v, ...row.body.args.slice(1)) });
        const proofs = [link];
        let count = 1;
        for (const [i, raw] of parts.entries()) {
          const scope = new Map(goal.scope);
          const part = freshenClause(c, raw, scope, stripQuoted(goal.lhs), `cs_${depth}_${i}`);
          const a = possible(() => bind(c, part.patterns[0]!, domain, scope));
          if (a === undefined) continue;
          const left = context(a);
          const branch = direct(c, { ...goal, scope, lhs: left, law: (n, rhs, lhs = left, env = scope) => goal.law(n, rhs, lhs, env) },
            part, `${name}_case${i}`, depth + 1, suspended);
          proofs.push(branch.text);
          count += branch.count;
          for (const h of branch.used) reader.used.add(h);
        }
        return { text: proofs.join("\n"), used: reader.used, count };
      }
    }
  }
  let why = "no reading";
  const masks = [0];
  let expanded = false;
  let request: Reader["request"];
  let failure: unknown;
  for (let idx = 0; idx < masks.length; idx++) {
    const reader = new Reader(c, masks[idx]!, suspended);
    reader.unfoldForwardedPairs = true;
    let rhs: string;
    try {
      rhs = reader.read(row.body, goal.type, goal.scope);
    } catch (e) {
      if (e instanceof NaNPayload) throw e;
      if (!idx && message(e) === "expansion limit" && (reader.request || freeElim(c, goal, row))) {
        request = reader.request;
        why = "expansion limit";
        break;
      }
      if (!idx) failure = e;
      continue;
    } finally {
      if (!expanded && reader.choices > 0) {
        expanded = true;
        masks.push(...readingMasks(reader.choices, reader.directOrder));
      }
    }
    const text = goal.law(name, rhs);
    const error = c.source.tryLaw(text);
    if (!error) return { text, used: reader.used, count: 1 };
    if (!idx && reader.request?.text === rhs) request = reader.request;
    if (!idx) why = error;
  }
  if (failure) throw failure;
  // A % rewrite transport changes only the type index (or erases at runtime);
  // recover the transport shell from the source while taking the payload from AnTT.
  const wrap = rewriteWrap(c.source, goal.law(name, "0n"));
  if (wrap) {
    let rwCount = 1;
    for (let n = 0; n < rwCount; n++) {
      const reader = new Reader(c, n === 32 ? -1 : n, suspended);
      try {
        const rhs = reader.read(row.body, goal.type, goal.scope);
        const text = goal.law(name, wrap(rhs));
        if (!c.source.tryLaw(text)) return { text, used: reader.used, count: 1 };
      } catch (e) { stopOnRefusal(e); }
      rwCount = Math.max(rwCount, Math.min(33, 2 ** reader.choices));
    }
  }
  // Separate the request from its continuation. The link proves the
  // operation and arguments; the next law quantifies over every reply.
  if (request) {
    const { call, result, fresh, answer, next, used } = request;
    if (!result) {
      const scope = new Map(goal.scope);
      scope.set(fresh, { text: `(${call})`, type: answer, inline: true });
      const proof = direct(c, { ...goal, scope }, { patterns: [], body: next }, `${name}_value`, depth + 1, suspended);
      for (const h of used) proof.used.add(h);
      return proof;
    }
    const baseLaw = goal.law(name, "0n");
    const primary = cleanContinuation(c.source, baseLaw, fresh);
    const opaque = opaqueContinuation(c.source, baseLaw, fresh, call);
    const lefts = [primary, opaque].filter((x, i, a): x is string => !!x && a.indexOf(x) === i);
    for (const left of lefts) {
      const link = goal.law(name, `${call}(${result}, ${fresh} => ${left})`);
      if (!c.source.tryLaw(link)) {
        const scope = new Map(goal.scope);
        scope.set(fresh, { text: fresh, type: answer });
        const reply: typeof goal = { ...goal, scope, lhs: left, law: (n, rhs, lhs = left, env = scope) => goal.law(n, rhs, lhs, env) };
        const row = { patterns: [], body: next };
        // Specialize the reply binder as part of the request, rather than
        // expanding the entire continuation once before each case split.
        const split = next.head === "elim" && next.args[0]?.head === fresh && freeElim(c, reply, row);
        const proof = split
          ? proveSplit(c, reply, split, `${name}_reply`, depth, suspended)
          : direct(c, reply, row, `${name}_reply`, depth + 1, suspended);
        for (const h of proof.used) used.add(h);
        return { text: `${link}\n${proof.text}`, used, count: proof.count + 1 };
      }
    }
    const left = primary;
    if (left) {
      if (call.startsWith("IO.spawn(") && row.body.args.length === 2) {
        const actExpr = row.body.args[0]!;
        const target = c.byCtor.get(actExpr.head);
        const startEntry = target && [...c.generated].find(([k, n]) => n.startsWith("start.") && !n.includes(".into.") && c.specs.defs.get(k)?.types[0] === target);
        const actLHS = startEntry && spawnActionLHS(c.source, goal.law(name, "0n"));
        const spawnA = split(call.slice(9, -1), ",")[0];
        if (startEntry && actLHS && spawnA) {
          const spawnLink = goal.law(name, `IO.spawn(${spawnA}, ${actLHS})(${result}, ${fresh} => ${left})`);
          if (!c.source.tryLaw(spawnLink)) {
            const Rname = `R_${depth}`, kname = `k_${depth}`;
            const spawnScope: Scope = new Map(goal.scope);
            spawnScope.set(Rname, { text: Rname, type: "Type" });
            spawnScope.set(kname, { text: kname, type: `@_:${spawnA} -> IO.OP<${Rname}>` });
            const spawnLhs = `(${actLHS})(${Rname}, ${kname})`;
            const spawnType = `IO.OP<${Rname}>`;
            const spawnLaw = (ln: string, rhs: string, l = spawnLhs, env = spawnScope) => {
              const vs = [...env.values()].filter((v) => !v.inline);
              const voidArg = vs.find((v) => v.empty);
              return [`law ${ln}:`, ...vs.map((v) => `  for ${v.erased ? "-" : ""}${v.text}: ${v.type}`),
                `  {${l} == ${rhs} : ${spawnType}}`, `def ${app(ln, vs.map((v) => v.text))}:`, voidArg ? `  match ${voidArg.text}:` : "  {==}", ""].join("\n");
            };
            const spawnUsed = new Set<string>([startEntry[0]]);
            const spawnBody = select(c, c.specs.defs.get(startEntry[0])!, [actExpr], spawnUsed);
            const spawnProof = direct(c, { scope: spawnScope, lhs: spawnLhs, type: spawnType, law: spawnLaw },
              { patterns: [], body: spawnBody }, `${name}_spawn`, depth + 1, { answer: spawnA, result: Rname, k: kname });
            const replyScope = new Map(goal.scope);
            replyScope.set(fresh, { text: fresh, type: answer });
            const replyProof = direct(c, { ...goal, scope: replyScope, lhs: left, law: (n, rhs, lhs = left, env = replyScope) => goal.law(n, rhs, lhs, env) },
              { patterns: [], body: next }, `${name}_reply`, depth + 1, suspended);
            const allUsed = new Set([...spawnUsed, ...spawnProof.used, ...replyProof.used]);
            const stateTag = row.body.args[1]!.head;
            const stateType = c.byCtor.get(stateTag);
            const resDef = stateType && [...c.generated].find(([k, n]) => n.startsWith("resume.") && c.specs.defs.get(k)?.types[0] === stateType)?.[0];
            if (resDef) { allUsed.add(resDef); allUsed.add(`${resDef}:${stateTag}`); }
            return { text: `${spawnLink}\n${spawnProof.text}\n${replyProof.text}`, used: allUsed, count: 1 + spawnProof.count + replyProof.count };
          }
        }
      }
    }
  }
  const splitElim = freeElim(c, goal, row);
  if (splitElim) return proveSplit(c, goal, splitElim, name, depth, suspended);
  if (row.body.head === "elim") {
    const x = row.body.args[0]!;
    const { rows, type } = arms(c.specs, row.body);
    const domain = infer(c, x, goal.scope) ?? c.byTarget.get(type);
    if (domain) {
      for (const [i, chosen] of rows.entries()) {
        if (chosen.pattern.args.length) continue;
        let link: string | undefined;
        let usedByArm: Set<string> | undefined;
        try {
          if (c.variant(domain, chosen.pattern.head).fields.length) continue;
          const reader = new Reader(c, 0, suspended);
          const scrut = reader.read(x, domain, goal.scope);
          const parts: string[][] = [];
          let ok = true;
          for (const [j, r] of rows.entries()) {
            const rv = c.variant(domain, r.pattern.head);
            if (rv.fields.some((f) => f.proof || f.erased)) { ok = false; break; }
            const inner = new Map(goal.scope);
            const fields = r.pattern.args.map((a, k) => bind(c, a, rv.fields[k]!.type, inner, false));
            parts.push([rv.key, ...fields, j === i ? goal.lhs : reader.read(r.body, goal.type, inner)]);
          }
          if (!ok) continue;
          const matchExpr = parts.reduceRight((tail, [key, ...xs]) => `\\{${key}: ${xs.join(" => ")}; ${tail}}`, "\\{}");
          const cand = goal.law(name, `({${matchExpr} : (${domain}) -> (${goal.type})})(${scrut})`);
          if (!c.source.tryLaw(cand)) { link = cand; usedByArm = reader.used; }
        } catch (e) { stopOnRefusal(e); }
        if (link && usedByArm) {
          const branch = direct(c, goal, { ...row, body: chosen.body }, `${name}_arm`, depth + 1, suspended);
          for (const h of usedByArm) branch.used.add(h);
          return { text: `${link}\n${branch.text}`, used: branch.used, count: branch.count + 1 };
        }
      }
    }
  }
  if (depth > 0) {
    const tbl = table(c, goal, row.body, name, (g, b, n) => direct(c, g, { patterns: [], body: b }, n, depth + 1, suspended));
    if (tbl) return tbl;
  }
  return reject(`Bend rejected ${name}: ${why}`);
}

function collectBendTypes(c: Catalog): Map<string, string> {
  const byLabel = new Map<string, string>([
    ["Bool", "Bool"], ["Unit", "Unit"], ["Text", "String"], ["U32", "U32"],
    ["Nat", "Nat"], ["Char", "Char"], ["F32", "F32"], ["b2r_float.Float", "F32"],
  ]);
  const seen = new Set<string>();
  const queue: string[] = [...c.byTarget.values()];
  for (const [target, ty] of c.byTarget) byLabel.set(target, ty);
  for (const fn of c.functions.values()) {
    queue.push(fn.result, ...fn.params.filter((p) => !p.erased && !p.proof).map((p) => p.type));
  }
  const add = (t: string) => {
    if (!t || seen.has(t) || t.startsWith("&") || t.startsWith("{")) return;
    if (t.length > 50_000 || seen.size >= 5000) reject("closure type expansion limit");
    seen.add(t);
    queue.push(t);
  };
  while (queue.length) {
    const raw = queue.shift()!;
    let norm = raw;
    try { norm = c.normalize(raw, []); } catch (e) { stopOnRefusal(e); }
    for (const t of [raw, norm]) {
      if (!byLabel.has(label(t))) byLabel.set(label(t), norm);
    }
    if (norm.startsWith("@")) {
      const { inputs, result } = arrow(norm);
      inputs.forEach(add);
      add(result);
    }
    const inner = io(norm);
    if (inner) add(inner);
    for (const a of args(norm)) add(a.replace(/^_ => /, ""));
    try { for (const f of c.inside(norm, [])) add(f.type); } catch (e) { stopOnRefusal(e); }
  }
  return byLabel;
}

function inferFnType(fnData: string, anttArgs: string[], anttRes: string, byLabel: Map<string, string>): string | undefined {
  const known = byLabel.get(fnData);
  if (known?.startsWith("@")) return known;
  if (!fnData.startsWith("Fn")) return;
  const numOpts = ["U32", "Nat", "Char"];
  const choicesFor = (t: string) => t === "ℕ" ? numOpts : byLabel.has(t) ? [byLabel.get(t)!] : [];
  const resTag = anttRes.startsWith("Step") ? anttRes.slice(4) : anttRes;
  const resOpts = resTag === "ℕ" ? numOpts : byLabel.has(resTag) ? [byLabel.get(resTag)!] : [];
  const go = (rest: string, idx: number, acc: string[]): string | undefined => {
    if (idx === anttArgs.length) {
      if (!rest.startsWith("To")) return;
      const tail = rest.slice(2);
      const r = resOpts.find((t) => label(t) === tail);
      return r ? [...acc.map((t) => `@_:${t.startsWith("@") ? `(${t})` : t}`), r].join(" -> ") : undefined;
    }
    for (const t of choicesFor(anttArgs[idx]!)) {
      const tag = label(t);
      if (rest.startsWith(tag)) {
        const hit = go(rest.slice(tag.length), idx + 1, [...acc, t]);
        if (hit) return hit;
      }
    }
  };
  return go(fnData.slice(2), 0, []);
}
function tryReadLaw(c: Catalog, read: (attempt: number) => { lhs: string; rhs: string; used: Set<string>; choices: number }, makeLaw: (lhs: string, rhs: string) => string) {
  let count = 1;
  for (let n = 0; n < count; n++) {
    try {
      const res = read(n === 32 ? -1 : n);
      count = Math.max(count, Math.min(33, 2 ** res.choices));
      const law = makeLaw(res.lhs, res.rhs);
      if (!c.source.tryLaw(law)) return { law, used: res.used };
    } catch (e) { stopOnRefusal(e); }
  }
}

// A CPS closure helper apply.Fn.into.R may have cases that were only grounded
// through apply.Fn (or vice versa). Prove each missing case equivalent in Bend.
function verifyApplyCases(c: Catalog, used: Set<string>, lines: string[], report: Report) {
  const groups = new Map<string, { base?: string; intos: { name: string; resLabel: string }[] }>();
  for (const [name, origin] of c.generated) {
    if (!origin.startsWith("apply.")) continue;
    const def = c.specs.defs.get(name);
    const fnData = def?.types[0];
    if (!fnData) continue;
    const g = groups.get(fnData) ?? { intos: [] };
    const m = /\.into\.(\w+)(?: \d+)?$/.exec(origin);
    if (m) g.intos.push({ name, resLabel: m[1]! });
    else if (!g.base) g.base = name;
    groups.set(fnData, g);
  }
  if (!groups.size) return;
  const byLabel = collectBendTypes(c);
  for (const [fnData, { base }] of groups) {
    if (!base) continue;
    const baseDef = c.specs.defs.get(base)!;
    const inferred = inferFnType(fnData, baseDef.types.slice(1, -1), baseDef.types.at(-1)!, byLabel);
    if (inferred && !byLabel.has(fnData)) byLabel.set(fnData, inferred);
  }
  for (const [fnData, { base, intos }] of groups) {
    if (!base) continue;
    if (!used.has(base) && !intos.some((i) => used.has(i.name))) continue;
    const baseDef = c.specs.defs.get(base)!;
    const fnBend = inferFnType(fnData, baseDef.types.slice(1, -1), baseDef.types.at(-1)!, byLabel);
    if (!fnBend || !fnBend.startsWith("@")) continue;
    const { inputs, result: fnRes } = arrow(fnBend);
    if (io(fnRes)) continue;
    const liveArgs = inputs.map((t, idx) => ({ t, idx })).filter((x) => !x.t.startsWith("{"));
    const tags = c.specs.data.get(fnData);
    if (!tags) continue;
    const handleTag = `${fnData}Handle`;

    // Verify any unread Handle case directly against f(a0, ...).
    if (tags.has(handleTag)) {
      for (const target of [{ name: base, resBend: fnRes, isInto: false }, ...intos.map((i) => ({ name: i.name, resBend: byLabel.get(i.resLabel), isInto: true }))]) {
        if (!target.resBend || used.has(`${target.name}:${handleTag}`)) continue;
        const scope: Scope = new Map([["f", { text: "f", type: fnBend }]]);
        const aExprs: Expr[] = [];
        const callArgs: string[] = [];
        for (const [j, t] of inputs.entries()) {
          if (t.startsWith("{")) { callArgs.push("{==}"); continue; }
          const an = `a${j}`;
          scope.set(an, { text: an, type: t });
          aExprs.push(expr(an));
          callArgs.push(an);
        }
        const kType = `@_:${fnRes} -> ${target.resBend}`;
        if (target.isInto) scope.set("k", { text: "k", type: kType });
        const call = inputs.length ? app("f", callArgs) : "f";
        const lhs = target.isInto ? app("k", [call]) : call;
        const binders = [...scope.values()].map((v) => `  for ${v.text}: ${v.type}`);
        const names = [...scope.values()].map((v) => v.text);
        const lawName = `back_handle_${target.name}`;
        const proved = tryReadLaw(c, (attempt) => {
          const reader = new Reader(c, attempt);
          const rhs = reader.read(expr(target.name, expr("f"), ...aExprs, ...(target.isInto ? [expr("k")] : [])), target.resBend!, scope);
          return { lhs, rhs, used: reader.used, choices: reader.choices };
        }, (l, r) => [`law ${lawName}:`, ...binders, `  {${l} == ${r} : ${target.resBend}}`, `def ${app(lawName, names)}:`, "  {==}", ""].join("\n"));
        if (proved) {
          lines.push(proved.law);
          for (const h of proved.used) used.add(h);
          report.equations++;
          report.confirmed++;
        }
      }
    }

    // Transfer every grounded closure constructor between apply.Fn and apply.Fn.into.R.
    for (const [tag, fieldAnTTs] of tags) {
      if (tag === handleTag) continue;
      if (!used.has(`${base}:${tag}`) && !intos.some((i) => used.has(`${i.name}:${tag}`))) continue;
      for (const { name: into, resLabel } of intos) {
        if (used.has(`${base}:${tag}`) && used.has(`${into}:${tag}`)) continue;
        const resBend = byLabel.get(resLabel);
        if (!resBend) continue;
        const intoDef = c.specs.defs.get(into)!;
        const options = fieldAnTTs.map((ft) => ft === "ℕ" ? ["Nat", "U32", "Char"] : byLabel.has(ft) ? [byLabel.get(ft)!] : []);
        if (options.some((o) => !o.length) || options.reduce((n, o) => n * o.length, 1) > 27) continue;
        let combos: string[][] = [[]];
        for (const opts of options) combos = combos.flatMap((prev) => opts.map((o) => [...prev, o]));
        for (const fieldTypes of combos) {
          const baseScope: Scope = new Map();
          const fExprs: Expr[] = [];
          for (const [j, ft] of fieldTypes.entries()) {
            const fn = `f${j}`;
            baseScope.set(fn, { text: fn, type: ft });
            fExprs.push(expr(fn));
          }
          const aExprs: Expr[] = [];
          for (const { t, idx } of liveArgs) {
            const an = `a${idx}`;
            baseScope.set(an, { text: an, type: t });
            aExprs.push(expr(an));
          }
          const intoScope: Scope = new Map(baseScope);
          intoScope.set("k", { text: "k", type: `@_:${fnRes} -> ${resBend}` });
          const ctorExpr = expr(tag, ...fExprs);
          const binders = [...intoScope.values()].map((v) => `  for ${v.text}: ${v.type}`);
          const names = [...intoScope.values()].map((v) => v.text);
          const lawName = `back_into_${into}_${tag}`;
          const proved = tryReadLaw(c, (attempt) => {
            const baseR = new Reader(c, attempt);
            const intoR = new Reader(c, attempt);
            const b = baseR.read(select(c, baseDef, [ctorExpr, ...aExprs], baseR.used), fnRes, baseScope);
            const rhs = intoR.read(select(c, intoDef, [ctorExpr, ...aExprs, expr("k")], intoR.used), resBend, intoScope);
            const combined = new Set([...baseR.used, ...intoR.used]);
            return { lhs: app("k", [b]), rhs, used: combined, choices: Math.max(baseR.choices, intoR.choices) };
          }, (l, r) => [`law ${lawName}:`, ...binders, `  {${l} == ${r} : ${resBend}}`, `def ${app(lawName, names)}:`, "  {==}", ""].join("\n"));
          if (proved) {
            lines.push(proved.law);
            for (const h of proved.used) used.add(h);
            report.equations++;
            report.confirmed++;
            break;
          }
        }
      }
    }
  }
}

export async function roundtrip(
  engine: Engine,
  kernel: string,
  out: string,
  { laws, proved, rejectUnsafe, progress }: { laws?: string; proved?: boolean; rejectUnsafe?: boolean; progress?: (phase: string) => void } = {},
): Promise<Report> {
  const report: Report = { functions: 0, equations: 0, confirmed: 0, unread: [], outside: [] };
  const back = join(out, "roundtrip/Back.bend");
  const read = (path: string) => file(join(out, path)).toString("utf8");
  const lines: string[] = [];
  mkdirSync(dirname(back), { recursive: true });
  try {
    const manifest = read("bend2rattle.manifest.json");
    crateName(manifest, read);
    const rows = links(manifest, read("src/kernel.rt"));
    const text = read("specs/Lib.antt");
    if (text.length > 5_000_000) reject("specification exceeds reader limit");
    const spec = parseSpecs(text, new Set(rows.rows.map((r) => r.antt_name)));
    rows.check(spec.data);
    const source = new Source(engine, kernel, laws);
    await source.load(back);
    const sharedCells = spec.data.get("Cells");
    const hasCells = Boolean(
      sharedCells?.has("NoCells") && sharedCells.has("MoreCells") &&
      rows.rows.some((row) => row.antt_name.endsWith("_with_cells") && spec.defs.get(row.antt_name)?.types.includes("Cells")),
    );
    const mentionedRefs = (root: unknown): string[] => {
      const seen = new Set<object>();
      const queue: object[] = [];
      if (typeof root === "object" && root !== null) { seen.add(root); queue.push(root); }
      const refs: string[] = [];
      for (let i = 0; i < queue.length; i++) {
        const node = queue[i]! as Record<string, unknown>;
        if ((node.$ === "Ref" || node.$ === "ADT") && typeof node.k === "string") refs.push(node.k);
        for (const [k, v] of Object.entries(node)) {
          if (k === "s") continue;
          if (typeof v === "object" && v !== null && !seen.has(v)) { seen.add(v); queue.push(v); }
        }
      }
      return refs;
    };
    const reachable = new Set<string>();
    for (const [key, d] of Object.entries(source.book.tlds)) {
      if (key in engine.base.tlds) continue;
      const terms = d.$ === "Def" ? [d.T, d.v] : d.c.map((c) => c.T);
      for (const term of terms) {
        if (term) for (const k of mentionedRefs(source.bend.term_lower(term))) reachable.add(k);
      }
    }
    for (const row of rows.rows) {
      for (const [baseKey, baseDecl] of Object.entries(engine.base.tlds)) {
        if (baseDecl.$ === "Def" && baseDecl.u && (row.bend_name === baseKey || row.bend_name.startsWith(`${baseKey}.`))) {
          reachable.add(baseKey);
        }
      }
    }
    const allowCells = hasCells && !laws && !rejectUnsafe;
    for (const key of reachable) {
      const d = source.book.tlds[key] ?? engine.base.tlds[key];
      if (!d) continue;
      if (key in engine.base.tlds && d.$ === "Def" && d.u) {
        const refusal = refuseBaseUnsafeReason(key, checkReadbackBaseUnsafe(key, true, allowCells), Boolean(laws));
        if (refusal) report.unread.push({ name: refusal.subject, reason: refusal.reason });
        continue;
      }
      const terms = d.$ === "Def" ? [d.T, d.v] : d.c.map((c) => c.T);
      for (const term of terms) {
        if (term) for (const k of mentionedRefs(source.bend.term_lower(term))) reachable.add(k);
      }
    }
    if (laws || rejectUnsafe) {
      for (const [key, d] of Object.entries(source.book.tlds)) {
        if (d.$ !== "Def" || key in engine.base.tlds) continue;
        if (d.u) {
          report.unread.push({ name: source.name(key), reason: "@unsafe definition is not allowed in verified Bend source" });
        } else if (d.l && !key.startsWith("L:")) {
          report.unread.push({ name: `law ${source.name(key)}`, reason: "law declared outside LAWS.bend is not verified" });
        }
      }
    }
    if (report.unread.length) {
      writeFileSync(back, [...source.imports, "", ...report.unread.map((p) => `# Unread: ${p.name}: ${p.reason}`)].join("\n") + "\n");
      return report;
    }
    const c = new Catalog(source, spec, rows);
    const used = new Set<string>();
    const checked = new Set<string>();
    const incomplete = new Set<string>();
    const outsideKeys = new Map<string, string>();
    lines.push(...source.imports, "");
    report.unread.push(...c.errors);
    if (c.outside.length) {
      report.outside.push(...c.outside);
      writeFileSync(back, [...lines, ...c.outside.map((p) => `# Outside: ${p.name}: ${p.reason}`)].join("\n") + "\n");
      return report;
    }
    if (c.functions.size) report.checkedBy = {};
    let coreConfirmedAll = false;
    let component: ReadonlySet<string> | undefined;
    let coreProofFile: string | undefined;
    let pendingSyntax: (() => Promise<EffectsCoreResult>) | undefined;
    const hasPolySpecs = Boolean(spec.dataParams?.size) || Boolean(spec.predicates?.size) || [...spec.defs.values()].some((d) => d.typeParams?.length);
    const hasImports = /^from |^use /m.test(text);
    if (hasImports && hasPolySpecs && !readerStringHelpersOk(text)) {
      report.unread.push({ name: "whole-file", reason: "invalid string helpers" });
    }
    if (!report.unread.length && !hasPolySpecs && hasImports) {
      progress?.("spec core");
      const direct = await checkSpecCore(engine, kernel, out, {
        lawsPath: laws,
        workDir: dirname(back),
        deferWholeFile: true,
        preloaded: { read, manifest, rows, specText: text, spec, source, catalog: new Catalog(source, spec, rows) },
      });
      let coreSpec: EffectsCoreResult = direct;
      let syntaxChecked = coreSpec.wholeFileChecked;
      if (!(direct.wholeFileChecked && direct.component) && !direct.errors.length && !direct.outside.length && direct.fallback.length) {
        const checkEffects = () => checkEffectsCore(engine, kernel, out, {
          lawsPath: laws,
          workDir: dirname(back),
          wholeFileAlreadyChecked: coreSpec.wholeFileChecked,
          preloaded: { read, manifest, rows, specText: text, spec, source, catalog: new Catalog(source, spec, rows) },
        });
        // Above both cores' shared size limit, effects can only check syntax.
        // Try the reader equations first: a counterexample already rejects
        // the crate. Never publish a proof before discharging the syntax gate.
        if (!syntaxChecked && Buffer.byteLength(text) > MAX_CORE_SPEC_BYTES) {
          pendingSyntax = checkEffects;
        } else {
          progress?.("effects core");
          const effSpec = await checkEffects();
          syntaxChecked ||= effSpec.wholeFileChecked;
          const hasMeanings = effSpec.wholeFileChecked && (effSpec.component !== undefined || (!effSpec.fallback.length && effSpec.checked.length > 0));
          if (effSpec.errors.length || effSpec.outside.length || hasMeanings) {
            coreSpec = effSpec;
          } else if (effSpec.fallback.length && !effSpec.fallback.every((p) => /U32 wrap|Word|F32 float/.test(p.reason))) {
            coreSpec = effSpec;
          }
        }
      }
      if (coreSpec.errors.length) {
        report.functions = c.functions.size;
        report.unread.push(...coreSpec.errors);
      } else if (coreSpec.outside.length) {
        report.functions = c.functions.size;
        report.outside.push(...coreSpec.outside);
        for (const p of coreSpec.outside) {
          const fn = c.functions.get(p.name);
          if (fn) outsideKeys.set(fn.key, c.source.name(fn.key));
        }
      } else if (!syntaxChecked && !pendingSyntax && ![...spec.defs.keys(), ...spec.guards.keys()].some((name) => name.startsWith("_"))) {
        // A preferred diagnostic can come from the first core even when
        // the second proved syntax. Never infer a proof from that reason.
        report.unread.push({ name: "whole-file", reason: "neither core checked the whole specification" });
      } else if (coreSpec.wholeFileChecked && !coreSpec.fallback.length && coreSpec.checked.length) {
        const coreSet = new Set(coreSpec.checked);
        const allMappedInCore = [...c.functions.keys()].every((name) => coreSet.has(name));
        if (allMappedInCore) {
          coreConfirmedAll = true;
          coreProofFile = coreSpec.proofFile;
          report.functions = c.functions.size;
          const eqs = coreSpec.equations ?? c.functions.size;
          report.equations = eqs;
          report.confirmed = eqs;
          for (const [name, fn] of c.functions) {
            checked.add(fn.key);
            report.checkedBy![name] = "core";
          }
          for (const h of coreSpec.checked) used.add(h);
          for (const u of coreSpec.used ?? []) used.add(u);
        } else {
          for (const name of c.functions.keys()) {
            if (!coreSet.has(name)) (report.fallback ??= []).push({ name, reason: "not covered by spec core" });
          }
        }
      } else if (coreSpec.fallback.length) {
        if (coreSpec.wholeFileChecked && coreSpec.component) component = new Set(coreSpec.component);
        (report.fallback ??= []).push(...coreSpec.fallback);
      }
    }
    if (!coreConfirmedAll && !report.unread.length && !report.outside.length) {
      for (const [name, fn] of c.functions) {
        progress?.(name);
        report.functions++;
        const before = report.confirmed;
        const failures = report.unread.length;
        const outsideBefore = report.outside.length;
        let n = 0;
        for (const clause of fn.def.clauses) {
          let parts: Clause[];
          try { parts = cases(c, clause); }
          catch (e) { report.equations++; report.unread.push({ name, reason: message(e) }); continue; }
          for (const row of parts) {
            const law = `back_${name}_${++n}`;
            report.equations++;
            try {
              const goal = possible(() => obligation(c, readerInstance(c, fn), row));
              if (!goal) { report.equations--; continue; }
              const product = component?.has(name) ? undefined : productProof(c, rows, fn);
              // This induction needs several declarations, not a single tryLaw.
              // Check them together before crediting either caller or auxiliary.
              if (product) {
                writeFileSync(back, [...source.imports, "", product.text].join("\n"));
                await source.checkFile(back);
              }
              const proof = product ?? prove(c, goal, row, law);
              for (const helper of proof.used) used.add(helper);
              for (const pattern of row.patterns) if (pattern.head === "$word" && pattern.args[1]) used.add(pattern.args[1].head);
              lines.push(proof.text);
              report.equations += proof.count - 1;
              report.confirmed += proof.count;
            } catch (e) {
              if (e instanceof NaNPayload) {
                report.equations--;
                report.outside.push({ name: law, reason: e.message });
                outsideKeys.set(fn.key, c.source.name(fn.key));
                for (const model of c.models.keys()) used.add(model);
                continue;
              }
              report.unread.push({ name: law, reason: source.explain(e) });
            }
          }
        }
        if (report.confirmed === before && report.unread.length === failures && report.outside.length === outsideBefore) {
          report.unread.push({ name, reason: "no reachable equation proved" });
        }
        if (report.confirmed > before && report.unread.length === failures && report.outside.length === outsideBefore) {
          checked.add(fn.key);
          // In mixed files the entire reader (guards and auxiliary accounting
          // included) is still mandatory. The selected core independently proved
          // the closed component against the *same* whole file.
          report.checkedBy![name] = component?.has(name) ? "core" : "reader";
        } else {
          incomplete.add(fn.key);
        }
      }
    }
    if (pendingSyntax) {
      if (!report.unread.length) {
        progress?.("effects core");
        const result = await pendingSyntax();
        report.unread.push(...result.errors);
        if (!result.wholeFileChecked || result.outside.length) {
          report.unread.push({ name: "whole-file", reason: "missing whole-file proof for oversized specification" });
        }
      }
      if (report.unread.length) {
        report.confirmed = 0;
        delete report.checkedBy;
        writeFileSync(back, "# Unconfirmed: oversized specification failed verification\n");
        return report;
      }
    }
    const outsideDeps = new Map(outsideKeys);
    for (const [key, root] of outsideDeps) {
      for (const caller of c.callers.get(key) ?? []) {
        if (!outsideDeps.has(caller)) outsideDeps.set(caller, root);
      }
    }
    const lawOutsideDep = (name: string): string | undefined => {
      if (!outsideDeps.size) return;
      const decl = source.book.tlds[`L:${name}`];
      if (decl?.$ !== "Def") return;
      const seen = (node: unknown): string | undefined => {
        if (!node || typeof node !== "object") return;
        if ("$" in node && node.$ === "Ref" && "k" in node && typeof node.k === "string") {
          return outsideDeps.get(node.k);
        }
        for (const v of Object.values(node)) {
          const hit = seen(v);
          if (hit) return hit;
        }
      };
      return seen(JSON.parse(source.bend.term_key(source.bend.term_lower(decl.T))));
    };
    let hasReaderLaws = false;
    if (!report.unread.length && !report.outside.length && spec.predicates?.size) {
      for (const pred of spec.predicates.values()) {
        progress?.(`predicate ${pred.name}`);
        try {
          const checkedPred = checkPredicate(c, pred);
          lines.push(checkedPred.text);
          for (const h of checkedPred.used) used.add(h);
        } catch (e) {
          report.unread.push({ name: `predicate ${pred.name}`, reason: source.explain(e) });
        }
      }
    }
    const statements = lawStatements(manifest, spec, read);
    const bendLaws = Object.entries(source.book.tlds)
      .filter(([key, d]) => key.startsWith("L:") && d.$ === "Def" && d.l)
      .map(([key]) => key.slice(2));
    const bendLawSet = new Set(bendLaws);
    // Independently verify any manifest-claimed skipped laws against Bend's book:
    // only laws using custom propositions that Rattle cannot state may be skipped.
    const manifestObj = JSON.parse(manifest) as { skipped_laws?: { name?: unknown; reason?: unknown }[] };
    const translatedAdtKeys = new Set(
      [...c.adtBend.values()].flatMap((b) =>
        [c.byName.get(`K.${b}`), c.byName.get(`L.${b}`), c.byName.get(b)].filter((k): k is string => Boolean(k))),
    );
    const skippedLawSet = new Set<string>();
    const skippedList: Problem[] = [];
    if (Array.isArray(manifestObj.skipped_laws)) {
      for (const entry of manifestObj.skipped_laws) {
        if (!entry || typeof entry.name !== "string" || typeof entry.reason !== "string") continue;
        if (statements.has(entry.name) || !bendLawSet.has(entry.name)) continue;
        if (isCustomPropLaw(source, entry.name, translatedAdtKeys)) {
          skippedLawSet.add(entry.name);
          skippedList.push({ name: `law ${entry.name}`, reason: entry.reason });
        }
      }
    }
    if (skippedList.length) report.skippedLaws = skippedList;
    if (statements.size || bendLaws.length) report.laws = 0;
    if (statements.size && !laws) report.unread.push({ name: "laws", reason: "needs --laws LAWS.bend" });
    else if (statements.size && laws) {
      report.lawsCheckedBy = {};
      progress?.("laws core");
      const coreLaws: CoreLawsResult = hasPolySpecs
        ? { checked: [], fallback: [...statements.keys()].map((name) => ({ name, reason: "polymorphic specs" })), outside: [], errors: [] }
        : await checkLawsCore(engine, kernel, laws, out, {
            proved,
            workDir: dirname(back),
            skipped: skippedLawSet,
            preloaded: { read, manifestText: manifest, rows, specText: text, spec, statements, source, catalog: c },
          });
      for (const helper of coreLaws.used ?? []) used.add(helper);
      for (const name of coreLaws.checked) {
        const dep = lawOutsideDep(name);
        if (dep) {
          report.outside.push({ name: `law ${name}`, reason: `depends on ${dep}, which is outside what read-back confirms` });
          continue;
        }
        report.laws!++;
        report.lawsCheckedBy[name] = "core";
      }
      for (const p of coreLaws.outside) report.outside.push({ name: `law ${p.name}`, reason: p.reason });
      for (const p of coreLaws.errors) {
        const label = p.name === "crate" || p.name === "LawsCore" ? p.name : `law ${p.name}`;
        report.unread.push({ name: label, reason: p.reason });
      }
      let readerLawLimitUsed = false;
      const limitVerifier = coreLaws.fallback.length ? new LawLimitVerifier(c) : undefined;
      const readerLawBlocks: string[] = [];
      for (const fb of coreLaws.fallback) {
        const statement = statements.get(fb.name);
        if (!statement) {
          report.unread.push({ name: `law ${fb.name}`, reason: "Rattle does not state this law" });
          continue;
        }
        if (statement.hasLet) {
          report.unread.push({ name: `law ${fb.name}`, reason: `target let requires the law core: ${fb.reason}` });
          continue;
        }
        progress?.(`law ${fb.name} (reader)`);
        (report.fallback ??= []).push({ name: `law ${fb.name}`, reason: fb.reason });
        try {
          const law = await readLaw(c, fb.name, statement, limitVerifier);
          readerLawBlocks.push(law.text);
          if (law.hasLimits) readerLawLimitUsed = true;
          for (const helper of law.used) used.add(helper);
          const dep = lawOutsideDep(fb.name);
          if (law.less && !proved) report.outside.push({ name: `law ${fb.name}`, reason: law.less });
          else if (dep) report.outside.push({ name: `law ${fb.name}`, reason: `depends on ${dep}, which is outside what read-back confirms` });
          else {
            report.laws!++;
            report.lawsCheckedBy[fb.name] = "reader";
          }
        } catch (e) {
          if (e instanceof NaNPayload) {
            report.outside.push({ name: `law ${fb.name}`, reason: e.message });
            for (const model of c.models.keys()) used.add(model);
            continue;
          }
          report.unread.push({ name: `law ${fb.name}`, reason: source.explain(e) });
        }
      }
      if (readerLawLimitUsed && limitVerifier) {
        limitVerifier.copyFilesTo(dirname(back));
        lines.splice(source.imports.length, 0, ...LIMIT_IMPORTS);
        const defsText = limitVerifier.definitionsText();
        if (defsText) lines.push(defsText);
      }
      lines.push(...readerLawBlocks);
      if (readerLawBlocks.length) hasReaderLaws = true;
    }
    // Every law that Bend sees in LAWS.bend and every law in the Rattle crate must be
    // accounted for by Bend's own book, never by a regex over source text.
    const outsideLaws = new Set(report.outside.filter((p) => p.name.startsWith("law ")).map((p) => p.name.slice(4)));
    const unreadLaws = new Set(report.unread.filter((p) => p.name.startsWith("law ")).map((p) => p.name.slice(4)));
    for (const name of bendLaws) {
      if (skippedLawSet.has(name)) continue;
      if (!statements.has(name)) {
        if (!unreadLaws.has(name)) {
          report.unread.push({ name: `law ${name}`, reason: "Rattle does not prove it" });
          unreadLaws.add(name);
        }
      } else if (!report.lawsCheckedBy?.[name] && !outsideLaws.has(name) && !unreadLaws.has(name)) {
        report.unread.push({ name: `law ${name}`, reason: "Bend sees this law, but read-back did not check it" });
        unreadLaws.add(name);
      }
    }
    for (const name of statements.keys()) {
      if (!bendLawSet.has(name)) {
        if (laws && !unreadLaws.has(name)) {
          report.unread.push({ name: `law ${name}`, reason: "LAWS.bend does not have it" });
          unreadLaws.add(name);
        }
      } else if (!report.lawsCheckedBy?.[name] && !outsideLaws.has(name) && !unreadLaws.has(name)) {
        report.unread.push({ name: `law ${name}`, reason: "Rattle states this law, but read-back did not check it" });
        unreadLaws.add(name);
      }
    }
    if ((bendLaws.length || statements.size) && !report.unread.length &&
        ((report.laws ?? 0) + outsideLaws.size + skippedLawSet.size !== bendLaws.length ||
          bendLaws.length !== statements.size + skippedLawSet.size)) {
      report.unread.push({
        name: "laws",
        reason: `law count mismatch: Bend saw ${bendLaws.length}, Rattle stated ${statements.size}, skipped ${skippedLawSet.size}, read-back accounted for ${(report.laws ?? 0) + outsideLaws.size + skippedLawSet.size}`,
      });
    }
    for (const key of incomplete) checked.delete(key);
    if (!coreConfirmedAll && !report.unread.length && !report.outside.length) verifyApplyCases(c, used, lines, report);
    account(c, report, checked);
    if (!coreConfirmedAll) report.unread.push(...checkGuards(c, rows.guarded.values(), report.outside, lines));
    // Unfolding one continuation is not evidence for its siblings.
    let dead: Set<string> | undefined;
    for (const [name, origin] of c.generated) {
      if (!/^(resume|apply|start)\./.test(origin) || !used.has(name)) continue;
      const type = spec.defs.get(name)!.types[0]!;
      for (const tag of spec.data.get(type)?.keys() ?? []) {
        if (used.has(`${name}:${tag}`)) continue;
        if (!coreConfirmedAll && origin.startsWith("resume.") && (dead ??= deadContinuations(c)).has(tag)) {
          lines.push(`# ${name}: ${tag} occurs only in unselected constant branches`);
          continue;
        }
        // start runs local programs only. A handle belongs to the host.
        const guard = spec.guards.get(`${name}_fits`);
        if (origin.startsWith("start.") && tag === `${type}Handle` && rows.guarded.has(name) &&
            guard && guard.types.join() === `${type},Bool`) {
          cover(spec.data, [type], guard.clauses.map((r) => r.patterns), guard.name);
          const fits = select(c, guard, [expr(tag, expr("#id"))]);
          if (fits.head === "false" && !fits.args.length) {
            lines.push(`# ${name}: ${tag} excluded by ${guard.name}`);
            continue;
          }
        }
        report.unread.push({ name, reason: `unread case ${tag}` });
      }
    }
    for (const name of spec.defs.keys()) {
      if (!used.has(name) && !c.functions.has(name) && !c.errors.some((p) => p.name === name)) {
        report.unread.push({ name, reason: "unread auxiliary definition" });
      }
    }
    if (!report.equations && !report.unread.length && !report.outside.length) reject("no runtime equations");
    if (coreConfirmedAll && coreProofFile && lines.length <= source.imports.length + 1) {
      renameSync(coreProofFile, back);
    } else {
      for (const p of report.outside) lines.push(`# Outside: ${p.name}: ${p.reason}`);
      for (const p of report.expanded ?? []) lines.push(`# ${p.name}: ${p.reason}`);
      for (const p of report.unread) lines.push(`# Unread: ${p.name.replace(/\s/g, " ")}`);
      writeFileSync(back, lines.join("\n") + "\n");
      if (report.confirmed && (!coreConfirmedAll || hasReaderLaws)) {
        progress?.("whole proof file");
        await source.checkFile(back);
      }
    }
  } catch (e) {
    report.confirmed = 0;
    delete report.expanded;
    report.unread.push({ name: "crate", reason: message(e) });
    writeFileSync(back, "# Unconfirmed: " + message(e).replace(/\s+/g, " ").slice(0, 500) + "\n");
  }
  return report;
}

const DEFAULT_MEMORY_LIMIT_MB = 4096;

function readRssKb(pid: number): number {
  if (process.platform === "linux") {
    try {
      const st = readFileSync(`/proc/${pid}/status`, "utf8");
      return Number(/^VmRSS:\s+(\d+)\s+kB/m.exec(st)?.[1] ?? 0);
    } catch {
      return 0;
    }
  }
  if (process.platform === "win32") {
    // WorkingSet64 is in bytes. Do not parse localized tasklist columns.
    const res = Bun.spawnSync(["powershell.exe", "-NoProfile", "-NonInteractive", "-Command",
      `(Get-Process -Id ${pid} -ErrorAction SilentlyContinue).WorkingSet64`], { stdout: "pipe", stderr: "ignore" });
    return Number(res.stdout.toString().trim()) / 1024 || 0;
  }
  const res = Bun.spawnSync(["ps", "-o", "rss=", "-p", String(pid)], { stdout: "pipe", stderr: "ignore" });
  return Number(res.stdout.toString().trim()) || 0;
}

async function runGuarded(out: string, limitMB: number): Promise<never> {
  const trace = Boolean(process.env.B2R_TRACE_CHECK);
  const child = Bun.spawn(checkerCommand(import.meta.path), {
    env: { ...process.env, B2R_MEMORY_GUARD: "1", B2R_TRACE_CHECK: "1" }, stdout: "pipe", stderr: "pipe",
  });
  let forwarded: NodeJS.Signals | undefined;
  const handlers: Record<"SIGTERM" | "SIGINT", () => void> = {
    SIGTERM: () => { forwarded = "SIGTERM"; try { child.kill("SIGKILL"); } catch {} process.off("SIGTERM", handlers.SIGTERM); process.kill(process.pid, "SIGTERM"); },
    SIGINT: () => { forwarded = "SIGINT"; try { child.kill("SIGKILL"); } catch {} process.off("SIGINT", handlers.SIGINT); process.kill(process.pid, "SIGINT"); },
  };
  process.on("SIGTERM", handlers.SIGTERM);
  process.on("SIGINT", handlers.SIGINT);

  let lastPhase = "";
  let exceededMB: number | undefined;
  const timer = setInterval(() => {
    const rssKb = readRssKb(child.pid);
    if (rssKb > limitMB * 1024) {
      exceededMB = Math.round(rssKb / 1024);
      clearInterval(timer);
      try { child.kill("SIGKILL"); } catch {}
    }
  }, process.platform === "linux" ? 50 : 250);

  const pumpStdout = (async () => {
    const r = child.stdout.getReader();
    for (;;) {
      const { done, value } = await r.read();
      if (done) break;
      process.stdout.write(value);
    }
  })();
  const pumpStderr = (async () => {
    const dec = new TextDecoder();
    let buf = "";
    const r = child.stderr.getReader();
    const emit = (line: string, nl: string) => {
      const m = /^CHECKING (.*)$/.exec(line);
      if (m) { lastPhase = m[1]!; if (trace) process.stderr.write(line + nl); }
      else process.stderr.write(line + nl);
    };
    for (;;) {
      const { done, value } = await r.read();
      if (done) break;
      buf += dec.decode(value, { stream: true });
      for (let i = buf.indexOf("\n"); i >= 0; i = buf.indexOf("\n")) {
        emit(buf.slice(0, i), "\n");
        buf = buf.slice(i + 1);
      }
    }
    buf += dec.decode();
    if (buf) emit(buf, "");
  })();

  const [code] = await Promise.all([child.exited, pumpStdout, pumpStderr]);
  clearInterval(timer);
  process.off("SIGTERM", handlers.SIGTERM);
  process.off("SIGINT", handlers.SIGINT);

  if (exceededMB !== undefined || (!forwarded && (code === 137 || child.signalCode === "SIGKILL"))) {
    const where = lastPhase ? ` during ${lastPhase}` : "";
    const detail = exceededMB !== undefined ? `${exceededMB} MB > ${limitMB} MB${where}` : `killed (limit ${limitMB} MB)${where}`;
    const reason = `memory limit exceeded (${detail})`;
    const back = join(out, "roundtrip/Back.bend");
    mkdirSync(dirname(back), { recursive: true });
    writeFileSync(back, `# Unconfirmed: ${reason}\n`);
    console.error(`UNREAD crate: ${reason}`);
    console.log("ROUNDTRIP functions=0 equations=0 confirmed=0 outside=0 unread=1");
    process.exit(1);
  }
  process.exit(code);
}

if (import.meta.main) {
  const path = { type: "string" } as const;
  const { kernel, laws, out, "memory-limit": memoryLimitArg } = parseArgs({
    options: { kernel: path, laws: path, out: path, "memory-limit": path },
  }).values;
  if (!kernel || !out) reject("usage: bun checker/roundtrip.ts --kernel K.bend [--laws LAWS.bend] --out CRATE [--memory-limit MB]");
  const rawLimit = memoryLimitArg ?? process.env.B2R_MEMORY_LIMIT_MB;
  const limitMB = rawLimit === undefined ? DEFAULT_MEMORY_LIMIT_MB : Number(rawLimit);
  if (!Number.isFinite(limitMB) || limitMB < 0) reject(`invalid --memory-limit ${rawLimit}`);
  if (limitMB > 0 && !process.env.B2R_MEMORY_GUARD) await runGuarded(out, limitMB);
  deepen(import.meta.path);
  const progress = process.env.B2R_TRACE_CHECK ? (phase: string) => console.error(`CHECKING ${phase}`) : undefined;
  const report = await roundtrip(await compiler(), kernel, out, { laws, progress });
  for (const { name, reason } of report.outside) console.error(`OUTSIDE ${name}: ${reason}`);
  for (const { name, reason } of report.expanded ?? []) console.error(`EXPANDED ${name}: ${reason}`);
  for (const { name, reason } of report.unread) console.error(`UNREAD ${name}: ${reason.replace(/\s+/g, " ").slice(0, 360)}`);
  for (const line of formatAttribution(report)) console.log(line);
  console.log(summary(report));
  if (report.unread.length || report.equations !== report.confirmed) process.exitCode = 1;
}
