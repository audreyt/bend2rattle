import { cover, type Claim, type Predicate, type Statement } from "./antt.ts";
import { typeLevel, type Catalog } from "./catalog.ts";
import { app, bind, possible, type Scope } from "./clauses.ts";
import { usesFloatBits } from "./crate.ts";
import { LawLimitVerifier, lawTerms, type BoundVar, type Open } from "./law_limits.ts";
import { infer } from "./primitives.ts";
import { Reader } from "./reader.ts";
import { reject } from "./source.ts";
import { NAN_PAYLOAD_REASON, NaNPayload } from "./tables.ts";
import { io } from "./types.ts";

function predicateNames(key: string): string[] {
  const stem = key.replace(/^[KL]:|^(?:\.\.\/)+|^0x[0-9a-f]+\//, "").replace(/\W/g, "_");
  return [stem, `k_${stem}`];
}

function resolvePredKey(c: Catalog, anttName: string): string {
  if (!c.specs.predicates?.has(anttName)) reject(`unknown predicate ${anttName}`);
  const { book } = c.source;
  for (const [k, d] of Object.entries(book.tlds)) {
    if (d.$ !== "Def" || !d.v || d.u || d.x) continue;
    if (predicateNames(k).includes(anttName) && typeLevel(c.source.signature(d.T).result)) return k;
  }
  reject(`unknown predicate ${anttName}`);
}

export function checkPredicate(c: Catalog, pred: Predicate): { text: string; used: Set<string>; count: number } {
  const key = resolvePredKey(c, pred.name);
  const sig = c.source.signature(c.source.book.tlds[key]!.T);
  if (sig.params.length !== pred.types.length) reject(`predicate arity of ${pred.name}`);
  sig.params.forEach((p, i) => c.register(p.type, pred.types[i]!));
  cover(c.data, pred.types, pred.clauses.map((cl) => cl.patterns), pred.name);
  const bendName = c.source.name(key);
  const used = new Set<string>();
  const proofs: string[] = [];
  let count = 0;

  const writeClaim = (reader: Reader, cl: Claim, scope: Scope): string => {
    if (cl.op === "⊥") return "Empty";
    if (cl.op === "⊤") return "Unit";
    if (cl.op === "pred") {
      const pKey = resolvePredKey(c, cl.expr.head);
      const pSig = c.source.signature(c.source.book.tlds[pKey]!.T);
      if (cl.expr.args.length !== pSig.params.length) reject(`predicate call arity for ${cl.expr.head}`);
      const readArgs = cl.expr.args.map((a, i) => reader.read(a, pSig.params[i]!.type, scope));
      return app(c.source.name(pKey), readArgs);
    }
    if (cl.op === "×") return `Pair(${writeClaim(reader, cl.parts[0], scope)}, ${writeClaim(reader, cl.parts[1], scope)})`;
    if (cl.op === "⊎") return `Or(${writeClaim(reader, cl.parts[0], scope)}, ${writeClaim(reader, cl.parts[1], scope)})`;
    if (cl.op === "→") return `(${writeClaim(reader, cl.parts[0], scope)} -> ${writeClaim(reader, cl.parts[1], scope)})`;
    if (cl.op === "≡" || cl.op === "≢") {
      // ℕ alone cannot distinguish a U32 payload from a Nat. Use the bound
      // fields or the callee's signature, then have Bend check the equation.
      const ty = infer(c, cl.sides[0], scope) ?? infer(c, cl.sides[1], scope) ?? reader.choose("Nat", "U32");
      const [a, b] = cl.sides.map((s) => reader.read(s, ty, scope));
      return `{${a} ${cl.op === "≢" ? "!=" : "=="} ${b} : ${ty}}`;
    }
    reject(`unsupported claim ${cl.op} inside predicate ${pred.name}`);
  };

  for (const [idx, row] of pred.clauses.entries()) {
    const scope: Scope = new Map();
    const xs = possible(() => row.patterns.map((p, i) => bind(c, p, sig.params[i]!.type, scope)));
    if (!xs) continue;
    const lhs = app(bendName, xs);
    const args = [...scope.values()].filter((v) => !v.inline);
    const lawName = `pred_${pred.name.replace(/\W/g, "_")}_${idx}`;
    let ok = false;
    let lastErr = "";
    for (let n = 0, limit = 1; n < limit; n++) {
      const reader = new Reader(c, n === 32 ? -1 : n);
      let rhs: string;
      try { rhs = writeClaim(reader, row.body, scope); }
      catch (e) { lastErr ||= c.source.explain(e); continue; }
      finally { limit = Math.max(limit, Math.min(33, 2 ** reader.choices)); }
      const text = [
        `law ${lawName}:`,
        ...args.map((v) => `  for ${v.erased ? "-" : ""}${v.text}: ${v.type}`),
        `  {${lhs} == ${rhs} : ${sig.result}}`,
        `def ${app(lawName, args.map((v) => v.text))}:`,
        "  {==}",
        "",
      ].join("\n");
      const err = c.source.tryLaw(text);
      if (!err) {
        proofs.push(text);
        for (const h of reader.used) used.add(h);
        count++;
        ok = true;
        break;
      }
      lastErr ||= err;
    }
    if (!ok) reject(lastErr || `failed predicate clause ${lawName}`);
  }
  return { text: proofs.join("\n"), used, count };
}

type Var = { name: string; type: string; q: string };
/** A value of the law in LAWS.bend, made of the variables of the one that Rattle proves. */
type Value = { term: object; text: string };
const QUANTITY: Record<string, string> = { None: "-", Many: "+", Lone: "" };

/**
 * Compare each part of the law in the Rattle file with the one in LAWS.bend. Then let Bend
 * prove that the two follow from each other. They need not look the same: Rattle has a
 * condition for each part of `P & Q`, and the fields of a record with a proof in it.
 */
export async function readLaw(
  c: Catalog,
  name: string,
  { given, says }: Statement,
  limitVerifier?: LawLimitVerifier,
): Promise<{ text: string; used: Set<string>; less?: string | undefined; hasLimits?: boolean }> {
  const { bend, book } = c.source;
  const decl = book.tlds[`L:${name}`];
  if (decl?.$ !== "Def" || !decl.l) reject("LAWS.bend does not have it");
  if (usesFloatBits(c.source, name, { given, says }, c.models)) throw new NaNPayload(NAN_PAYLOAD_REASON);
  const used = new Set<string>();
  const names: string[] = [];
  const varSlots: Var[][] = [];
  const pendingQuants: Var[] = [];
  const staticParams: Var[] = [];
  const flatVars = () => [...varSlots.flatMap((s) => s ?? []), ...pendingQuants];
  const scope: Scope = new Map();
  const boundVars = new Map<string, BoundVar>();
  const verifier = limitVerifier ?? new LawLimitVerifier(c);
  let scopedLimits = false;
  const scopedBody = (claim: Extract<Claim, { binder: unknown }>, type: string) => {
    const body = verifier.scopedBody(claim, type, staticParams);
    if (body !== claim.body) scopedLimits = true;
    return body;
  };
  const values = given.flatMap((g, at) => "op" in g ? [] : [{ ...g, at }]);
  const claims = given.flatMap((g, at) => "op" in g ? [{ claim: g, at }] : []);

  const { open, binder, apply } = lawTerms(c.source);
  const show = (t: unknown) => c.source.show(bend.term_lower(t, names.length), names);
  const fresh = (base: string) => {
    // A condition written as `P -> Q` has no name.
    let text = base === "_" ? "it" : base;
    for (let n = 2; names.includes(text) || ["proved", "given"].includes(text); n++) text = `${base === "_" ? "it" : base}_${n}`;
    return text;
  };
  const add = (at: number, base: string, type: string, q: string): Value => {
    const text = fresh(base);
    const slot = varSlots[at] ?? [];
    if (pendingQuants.length) {
      slot.push(...pendingQuants.splice(0));
    }
    slot.push({ name: text, type, q });
    varSlots[at] = slot;
    return { term: { $: "Var", k: text, i: names.push(text) - 1 }, text };
  };

  // Rattle has only the functions and programs that the kernel makes, one NaN, and no field
  // that Bend erases. So something can hold there for every value, or two values can be the
  // same, when it is not so in Bend.
  let less: string | undefined;
  const compare = (type: string, equation: boolean) => {
    for (const f of c.inside(type, names)) {
      if (f.type.startsWith("@") || io(f.type)) less ??= `Rattle does not have every ${f.type}`;
      else if (equation && f.type === "F32") less ??= "Rattle has one NaN, and Bend has many";
      else if (equation && f.erased && !f.proof) less ??= `Rattle does not have ${f.name}, which is a part of ${type}`;
    }
  };

  // `{a != b : T}` is a function from the equation to Empty.
  const denied = (t: Open) => {
    if (t.$ !== "All") return;
    const [from, to] = [open(t.A), open(t.B({ $: "Var", k: "_", i: names.length }))];
    return from.$ === "Eql" && to.$ === "ADT" && to.k === "Empty" ? from : undefined;
  };
  const isPredOpen = (t: Open): boolean => {
    if (t.$ !== "App" && t.$ !== "Ref") return false;
    let h = bend.term_lower(t, names.length);
    while (h.$ === "App") h = h.f;
    if (h.$ !== "Ref") return false;
    // Indexed data such as Word(n) also returns a type. Only a predicate
    // that resolves to this same Bend definition contributes a premise.
    const key = h.k;
    return predicateNames(key).some((name) => c.specs.predicates?.has(name) && resolvePredKey(c, name) === key);
  };
  const isClaim = (t: Open, depth = names.length): boolean => t.$ === "Eql" || denied(t) !== undefined ||
    (t.$ === "ADT" && (t.k === "Unit" || t.k === "Empty")) ||
    isPredOpen(t) ||
    (t.$ === "ADT" && t.k === "Either" && t.x.slice(-2).every((x) => isClaim(open(x), depth))) ||
    (t.$ === "All" && (() => {
      const b = open(t.B({ $: "Var", k: "_", i: depth }));
      return (b.$ === "ADT" && b.k === "Empty") || isClaim(b, depth + 1);
    })());
  // The type of an equation comes from LAWS.bend, because ℕ stands for several.
  const write = (reader: Reader, t: Open, claim: Claim, localScope: Scope = scope, localNames: string[] = names): string => {
    const equation = denied(t) ?? t;
    if (claim.op === "⊥") {
      if (t.$ !== "ADT" || t.k !== "Empty") reject(`⊥ does not fit ${c.source.show(bend.term_lower(t, localNames.length), localNames)}`);
      return "Empty";
    }
    if (claim.op === "⊤") {
      if (t.$ !== "ADT" || t.k !== "Unit") reject(`Unit does not fit ${c.source.show(bend.term_lower(t, localNames.length), localNames)}`);
      return "Unit";
    }
    if (claim.op === "pred") {
      const pKey = resolvePredKey(c, claim.expr.head);
      const pSig = c.source.signature(book.tlds[pKey]!.T);
      if (claim.expr.args.length !== pSig.params.length) reject(`predicate arity of ${claim.expr.head}`);
      const readArgs = claim.expr.args.map((a, i) => reader.read(a, pSig.params[i]!.type, localScope));
      return app(c.source.name(pKey), readArgs);
    }
    if ("parts" in claim) {
      if (claim.op === "→") {
        if (t.$ !== "All") reject("an implication instead of an equation");
        const a = write(reader, open(t.A), claim.parts[0]!, localScope, localNames);
        const b = write(reader, open(t.B({ $: "Var", k: "_", i: localNames.length })), claim.parts[1]!, localScope, [...localNames, "_"]);
        return `(${a} -> ${b})`;
      }
      if (claim.op === "⊎") {
        if (t.$ !== "ADT" || t.k !== "Either") reject("a choice instead of an equation");
        const [a, b] = t.x.slice(-2).map((x, i) => write(reader, open(x), claim.parts[i]!, localScope, localNames));
        return `Or(${a}, ${b})`;
      }
      if (t.$ !== "ADT" || t.k !== "Sigma") reject("a conjunction instead of an equation");
      const [left, right] = t.x.slice(-2);
      const r = open(right!);
      if (r.$ !== "Lam") reject("malformed conjunction");
      const a = write(reader, open(left!), claim.parts[0]!, localScope, localNames);
      const b = write(reader, open(r.f({ $: "Var", k: "_", i: localNames.length })), claim.parts[1]!, localScope, [...localNames, "_"]);
      return `Pair(${a}, ${b})`;
    }
    if ("binder" in claim) {
      if (claim.op === "∀") {
        if (t.$ !== "All") reject("a universal quantifier instead of an equation");
        const bType = c.numericType(c.source.show(bend.term_lower(t.A, localNames.length), localNames), localNames);
        if (claim.binder.type !== c.target(bType)) reject(`binder ${claim.binder.name}: expected ${c.target(bType)}, got ${claim.binder.type}`);
        if (open(t.A).$ === "ADT") c.register(bType, claim.binder.type);
        compare(bType, false);
        const bName = claim.binder.name;
        const nextNames = [...localNames, bName];
        const nextScope = new Map(localScope);
        nextScope.set(`law.${bName}`, { text: bName, type: bType });
        const body = write(reader, open(t.B({ $: "Var", k: bName, i: localNames.length })), scopedBody(claim, bType), nextScope, nextNames);
        return `(@${bName}: ${bType} -> ${body})`;
      }
      if (t.$ !== "ADT" || t.k !== "Sigma") reject("an existential instead of an equation");
      const [left, right] = t.x.slice(-2);
      const r = open(right!);
      if (r.$ !== "Lam") reject("malformed existential");
      const wType = c.numericType(c.source.show(bend.term_lower(left!, localNames.length), localNames), localNames);
      if (claim.binder.type !== c.target(wType)) reject(`witness ${claim.binder.name}: expected ${c.target(wType)}, got ${claim.binder.type}`);
      if (open(left!).$ === "ADT") c.register(wType, claim.binder.type);
      compare(wType, false);
      const wName = claim.binder.name;
      const nextNames = [...localNames, wName];
      const nextScope = new Map(localScope);
      nextScope.set(`law.${wName}`, { text: wName, type: wType });
      const body = write(reader, open(r.f({ $: "Var", k: wName, i: localNames.length })), scopedBody(claim, wType), nextScope, nextNames);
      return `(&${wName}: ${wType} -> ${body})`;
    }
    if (equation.$ !== "Eql" || (claim.op === "≢") !== (equation !== t)) reject(`${claim.op} does not fit ${c.source.show(bend.term_lower(t, localNames.length), localNames)}`);
    const type = c.numericType(c.source.show(bend.term_lower(equation.T, localNames.length), localNames), localNames);
    compare(type, true);
    const [a, b] = claim.sides.map((e) => reader.read(e, type, localScope));
    return `{${a} ${claim.op === "≢" ? "!=" : "=="} ${b} : ${type}}`;
  };
  // Of several readings, take the one that is this proposition.
  const settle = (type: () => unknown, claim: Claim): string => {
    const shown = show(type());
    let why = "";
    for (let n = 0, count = 1; n < count; n++) {
      const reader = new Reader(c, n === 32 ? -1 : n);
      let text: string;
      try {
        text = write(reader, open(type()), claim);
      } catch (e) {
        if (e instanceof NaNPayload) throw e;
        why ||= c.source.explain(e);
        continue;
      } finally {
        count = Math.max(count, Math.min(33, 2 ** reader.choices));
      }
      const context = flatVars();
      const said = c.source.states(["law read_claim:", ...context.map((v) => `  for ${v.q}${v.name}: ${v.type}`), `  ${text}`, ""].join("\n"),
        context.map((v) => ({ $: "Var", k: v.name, i: names.indexOf(v.name) })));
      if (c.source.agree(said, type(), names.length, c.omitted)) {
        for (const h of reader.used) used.add(h);
        return text;
      }
      why ||= `Rattle has ${text}, but LAWS.bend has ${shown}`;
    }
    return reject(why);
  };

  // Count how many user-written conditions LAWS.bend expects (including unpacked proof records & pairs).
  const compound = (t: Open, claim?: Claim) =>
    t.$ === "ADT" && t.k === "Sigma" && (claim?.op === "∃" || claim?.op === "×");
  // Keep open families such as Vec(n) intact in both passes.
  const binderType = (t: Open, text: string, bound: string[]) => t.$ === "ADT" ? c.numericType(text, bound) : text;
  const countBendClaims = (): number => {
    let total = 0;
    let valueIdx = 0;
    let claimIdx = claims.findIndex(({ claim }) => claim.op !== "≡");
    if (claimIdx < 0) claimIdx = claims.length;
    const countOne = (raw: unknown, d: number): number => {
      const t = open(raw);
      if (isClaim(t) || compound(t, claims[claimIdx]?.claim)) {
        claimIdx++;
        return 1;
      }
      if (t.$ === "Qnt") return 0;
      if (t.$ === "Typ" && values[valueIdx]?.type === "Type 0") {
        valueIdx++;
        return 0;
      }
      const bound = Array.from({ length: d }, (_, k) => `v${k}`);
      const shown = binderType(t, c.source.show(bend.term_lower(raw, d), bound), bound);
      const next = values[valueIdx];
      if (next && next.type === c.target(shown)) {
        valueIdx++;
        return 0;
      }
      if (t.$ !== "ADT") return 0;
      const adt = book.tlds[t.k];
      if (adt?.$ === "ADT" && adt.c.length === 1) {
        const ctor = adt.c[0]!;
        let f = apply(ctor.T, t.x);
        let sub = 0;
        let dd = d;
        while (f.$ === "All") {
          sub += countOne(f.A, dd);
          f = open(f.B({ $: "Var", k: f.k, i: dd++ }));
        }
        return sub;
      }
      return 0;
    };
    let cur = open(decl.T);
    let d = 0;
    while (cur.$ === "All" && !denied(cur)) {
      total += countOne(cur.A, d);
      cur = open(cur.B({ $: "Var", k: cur.k, i: d++ }));
    }
    return total;
  };
  const bendClaimCount = claims.length ? countBendClaims() : 0;
  const extraCount = Math.max(0, claims.length - bendClaimCount);
  const limitClaims = claims.slice(0, extraCount);
  const userClaims = claims.slice(extraCount);

  // Bend keeps what it computes inside a term. So each `type` here gives a new one.
  let value = 0, condition = 0;
  const take = (type: () => unknown, base: string, q: string): Value => {
    const t = open(type());
    const shown = binderType(t, show(type()), names);
    if (isClaim(t) || compound(t, userClaims[condition]?.claim)) {
      const { claim, at } = userClaims[condition++] ?? reject(`the condition ${base} is missing`);
      const v = add(at, base, settle(type, claim), q);
      // The fields of a record can need this proof.
      scope.set(`#${v.text}`, { text: v.text, type: shown, erased: q === "-" });
      return v;
    }
    if (t.$ === "Qnt") {
      const text = fresh(base);
      const param = { name: text, type: shown, q };
      pendingQuants.push(param);
      staticParams.push(param);
      const v: Value = { term: { $: "Var", k: text, i: names.push(text) - 1 }, text };
      scope.set(text, { text, type: shown, erased: true });
      return v;
    }
    const next = values[value];
    if (t.$ === "Typ" && next?.type === "Type 0") {
      value++;
      const v = add(next.at, next.name, shown, q);
      staticParams.push({ name: v.text, type: shown, q });
      scope.set(next.name, { text: v.text, type: shown, erased: true, typeVar: true });
      return v;
    }
    if (next && next.type === c.target(shown)) {
      if (t.$ === "ADT") c.register(shown, next.type);
      compare(shown, false);
      value++;
      const v = add(next.at, next.name, shown, q);
      scope.set(`law.${next.name}`, { text: v.text, type: shown });
      boundVars.set(next.name, { name: v.text, bendType: shown, anttType: next.type });
      return v;
    }
    const adt = t.$ === "ADT" ? book.tlds[t.k] : undefined;
    const ctor = adt?.$ === "ADT" && adt.c.length === 1 ? adt.c[0]! : reject(`no variable for ${base}: ${shown}`);
    const parts: Value[] = [];
    const fields = () => {
      const record = open(type());
      if (record.$ !== "ADT") reject(`expected a record for ${base}`);
      return apply(ctor.T, [...record.x, ...parts.map((p) => p.term)]);
    };
    for (let f = fields(); f.$ === "All"; f = fields()) parts.push(take(() => binder(fields()).A, `${base}_${f.k}`, f.q.$ === "None" ? "-" : q || QUANTITY[f.q.$]!));
    return { term: { $: "Ctr", k: ctor.k, x: parts.map((p) => p.term) }, text: `${c.source.name(ctor.k)}{${parts.map((p) => p.text).join(", ")}}` };
  };

  const taken: Taken[] = [];
  const rest = () => taken.reduce<unknown>((T, { value: v }) => binder(T).B(v.term), decl.T);
  for (let t = open(rest()); t.$ === "All" && !denied(t); t = open(rest())) {
    const q = QUANTITY[t.q.$]!;
    taken.push({ base: t.k, q, value: take(() => binder(rest()).A, t.k, q) });
  }
  if (value < values.length) reject(`the variable ${values[value]!.name} is not in LAWS.bend`);
  if (condition < userClaims.length) reject(`it has ${claims.length} conditions, and LAWS.bend has ${condition}`);

  // Verify every leading added domain limit verbatim from src/laws.rt and specs/Lib.antt in Bend.
  const limitProofAt = new Map<Var, string>();
  for (const { claim, at } of limitClaims) {
    const { prop, proof } = verifier.verifyClaim(claim, boundVars, staticParams);
    const limName = fresh(`_lim${at}`);
    const variable = { name: limName, type: prop, q: "-" };
    varSlots[at] = [variable];
    limitProofAt.set(variable, proof);
  }
  const conclusion = settle(rest, says);
  const hasLimits = scopedLimits || limitProofAt.size > 0;
  if (hasLimits) for (const h of verifier.used) used.add(h);

  return {
    text: await proofs(c, name, decl.T, taken, flatVars(), conclusion, fresh, limitProofAt, hasLimits ? verifier : undefined),
    used,
    less,
    hasLimits,
  };
}

type Taken = { readonly base: string; readonly q: string; readonly value: Value };
/** Two laws for Bend: the one in LAWS.bend from the one that Rattle proves, and the other way round. */
async function proofs(
  c: Catalog,
  name: string,
  T: unknown,
  taken: readonly Taken[],
  vars: readonly Var[],
  conclusion: string,
  fresh: (base: string) => string,
  limitProofAt: ReadonlyMap<Var, string>,
  verifier?: LawLimitVerifier,
): Promise<string> {
  const { bend, book } = c.source;
  // The variables that LAWS.bend has. One that Rattle has too keeps its name.
  const params: Var[] = [];
  const { binder } = lawTerms(c.source);
  const print = (t: unknown) => c.source.show(bend.term_lower(t, params.length), params.map((p) => p.name));
  let source = T;
  for (const { base, q, value } of taken) {
    const param = binder(source);
    const own = vars.some((v) => v.name === value.text) ? value.text : fresh(base);
    const type = print(param.A);
    source = param.B({ $: "Var", k: own, i: params.length });
    params.push({ name: own, type, q });
  }
  const written = print(source);
  const arrow = (vs: readonly Var[], end: string) => [...vs.map((v) => `@${v.q}${v.name}: ${/^[@&]| (?:->|&|\|) /.test(v.type) ? `(${v.type})` : v.type}`), vs.length && (end.includes(";") || /^[@&]/.test(end)) ? `(${end})` : end].join(" -> ");
  const call = (f: string, xs: readonly string[]) => xs.length ? app(f, [...xs]) : f;
  const law = (id: string, first: string, type: string, vs: readonly Var[], end: string, proof: readonly string[]) => [`law ${id}:`, `  for ${first}: ${type}`,
    ...vs.map((v) => `  for ${v.q}${v.name}: ${v.type}`), `  ${end.startsWith("&") ? `(${end})` : end}`, `def ${app(id, [first, ...vs.map((v) => v.name)])}:`, ...proof, ""].join("\n");
  // Take apart what Rattle has in parts.
  const lines = taken.flatMap(({ value }, i) => value.text === params[i]!.name ? [] : [`match ${params[i]!.name}:`, `  case ${value.text}:`]);
  lines.push(call("proved", vars.map((v) => limitProofAt.get(v) ?? v.name)));
  const id = `law_${name.replace(/\W/g, "_")}`;
  const one = law(`${id}_1`, "proved", arrow(vars, conclusion), params, written, lines.map((line, i) => `${"  ".repeat(i - Number(line.startsWith("  ")) + 1)}${line}`));
  const two = law(`${id}_2`, "given", arrow(params, written), vars, conclusion, [`  ${call("given", taken.map((t) => t.value.text))}`]);
  // Compare what Bend reads here with the law itself, not only with how it was printed.
  const same = (term: unknown, depth: number) => bend.term_compare("EQ", book, term, T, depth) ? undefined : "this is not the law in LAWS.bend";
  const checkOne = (lawT: unknown) => same(binder(lawT).B({ $: "Var", k: "proved", i: 0 }), 1);
  const checkTwo = (lawT: unknown) => same(binder(lawT).A, 0);
  const error = verifier
    ? await verifier.verifyLawProofs(one, two, checkOne, checkTwo)
    : c.source.tryLaw(one, checkOne) ?? c.source.tryLaw(two, checkTwo);
  if (error) reject(error);
  return `# ${name}: Rattle's law and the one in LAWS.bend follow from each other.\n${one}\n${two}`;
}
