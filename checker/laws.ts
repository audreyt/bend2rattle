import type { Claim, Statement } from "./antt.ts";
import type { Catalog } from "./catalog.ts";
import { app, type Scope } from "./clauses.ts";
import { Reader } from "./reader.ts";
import { reject } from "./source.ts";
import { NaNPayload } from "./tables.ts";
import { io } from "./types.ts";

// Under a binder, Bend's terms are functions. Open them with variables.
type Open = { $: string; k: string; q: { $: string }; A: Open; B: (v: object) => Open; T: Open; x: Open[]; f: (v: object) => Open };
type Var = { name: string; type: string; q: string };
/** A value of the law in LAWS.bend, made of the variables of the one that Rattle proves. */
type Value = { term: object; text: string };
const QUANTITY: Record<string, string> = { None: "-", Many: "+", Lone: "" };

/**
 * Compare each part of the law in the Rattle file with the one in LAWS.bend. Then let Bend
 * prove that the two follow from each other. They need not look the same: Rattle has a
 * condition for each part of `P & Q`, and the fields of a record with a proof in it.
 */
export function readLaw(c: Catalog, name: string, { given, says }: Statement): { text: string; used: Set<string>; less?: string | undefined } {
  const { bend, book } = c.source;
  const decl = book.tlds[`L:${name}`];
  if (decl?.$ !== "Def") reject("LAWS.bend does not have it");
  const used = new Set<string>();
  const names: string[] = [];
  const vars: Var[] = [];
  const scope: Scope = new Map();
  const values = given.flatMap((g, at) => "op" in g ? [] : [{ ...g, at }]);
  const claims = given.flatMap((g, at) => "op" in g ? [{ claim: g, at }] : []);

  const open = (t: Open) => bend.term_wnf(book, t) as Open;
  const show = (t: Open) => c.source.show(bend.term_lower(t, names.length), names);
  const fresh = (base: string) => {
    // A condition written as `P -> Q` has no name.
    let text = base === "_" ? "it" : base;
    for (let n = 2; names.includes(text) || ["proved", "given"].includes(text); n++) text = `${base === "_" ? "it" : base}_${n}`;
    return text;
  };
  const add = (at: number, base: string, type: string, q: string): Value => {
    const text = fresh(base);
    vars[at] = { name: text, type, q };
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
  const isClaim = (t: Open): boolean => t.$ === "Eql" || denied(t) !== undefined ||
    (t.$ === "ADT" && t.k === "Either" && t.x.slice(-2).every((x) => isClaim(open(x))));
  // The type of an equation comes from LAWS.bend, because ℕ stands for several.
  const write = (reader: Reader, t: Open, claim: Claim): string => {
    const equation = denied(t) ?? t;
    if (claim.op === "⊎") {
      if (t.$ !== "ADT") reject("a choice instead of an equation");
      const [a, b] = t.x.slice(-2).map((x, i) => write(reader, open(x), claim.parts[i]!));
      return `Or(${a}, ${b})`;
    }
    if (equation.$ !== "Eql" || (claim.op === "≢") !== (equation !== t)) reject(`${claim.op} does not fit ${show(t)}`);
    const type = show(equation.T);
    compare(type, true);
    const [a, b] = claim.sides.map((e) => reader.read(e, type, scope));
    return `{${a} ${claim.op === "≢" ? "!=" : "=="} ${b} : ${type}}`;
  };
  // Of several readings, take the one that is this proposition.
  const settle = (type: () => Open, claim: Claim): string => {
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
      const context = vars.filter(Boolean);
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

  // Bend keeps what it computes inside a term. So each `type` here gives a new one.
  let value = 0, condition = 0;
  const take = (type: () => Open, base: string, q: string): Value => {
    const t = open(type());
    const shown = show(type());
    if (isClaim(t)) {
      const { claim, at } = claims[condition++] ?? reject(`the condition ${base} is missing`);
      const v = add(at, base, settle(type, claim), q);
      // The fields of a record can need this proof.
      scope.set(`#${v.text}`, { text: v.text, type: shown, erased: q === "-" });
      return v;
    }
    const next = values[value];
    if (next && next.type === c.target(shown)) {
      if (t.$ === "ADT") c.register(shown, next.type);
      compare(shown, false);
      value++;
      const v = add(next.at, next.name, shown, q);
      scope.set(`law.${next.name}`, { text: v.text, type: shown });
      return v;
    }
    const adt = t.$ === "ADT" ? book.tlds[t.k] : undefined;
    const ctor = adt?.$ === "ADT" && adt.c.length === 1 ? adt.c[0]! : reject(`no variable for ${base}: ${shown}`);
    const parts: Value[] = [];
    const fields = () => open([...open(type()).x, ...parts.map((p) => p.term)].reduce<Open>((T, x) => open(T).B(x), ctor.T as Open));
    for (let f = fields(); f.$ === "All"; f = fields()) parts.push(take(() => fields().A, `${base}_${f.k}`, f.q.$ === "None" ? "-" : q || QUANTITY[f.q.$]!));
    return { term: { $: "Ctr", k: ctor.k, x: parts.map((p) => p.term) }, text: `${c.source.name(ctor.k)}{${parts.map((p) => p.text).join(", ")}}` };
  };

  const taken: Taken[] = [];
  const rest = () => taken.reduce((T, { value: v }) => open(T).B(v.term), decl.T as Open);
  for (let t = open(rest()); t.$ === "All" && !denied(t); t = open(rest())) {
    const q = QUANTITY[t.q.$]!;
    taken.push({ base: t.k, q, value: take(() => open(rest()).A, t.k, q) });
  }
  if (value < values.length) reject(`the variable ${values[value]!.name} is not in LAWS.bend`);
  if (condition < claims.length) reject(`it has ${claims.length} conditions, and LAWS.bend has ${condition}`);
  const conclusion = settle(rest, says);

  return { text: proofs(c, name, decl.T as Open, taken, vars, conclusion, fresh), used, less };
}

type Taken = { readonly base: string; readonly q: string; readonly value: Value };
/** Two laws for Bend: the one in LAWS.bend from the one that Rattle proves, and the other way round. */
function proofs(c: Catalog, name: string, T: Open, taken: readonly Taken[], vars: readonly Var[], conclusion: string, fresh: (base: string) => string): string {
  const { bend, book } = c.source;
  // The variables that LAWS.bend has. One that Rattle has too keeps its name.
  const params: Var[] = [];
  const print = (t: Open) => c.source.show(bend.term_lower(t, params.length), params.map((p) => p.name));
  let source = T;
  for (const { base, q, value } of taken) {
    source = bend.term_wnf(book, source) as Open;
    const own = vars.some((v) => v.name === value.text) ? value.text : fresh(base);
    const type = print(source.A);
    source = source.B({ $: "Var", k: own, i: params.length });
    params.push({ name: own, type, q });
  }
  const written = print(source);
  const arrow = (vs: readonly Var[], end: string) => [...vs.map((v) => `@${v.q}${v.name}: ${/^[@&]| (?:->|&|\|) /.test(v.type) ? `(${v.type})` : v.type}`), end].join(" -> ");
  const call = (f: string, xs: readonly string[]) => xs.length ? app(f, [...xs]) : f;
  const law = (id: string, first: string, type: string, vs: readonly Var[], end: string, proof: readonly string[]) => [`law ${id}:`, `  for ${first}: ${type}`,
    ...vs.map((v) => `  for ${v.q}${v.name}: ${v.type}`), `  ${end}`, `def ${app(id, [first, ...vs.map((v) => v.name)])}:`, ...proof, ""].join("\n");
  // Take apart what Rattle has in parts.
  const lines = taken.flatMap(({ value }, i) => value.text === params[i]!.name ? [] : [`match ${params[i]!.name}:`, `  case ${value.text}:`]);
  lines.push(call("proved", vars.map((v) => v.name)));
  const id = `law_${name.replace(/\W/g, "_")}`;
  const one = law(`${id}_1`, "proved", arrow(vars, conclusion), params, written, lines.map((line, i) => `${"  ".repeat(i - Number(line.startsWith("  ")) + 1)}${line}`));
  const two = law(`${id}_2`, "given", arrow(params, written), vars, conclusion, [`  ${call("given", taken.map((t) => t.value.text))}`]);
  // Compare what Bend reads here with the law itself, not only with how it was printed.
  const same = (term: Open, depth: number) => bend.term_compare("EQ", book, term, T, depth) ? undefined : "this is not the law in LAWS.bend";
  const open = (law: unknown) => bend.term_wnf(book, law) as Open;
  const error = c.source.tryLaw(one, (law) => same(open(law).B({ $: "Var", k: "proved", i: 0 }), 1)) ?? c.source.tryLaw(two, (law) => same(open(law).A, 0));
  if (error) reject(error);
  return `# ${name}: Rattle's law and the one in LAWS.bend follow from each other.\n${one}\n${two}`;
}
