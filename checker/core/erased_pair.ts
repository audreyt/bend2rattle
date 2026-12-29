// not Bend: b2r's effects proof generator instantiates Bend obligations from the checked telescope and target names.
import type { Catalog } from "../catalog.ts";
import { root } from "../types.ts";
import type { CrateModel } from "./effects_core.ts";
import { bendList, collectDefs, FallbackReason, quote, type SpecFileAst } from "./spec_common.ts";
import { closedSegment } from "./spec_segments.ts";

// The pair has no index field. Both fields depend on the *same external*
// erased argument. This is neither (b, Pick(b)) nor a decoder for arbitrary
// mixed tags. Limit the call table to a single, non-recursive forwarding row.
export function erasedPair(c: Catalog, types: CrateModel["typeByAnTT"]) {
  const fns = [...c.functions.values()];
  const makers = fns.filter(f => f.params[0]?.erased && f.params[0].type === "Bool" && root(f.result) === "Pair");
  const [make] = makers;
  if (!make || makers.length !== 1 || c.generated.size || fns.some(f =>
    f.prefix.length || f.fixed.size || f.frame || f.caseWrap || f.def.typeParams?.length)) return;
  const [index, ...inputs] = make.params;
  const family = types.get(make.def.types[0]!);
  const pair = types.get(make.def.types.at(-1)!);
  const tuple = pair?.variants[0];
  if (!index || !inputs.length || inputs.length > 2 || family?.kind !== "family" ||
      !family.encName || !family.isData || family.familyParamType !== "Bool" ||
      family.localCtors.length !== 2 || family.familyCases.length !== 2 ||
      pair?.kind !== "std" || !pair.mirrored || pair.variants.length !== 1 ||
      !tuple || tuple.bend !== "Tuple" || tuple.liveFieldAnTTs.join() !== `${family.antt},${family.antt}`) return;
  const head = root(family.bend);
  const field = `${head}(${index.name})`;
  if (make.result !== `Pair(${field}, ${field})` || pair.bend !== make.result ||
      inputs.some((p, i) => p.erased || p.proof || p.type !== field || make.def.types[i] !== family.antt)) return;
  const nat = family.familyCases.find(t => t.fieldBend === "Nat" && t.fieldAnTT === "ℕ");
  const bool = family.familyCases.find(t => t.fieldBend === "Bool" && t.fieldAnTT === "Bool");
  if (!nat || !bool || nat.ctorAnTT === bool.ctorAnTT) return;
  const [row] = make.def.clauses;
  if (!row || make.def.clauses.length !== 1 || row.body.head !== tuple.antt || row.body.args.length !== 2 ||
      row.patterns.some(p => p.args.length || p.head === "_" || c.byCtor.has(p.head))) return;
  const slots = row.body.args.map(a => row.patterns.findIndex(p => !a.args.length && a.head === p.head));
  if (slots.includes(-1) || new Set(slots).size !== inputs.length) return;

  const projections = new Map<string, {
    tag: string; other: string; output: string; guard: string; callee: string; consumer: string | undefined;
  }>();
  const composed = new Set<string>();
  const consumers = new Set<string>();
  for (const f of fns) {
    if (f === make) continue;
    if (f.def.types.includes(family.antt) || f.def.types.includes(pair.antt)) return;
    if (!c.callers.get(make.key)?.has(f.key)) continue;
    const [clause] = f.def.clauses;
    if (!clause || f.def.clauses.length !== 1 || f.params.some(p => p.erased || p.proof)) return;
    const body = clause.body;
    const direct = body.head === "elim";
    const consumer = direct ? undefined : c.functions.get(body.head);
    const view = direct ? body : body.args[0];
    if (!direct && (!consumer || body.args.length !== 1 || consumer.params.length !== 1 ||
        consumer.params[0]!.erased || consumer.params[0]!.proof || f.result !== "Nat" ||
        consumer.result !== "Nat")) return;
    if (view?.head !== "elim" || view.args.length !== 2 || view.args[0]?.head !== make.def.name) return;
    const result = direct ? f.result : consumer!.params[0]!.type;
    const choice = [nat, bool].find(t => result === `Pair(${t.fieldBend}, ${t.fieldBend})`);
    const output = types.get(direct ? f.def.types.at(-1)! : consumer!.def.types[0]!);
    if (!choice || output?.kind !== "std" || output.bend !== result || !output.encName ||
        f.params.length !== inputs.length || f.params.some(p => p.type !== choice.fieldBend)) return;
    const rebuild = view.args[1]?.args[1];
    // Only projection arms, not arithmetic or constants in the live arm.
    // Which field feeds which result is deliberately left to Bend.
    if (!rebuild || rebuild.args.length !== 2 || !rebuild.args.every(e => e.head === "elim" &&
      e.args.slice(1).some(({ args: [pat, value] }) => pat?.head === choice.ctorAnTT &&
        value && !value.args.length && pat.args[0]?.head === value.head))) return;
    const guard = [...c.specs.guards.keys()].find(g => g.replace(/_fits(?:_here)*$/, "") === f.def.name);
    if (!guard) return;
    if (consumer) {
      consumers.add(consumer.def.name);
      composed.add(f.def.name);
    }
    projections.set(f.def.name, {
      tag: choice.ctorAnTT, other: choice === nat ? bool.ctorAnTT : nat.ctorAnTT, output: output.antt, guard, callee: f.callee,
      consumer: consumer?.def.name,
    });
  }
  if (!projections.size || fns.some(f => f !== make && !projections.has(f.def.name) && !consumers.has(f.def.name))) return;
  return { producer: make.def.name, family, head, pair, tuple: tuple.antt, slots, projections, composed };
}

export type ErasedPair = NonNullable<ReturnType<typeof erasedPair>>;

// A call consuming a projection inside another guard (e.g. total_fits)
// still needs reader reachability. Keep the consumer's argument projection
// as a separate theorem, without crediting the enclosing scalar equation.
export function pairScope(sf: SpecFileAst, c: Catalog, full: CrateModel, roots: Set<string>) {
  const reason = "guarded call on a projected family pair";
  const part = closedSegment(sf, c, { roots, reason });
  if (!part || full.lits.length || full.steps.size || full.closures.size ||
      [...part.omitted].some(n => !roots.has(n) && !c.specs.guards.has(n))) throw new FallbackReason(reason);
  const fns = full.fns.filter(f => !part.omitted.has(f.antt));
  const model: CrateModel = {
    ...full, fns, fnByAnTT: new Map(fns.map(f => [f.antt, f])),
    defsByName: new Map(collectDefs(part.file).map(d => [d.name, d])),
    guards: full.guards.filter(g => !part.omitted.has(g.antt)),
  };
  return { part, model };
}

export function pairCall(p: ErasedPair, prefix: string) {
  return `M_${p.tuple}{${p.slots.map(i => prefix + i).join(", ")}}`;
}

export function pairLaws(p: ErasedPair, model: CrateModel): string[] {
  const { producer, head, family, pair, tuple } = p;
  const f = model.fnByAnTT.get(producer)!;
  const xs = f.argCodes.map((_, i) => `a${i}`);
  const values = (args: string[]) => args.map(x => `Ok{${family.code}{}, ${x}}`);
  const run = (args: string[]) => `run(d_${producer}(), ${quote(producer)}, ${bendList(values(args).reverse())})`;
  const enc = (x: string) => `${family.encName}(b, ${x})`;
  const out = [`def pair_enc_${producer}(+b: Bool, p: Pair(${head}(b), ${head}(b))) -> ${pair.elType}:
  match p:
    case Tuple{x, y}: M_${tuple}{${enc("x")}, ${enc("y")}}

law mean_${producer}:
  for -b: Bool
${xs.map(x => `  for ${x}: ${head}(b)`).join("\n")}
  {${run(xs.map(enc))} == Ok{${pair.code}{}, pair_enc_${producer}(b, ${f.bend}(b, ${xs.join(", ")}))} : Val}
def mean_${producer}(b, ${xs.join(", ")}):
  {==}

law pair_call_${producer}:
${xs.map(x => `  for +${x}: ${family.elType}`).join("\n")}
  {name(${quote(producer)}, ${bendList(values(xs))}) == ${run(xs)} : Val}
def pair_call_${producer}(${xs.join(", ")}):
  {==}

# Read the actual conversion before any enclosing call. The guard's
# tag test may be the left operand of a conjunction with the callee's guard.
def pair_arms(t: T) -> T:
  match t:
    case El{_, arms}: arms
    case Ap{Nm{_}, El{_, arms}}: arms
    case Op{o, El{_, arms}, _}: Bool.pick(T, String.eq(o, "&&"), arms, No{})
    case _: No{}
def pair_at_eqs(es: List<&2, Eq>, +v: Val) -> Val:
  match es:
    case Eq{_, r} <> Nil{}: eval_m(pair_arms(flat(r)), Nil{}, EvArms{open(v)})
    case _: Bad{}
def pair_at(s: String, +v: Val) -> Val:
  pair_at_eqs(def_eqs(spec(), s), v)

# The arm tests say nothing about the pair that the program passed in.
# Evaluate that expression with the actual left-hand side and arguments.
def pair_subject(t: T) -> T:
  match t:
    case Ap{Nm{_}, El{x, _}}: x
    case Op{o, El{x, _}, _}: Bool.pick(T, String.eq(o, "&&"), x, No{})
    case _: No{}
def pair_input(es: List<&2, Eq>, +s: String, +xs: List<&2, Val>) -> Val:
  match es:
    case Eq{l, r} <> Nil{}: run([Eq{l, pair_subject(flat(r))}], s, xs)
    case _: Bad{}
`];
  for (const [name, { tag, other, output, guard, callee, consumer }] of p.projections) {
    const good = family.familyCases.find(t => t.ctorAnTT === tag)!;
    const bad = family.familyCases.find(t => t.ctorAnTT === other)!;
    const dest = model.typeByAnTT.get(output)!;
    const at = (s: string, left: string, right: string) =>
      `pair_at(${quote(s)}, Ok{${pair.code}{}, M_${tuple}{${left}, ${right}}})`;
    // Even if the only producer duplicates its argument, these two fields
    // vary independently. The guard must also reject either mixed pair.
    const a = `M_${tag}{x}`, b = `M_${tag}{y}`, wrong = `M_${other}{z}`;
    out.push(`law pair_order_${name}:
  for +x: ${good.fieldBend}
  for +y: ${good.fieldBend}
  {${at(name, a, b)} == Ok{${dest.code}{}, ${dest.encName}(Tuple{x, y})} : Val}
def pair_order_${name}(x, y):
  {==}
`);
    for (const [i, left, right] of [[0, wrong, a], [1, a, wrong]] as const) {
      out.push(`law pair_reject_${name}_${i}:
  for +x: ${good.fieldBend}
  for +z: ${bad.fieldBend}
  {${at(guard, left, right)} == Ok{Boo{}, False{}} : Val}
def pair_reject_${name}_${i}(x, z):
  {==}
`);
    }
    if (p.composed.has(name)) {
      // A constant pair could pass both tag tests while ignoring the
      // input. Tie each scrutinee to the producer and run the full guard.
      const target = model.guards.find(g => g.target === consumer);
      if (!target) throw new FallbackReason("missing guard for projected pair consumer");
      const args = bendList(xs.map(x => `Ok{${model.typeByAnTT.get(good.fieldAnTT)!.code}{}, ${x}}`).reverse());
      const binders = xs.map(x => `  for +${x}: ${good.fieldBend}`).join("\n");
      const expected = run(xs.map(x => `M_${tag}{${x}}`));
      const tupleValue = `${dest.encName}(Tuple{${p.slots.map(i => xs[i]).join(", ")}})`;
      for (const s of [name, guard]) {
        out.push(`law pair_input_${s}:
${binders}
  {pair_input(def_eqs(spec(), ${quote(s)}), ${quote(s)}, ${args}) == ${expected} : Val}
def pair_input_${s}(${xs.join(", ")}):
  {==}
`);
      }
      out.push(`law pair_guard_${name}:
${binders}
  {run(def_eqs(spec(), ${quote(guard)}), ${quote(guard)}, ${args}) == Ok{Boo{}, fits_${target.antt}(${tupleValue})} : Val}
def pair_guard_${name}(${xs.join(", ")}):
  {==}
`);
      out.push(`law pair_value_${name}:
${binders}
  {run(def_eqs(spec(), ${quote(name)}), ${quote(name)}, ${args}) == Ok{Num{}, ${callee}(${xs.join(", ")})} : Val}
def pair_value_${name}(${xs.join(", ")}):
  {==}
`);
    }
  }
  return out;
}
