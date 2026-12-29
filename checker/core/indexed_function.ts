// not Bend: b2r's proof generator supplies book and mirror names to the Bend obligations below.
import { expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { select } from "../clauses.ts";
import { arrow, live, root } from "../types.ts";
import type { Guards } from "./guard_proofs.ts";
import { quote } from "./spec_common.ts";

// Resolve both uses before byTarget normalizes the shared field to just
// one of them. The source probes select a proof strategy, never a verdict.
export function indexedFunction(c: Catalog) {
  if (c.functions.size !== 3 || c.generated.size !== 1 || c.omitted.size || c.effects.size ||
      c.specs.guards.size !== 3 || c.data.size !== 5) return;
  const fns = [...c.functions.values()];
  for (const f of fns) {
    const decl = c.source.book.tlds[f.key];
    if (decl?.$ !== "Def" || decl.u || decl.i || !decl.v || f.frame || f.caseWrap ||
        f.fixed.size || f.prefix.length || !f.key.startsWith("K:") || !f.params.every(live)) return;
  }
  const make = fns.find(f => !f.params.length);
  const call = fns.find(f => f.params.length === 2 && f.result === "Nat");
  const probe = fns.find(f => f.params.length === 1 && f.params[0]?.type === "Nat" && f.result === "Nat");
  const box = make?.def.types[0];
  const first = call?.params[0]?.type;
  if (!make || !call || !probe || !box || !first || !first.endsWith("<False{}>") ||
      make.result !== `${root(first)}<True{}>` || call.params[1]?.type !== make.result ||
      call.def.types.join() !== `${box},${box},ℕ` || c.data.get(box)?.size !== 1 ||
      !c.callers.get(call.key)?.has(probe.key) || !c.callers.get(make.key)?.has(probe.key)) return;
  const decl = c.source.book.tlds[c.byName.get(root(first)) ?? ""];
  if (decl?.$ !== "ADT" || decl.n !== 1 || decl.c.length !== 1) return;
  const index = c.source.signature(decl.T).params[0];
  if (!index?.erased || index.type !== "Bool") return;
  const [put] = c.variants(first, box);
  const [other] = c.variants(make.result, box);
  const nat = put?.fields[0]?.type;
  const fn = other?.fields[0]?.type;
  if (!put || !other || !nat || !fn || put.key !== other.key ||
      put.fields.length !== 1 || other.fields.length !== 1 ||
      nat !== `${root(nat)}(False{})` || fn !== `${root(nat)}(True{})` || c.normalize(nat, []) !== "Nat") return;
  const fnType = c.normalize(fn, []);
  if (!/^@\w+:/.test(fnType) || arrow(fnType).inputs.join() !== "Nat" || arrow(fnType).result !== "Nat") return;
  const family = c.data.get(box)?.get(put.tag)?.[0];
  if (!family || c.data.get(family)?.size !== 2) return;
  const natTag = family + c.label("Nat");
  const fnTag = family + c.label(fnType);
  const schema = c.data.get(family);
  const fields = schema?.get(fnTag);
  const callback = fields?.[0];
  if (!callback || fields?.length !== 1 || schema?.get(natTag)?.join() !== "ℕ") return;
  const tags = c.data.get(callback);
  const local = tags?.keys().next().value;
  const [dispatch] = c.generated.keys();
  if (!local || tags?.size !== 1 || tags.get(local)?.length !== 0 || local === `${callback}Handle` ||
      !dispatch || c.generated.get(dispatch) !== `apply.${callback}`) return;
  const applyDef = c.specs.defs.get(dispatch);
  if (!applyDef || applyDef.types.join() !== `${callback},ℕ,ℕ`) return;
  // Only one growing operation. For a compound expression a bound on
  // the result alone might miss an intermediate overflow.
  const body = select(c, applyDef, [expr(local), expr("#n")]);
  if (body.head !== "+" || body.args.length !== 2 ||
      !body.args.every(a => !a.args.length && (a.head === "#n" || /^\d{1,4}$/.test(a.head)))) return;
  const maker = make.def.name, consumer = call.def.name, entry = probe.def.name;
  const guards = [dispatch, consumer, entry].map(name => `${name}_fits`);
  if (guards.some(name => !c.specs.guards.has(name))) return;

  const source = `law indexed_source:
  for x: Nat
  for g: Nat -> Nat
  {${call.callee}(${put.key}{x}, ${put.key}{g}) == g(x) : Nat}
def indexed_source(x, g):
  {==}
`;
  const client = `law indexed_client:
  for n: Nat
  {${probe.callee}(n) == ${call.callee}(${put.key}{n}, ${make.callee}()) : Nat}
def indexed_client(n):
  {==}
`;
  if (c.source.tryLaw(source) || c.source.tryLaw(client)) return;
  const num = (x: string) => `M_${put.tag}{M_${natTag}{${x}}}`;
  const fun = (f: string) => `M_${put.tag}{M_${fnTag}{${f}}}`;
  const tag = `M_${local}{}`;
  const made = fun(tag);
  const val = (x: string) => `Ok{T_${box}{}, ${x}}`;
  const valid = `${call.callee}(${put.key}{n}, ${put.key}{dec_${callback}(f)})`;
  // A nested call has arguments in declaration order; run fits them in
  // reverse. Never supply a default source function for an ill-indexed box.
  const table = `def f_${consumer}(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{${val(num("+n"))}, Con{${val(fun("+f"))}, Nil{}}}: Ok{Num{}, ${valid}}
    case _: Bad{}
`;
  const guardCases = [
    { pats: [num("+n"), fun("+f")], bodyCode: `fits_${dispatch}_fits(f, n)` },
    { pats: [num("_"), num("_")], bodyCode: "False{}" },
    { pats: [fun("_"), num("_")], bodyCode: "False{}" },
    { pats: [fun("_"), fun("_")], bodyCode: "False{}" },
  ];
  const run = (name: string, args: string) => `run(d_${name}(), ${quote(name)}, [${args}])`;
  const inputs = `${val(fun("f"))}, ${val(num("n"))}`;
  const binders = `  for +n: Nat\n  for +f: M_${callback}\n`;
  const numArg = "Ok{Num{}, n}";
  const applyArgs = `${numArg}, Ok{T_${callback}{}, f}`;
  const apply = run(dispatch, applyArgs);
  const applyGuard = run(`${dispatch}_fits`, applyArgs);
  const meanings = new Map([
    [maker, `law mean_${maker}:
  {${run(maker, "")} == ${val(made)} : Val}
def mean_${maker}():
  {==}
law indexed_decode_${maker}:
  {${put.key}{dec_${callback}(${tag})} == ${make.callee}() : ${make.result}}
def indexed_decode_${maker}():
  {==}
law table_${maker}:
  {${run(maker, "")} == name(${quote(maker)}, []) : Val}
def table_${maker}():
  {==}
`],
    [consumer, `${source}
law mean_${consumer}:
${binders}  {${run(consumer, inputs)} == Ok{Num{}, ${valid}} : Val}
def mean_${consumer}(n, f):
  {==}
law table_${consumer}:
${binders}  {${run(consumer, inputs)} == name(${quote(consumer)}, [${val(num("n"))}, ${val(fun("f"))}]) : Val}
def table_${consumer}(n, f):
  mean_${consumer}(n, f)
law table_${dispatch}:
${binders}  {${apply} == name(${quote(dispatch)}, [Ok{T_${callback}{}, f}, ${numArg}]) : Val}
def table_${dispatch}(n, f):
  mean_${dispatch}(f, n)
`],
    [entry, `${client}
law mean_${entry}:
  for +n: Nat
  {${run(entry, numArg)} == Ok{Num{}, ${probe.callee}(n)} : Val}
def mean_${entry}(n):
  {==}
`],
  ]);
  function meaning(name: string, guarded: Guards) {
    const proof = meanings.get(name);
    if (!proof || name !== consumer || !guarded.of(consumer)) return proof;
    return proof + guarded.show(consumer, binders, ["n", "f"], inputs, "  {==}");
  }
  // Compare the bound to the evaluated arithmetic, before rewriting
  // Nat.add(n, 1n) to successor. A guard that merely returns true fails.
  const bounds = `def indexed_fits(v: Val) -> Val:
  match v:
    case Ok{Num{}, n}: Ok{Boo{}, B.fits_u64(n)}
    case _: Bad{}
law indexed_dispatch_bound:
${binders}  {${applyGuard} == indexed_fits(${apply}) : Val}
def indexed_dispatch_bound(n, f):
  match f:
    case ${tag}: {==}
law indexed_call_bound:
${binders}  {${run(`${consumer}_fits`, inputs)} == ${applyGuard} : Val}
def indexed_call_bound(n, f):
  match f:
    case ${tag}: {==}
law indexed_entry_bound:
  for +n: Nat
  {${run(`${entry}_fits`, numArg)} == ${run(`${dispatch}_fits`, `${numArg}, Ok{T_${callback}{}, ${tag}}`)} : Val}
def indexed_entry_bound(n):
  {==}
def indexed_required() -> {all_str_in([${guards.map(quote).join(", ")}], required(kernel())) == True{} : Bool}:
  {==}
`;
  const fieldType = `def typed_${natTag}(n: rg_type(rg_at(rg_fields(${quote(natTag)}), 0n), Nat)) -> ${first}:
  ${put.key}{n}
`;
  return {
    family, callback, maker, consumer, made, table, guardCases, meaning, bounds, fieldType,
    cases: [
      { idxPat: "False{}", ctorAnTT: natTag, fieldAnTT: "ℕ", fieldBend: "Nat" },
      { idxPat: "True{}", ctorAnTT: fnTag, fieldAnTT: callback, fieldBend: fnType },
    ],
  };
}
