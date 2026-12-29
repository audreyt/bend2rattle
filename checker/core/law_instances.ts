// not Bend: b2r's reader proposes instance syntax and table entries for Bend to check.
import { subst, type Source } from "../book.ts";
import type { Catalog, Function as CheckedFunction } from "../catalog.ts";
import { args, live } from "../types.ts";
import { quote } from "./spec_common.ts";

export type Sep = { readonly tag: "Em" } | { readonly tag: "Sp" | "Nl"; readonly n: number };
export type Instance =
  | { readonly tag: "Templates"; readonly ts: readonly string[] }
  | { readonly tag: "StaticArgs"; readonly values: readonly string[] }
  | { readonly tag: "ErasedNames"; readonly index: string; readonly gap: Sep; readonly witness: string }
  | { readonly tag: "ErasedRefl"; readonly digits: string; readonly gap: Sep }
  | { readonly tag: "PickOf"; readonly pre: Sep; readonly ty: string }
  | { readonly tag: "ListOf"; readonly pre: Sep; readonly q: "&1" | "&2"; readonly gap: Sep; readonly ty: string };

export function showInstance(i: Instance, sep: (s: Sep) => string): string {
  switch (i.tag) {
    case "Templates": return i.ts.length ? i.ts.map((t) => `~${t}`).join(", ") + "," : "";
    case "StaticArgs": return i.values.join(", ") + ",";
    case "ErasedNames": return `${i.index},${sep(i.gap)}${i.witness},`;
    case "ErasedRefl": return `${i.digits}n,${sep(i.gap)}{==},`;
    case "PickOf": return `${sep(i.pre)}${i.ty},`;
    case "ListOf": return `${sep(i.pre)}${i.q},${sep(i.gap)}${i.ty},`;
  }
}

export function emitInstance(i: Instance, sep: (s: Sep) => string): string {
  switch (i.tag) {
    case "Templates": return `Templates{[${i.ts.map(quote).join(", ")}]}`;
    case "StaticArgs": return `StaticArgs{[${i.values.map(quote).join(", ")}]}`;
    case "ErasedNames": return `ErasedNames{${quote(i.index)}, ${sep(i.gap)}, ${quote(i.witness)}}`;
    case "ErasedRefl": return `ErasedRefl{${quote(i.digits)}, ${sep(i.gap)}}`;
    case "PickOf": return `PickOf{${sep(i.pre)}, ${quote(i.ty)}}`;
    case "ListOf": return `ListOf{${sep(i.pre)}, ${i.q === "&2" ? "True" : "False"}{}, ${sep(i.gap)}, ${quote(i.ty)}}`;
  }
}

export function qualifyInstance(i: Instance, qualify: (s: string) => string): string {
  switch (i.tag) {
    case "Templates": return i.ts.map((t) => `~${qualify(t)}, `).join("");
    case "StaticArgs": return i.values.map(t => `${qualify(t)}, `).join("");
    case "ErasedNames": return `${i.index}, ${i.witness}, `;
    case "ErasedRefl": return `${i.digits}n, {==}, `;
    case "PickOf": return `${qualify(i.ty)}, `;
    case "ListOf": return `${i.q}, ${qualify(i.ty)}, `;
  }
}

// Only the original telescope, never a short target application, may
// authorize this split. No dependent live types or additional hidden slots.
export function indexedPrefix(source: Source, name: string) {
  const alias = source.kernelAlias;
  if (!alias || !name.startsWith(`${alias}.`)) return;
  return indexedTelescope(source, `K:${name.slice(alias.length + 1)}`);
}

function indexedTelescope(source: Source, key: string) {
  const decl = source.book.tlds[key];
  if (decl?.$ !== "Def" || !decl.v || decl.u || decl.i || decl.l || decl.x) return;
  const { params, result } = source.signature(decl.T);
  const [index, witness, ...rest] = params;
  const scalar = (ty: string) => ty === "Bool" || ty === "Nat";
  if (!index?.erased || index.type !== "Nat" || !witness?.erased || !witness.proof ||
      !rest.length || !rest.every(p => live(p) && scalar(p.type)) || !scalar(result)) return;
  return { key, rest, guard: (i: string) => subst(witness.type, new Map([[index.name, i]])) };
}

function indexWitness(catalog: Catalog, fn: CheckedFunction, guard: (index: string) => string) {
  const target = fn.def.name;
  // Prefer a reflexive application from the checked book. With only open
  // calls, propose zero; a non-reflexive guard there must fail the proof.
  let at = "0n";
  for (const [n, h] of catalog.calls.get(fn.key) ?? []) {
    if (h?.$ !== "Rfl" || (n?.$ !== "Lit" && n?.$ !== "Ctr")) continue;
    const literal = catalog.source.show(n);
    if (/^\d+n$/.test(literal)) { at = literal; break; }
  }
  const witness = `law index_witness_${target}:
  ${guard(at)}
def index_witness_${target}():
  {==}
`;
  return { witness, args: [at, `index_witness_${target}()`] };
}

// The spec table has no laws-file alias. Start at the checked kernel key,
// and only propose a prefix for an index-independent Bool triple.
export function boundedBoolCall(catalog: Catalog, fn: CheckedFunction) {
  if (!fn.key.startsWith("K:") || fn.fixed.size || fn.prefix.length || fn.frame || fn.caseWrap || fn.typeParamOf ||
      fn.result !== "Bool" || fn.def.types.length !== 4 || fn.def.types.some(t => t !== "Bool")) return;
  const prefix = indexedTelescope(catalog.source, fn.key);
  if (!prefix || prefix.rest.length !== 3 || prefix.rest.some(p => p.type !== "Bool") ||
      !/^\{Nat\.is_lt\(e0, \d+n\) == True\{\} : Bool\}$/.test(prefix.guard("e0"))) return;
  const entry = indexWitness(catalog, fn, prefix.guard);
  if (!catalog.source.tryLaw(entry.witness)) return entry;
}

// A closed representative makes real_ops total. Prove its guard separately,
// then check the actual table on *every* index and witness, not just this one.
export function indexedOperation(catalog: Catalog, fn: CheckedFunction, name: string) {
  if (fn.fixed.size || fn.prefix.length || fn.frame || fn.caseWrap || fn.typeParamOf) return;
  const prefix = indexedPrefix(catalog.source, name);
  if (!prefix || prefix.key !== fn.key) return;
  const { rest, guard } = prefix;
  const target = fn.def.name;
  const vars = rest.map((_, i) => `v${i}`);
  const args = vars.join(", ");
  const code = (ty: string) => ty === "Nat" ? "Num" : "Boo";
  const values = rest.map((p, i) => `Val{${code(p.type)}{}, ${vars[i]}}`).join(", ");
  const binders = rest.map((p, i) => `  for ${vars[i]}: ${p.type}`).join("\n");
  const { witness, args: hidden } = indexWitness(catalog, fn, guard);
  const telescope = `  for -e0: Nat
  for -e1: ${guard("e0")}
${binders}`;
  const params = `e0, e1, ${args}`;
  const actual = `${fn.callee}(${params})`;
  const representative = `${hidden.join(", ")}, `;
  const model = `${fn.callee}(${representative}${args})`;
  const table = `fn_${target}(real_ops(), [${values}])`;
  const result = `${code(fn.result)}{}`;
  // A neutral match can keep both erased arguments in its spine. Split
  // the live scrutinee, never the index or its proof. Check the table
  // separately on open variables so even a commuting swap is detectable.
  const branches = rest[0]?.type === "Bool" ? ["False{}", "True{}"] : ["0n", "1n+p"];
  const equality = `index_param_${target}(${params})`;
  const proof = `law index_param_${target}:
${telescope}
  {${model} == ${actual} : ${fn.result}}
def ${equality}:
  match v0:
${branches.map(pattern => `    case ${pattern}: {==}`).join("\n")}

law real_index_${target}:
${telescope}
  {${table} == Val{${result}, ${actual}} : Val<Ty, El(real_ops())>}
def real_index_${target}(${params}):
  %${equality} : {${table} == Val{${result}, _} : Val<Ty, El(real_ops())>}
  {==}

law index_to_source_${target}:
${telescope}
  for -P: @-x: ${fn.result} -> Type
  P(${model}) -> P(${actual})
def index_to_source_${target}(${params}, P, h):
  %${equality} : P(_)
  h

law index_to_model_${target}:
${telescope}
  for -P: @-x: ${fn.result} -> Type
  P(${actual}) -> P(${model})
def index_to_model_${target}(${params}, P, h):
  %Equal.sym(${fn.result}, ${model}, ${actual}, ${equality}) : P(_)
  h
`;
  const realExpr = `${vars.join(" => ")} => ${model}`;
  return { bendKey: `${name}#-`, realExpr, witness, proof, target, representative };
}

// Catalog recovers fixed parameters from calls in the checked Bend book.
// Neither the Rattle spelling nor the suffix of the manifest entry carries
// the quantity. Require the specialized list argument to agree with both
// fixed parameters; Bend checks the resulting function at its full Ops type.
export function listInstance(fn: CheckedFunction) {
  const [quantity, element, ...params] = fn.params;
  if (!fn.key.startsWith("List.") || quantity?.type !== "Quant" || !element || fn.fixed.size !== 2) return;
  const q = fn.fixed.get(quantity.name);
  const ty = fn.fixed.get(element.name);
  if ((q !== "&1" && q !== "&2") || !ty || !params.every(live)) return;
  const list = params[0]?.type;
  if (!list?.startsWith("List<")) return;
  const [actualQ, actualTy] = args(list);
  if (actualQ !== q || actualTy !== ty) return;
  const vs = params.map((_, i) => `v${i}`);
  return {
    list,
    key: `${fn.key}#${q}#`,
    realExpr: `${vs.join(" => ")} => ${fn.key}(${q}, ${ty}, ${vs.join(", ")})`,
  };
}
