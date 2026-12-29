// not Bend: b2r's reader scopes lowered Bend terms before asking Bend to prove each equation.
import type { Term } from "./book.ts";
import type { Catalog, Function } from "./catalog.ts";
import type { Scope } from "./clauses.ts";
import { reject } from "./source.ts";
import { specialize } from "./types.ts";

// A specialization label forgets value indices. For a unary container chain
// ending in F(i), keep the checked type argument, not the caller's binder.
export function readerInstance(c: Catalog, fn: Function, scope?: Scope): Function {
  if (fn.fixed.size !== 1 || fn.prefix.length || fn.frame || fn.caseWrap || fn.typeParamOf || !fn.key.startsWith("K:")) return fn;
  const calls = c.calls.get(fn.key);
  const arg = calls?.[0]?.[0];
  if (calls?.length !== 1 || arg?.$ !== "ADT") return fn;
  if (fn.def.types.length !== 2 || fn.def.types[0] !== fn.def.types[1]) return fn;
  const wrappers: Extract<Term, { $: "ADT" | "Ctr" }>[] = [];
  let node: Term = arg;
  while (node.$ === "ADT") {
    const inner: Term | undefined = node.x.at(-1);
    if (!inner || node.x.slice(0, -1).some((a) => a.$ !== "Qua")) return fn;
    wrappers.push(node);
    node = inner;
  }
  if (node.$ !== "App" || node.f.$ !== "Ref" || node.x.$ !== "Var") return fn;
  const family = c.source.book.tlds[node.f.k];
  const helper = c.source.book.tlds[fn.key];
  if (family?.$ !== "Def" || !family.v || family.u || family.i || helper?.$ !== "Def" || helper.u || helper.i) return fn;
  const sig = c.source.signature(helper.T);
  const [type, value] = sig.params;
  if (sig.params.length !== 2 || !type?.erased || type.type !== "Data" || !value || value.erased ||
      value.type !== type.name || sig.result !== type.name) return fn;
  const witnessed = c.source.argument(arg);
  if (fn.fixed.get(type.name) !== witnessed || c.label(witnessed) !== fn.def.types[0]) return fn;

  const familySig = c.source.signature(family.T);
  const [index] = familySig.params;
  if (!index || familySig.params.length !== 1 || familySig.result !== "Data") return fn;

  // At the definition, prove the stronger polymorphic equation. The target
  // body is still read independently, with no caller's index in scope.
  if (!scope) return { ...fn, ...sig, fixed: new Map() };

  // Both the eliminator's domain and the actual application need the same
  // instantiation. Never guess between two indices or bind by source spelling.
  const candidates = [...scope.values()].filter((v) => v.type === index.type && !v.inline && !v.wrapped && !v.erased);
  const [bound] = candidates;
  if (!bound || candidates.length !== 1) reject(`need one index of type ${index.type} for ${fn.callee}`);
  let applied: Term = { ...node, x: { $: "Var", k: bound.text, i: 0 } };
  for (const outer of wrappers.reverse()) {
    applied = { ...outer, x: [...outer.x.slice(0, -1), applied] };
  }
  const fixed = new Map([[type.name, c.source.show(applied, [bound.text])]]);
  return { ...fn, ...specialize(sig, fixed), fixed };
}
