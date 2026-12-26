import type { Function as CheckedFunction } from "../catalog.ts";
import { args, live } from "../types.ts";
import { quote } from "./spec_common.ts";

export type Sep = { readonly tag: "Em" } | { readonly tag: "Sp" | "Nl"; readonly n: number };
export type Instance =
  | { readonly tag: "Templates"; readonly ts: readonly string[] }
  | { readonly tag: "StaticArgs"; readonly values: readonly string[] }
  | { readonly tag: "PickOf"; readonly pre: Sep; readonly ty: string }
  | { readonly tag: "ListOf"; readonly pre: Sep; readonly q: "&1" | "&2"; readonly gap: Sep; readonly ty: string };

export function showInstance(i: Instance, sep: (s: Sep) => string): string {
  switch (i.tag) {
    case "Templates": return i.ts.length ? i.ts.map((t) => `~${t}`).join(", ") + "," : "";
    case "StaticArgs": return i.values.join(", ") + ",";
    case "PickOf": return `${sep(i.pre)}${i.ty},`;
    case "ListOf": return `${sep(i.pre)}${i.q},${sep(i.gap)}${i.ty},`;
  }
}

export function emitInstance(i: Instance, sep: (s: Sep) => string): string {
  switch (i.tag) {
    case "Templates": return `Templates{[${i.ts.map(quote).join(", ")}]}`;
    case "StaticArgs": return `StaticArgs{[${i.values.map(quote).join(", ")}]}`;
    case "PickOf": return `PickOf{${sep(i.pre)}, ${quote(i.ty)}}`;
    case "ListOf": return `ListOf{${sep(i.pre)}, ${i.q === "&2" ? "True" : "False"}{}, ${sep(i.gap)}, ${quote(i.ty)}}`;
  }
}

export function qualifyInstance(i: Instance, qualify: (s: string) => string): string {
  switch (i.tag) {
    case "Templates": return i.ts.map((t) => `~${qualify(t)}, `).join("");
    case "StaticArgs": return i.values.map(t => `${qualify(t)}, `).join("");
    case "PickOf": return `${qualify(i.ty)}, `;
    case "ListOf": return `${i.q}, ${qualify(i.ty)}, `;
  }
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
