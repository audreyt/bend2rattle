// not Bend: b2r's proof generator connects the pinned book and the parsed target to Bend.
import type { Catalog } from "../catalog.ts";
import { quote } from "./spec_common.ts";

// Only the direct, live, unary self-edge. A Never spelling is not evidence:
// Bend must also check the exhaustive descent and the actual Rust model.
export function cycleConstructor(c: Catalog, bend: string, target: string): string | undefined {
  const entry = c.manifestAdts.get(target);
  if (!entry || entry.constructors.length || entry.bendName || entry.bendConstructors) return;
  const schema = c.data.get(target);
  if (bend !== `K.${target}` || schema?.size !== 1 || schema.get(`${target}Never`)?.length !== 0) return;
  const key = c.byName.get(bend);
  const d = key && c.source.book.tlds[key];
  if (!d || d.$ !== "ADT" || d.n !== 0 || d.c.length !== 1) return;
  const ctor = d.c[0];
  if (!ctor || ctor.n !== 1) return;
  const { params } = c.source.signature(ctor.T);
  const field = params[0];
  if (params.length !== 1 || !field || field.erased || field.proof || field.type !== bend) return;
  return c.source.name(ctor.k);
}

// kernel_fits proves never_as (including the Infallible field) for Never items.
// Require that shape for each collapsed type, not merely a nullary spec tag.
export function cycleModels(names: readonly string[]): string[] {
  if (!names.length) return [];
  return [
`def cycle_model(ks: List<&2, KItem>, +wanted: String) -> Bool:
  match ks:
    case Nil{}: False{}
    case KType{_, Never{}, n, _, _} <> rest:
      Bool.or(String.eq(n, wanted), cycle_model(rest, wanted))
    case _ <> rest: cycle_model(rest, wanted)
`,
    ...names.map(name => `def cycle_model_${name}() -> {cycle_model(kernel(), ${quote(name)}) == True{} : Bool}:\n  {==}\n`),
  ];
}
