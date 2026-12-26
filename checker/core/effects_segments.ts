import type { Catalog } from "../catalog.ts";
import type { CrateModel } from "./effects_core.ts";
import {
  collectDefs, collectTreeNames, FallbackReason, isLawLimitHelper, isStrHelperDef, type SpecFileAst,
} from "./spec_common.ts";
import { closedSegment } from "./spec_segments.ts";

export function effectCalls(sf: SpecFileAst): Set<string> {
  const names = new Set<string>();
  for (const d of collectDefs(sf)) {
    if (isStrHelperDef(d) || isLawLimitHelper(d.name)) continue;
    for (const eq of d.eqs) collectTreeNames(eq.r, names);
  }
  return names;
}

// Keep the complete model for kernel signatures. Only the evaluator and
// meaning proofs lose entries, never the tree printed by emitWholeFileProofs.
export function effectScope(sf: SpecFileAst, catalog: Catalog, full: CrateModel) {
  const { lits } = full;
  if (lits.length < 2 || lits.reduce((n, l) => n + l.valExpr.length, 0) <= 4000) {
    return { model: full, part: undefined };
  }

  const reason = "large pooled list literal";
  const roots = new Set(lits.map(l => l.antt));
  const part = closedSegment(sf, catalog, { roots, reason });
  if (!part) throw new FallbackReason(reason);

  // A decoder can enter a generated helper implicitly. Conversely, removing
  // a Step producer can strand the only witness for a resume arm, even when
  // the resume equation itself never mentions the pool.
  for (const name of part.omitted) {
    if (roots.has(name) || catalog.specs.guards.has(name)) continue;
    const fn = full.fnByAnTT.get(name);
    if (!fn || fn.frame || full.steps.has(fn.resultAnTT)) throw new FallbackReason(reason);
  }
  const keep = ({ antt }: { readonly antt: string }) => !part.omitted.has(antt);
  const fns = full.fns.filter(keep);
  const model: CrateModel = {
    ...full, fns, fnByAnTT: new Map(fns.map(f => [f.antt, f])),
    defsByName: new Map(collectDefs(part.file).map(d => [d.name, d])),
    lits: [], guards: full.guards.filter(keep),
  };
  return { model, part };
}
