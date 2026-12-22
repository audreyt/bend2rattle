import type { LTerm } from "./loader.ts";
import { isTemplateHelper } from "./templates.ts";

// A local closure may be the only higher-order value in the whole file.
// Preserve unrelated first-order lets, including shared computations.
export function needsReduction(term: LTerm, special: ReadonlySet<string>): boolean {
  const visit = (x: LTerm) => needsReduction(x, special);
  switch (term.$) {
    case "App": return term.f.$ === "Var" || term.f.$ === "Lam" || term.f.$ === "Ann" ||
      term.f.$ === "Let" || visit(term.f) || visit(term.x);
    case "Ref": return special.has(term.k) || isTemplateHelper(term.k);
    case "Lam": return visit(term.f);
    case "Mat": return visit(term.h) || visit(term.m);
    case "Let": return term.v.some(visit) || visit(term.f);
    case "All": return visit(term.A) || visit(term.B);
    case "Ann": return visit(term.x);
    case "Ctr":
    case "ADT": return term.x.some(visit);
    case "Eql": return visit(term.a) || visit(term.b);
    default: return false;
  }
}

// Generated names use this exact snake_case spelling on both targets.
// Reserve all parameter spellings, including camelCase equivalents.
export function freshBinder(reserved: ReadonlySet<string>, next: number) {
  let index = next;
  while (reserved.has(`b2rlocal${index}`)) index++;
  return { i: -1_000_000 - index, k: `b2r_local${index}`, next: index + 1 };
}
