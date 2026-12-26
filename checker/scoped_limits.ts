import type { Expr } from "./antt.ts";
import type { Catalog } from "./catalog.ts";
import { reject } from "./source.ts";

const scalar = (type: string) => type === "U32" || type === "Char";

export function needsCap(c: Catalog, type: string): boolean {
  return scalar(type) || c.inside(type, []).some((f) => !f.erased && !f.proof && scalar(f.type));
}

// Proving that every Bend value passes a test is not enough for a witness:
// a constant true test would pass that proof but also admit out-of-range
// naturals. Require a cap on each live payload, following recursive calls.
export function checkScopedCap(c: Catalog, type: string, name: string, test: Expr): void {
  const seen = new Set<string>();
  const check = (ty: string, variable: string, term: Expr): void => {
    const fail = () => reject(`wrong or missing ${ty} domain for ${variable}`);
    if (scalar(ty)) {
      const [x, cap] = term.args;
      if (term.head !== "leb" || term.args.length !== 2 || x?.head !== variable || x.args.length ||
          cap?.head !== "4294967295" || cap.args.length) fail();
      return;
    }
    const def = c.specs.defs.get(term.head);
    const x = term.args.at(-1);
    if (!def || !term.head.startsWith("b2r_in_") || x?.head !== variable || x.args.length ||
        term.args.length !== (def.typeParams?.length ?? 0) + 1) return fail();
    const key = `${term.head}:${ty}`;
    if (seen.has(key)) return;
    seen.add(key);
    const variants = c.variants(ty);
    for (const row of def.clauses) {
      const pat = row.patterns[0];
      const variant = variants.find((v) => v.tag === pat?.head);
      if (!pat || !variant) return fail();
      const fields = variant.fields.filter((f) => !f.erased && !f.proof);
      const checks = fields.flatMap((f, i) => needsCap(c, f.type) ? [{ type: f.type, bind: pat.args[i] }] : []);
      let body = row.body;
      for (const [i, field] of checks.entries()) {
        if (!field.bind || field.bind.args.length) return fail();
        if (i === checks.length - 1) {
          check(field.type, field.bind.head, body);
        } else {
          const [first, rest] = body.args;
          if (body.head !== "&&" || !first || !rest || body.args.length !== 2) return fail();
          check(field.type, field.bind.head, first);
          body = rest;
        }
      }
      if (!checks.length && (body.head !== "true" || body.args.length)) return fail();
    }
  };
  check(type, `law.${name}`, test);
}
