import { expr, parseExpr, type Definition, type Expr } from "./antt.ts";
import { replace } from "./clauses.ts";
import { reject } from "./source.ts";

// These three support definitions have no counterpart with a body in Bend.
// Accept only the exact primitive models, up to the names of bound variables.
export type Model = "bits" | "pack" | "unpack";
export function model(d: Definition): Model | undefined {
  const name = d.name;
  const rules = /^b2r_f32_bits(?:_\d+)?$/.test(name) ? {
    kind: "bits" as const, types: ["b2r_float.Float", "ℕ"], rows: [
      ["X", "cond (b2r_float.is_nan X) 2143289344 (b2r_bits.to_bits b2r_float.binary32 X)"],
    ],
  } : /^U32_to_word(?:_\d+)?$/.test(name) ? {
    kind: "unpack" as const, types: ["ℕ", "ℕ", "Word"], rows: [
      ["zero X", "WNil"], ["(suc X) Y", `WCon (eqb (bit_and Y 1) 1) (${name} X (Y / 2))`],
    ],
  } : /^U32_of_word(?:_\d+)?$/.test(name) ? {
    kind: "pack" as const, types: ["ℕ", "Word", "ℕ"], rows: [
      ["zero X", "0"], ["(suc X) WNil", "0"],
      ["(suc X) (WCon Y Z)", `((cond Y 1 0) + (((${name} X Z) * 2) % 4294967296)) % 4294967296`],
    ],
  } : undefined;
  if (!rules) return;
  const check = d.types.join() === rules.types.join() && d.clauses.length === rules.rows.length && d.clauses.every(({ patterns, body }, i) => {
    const [pattern, rhs] = rules.rows[i]!;
    const env = new Map<string, Expr>();
    const collect = (p: Expr) => {
      if (p.args.length) p.args.forEach(collect);
      else if (p.head !== "zero" && p.head !== "WNil") env.set(p.head, expr("XYZ"[env.size]!));
    };
    patterns.forEach(collect);
    const same = (e: Expr, text: string) => JSON.stringify(replace(e, env)) === JSON.stringify(parseExpr(text));
    return same(expr("lhs", ...patterns), `lhs ${pattern}`) && same(body, rhs!);
  });
  if (!check) reject(`changed primitive model ${name}`);
  return rules.kind;
}
