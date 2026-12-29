// not Bend: b2r's untrusted proof writer. Bend checks both eliminators,
// every cell and the application to the original mean_* goal.
import type { Expr } from "../antt.ts";
import type { Function as CatalogFn } from "../catalog.ts";
import { partition } from "../literals.ts";

function test(e: Expr, input: string) {
  const [cmp, yes, no] = e.args;
  if (e.head !== "cond" || e.args.length !== 3 || !yes || !no || cmp?.head !== "eqb" || cmp.args.length !== 2) return;
  const [subject, key] = cmp.args;
  if (subject?.head !== input || subject.args.length || !key || key.args.length || !/^\d{1,10}$/.test(key.head)) return;
  const n = Number(key.head);
  if (n <= 0xffffffff) return { n, yes, no };
}

const equal = (u: string, k: number) => `B.bin_is_eq(B.u32_to_bin(${u}), B.u32_to_bin(${k}))`;

// Eliminate a word together with the *actual* binary comparison. Each
// negative premise quantifies over every suffix after the first mismatch.
// A wrong partition has to fail coverage, word_bit_diff, or a premise.
function column(name: string, key: number) {
  const rows = [...partition("U32", [[key]], "tail")];
  const params: string[] = [];
  const branches: string[] = [];
  for (const [i, { value, binders }] of rows.entries()) {
    const tail = binders[0];
    if (!tail) {
      params.push(`k${i}: P(${value}, True{})`);
      branches.push(`    case ${value}: k${i}`);
      continue;
    }
    const bit = value.split("WCon{").length - 2;
    params.push(`k${i}: @tail: ${tail.type} -> P(${value}, False{})`);
    branches.push(`    case ${value}:
      %Equal.sym(Bool, ${equal(value, key)}, False{}, u32_bin_neq_at(${bit}n, ${value}, ${key}, {==})) : P(${value}, _)
      k${i}(tail)`);
  }
  const text = `def ${name}(-P: U32 -> Bool -> Type,
  ${params.join(",\n  ")}, +u: U32) -> P(u, ${equal("u", key)}):
  match u:
${branches.join("\n")}
`;
  return { name, rows, text };
}

// Two independent tests, the same second key on both paths. Only variables
// and small literals: no calls, arithmetic, hidden arguments or extra splits.
export function wordColumns(fn: CatalogFn, count: number) {
  if (fn.params.length !== 2 || fn.params.some(p => p.erased || p.proof || p.type !== "U32") ||
      fn.result !== "U32" || fn.fixed.size || fn.prefix.length || fn.def.clauses.length !== 1) return;
  const [clause] = fn.def.clauses;
  if (!clause || clause.patterns.length !== 2) return;
  const [x, y] = clause.patterns;
  if (!x || !y || x.args.length || y.args.length || x.head === y.head || x.head === "_" || y.head === "_") return;
  const outer = test(clause.body, x.head);
  if (!outer) return;
  const hit = test(outer.yes, y.head);
  const miss = test(outer.no, y.head);
  if (!hit || !miss || hit.n !== miss.n) return;
  const leaf = (e: Expr) => {
    if (e.args.length) return;
    if (e.head === x.head) return "Ok{Big{}, B.u32_to_bin(x)}";
    if (e.head === y.head) return "Ok{Big{}, B.u32_to_bin(y)}";
    if (/^\d{1,3}$/.test(e.head) && Number(e.head) < 256) return `Ok{Num{}, ${Number(e.head)}n}`;
  };
  const [tt, tf, ft, ff] = [hit.yes, hit.no, miss.yes, miss.no].map(leaf);
  if (!tt || !tf || !ft || !ff) return;

  const name = fn.def.name;
  const first = column(`word_first_${name}`, outer.n);
  const second = column(`word_second_${name}`, hit.n);
  if (first.rows.length !== 33 || second.rows.length !== 33 || count !== first.rows.length * second.rows.length) return;
  const goal = `word_goal_${name}`;
  const helpers = [first.text, second.text, `def ${goal}(+x: U32, +y: U32, a: Bool, +b: Bool) -> Type:
  {val_to_bin(p_cond([Ok{Boo{}, a}, p_cond([Ok{Boo{}, b}, ${tt}, ${tf}]), p_cond([Ok{Boo{}, b}, ${ft}, ${ff}])])) == Ok{Big{}, B.u32_to_bin(${fn.callee}(x, y))} : Val}
`];
  // The goal with both comparisons supplied must reduce from run(d_f(),...)
  // in mean_f. After each split K.f still sees the reconstructed words, not
  // representatives. Keep each inner application in a separate definition.
  const cells = second.rows.map(r => r.binders.length ? "rest => {==}" : "{==}").join(", ");
  const calls = first.rows.map(({ value, binders }, i) => {
    const row = `word_row_${name}_${i}`;
    const tail = binders[0];
    const apply = (y: string, b: string) => `${goal}(${value}, ${y}, ${tail ? "False{}" : "True{}"}, ${b})`;
    helpers.push(`def ${row}(${tail ? `+tail: ${tail.type}, ` : ""}+y: U32) -> ${apply("y", equal("y", hit.n))}:
  ${second.name}(v => b => ${apply("v", "b")}, ${cells}, y)
`);
    return tail ? `tail => ${row}(tail, a1)` : `${row}(a1)`;
  });
  const proof = `${first.name}(x => a => ${goal}(x, a1, a, ${equal("a1", hit.n)}),\n    ${calls.join(",\n    ")}, a0)`;
  return { name, helpers: helpers.join("\n"), proof };
}
