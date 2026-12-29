// not Bend: b2r's untrusted proof emitter. Bend checks run on the real
// equations, the dispatch of each suffix and the result on every input.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import type { Definition, Expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { quote, type DefAst } from "./spec_common.ts";

export interface NatTable {
  readonly root: string;
  readonly helpers: ReadonlySet<string>;
  readonly models: readonly string[];
}

const atom = (e: Expr | undefined, s: string) => e?.head === s && !e.args.length;
const small = (e: Expr | undefined): e is Expr => !!e && !e.args.length && /^\d{1,4}$/.test(e.head);

// Only the four-digit Num arm of parse_num. Read the target spine in
// order, including its actual final expression (default or continuation).
function literalRows(def: Definition, limit: number) {
  const [clause] = def.clauses;
  const input = clause?.patterns[0];
  if (def.clauses.length !== 1 || !clause || clause.patterns.length !== 1 || !input || input.args.length) return;
  const rows: { readonly key: string; readonly value: string }[] = [];
  let tail = clause.body;
  while (tail.head === "cond") {
    const [test, value, rest] = tail.args;
    const key = test?.args[1];
    if (rows.length >= limit || tail.args.length !== 3 || test?.head !== "eqb" || test.args.length !== 2 ||
        !atom(test.args[0], input.head) || !small(key) || !small(value) || !rest) return;
    rows.push({ key: key.head, value: value.head });
    tail = rest;
  }
  if (rows.length) return { input: input.head, rows, tail };
}

export function wordTable(def: Definition) {
  const table = literalRows(def, 128);
  if (!table || !small(table.tail)) return;
  const rows = table.rows.map(({ key, value }) => `WordRow{${key}, ${value}n}`);
  return { rows: `[${rows.join(", ")}]`, otherwise: `${table.tail.head}n` };
}

// A single closed Nat -> Nat chain. Never infer types from ℕ alone (also
// used for U32 and Char), or meaning from helper names or declaration order.
export function natTable(c: Catalog, defs: ReadonlyMap<string, DefAst>): NatTable | undefined {
  const [fn] = c.functions.values();
  if (!fn || c.functions.size !== 1 || c.specs.defs.size < 2 || fn.params.length !== 1 ||
      fn.params[0]?.type !== "Nat" || fn.params[0].erased || fn.params[0].proof ||
      fn.result !== "Nat" || fn.fixed.size || fn.prefix.length) return;
  const root = fn.def.name;
  const helpers = new Set<string>();
  const models: string[] = [];
  const keys = new Set<string>();
  let name = root;
  for (;;) {
    const d = c.specs.defs.get(name);
    const decl = defs.get(name);
    const chunk = d && literalRows(d, 64);
    if (!decl || decl.sig.length !== 2 || decl.sig.some(t => t !== "ℕ") || decl.eqs.length !== 1 ||
        !chunk || chunk.input === "_" || c.byCtor.has(chunk.input)) return;
    const { input, tail: e } = chunk;
    const rows: string[] = [];
    // Keep the open successor pattern at most 256 deep across all chunks.
    for (const { key, value } of chunk.rows) {
      if (Number(key) >= 256 || keys.has(key)) return;
      keys.add(key);
      rows.push(`Bool.pick(Nat, Nat.is_eq(x, ${key}n), ${value}n, `);
    }
    const next = e.head;
    const last = atom(e, input) ? "x" : small(e) ? `${next}n` : undefined;
    if (last === undefined) {
      if (!/^lit_\w+$/.test(next) || next === root || helpers.has(next) ||
          e.args.length !== 1 || !atom(e.args[0], input)) return;
      helpers.add(next);
    }
    const tail = last ?? `tab_${next}(x)`;
    models.unshift(`def tab_${name}(+x: Nat) -> Nat:\n  ${rows.join("")}${tail}${")".repeat(rows.length)}\n`);
    if (last !== undefined) break;
    name = next;
  }
  // Do not grant credit to disconnected definitions, even well-typed ones.
  if (helpers.size + 1 !== c.specs.defs.size) return;
  return { root, helpers, models };
}

export function suffixProofs(name: string): string {
  const key = quote(name);
  const args = `${key}, [Ok{Num{}, x}]`;
  return `law sig_match_${name}:
  {def_sig(spec(), ${key}) == Some{[antt_type(Num{}), antt_type(Num{})]} : Maybe<&2, List<&2, String>>}
def sig_match_${name}():
  {==}
law def_eqs_${name}:
  {def_eqs(spec(), ${key}) == d_${name}() : List<&2, Eq>}
def def_eqs_${name}():
  {==}
law dispatch_${name}:
  for +x: Nat
  {name(${args}) == Ok{Num{}, tab_${name}(x)} : Val}
def dispatch_${name}(x):
  {==}
law mean_${name}:
  for +x: Nat
  {run(d_${name}(), ${args}) == Ok{Num{}, tab_${name}(x)} : Val}
def mean_${name}(x):
  {==}
`;
}

interface Meaning {
  readonly header: string;
  readonly run: string;
  readonly rhs: string;
  readonly cases: string;
}

// Evaluate the strict AnTT spine once with a neutral input, not again
// under each of the source patterns. Only the cheaper Nat model is split.
export function tableMeaning(root: string, goal: Meaning): string {
  const mid = `Ok{Num{}, tab_${root}(a0)}`;
  return `law table_result_${root}:
  for +a0: Nat
  {${mid} == ${goal.rhs} : Val}
def table_result_${root}(a0):
${goal.cases}
${goal.header}
def mean_${root}(a0):
  Equal.trans(Val, ${goal.run}, ${mid}, ${goal.rhs}, {==}, table_result_${root}(a0))
`;
}

export function wordTableProof(table: NonNullable<ReturnType<typeof wordTable>>, name: string, goal: Meaning) {
  // CoreSpec already imports Base, B and UL. Keep the lemmas independently
  // checkable without adding a new sidecar to the exported proof directory.
  const lemmas = readFileSync(join(import.meta.dir, "word_table.bend"), "utf8").replace(/^(?:import [^\n]+\n)+/, "");
  const args = `wt_rows(), a0, ${table.otherwise}`;
  const value = `Ok{Num{}, wt_bin(${args})}`;
  return `${lemmas}
def wt_rows() -> List<&2, WordRow>:
  ${table.rows}

law wt_run:
  for +a0: U32
  {${goal.run} == ${value} : Val}
def wt_run(a0):
  {==}

law wt_source:
  for +a0: U32
  {Ok{Big{}, B.nat_to_bin(wt_bits(${args}))} == ${goal.rhs} : Val}
def wt_source(a0):
${goal.cases}

${goal.header}
def mean_${name}(a0):
  %Equal.sym(Val, ${goal.run}, ${value}, wt_run(a0)) : {val_to_bin(_) == ${goal.rhs} : Val}
  %wt_agree(${args}) : {Ok{Big{}, B.nat_to_bin(_)} == ${goal.rhs} : Val}
  wt_source(a0)
`;
}
