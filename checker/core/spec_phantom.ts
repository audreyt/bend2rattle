// not Bend: b2r's own untrusted proof generator. Bend checks the table call
// at every index, not just the literal suggested by the source applications.
import type { Term } from "../book.ts";
import type { Catalog, Function as CatalogFn } from "../catalog.ts";
import { isClosed } from "../reader.ts";
import { root } from "../types.ts";
import { collectElimScrutineeNames, collectTreeNames, quote, type Tree } from "./spec_common.ts";

export interface PhantomInput {
  param: string;
  literal: string;
  encode: string;
  proof: string;
}

/** The index of a one-field wrapper is NOT recoverable from its payload.
 * Use the concrete table type only for calls; the meaning of the equation
 * must still take an arbitrary index and the original wrapper at that index.
 */
export function phantomInput(catalog: Catalog, fn: CatalogFn, code: string, concrete: string): PhantomInput | undefined {
  // Only opened library calls. Do not change the policy for a kernel's
  // own erased parameters, Base primitives or declarations beside laws.
  if (!fn.key.includes(":") || /^[KL]:/.test(fn.key)) return;
  const [index, value] = fn.params;
  if (fn.params.length !== 2 || !index?.erased || index.type !== "Nat" || index.proof ||
      !value || value.erased || value.proof || fn.result !== "Nat" ||
      fn.fixed.size || fn.prefix.length || fn.caseWrap || fn.frame) return;
  const base = root(concrete);
  if (value.type !== `${base}<${index.name}>`) return;
  const key = catalog.byName.get(base);
  const decl = key && catalog.source.book.tlds[key];
  if (!decl || decl.$ !== "ADT" || decl.n !== 1 || decl.c.length !== 1) return;
  const type = catalog.source.signature(decl.T);
  const formal = type.params[0];
  if (type.result !== "Data" || !formal?.erased || formal.type !== "Nat") return;
  const ctor = decl.c[0]!;
  const fields = catalog.source.signature(ctor.T).params.slice(decl.n);
  if (fields.length !== 1 || fields[0]!.type !== "Nat" || fields[0]!.erased || fields[0]!.proof) return;

  const uses = catalog.calls.get(fn.key);
  if (!uses?.length || !catalog.callers.get(fn.key)?.size) return;
  // Types.register retains only one representative per AnTT type. It is
  // not evidence that every source application used that representative.
  const sourceIndex = (args: Term[]) => {
    const arg = args[0];
    if (args.length !== 2 || !arg || (arg.$ !== "Lit" && arg.$ !== "Ctr") || !isClosed(arg)) return;
    return catalog.source.show(arg);
  };
  const literal = sourceIndex(uses[0]!);
  if (!literal || !/^\d+n$/.test(literal) || concrete !== `${base}<${literal}>` ||
      !uses.every(args => sourceIndex(args) === literal)) return;

  const name = fn.def.name;
  const tag = catalog.source.name(ctor.k);
  const encode = `reindex_${name}`;
  const proof = `def ${encode}(-i: Nat, x: ${base}<i>) -> ${concrete}:
  match x:
    case ${tag}{payload}: ${tag}{payload}

law call_index_${name}:
  for -i: Nat
  for +x: ${base}<i>
  {name(${quote(name)}, [Ok{${code}{}, ${encode}(i, x)}]) == Ok{Num{}, ${fn.callee}(i, x)} : Val}
def call_index_${name}(i, x):
  match x:
    case ${tag}{payload}: {==}

law reindex_payload_${name}:
  for -i: Nat
  for +payload: Nat
  {${encode}(i, ${tag}{payload}) == ${tag}{payload} : ${concrete}}
def reindex_payload_${name}(i, payload):
  {==}
`;
  return { param: index.name, literal, encode, proof };
}

// The overflow test can contain the same input elimination twice: once
// for the selected callback's guard and once as an operand of the sum.
// Split on that input in the proof only. Both cases evaluate the entire
// original equation with run; no branch is pruned from the checked AST.
export function callbackGuardSplit(body: Tree, vars: ReadonlyMap<string, string>, callees: ReadonlySet<string>) {
  if (!callees.size) return;
  const names = new Set<string>();
  collectTreeNames(body, names);
  if (![...callees].some(name => names.has(name))) return;
  const inputs = new Set<string>();
  collectElimScrutineeNames(body, inputs);
  const [flag] = inputs;
  if (inputs.size === 1 && flag && vars.get(flag) === "Bool") {
    return { flag, proof: `match ${flag}:\n  case True{}: {==}\n  case False{}: {==}` };
  }
}
