// not Bend: b2r proof glue instantiates Bend's evaluator on the two parsed eliminations.
import type { Catalog, Function as CatalogFn } from "../catalog.ts";
import type { links } from "../contracts.ts";
import { productProof } from "../product.ts";
import { reject } from "../source.ts";
import { peelPa, quote, renderArmsAst, unwindLhs, type DefAst } from "./spec_common.ts";

// The producer's source result is a Church encoding, not the target pair.
// Only introduce a first-order entry together with the proof that packing
// its result recovers the original function at *every* index.
export function recursiveProduct(c: Catalog, rows: ReturnType<typeof links>) {
  if (c.generated.size !== 1 || c.functions.size !== 1 || c.specs.defs.size !== 2) return;
  const [consumer] = c.functions.values();
  if (!consumer) return;
  const consumerName = consumer.def.name;
  const fold = productProof(c, rows, consumer);
  if (!fold) return;
  const { key, def, pair, run, next, observe, id } = fold;
  const decl = c.source.book.tlds[key];
  if (decl?.$ !== "Def" || !decl.v || decl.u || decl.i || decl.x) return;
  const { params } = c.source.signature(decl.T);
  const [index] = params;
  if (params.length !== 1 || index?.type !== "Nat" || index.erased || index.proof) return;
  const result = "Pair(Nat, Nat)";
  c.register(result, pair);
  const producer: CatalogFn = { key, def, params, result, callee: run, prefix: [], fixed: new Map() };

  // Abstract the *value* of the call, leaving the index and the let in
  // the evaluator environment. Reduction of run(d_*(), ...) must supply
  // exactly those bindings and that value when the helper is applied.
  function meaning(d: DefAst, header: string): string {
    const step = d.name === def.name;
    if (!step && d.name !== consumerName) reject(`unexpected product function ${d.name}`);
    const eq = step ? d.eqs.find(e => {
      const [pat] = unwindLhs(e.l);
      return pat && peelPa(pat).k === "Ap";
    }) : d.eqs[0];
    if (!eq) reject(`missing product elimination in ${d.name}`);
    const [pat] = unwindLhs(eq.l);
    if (!pat) reject(`missing product index in ${d.name}`);
    const arg = peelPa(pat);
    const binder = step && arg.k === "Ap" ? peelPa(arg.x) : arg;
    const body = peelPa(eq.r);
    const elim = body.k === "Le" ? peelPa(body.t) : body;
    if (binder.k !== "Nm" || elim.k !== "El") reject(`invalid product elimination in ${d.name}`);
    const value = `Ok{T_${pair}{}, enc_${pair}(t)}`;
    const env = [`Bind{${quote(binder.s)}, Ok{Num{}, i}}`];
    if (body.k === "Le") env.unshift(`Bind{${quote(body.v)}, ${value}}`);
    const lhs = `eval_m(${renderArmsAst(elim.arms)}, [${env.join(", ")}], EvArms{open(${value})})`;
    const rhs = step ? `Ok{T_${pair}{}, enc_${pair}(${next}(t))}` : `Ok{Num{}, ${observe}(t)}`;
    const helper = `mean_${d.name}_open`;
    const call = `run(d_${d.name}(), ${quote(d.name)}, [Ok{Num{}, a0}])`;
    const proof = step ? `  match a0:
    case 0n: {==}
    case 1n+p: ${helper}(p, ${run}(p))

law dispatch_${d.name}:
  for +a0: Nat
  {${call} == name(${quote(d.name)}, [Ok{Num{}, a0}]) : Val}
def dispatch_${d.name}(a0):
  mean_${d.name}(a0)` : `  %${id}(a0) : {${call} == Ok{Num{}, _} : Val}
  ${helper}(a0, ${run}(a0))`;
    return `law ${helper}:
  for +i: Nat
  for t: Nat & Nat
  {${lhs} == ${rhs} : Val}
def ${helper}(i, t):
  match t:
    case Tuple{x, y}: {==}

${header}
def mean_${d.name}(a0):
${proof}
`;
  }
  return { producer, meaning, text: fold.text };
}
