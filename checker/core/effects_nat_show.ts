// not Bend: b2r's proof generator binds Bend laws to the crate's actual equations and local names.
import type { Catalog } from "../catalog.ts";
import { decimalLoop, decimalProofs } from "./effects_decimal.ts";
import { natShowReplies } from "./nat_show_replies.ts";
import { peelPa, quote, renderTree, unwindLhs, type DefAst } from "./spec_common.ts";

// Only the resolved Base printer can receive the wrap and computed-case
// proofs. The client protocol determines which continuation to verify.
export function showLink(catalog: Catalog, defs: ReadonlyMap<string, DefAst>, wrap: string) {
  const functions = [...catalog.functions.values()];
  const base = (key: string, sig: string) => functions.find(f =>
    f.key === key && f.callee === key && !f.prefix.length && !f.fixed.size && !f.frame && !f.caseWrap &&
    f.params.length === f.def.types.length - 1 && f.def.types.join() === sig &&
    defs.get(f.def.name)?.sig.join() === sig)?.def.name;
  const put = base("Nat.show.put", "PairNatNat,PairCharNat");
  const go = base("Nat.show.go", "ℕ,ℕ,Text,Text");
  const fin = base("Nat.show.fin", "ℕ,Text,PairCharNat,Text");
  const show = base("Nat.show", "ℕ,Text");
  if (!put || put !== wrap || !go || !fin || !show) return;
  const client = natShowReplies(catalog, defs) ?? decimalLoop(catalog, show);
  if (!client) return;

  const rows = defs.get(go)?.eqs;
  const step = rows?.[1];
  if (!step || rows?.length !== 2) return;
  const [fuel, num, acc] = unwindLhs(step.l).map(peelPa);
  const body = peelPa(step.r);
  if (fuel?.k !== "Ap" || fuel.f.k !== "Nm" || fuel.f.s !== "suc" || fuel.x.k !== "Nm" ||
      num?.k !== "Nm" || acc?.k !== "Nm" || body.k !== "Le" || peelPa(body.t).k !== "El") return;

  // fit visits arguments right-to-left, prepending each binding. Keep the
  // original n in scope as well: using it instead of the quotient must fail.
  const tree = renderTree(body.t);
  const pred = quote(fuel.x.s);
  const evaluate = (text: string, pair: string) => {
    const env = [
      `Bind{${quote(body.v)}, Ok{T_PairCharNat{}, ${pair}}}`,
      `Bind{${pred}, Ok{Num{}, g}}`,
      `Bind{${quote(num.s)}, Ok{Num{}, n}}`,
      `Bind{${quote(acc.s)}, Ok{T_Text{}, ${text}}}`,
    ];
    return `eval(${tree}, [${env.join(", ")}], Nil{})`;
  };
  const proof = decimalProofs({ put, go, fin, show }, client, evaluate);
  if (client.kind !== "lookup") return { ...proof, guards: undefined };

  // The post-lookup guard is not a premise of the meaning proof. Read
  // it separately, with the real capture and every possible answer.
  const { print, capture } = client;
  const guards = `
law show_required:
  {all_str_in([${[put, go, fin, show, print].map(n => quote(`${n}_fits`)).join(", ")}], required(kernel())) == True{} : Bool}
def show_required():
  {==}

law show_print_guard:
  for +n: Nat
  for +answer: El(T_MaybeNat{})
  {run(d_${print}_fits(), ${quote(`${print}_fits`)}, [Ok{T_MaybeNat{}, answer}, Ok{T_AfterMaybeNatInNat{}, M_${capture}{n}}]) == Ok{Boo{}, fits_${show}_fits(n)} : Val}
def show_print_guard(n, answer):
  {==}
`;
  return { ...proof, guards };
}
