// not Bend: b2r's proof emitter instantiates Bend laws with the parsed let body and its binders.
import type { Catalog } from "../catalog.ts";
import { quote } from "./spec_common.ts";
import type { natShowReplies } from "./nat_show_replies.ts";

// Both fin and the inlined fin in go consume a *source* pair. Only the
// successor calls go again, through the table's decoding of the new text.
function finish(lhs: (pair: string) => string) {
  const left = lhs("Tuple{Chr{u}, 1n+p}");
  const text = "SCon{Chr{u}, acc}";
  return `  match dq:
    case Tuple{Chr{u}, 0n}: {==}
    case Tuple{Chr{+u}, 1n+p}:
      %succ(p) : {${left} == Ok{T_Text{}, enc_Text(Nat.show.go(g, _, ${text}))} : Val}
      %dec_enc_Text(${text}) : {${left} == Ok{T_Text{}, enc_Text(Nat.show.go(g, Nat.add(p, 1n), _))} : Val}
      {==}`;
}

// Candidate only: printedHeadPlan must still follow the actual join,
// both print continuations and the recursive tail within its split budget.
export function decimalLoop(c: Catalog, show: string) {
  const functions = [...c.functions.values()];
  const joins = [...c.generated].filter(([, origin]) => /\.then(?: |$)/.test(origin));
  const join = joins[0];
  if (functions.length !== 6 || !join || joins.length !== 1 ||
      c.specs.defs.get(join[0])?.types.join() !== "ListNat,ℕ,StepUnit" ||
      !functions.some(f => f.def.types.join() === "ListNat,StepUnit") ||
      !functions.some(f => f.def.types.join() === "Bool,ℕ,StepNat")) return;
  return { kind: "loop", show } as const;
}

type Printer = {
  readonly put: string;
  readonly go: string;
  readonly fin: string;
  readonly show: string;
};
type Client = NonNullable<ReturnType<typeof decimalLoop> | ReturnType<typeof natShowReplies>>;

export function decimalProofs(
  { put, go, fin, show }: Printer,
  client: Client,
  evaluate: (acc: string, pair: string) => string,
) {
  const runFin = (acc: string, pair: string) =>
    `run(d_${fin}(), ${quote(fin)}, [Ok{T_PairCharNat{}, ${pair}}, Ok{T_Text{}, ${acc}}, Ok{Num{}, g}])`;
  const end = (pair: string) => runFin("enc_Text(acc)", `enc_PairCharNat(${pair})`);
  const runGo = (fuel: string) =>
    `run(d_${go}(), ${quote(go)}, [Ok{T_Text{}, enc_Text(acc)}, Ok{Num{}, n}, Ok{Num{}, ${fuel}}])`;
  const next = runGo("1n+g");
  const start = `run(d_${show}(), ${quote(show)}, [Ok{Num{}, n}])`;
  const digit = "Nat.show.put(Tuple{Nat.div(n, 10n), Nat.mod(n, 10n)})";

  // The lookup also checks inlining on arbitrary raw mirrors. For the
  // first-order clients prove the step directly on the encoded source pair.
  const tail = (pair: string) => evaluate("enc_Text(acc)", `enc_PairCharNat(${pair})`);
  const name = client.kind === "loop" ? "decimal_tail" : "show_tail";
  const helper = client.kind === "lookup" ? `law inline_${go}:
  for +g: Nat
  for +n: Nat
  for +acc: M_Text
  for +dq: M_PairCharNat
  {${evaluate("acc", "dq")} == ${runFin("acc", "dq")} : Val}
def inline_${go}(g, n, acc, dq):
  match dq:
    case M_TupleCharNat{ch, 0n}: {==}
    case M_TupleCharNat{ch, 1n+p}: {==}` : `law ${name}:
  for +g: Nat
  for +n: Nat
  for +acc: String
  for dq: Pair(Char, Nat)
  {${tail("dq")} == Ok{T_Text{}, enc_Text(Nat.show.fin(g, acc, dq))} : Val}
def ${name}(g, n, acc, dq):
${finish(tail)}`;
  const step = client.kind === "lookup" ? `trans(Val, ${next},
        ${end(digit)},
        Ok{T_Text{}, enc_Text(Nat.show.fin(g, acc, ${digit}))},
        inline_${go}(g, n, enc_Text(acc), enc_PairCharNat(${digit})),
        mean_${fin}(g, acc, ${digit}))` : `${name}(g, n, acc, ${digit})`;

  // Check the inlined step before fin (both call go), then use it at
  // the actual producer. No branch hint or bound on the remainder is used.
  const laws = `law mean_${put}:
  for qr: Pair(Nat, Nat)
  {run(d_${put}(), ${quote(put)}, [Ok{T_PairNatNat{}, enc_PairNatNat(qr)}]) == Ok{T_PairCharNat{}, enc_PairCharNat(Nat.show.put(qr))} : Val}
def mean_${put}(qr):
  match qr:
    case Tuple{q, r}:
      %UL.u32_from_nat_bin(Nat.add(48n, r)) : {Ok{T_PairCharNat{}, M_TupleCharNat{_, q}} == Ok{T_PairCharNat{}, enc_PairCharNat(Nat.show.put(Tuple{q, r}))} : Val}
      {==}

${helper}

law mean_${fin}:
  for +g: Nat
  for +acc: String
  for dq: Pair(Char, Nat)
  {${end("dq")} == Ok{T_Text{}, enc_Text(Nat.show.fin(g, acc, dq))} : Val}
def mean_${fin}(g, acc, dq):
${finish(end)}

law mean_${go}:
  for +f: Nat
  for +n: Nat
  for +acc: String
  {${runGo("f")} == Ok{T_Text{}, enc_Text(Nat.show.go(f, n, acc))} : Val}
def mean_${go}(f, n, acc):
  match f:
    case 0n: {==}
    case 1n+g:
      %nat_divmod_eq(n, 10n) : {${next} == Ok{T_Text{}, enc_Text(Nat.show.fin(g, acc, Nat.show.put(_)))} : Val}
      ${step}

law mean_${show}:
  for +n: Nat
  {${start} == Ok{T_Text{}, enc_Text(Nat.show(n))} : Val}
def mean_${show}(n):
  %nat_divmod_eq(n, 10n) : {${start} == Ok{T_Text{}, enc_Text(Nat.show.fin(n, SNil{}, Nat.show.put(_)))} : Val}
  %dec_enc_PairCharNat(${digit}) : {${start} == Ok{T_Text{}, enc_Text(Nat.show.fin(n, SNil{}, _))} : Val}
  {==}
`;
  return { put, go, client, members: new Set([put, go, fin, show]), laws };
}
