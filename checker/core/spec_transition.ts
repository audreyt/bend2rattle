// not Bend: b2r's proof assembly supplies names from the checked book and the target schema.
import type { Catalog } from "../catalog.ts";
import type { links } from "../contracts.ts";
import { root } from "../types.ts";
import { quote } from "./spec_common.ts";

// A two-Bool consumer and a client pairing the two directions. The hints
// select the proof only; neither target projection is inferred from a tag.
export function indexedTransition(c: Catalog, types: readonly string[], fields: ReturnType<typeof links>["adtFields"]) {
  if (types.length !== 2 || c.functions.size !== 2 || c.generated.size || c.omitted.size ||
      c.models.size || c.effects.size || c.specs.guards.size !== 2) return;
  const fns = [...c.functions.values()];
  for (const f of fns) {
    const d = c.source.book.tlds[f.key];
    if (!f.key.startsWith("K:") || d?.$ !== "Def" || !d.v || d.u || d.i || d.x ||
        f.frame || f.caseWrap || f.fixed.size || f.prefix.length || f.typeParamOf ||
        f.params.some(p => p.erased || p.proof) || !c.specs.guards.has(`${f.def.name}_fits`)) return;
  }
  const read = fns.find(f => f.params.length === 3);
  const client = fns.find(f => f.params.length === 2);
  if (!read || !client || read.result !== "Nat" || client.result !== "Pair(Nat, Nat)" ||
      client.params.some(p => p.type !== "Nat")) return;
  const [a, b, d] = read.params;
  const target = read.def.types[2], pair = client.def.types[2];
  if (!a || !b || !d || a.type !== "Bool" || b.type !== "Bool" || !target || !pair || target === pair ||
      !types.includes(target) || !types.includes(pair) || read.def.types.join() !== `Bool,Bool,${target},ℕ` ||
      client.def.types.join() !== `ℕ,ℕ,${pair}`) return;
  const family = root(d.type);
  if (!family.startsWith("K.") || d.type !== `${family}(${a.name}, ${b.name})`) return;
  const decl = c.source.book.tlds[c.byName.get(family) ?? ""];
  if (decl?.$ !== "Def" || !decl.v || decl.u || decl.i || decl.x) return;
  const sig = c.source.signature(decl.T);
  if (sig.result !== "Data" || sig.params.length !== 2 || sig.params.some(p => p.type !== "Bool" || p.erased)) return;

  const tags = c.data.get(target);
  if (tags?.size !== 2) return;
  const fibre = (i: string, j: string) => c.normalize(`${family}(${i}{}, ${j}{})`, []);
  const record = (type: string, arity: number) => {
    const adt = c.source.book.tlds[c.byName.get(type) ?? ""];
    if (adt?.$ !== "ADT" || adt.n || adt.c.length !== 1 || c.source.signature(adt.T).result !== "Data") return;
    const ctor = adt.c[0];
    if (!ctor || ctor.n !== arity) return;
    const params = c.source.signature(ctor.T).params;
    if (params.length !== arity || params.some(p => p.erased || p.proof || p.type !== "Nat")) return;
    const tag = [...tags].find(([, ts]) => ts.length === arity && ts.every(t => t === "ℕ"))?.[0];
    const rust = tag && fields.get(target)?.get(tag);
    if (!tag || !rust || rust.length !== arity || !rust.every(t => t === "u64") ||
        c.ctorBendName(target, tag) !== ctor.k.split(":").at(-1)) return;
    return { type, tag, key: c.source.name(ctor.k) };
  };
  const steady = record(fibre("False", "False"), 0);
  const edge = record(fibre("False", "True"), 2);
  if (!steady || !edge || fibre("True", "True") !== steady.type || fibre("True", "False") !== edge.type) return;
  // Restrict search to a direct pair of calls, without choosing either
  // index or the field order for the interpreter.
  const body = client.def.clauses[0]?.body;
  if (read.def.clauses.length !== 1 || read.def.clauses[0]?.body.head !== "elim" ||
      client.def.clauses.length !== 1 || !body || c.byCtor.get(body.head) !== pair || body.args.length !== 2 ||
      body.args.some(call => call.head !== read.def.name || call.args.length !== 3 ||
        call.args[2]?.head !== edge.tag || call.args[2].args.length !== 2)) return;
  const rise = `${read.callee}(False{}, True{}, ${edge.key}{x, y})`;
  const fall = `${read.callee}(True{}, False{}, ${edge.key}{x, y})`;
  const hint = (eq: string) => c.source.tryLaw(`law transition_hint:
  for +x: Nat
  for +y: Nat
  {${eq}}
def transition_hint(x, y):
  {==}
`);
  if (hint(`${rise} == x : Nat`) || hint(`${fall} == y : Nat`) ||
      hint(`${read.callee}(False{}, False{}, ${steady.key}{}) == 0n : Nat`) ||
      hint(`${read.callee}(True{}, True{}, ${steady.key}{}) == 0n : Nat`) ||
      hint(`${client.callee}(x, y) == Tuple{${rise}, ${fall}} : Pair(Nat, Nat)`)) return;
  return { family, target, steady, edge, read, client };
}

type Transition = NonNullable<ReturnType<typeof indexedTransition>>;

// Split the indices before opening the source value, including on the two
// distinct paths that happen to open the same constructor.
export function transitionCases({ steady, edge }: Transition, empty = "{==}", pair = "{==}") {
  const diagonal = `\n      match a2:\n        case ${steady.key}{}: ${empty}`;
  const change = `\n      match a2:\n        case ${edge.key}{x, y}: ${pair}`;
  return `  match a0 a1:
    case False{} False{}:${diagonal}
    case False{} True{}:${change}
    case True{} False{}:${change}
    case True{} True{}:${diagonal}`;
}

export function transitionTable(s: Transition) {
  const { family: F, target: t, steady, edge, read } = s;
  return `type M_${t} is Data:
  M_${edge.tag}{x: Nat, y: Nat}
  M_${steady.tag}{}

def enc_${t}(a0: Bool, a1: Bool, a2: ${F}(a0, a1)) -> M_${t}:
${transitionCases(s, `M_${steady.tag}{}`, `M_${edge.tag}{x, y}`)}

def dec_${t}(a: Bool, b: Bool, m: M_${t}) -> Maybe<&2, ${F}(a, b)>:
  match a b m:
    case False{} False{} M_${steady.tag}{}: Some{${steady.key}{}}
    case False{} True{} M_${edge.tag}{x, y}: Some{${edge.key}{x, y}}
    case True{} False{} M_${edge.tag}{x, y}: Some{${edge.key}{x, y}}
    case True{} True{} M_${steady.tag}{}: Some{${steady.key}{}}
    case _ _ _: None{}

law dec_enc_${t}:
  for +a0: Bool
  for +a1: Bool
  for a2: ${F}(a0, a1)
  {dec_${t}(a0, a1, enc_${t}(a0, a1, a2)) == Some{a2} : Maybe<&2, ${F}(a0, a1)>}
def dec_enc_${t}(a0, a1, a2):
${transitionCases(s)}

def transition_result(a: Bool, b: Bool, v: Maybe<&2, ${F}(a, b)>) -> Nat:
  match v:
    case Some{x}: ${read.callee}(a, b, x)
    case None{}: 0n
def transition_read(+a: Bool, +b: Bool, m: M_${t}) -> Nat:
  transition_result(a, b, dec_${t}(a, b, m))
`;
}

export function transitionFields({ edge, family }: Transition) {
  const field = (i: number) => `rg_type(rg_at(rg_fields(${quote(edge.tag)}), ${i}n), Nat)`;
  return `def typed_${edge.tag}(x: ${field(0)}, y: ${field(1)}) -> ${family}(False{}, True{}):
  ${edge.key}{x, y}
`;
}

// run consumes the reversed argument spine; name sees a call in source
// order. Check their agreement even outside the image of enc. On the
// diagonal the target ignores the tag, so fits is NOT decoder success.
export function transitionProofs({ target: t, steady, edge, read, client }: Transition) {
  const f = read.def.name;
  const cases = ["False{} False{}", "False{} True{}", "True{} False{}", "True{} True{}"].map(bits =>
    `    case ${bits} M_${steady.tag}{}: {==}\n    case ${bits} M_${edge.tag}{x, y}: {==}`).join("\n");
  return `law total_${f}:
  for +a: Bool
  for +b: Bool
  for +m: M_${t}
  {run(d_${f}(), ${quote(f)}, [Ok{T_${t}{}, m}, Ok{Boo{}, b}, Ok{Boo{}, a}]) == name(${quote(f)}, [Ok{Boo{}, a}, Ok{Boo{}, b}, Ok{T_${t}{}, m}]) : Val}
def total_${f}(a, b, m):
  match a b m:
${cases}

def transition_allowed(a: Bool, b: Bool, m: M_${t}) -> Bool:
  match a b m:
    case False{} True{} M_${steady.tag}{}: False{}
    case True{} False{} M_${steady.tag}{}: False{}
    case _ _ _: True{}
law transition_domain:
  for +a: Bool
  for +b: Bool
  for +m: M_${t}
  {fits_${f}_fits(a, b, m) == transition_allowed(a, b, m) : Bool}
def transition_domain(a, b, m):
  match a b m:
${cases}

law transition_client_fits:
  for +x: Nat
  for +y: Nat
  {fits_${client.def.name}_fits(x, y) == True{} : Bool}
def transition_client_fits(x, y):
  {==}
`;
}
