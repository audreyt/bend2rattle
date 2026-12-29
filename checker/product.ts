// not Bend: b2r's independent AnTT reader binds the on-disk clauses to a Bend induction proof.
import type { Expr } from "./antt.ts";
import type { Catalog, Function } from "./catalog.ts";
import { arms, type Scope } from "./clauses.ts";
import type { links } from "./contracts.ts";
import { Reader } from "./reader.ts";

// A unary Nat fold producing two Nats. The only recursive edge must be
// the scrutinee on the predecessor. In particular, neither the new fields
// nor the observation can call the producer or refer to the outer index.
export function productProof(c: Catalog, targets: ReturnType<typeof links>, fn: Function) {
  const [row] = fn.def.clauses;
  const index = row?.patterns[0];
  const binder = (v: Expr) => !v.args.length && /^[a-zA-Z_]\w*$/.test(v.head) &&
    v.head !== "_" && !c.byCtor.has(v.head);
  if (!row || !index || !/^K:\w+$/.test(fn.key) || !/^\w+$/.test(fn.def.name) ||
      fn.caseWrap || fn.frame || fn.prefix.length || fn.fixed.size || fn.def.typeParams?.length ||
      fn.def.clauses.length !== 1 || fn.def.types.join() !== "ℕ,ℕ" || fn.result !== "Nat" ||
      fn.params.length !== 1 || fn.params[0]?.type !== "Nat" || fn.params[0].erased ||
      !binder(index)) return;
  // The emitter can name the recursive value before unpacking it. Follow
  // only that binding, not an arbitrary let whose computation might be lost.
  // The arm below can mention only its two fields and literals.
  const elimination = (body: Expr) => {
    if (body.head === "elim") return body;
    const [name, value, match] = body.args;
    const target = match?.args[0];
    if (body.head !== "let" || !name || !binder(name) || !value || match?.head !== "elim" ||
        target?.head !== name.head || target.args.length) return;
    return { head: match.head, args: [value, ...match.args.slice(1)] };
  };
  const outer = elimination(row.body);
  const call = outer?.args[0];
  if (!outer || !call || call.args.length !== 1 ||
      call.args[0]?.head !== index.head || call.args[0].args.length) return;
  const origin = /^(\w+)\.product(?: \d+)?$/.exec(c.generated.get(call.head) ?? "");
  if (!origin) return;
  const key = `K:${origin[1]}`;
  const callers = c.callers.get(key);
  if (!c.omitted.has(key) || !callers?.has(key) || !callers.has(fn.key)) return;

  const def = c.specs.defs.get(call.head);
  const pair = def?.types[1];
  const sig = targets.signatures.get(call.head);
  if (!def || !pair || def.types.length !== 2 || def.types[0] !== "ℕ" || def.typeParams?.length ||
      c.byTarget.has(pair) || c.specs.dataParams?.has(pair) || c.data.get(pair)?.size !== 1 ||
      !sig || sig.params.join() !== "u64" || targets.models.get(sig.ret) !== pair) return;
  const zero = def.clauses.find((r) => r.patterns[0]?.head === "zero");
  const succ = def.clauses.find((r) => r.patterns[0]?.head === "suc");
  const pred = succ?.patterns[0]?.args[0];
  if (def.clauses.length !== 2 || !zero || !succ || !pred || !binder(pred)) return;
  const seed = zero.body;
  const tag = seed.head;
  if (c.data.get(pair)?.get(tag)?.join() !== "ℕ,ℕ" ||
      targets.adtFields.get(pair)?.get(tag)?.join() !== "u64,u64") return;
  const step = elimination(succ.body);
  const rec = step?.args[0];
  if (!step || rec?.head !== call.head || rec.args.length !== 1 ||
      rec.args[0]?.head !== pred.head || rec.args[0].args.length) return;

  // Only transport positions into Bend, never binder spellings from the spec.
  const unpack = (e: Expr) => {
    const { rows, type } = arms(c.specs, e);
    const arm = rows[0];
    if (!arm || type !== pair || rows.length !== 1 || arm.pattern.head !== tag) return;
    const [a, b] = arm.pattern.args;
    if (!a || !b || a.head === b.head || !binder(a) || !binder(b)) return;
    const scope: Scope = new Map([[a.head, { type: "Nat", text: "x" }], [b.head, { type: "Nat", text: "y" }]]);
    return { scope, body: arm.body };
  };
  const update = unpack(step), use = unpack(outer);
  if (!update || !use || update.body.head !== tag || seed.args.length !== 2 || update.body.args.length !== 2) return;
  const atom = (e: Expr, scope: Scope) => !e.args.length &&
    (scope.has(e.head) || (/^\d+$/.test(e.head) && Number(e.head) <= 256));
  const simple = (e: Expr, scope: Scope) => atom(e, scope) ||
    (e.head === "+" && e.args.length === 2 && e.args.every((v) => atom(v, scope)));
  const empty: Scope = new Map();
  if (!seed.args.every((e) => atom(e, empty)) || !update.body.args.every((e) => simple(e, update.scope)) ||
      !simple(use.body, use.scope)) return;
  const direct = new Reader(c, 0), successor = new Reader(c, -1);
  const base = seed.args.map((v) => direct.read(v, "Nat", empty));
  const fields = update.body.args.map((v) => direct.read(v, "Nat", update.scope));
  const lifted = update.body.args.map((v) => successor.read(v, "Nat", update.scope));
  const result = direct.read(use.body, "Nat", use.scope);
  const id = `back_${fn.def.name}_1`;
  const packed = `${id}_packed()`;
  const pack = `${id}_pack`, run = `${id}_run`, lift = `${id}_lift`, next = `${id}_step`;
  const produce = `${id}_product`, observe = `${id}_observe`, finish = `${id}_finish`;
  // The target says x + 1. Bend's Nat.add recurses on the left, so the
  // successor spelling used under a lambda needs a real equality.
  const rewrites: string[] = [];
  const current = [...lifted];
  for (const [i, field] of fields.entries()) {
    if (field === current[i]) continue;
    const arg = update.body.args[i]?.args[0];
    if (!arg) return;
    const x = direct.read(arg, "Nat", update.scope);
    current[i] = "_";
    rewrites.push(`      %${id}_inc(${x}) : {${pack}(${next}(Tuple{x, y})) == ${pack}(Tuple{${current.join(", ")}}) : ${packed}}`);
    current[i] = field;
  }
  const text = `def ${id}_packed() -> Type:
  @-R: Type -> (Nat -> Nat -> R) -> R
def ${pack}(t: Nat & Nat) -> ${packed}:
  match t:
    case Tuple{x, y}: R => k => k(x, y)
def ${next}(t: Nat & Nat) -> Nat & Nat:
  match t:
    case Tuple{+x, +y}: Tuple{${fields.join(", ")}}
def ${run}(n: Nat) -> Nat & Nat:
  match n:
    case 0n: Tuple{${base.join(", ")}}
    case 1n+p: ${next}(${run}(p))
def ${lift}(f: ${packed}) -> ${packed}:
  f(${packed}, x => y => R => k => k(${lifted.join(", ")}))
${rewrites.length ? `law ${id}_inc:
  for n: Nat
  {Nat.add(n, 1n) == 1n+n : Nat}
def ${id}_inc(n):
  match n:
    case 0n: {==}
    case 1n+p:
      %${id}_inc(p) : {1n+Nat.add(p, 1n) == 1n+_ : Nat}
      {==}
` : ""}
law ${id}_square:
  for t: Nat & Nat
  {${pack}(${next}(t)) == ${lift}(${pack}(t)) : ${packed}}
def ${id}_square(t):
  match t:
    case Tuple{+x, +y}:
${[...rewrites, "      {==}"].join("\n")}
law ${produce}:
  for +n: Nat
  {${pack}(${run}(n)) == ${c.source.name(key)}(n) : ${packed}}
def ${produce}(n):
  match n:
    case 0n: {==}
    case 1n+p:
      %${produce}(p) : {${pack}(${run}(1n+p)) == ${lift}(_) : ${packed}}
      ${id}_square(${run}(p))
def ${observe}(t: Nat & Nat) -> Nat:
  match t:
    case Tuple{+x, +y}: ${result}
def ${finish}(f: ${packed}) -> Nat:
  f(Nat, x => y => ${result})
law ${id}_apply:
  for t: Nat & Nat
  {${observe}(t) == ${finish}(${pack}(t)) : Nat}
def ${id}_apply(t):
  match t:
    case Tuple{x, y}: {==}
law ${id}:
  for +n: Nat
  {${observe}(${run}(n)) == ${fn.callee}(n) : Nat}
def ${id}(n):
  %${produce}(n) : {${observe}(${run}(n)) == ${finish}(_) : Nat}
  ${id}_apply(${run}(n))
`;
  // The core also needs the very same fold and observer as its table
  // witnesses. Their equations against the parsed file are separate goals.
  return { text, used: new Set([def.name]), count: 3, key, def, pair, run, next, observe, id };
}
