// not Bend: b2r proof generator; instantiate the indexed Bend laws with book and carrier names.
import type { Catalog, Function as CatalogFn } from "../catalog.ts";
import type { links } from "../contracts.ts";
import { root } from "../types.ts";
import { quote } from "./spec_common.ts";
import type { FixedSpine } from "./spec_fixed_spine.ts";

interface NatSpine extends Omit<FixedSpine, "build"> {
  fill: CatalogFn;
  top: CatalogFn;
  probe: CatalogFn;
}

// Unlike the U32 producer, the fold consumes an affine family at an open
// index. The literal is a hint for the client only, never a recursion bound.
export function natSpine(c: Catalog, types: readonly string[], fields: ReturnType<typeof links>["adtFields"]): NatSpine | undefined {
  if (types.length !== 3 || !types.includes("Unit") || c.functions.size !== 3 ||
      c.generated.size || c.omitted.size || c.models.size || c.specs.guards.size !== 2) return;
  const fns = [...c.functions.values()];
  for (const f of fns) {
    const d = c.source.book.tlds[f.key];
    if (!f.key.startsWith("K:") || d?.$ !== "Def" || !d.v || d.u || d.i || d.x ||
        f.fixed.size || f.prefix.length || f.frame || f.caseWrap || f.params[0]?.type !== "Nat" ||
        f.params.some(p => p.erased || p.proof)) return;
  }
  const fill = fns.find(f => f.params.length === 2 && f.params[1]?.type === "Nat" && f.result !== "Nat");
  const top = fns.find(f => f.params.length === 2 && f.result === "Nat");
  const probe = fns.find(f => f.params.length === 1 && f.result === "Nat");
  if (!fill || !top || !probe || !c.specs.guards.has(`${top.def.name}_fits`) ||
      !c.specs.guards.has(`${probe.def.name}_fits`)) return;
  const family = root(fill.result);
  const key = c.byName.get(family);
  const decl = key && c.source.book.tlds[key];
  if (!key?.startsWith("K:") || !decl || decl.$ !== "Def" || !decl.v || decl.u || decl.i || decl.x ||
      fill.result !== `${family}(${fill.params[0]?.name})` || top.params[1]?.type !== `${family}(${top.params[0]?.name})`) return;
  const sig = c.source.signature(decl.T);
  if (sig.params.length !== 1 || sig.params[0]?.type !== "Nat" || !["Type", "Kind(&1)"].includes(sig.result)) return;

  const outer = fill.def.types.at(-1);
  const inner = types.find(t => t !== outer && t !== "Unit");
  const unit = c.data.get("Unit");
  if (!outer || !inner || outer === "Unit" || !types.includes(outer) || top.def.types[1] !== outer ||
      unit?.size !== 1 || unit.get("MkUnit")?.length !== 0) return;
  const tags = c.data.get(outer);
  const tuples = c.data.get(inner);
  if (tags?.size !== 2 || tuples?.size !== 1) return;
  const leaf = [...tags].find(([, fs]) => fs.length === 1 && fs[0] === "Unit")?.[0];
  const step = [...tags].find(([, fs]) => fs.length === 1 && fs[0] === inner)?.[0];
  const [tuple] = tuples;
  if (!leaf || !step || !tuple || tuple[1].length !== 2 || tuple[1][0] !== "ℕ" ||
      tuple[1][1] !== outer || fields.get(inner)?.get(tuple[0])?.[0] !== "u64") return;

  const literal = probe.def.clauses[0]?.body.args[0];
  if (!literal || literal.args.length || !/^\d{1,3}$/.test(literal.head) || Number(literal.head) > 256) return;
  const depth = `${literal.head}n`;
  const hint = (params: string[], eq: string) => c.source.tryLaw(
    `law row_hint:\n${params.map(p => `  for ${p}\n`).join("")}  {${eq}}\n` +
    `def row_hint(${params.map(p => p.split(":")[0]).join(", ")}):\n  {==}\n`);
  const b = fill.callee, f = top.callee;
  if (hint(["x: Nat"], `${b}(0n, x) == Unit{} : ${family}(0n)`) ||
      hint(["p: Nat", "x: Nat"], `${b}(1n+p, x) == (x, ${b}(p, x)) : ${family}(1n+p)`) ||
      hint([`r: ${family}(0n)`], `${f}(0n, r) == 0n : Nat`) ||
      hint(["p: Nat", "h: Nat", `t: ${family}(p)`], `${f}(1n+p, (h, t)) == Nat.max(h, ${f}(p, t)) : Nat`) ||
      hint(["x: Nat"], `${probe.callee}(x) == ${f}(${depth}, ${b}(${depth}, x)) : Nat`)) return;
  return { outer, inner, leaf, step, pair: tuple[0], family, depth, fill, top, probe };
}

// The guard checks only a prefix. Decoding is strictly stronger: both an
// early Unit and an extra tuple are errors, even below a valid prefix.
export function rowTable({ outer, inner, leaf, step, pair, family: F, top }: NatSpine): string {
  return `type M_${outer} is Data:
  M_${leaf}{value: Unit}
  M_${step}{body: M_${inner}}
type M_${inner} is Data:
  M_${pair}{head: Nat, tail: M_${outer}}

def enc_${outer}(n: Nat, r: ${F}(n)) -> M_${outer}:
  match n:
    case 0n: M_${leaf}{r}
    case 1n+p:
      match r:
        case Tuple{h, t}: M_${step}{M_${pair}{h, enc_${outer}(p, t)}}

def row_cons(p: Nat, h: Nat, t: Maybe<&1, ${F}(p)>) -> Maybe<&1, ${F}(1n+p)>:
  match t:
    case None{}: None{}
    case Some{r}: Some{Tuple{h, r}}

def dec_${outer}(n: Nat, m: M_${outer}) -> Maybe<&1, ${F}(n)>:
  match n:
    case 0n:
      match m:
        case M_${leaf}{u}: Some{u}
        case M_${step}{_}: None{}
    case 1n++p:
      match m:
        case M_${leaf}{_}: None{}
        case M_${step}{M_${pair}{h, t}}: row_cons(p, h, dec_${outer}(p, t))

law dec_enc_${outer}:
  for +n: Nat
  for r: ${F}(n)
  {dec_${outer}(n, enc_${outer}(n, r)) == Some{r} : Maybe<&1, ${F}(n)>}
def dec_enc_${outer}(n, r):
  match n:
    case 0n: {==}
    case 1n+p:
      match r:
        case Tuple{h, t}:
          %dec_enc_${outer}(p, t) : {row_cons(p, h, dec_${outer}(p, enc_${outer}(p, t))) == row_cons(p, h, _) : Maybe<&1, ${F}(1n+p)>}
          {==}

def row_present(-A: Type, m: Maybe<&1, A>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

law row_tail:
  for +p: Nat
  for h: Nat
  for t: Maybe<&1, ${F}(p)>
  {row_present(${F}(1n+p), row_cons(p, h, t)) == row_present(${F}(p), t) : Bool}
def row_tail(p, h, t):
  match t:
    case None{}: {==}
    case Some{_}: {==}

def row_length(m: M_${outer}) -> Nat:
  match m:
    case M_${leaf}{_}: 0n
    case M_${step}{M_${pair}{_, t}}: 1n+row_length(t)

law row_index:
  for +n: Nat
  for +m: M_${outer}
  {row_present(${F}(n), dec_${outer}(n, m)) == Nat.is_eq(n, row_length(m)) : Bool}
def row_index(n, m):
  match n:
    case 0n:
      match m:
        case M_${leaf}{_}: {==}
        case M_${step}{M_${pair}{_, _}}: {==}
    case 1n++p:
      match m:
        case M_${leaf}{_}: {==}
        case M_${step}{M_${pair}{h, +t}}:
          %row_index(p, t) : {row_present(${F}(1n+p), row_cons(p, h, dec_${outer}(p, t))) == _ : Bool}
          row_tail(p, h, dec_${outer}(p, t))

def row_fold(n: Nat, m: M_${outer}) -> Nat:
  match n m:
    case 0n _: 0n
    case 1n+p M_${leaf}{_}: 0n
    case 1n+p M_${step}{M_${pair}{h, t}}: Nat.max(h, row_fold(p, t))

law row_fold_enc:
  for +n: Nat
  for r: ${F}(n)
  {row_fold(n, enc_${outer}(n, r)) == ${top.callee}(n, r) : Nat}
def row_fold_enc(n, r):
  match n:
    case 0n: {==}
    case 1n+p:
      match r:
        case Tuple{h, t}:
          %row_fold_enc(p, t) : {Nat.max(h, row_fold(p, enc_${outer}(p, t))) == Nat.max(h, _) : Nat}
          {==}
`;
}

export function rowSignature(s: NatSpine, name: string): string {
  const body = name === s.fill.def.name
    ? `a0 => a1 =>\n    +n = {a0 : Nat}\n    enc_${s.outer}(n, ${s.fill.callee}(n, a1))`
    : "a0 => a1 => row_fold(a0, a1)";
  return `def sig_type_${name}() -> fn_type(sig_${name}()):\n  ${body}\n`;
}

export function rowMeaning(s: NatSpine, name: string, header: string): string {
  const { outer, leaf, step, pair, depth, fill, top } = s;
  if (name === fill.def.name) return `${header}
def mean_${name}(a0, a1):
  match a0:
    case 0n: {==}
    case 1n+p: {==}
`;
  if (name === top.def.name) return `law total_${name}:
  for +n: Nat
  for +m: M_${outer}
  {run(d_${name}(), ${quote(name)}, [Ok{T_${outer}{}, m}, Ok{Num{}, n}]) == Ok{Num{}, row_fold(n, m)} : Val}
def total_${name}(n, m):
  match n m:
    case 0n M_${leaf}{_}: {==}
    case 0n M_${step}{M_${pair}{_, _}}: {==}
    case 1n+p M_${leaf}{_}: {==}
    case 1n+p M_${step}{M_${pair}{h, t}}: {==}

${header}
def mean_${name}(a0, a1):
  match a0:
    case 0n: {==}
    case 1n+p:
      match a1:
        case Tuple{h, t}:
          %row_fold_enc(p, t) : {Ok{Num{}, Nat.max(h, row_fold(p, enc_${outer}(p, t)))} == Ok{Num{}, Nat.max(h, _)} : Val}
          {==}
`;
  const made = `${fill.callee}(${depth}, a0)`;
  return `${header}
def mean_${name}(a0):
  Equal.cong(Nat, Val, z => Ok{Num{}, z}, row_fold(${depth}, enc_${outer}(${depth}, ${made})),
    ${top.callee}(${depth}, ${made}), row_fold_enc(${depth}, ${made}))
`;
}

// Besides the ordinary guard proofs, pin the target's total Bool semantics
// on *all* rows. In particular a valid head cannot mask an early end.
export function rowGuards({ outer, leaf, step, pair, family: F, fill, top, probe, depth }: NatSpine): string {
  const guard = `${top.def.name}_fits`, client = `${probe.def.name}_fits`;
  return `def row_prefix(n: Nat, m: M_${outer}) -> Bool:
  match n m:
    case 0n _: True{}
    case 1n+p M_${leaf}{_}: False{}
    case 1n+p M_${step}{M_${pair}{_, t}}: row_prefix(p, t)

law row_guard:
  for +n: Nat
  for +m: M_${outer}
  {fits_${guard}(n, m) == row_prefix(n, m) : Bool}
def row_guard(n, m):
  match n m:
    case 0n M_${leaf}{_}: {==}
    case 0n M_${step}{M_${pair}{_, _}}: {==}
    case 1n+p M_${leaf}{_}: {==}
    case 1n+p M_${step}{M_${pair}{_, t}}: row_guard(p, t)

law row_guard_enc:
  for +n: Nat
  for r: ${F}(n)
  {fits_${guard}(n, enc_${outer}(n, r)) == True{} : Bool}
def row_guard_enc(n, r):
  match n:
    case 0n: {==}
    case 1n+p:
      match r:
        case Tuple{_, t}: row_guard_enc(p, t)

# A surplus tuple can leave both the maximum and the guard unchanged.
# Decode the actual second argument at the actual first argument of each call.
def row_args(n: Val, r: Val) -> Bool:
  match n r:
    case Ok{Num{}, +d} Ok{T_${outer}{}, m}: row_present(${F}(d), dec_${outer}(d, m))
    case _ _: False{}

def row_call(t: T, f: String, +env: List<&2, Bind>) -> Bool:
  match t:
    case Ap{Ap{Nm{g}, n}, r}: Bool.and(String.eq(g, f), row_args(eval(n, env, []), eval(r, env, [])))
    case _: False{}

def row_client(es: List<&2, Eq>, f: String, x: Nat) -> Bool:
  match es:
    case Con{Eq{Ap{Nm{_}, Nm{v}}, rhs}, Nil{}}: row_call(flat(rhs), f, [Bind{v, Ok{Num{}, x}}])
    case _: False{}

law row_client_index:
  for +x: Nat
  {Bool.and(row_client(d_${probe.def.name}(), ${quote(top.def.name)}, x), row_client(d_${client}(), ${quote(guard)}, x)) == True{} : Bool}
def row_client_index(x):
  {==}

law row_client_guard:
  for +x: Nat
  {run(d_${client}(), ${quote(client)}, [Ok{Num{}, x}]) == Ok{Boo{}, True{}} : Val}
def row_client_guard(x):
  Equal.cong(Bool, Val, b => Ok{Boo{}, b}, fits_${guard}(${depth}, enc_${outer}(${depth}, ${fill.callee}(${depth}, x))),
    True{}, row_guard_enc(${depth}, ${fill.callee}(${depth}, x)))
`;
}
