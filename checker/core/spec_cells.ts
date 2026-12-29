// not Bend: b2r's proof emitter instantiates Bend obligations with the checked book's names.
import type { Catalog, Function as CatalogFn } from "../catalog.ts";
import type { links } from "../contracts.ts";
import { root } from "../types.ts";
import { quote } from "./spec_common.ts";

// A two-Nat family of single-constructor records. The closed fibres are
// hints for finding the constructors, not representatives for open indices.
export function indexedCells(c: Catalog, types: readonly string[], fields: ReturnType<typeof links>["adtFields"]) {
  const [target] = types;
  if (!target || types.length !== 1 || c.functions.size !== 3 || c.generated.size || c.omitted.size) return;
  const schema = c.data.get(target);
  if (schema?.size !== 2) return;
  const fns = [...c.functions.values()];
  for (const f of fns) {
    const d = c.source.book.tlds[f.key];
    if (d?.$ !== "Def" || !d.v || d.u || d.i || f.frame || f.caseWrap || f.fixed.size || f.prefix.length ||
        f.params.length !== 3 || f.params.some(p => p.erased || p.proof) ||
        f.params[0]?.type !== "Nat" || f.params[1]?.type !== "Nat") return;
  }
  const make = fns.find(f => f.def.types.at(-1) === target);
  const read = fns.find(f => f.def.types[2] === target);
  const use = fns.find(f => f.params[2]?.type === "U32" && f.result === "U32");
  if (!make || !read || !use || make.params[2]?.type !== "U32" || read.result !== "U32" ||
      c.specs.guards.size !== 2 || !c.specs.guards.has(`${read.def.name}_fits`) ||
      !c.specs.guards.has(`${use.def.name}_fits`)) return;
  const family = root(make.result);
  const at = (f: CatalogFn) => `${family}(${f.params[0]?.name}, ${f.params[1]?.name})`;
  if (make.result !== at(make) || read.params[2]?.type !== at(read)) return;
  const decl = c.source.book.tlds[c.byName.get(family) ?? ""];
  if (decl?.$ !== "Def" || !decl.v || decl.i || decl.u) return;
  const sig = c.source.signature(decl.T);
  if (sig.result !== "Data" || sig.params.length !== 2 || sig.params.some(p => p.type !== "Nat")) return;
  const record = (indices: string, width: number) => {
    const type = c.normalize(`${family}(${indices})`, []);
    const data = c.source.book.tlds[c.byName.get(type) ?? ""];
    if (data?.$ !== "ADT" || data.n || data.c.length !== 1) return;
    const ctor = data.c[0];
    if (!ctor || ctor.n !== width || c.source.signature(ctor.T).params.some(p => p.erased || p.proof || p.type !== "U32")) return;
    const key = c.source.name(ctor.k);
    const tag = [...schema].find(([, ts]) => ts.length === width && ts.every(t => t === "ℕ"))?.[0];
    if (!tag || fields.get(target)?.get(tag)?.join() !== Array(width).fill("u32").join()) return;
    const local = ctor.k.split(":").at(-1);
    const claimed = c.ctorBendName(target, tag);
    if (claimed ? claimed !== local && claimed !== key && claimed !== ctor.k : tag !== `Mk${local}`) return;
    return { key, tag, type };
  };
  const one = record("0n, 0n", 1);
  const two = record("1n, 1n", 2);
  if (!one || !two) return;
  // Limit proof search to the wrapping increment / sum and direct client.
  // None of these probes discharges the run or guard equations below.
  const hint = (eq: string) => c.source.tryLaw(`law cell_hint:
  for +r: Nat
  for +c: Nat
  for +x: U32
  for +y: U32
  {${eq}}
def cell_hint(r, c, x, y):
  {==}
`);
  if (hint(`${make.callee}(1n+r, 0n, x) == ${one.key}{U32.inc(x)} : ${family}(1n+r, 0n)`) ||
      hint(`${read.callee}(1n+r, 1n+c, ${two.key}{x, y}) == U32.add(x, y) : U32`) ||
      hint(`${use.callee}(r, c, x) == ${read.callee}(r, c, ${make.callee}(r, c, x)) : U32`)) return;
  return { target, family, one, two, make, read, use };
}

type Cells = NonNullable<ReturnType<typeof indexedCells>>;

// Split before opening the dependent payload. The same split specializes
// the source input for encoding, guard reachability and the two read proofs.
export function cellCases(s: Cells, single: string, pair: string) {
  const leaf = `\n      match a2:\n        case ${s.one.key}{+x}: ${single}`;
  return `  match a0 a1:
    case 0n 0n:${leaf}
    case 0n 1n+q:${leaf}
    case 1n+p 0n:${leaf}
    case 1n+p 1n+q:
      match a2:
        case ${s.two.key}{+x, +y}: ${pair}`;
}

export function cellTable(s: Cells) {
  const { family: F, target: t, one, two } = s;
  return `type M_${t} is Data:
  M_${one.tag}{x: B.Bin}
  M_${two.tag}{x: B.Bin, y: B.Bin}

def enc_${t}(a0: Nat, a1: Nat, a2: ${F}(a0, a1)) -> M_${t}:
${cellCases(s, `M_${one.tag}{B.u32_to_bin(x)}`, `M_${two.tag}{B.u32_to_bin(x), B.u32_to_bin(y)}`)}

def dec_${t}(r: Nat, c: Nat, m: M_${t}) -> Maybe<&2, ${F}(r, c)>:
  match r c m:
    case 0n 0n M_${one.tag}{x}: Some{${one.key}{B.u32_from_bin(x)}}
    case 0n 1n+q M_${one.tag}{x}: Some{${one.key}{B.u32_from_bin(x)}}
    case 1n+p 0n M_${one.tag}{x}: Some{${one.key}{B.u32_from_bin(x)}}
    case 1n+p 1n+q M_${two.tag}{x, y}: Some{${two.key}{B.u32_from_bin(x), B.u32_from_bin(y)}}
    case _ _ _: None{}
`;
}

export function cellDispatch({ target, family, read }: Cells) {
  return `def cell_result(r: Nat, c: Nat, m: Maybe<&2, ${family}(r, c)>) -> Val:
  match m:
    case Some{x}: Ok{Big{}, B.u32_to_bin(${read.callee}(r, c, x))}
    case None{}: Bad{}
def cell_read(+r: Nat, +c: Nat, m: M_${target}) -> Val:
  cell_result(r, c, dec_${target}(r, c, m))
`;
}

export function cellProofs(s: Cells) {
  const { family: F, target: t, one, two, read, use } = s;
  const field = (tag: string, i: number) => `rg_type(rg_at(rg_fields(${quote(tag)}), ${i}n), U32)`;
  const dx = "B.u32_from_bin(B.u32_to_bin(x))";
  const dy = "B.u32_from_bin(B.u32_to_bin(y))";
  const pair = (x: string, y: string) => `Some{${two.key}{${x}, ${y}}}`;
  const pairType = `Maybe<&2, ${two.type}>`;
  const first = `Equal.cong(U32, Maybe<&2, ${one.type}>, z => Some{${one.key}{z}}, ${dx}, x, UL.u32_from_to_bin(x))`;
  const both = `Equal.trans(${pairType}, ${pair(dx, dy)}, ${pair("x", dy)}, ${pair("x", "y")},
          Equal.cong(U32, ${pairType}, z => ${pair("z", dy)}, ${dx}, x, UL.u32_from_to_bin(x)),
          Equal.cong(U32, ${pairType}, z => ${pair("x", "z")}, ${dy}, y, UL.u32_from_to_bin(y)))`;
  return `def typed_${one.tag}(x: ${field(one.tag, 0)}) -> ${F}(0n, 0n):
  ${one.key}{x}
def typed_${two.tag}(x: ${field(two.tag, 0)}, y: ${field(two.tag, 1)}) -> ${F}(1n, 1n):
  ${two.key}{x, y}

def cell_orig(r: Nat, c: Nat, t: Ty) -> Type:
  match t:
    case T_${t}{}: ${F}(r, c)
    case other: OrigTy(other)
def cell_fn_type(s: SigTy) -> Type:
  match s:
    case SigTy{Con{Num{}, Con{Num{}, Con{a, Nil{}}}}, b}: @r: Nat -> @c: Nat -> cell_orig(r, c, a) -> cell_orig(r, c, b)
    case _: Empty

def cell_defined(v: Val) -> Bool:
  match v:
    case Ok{Big{}, _}: True{}
    case _: False{}
law cell_domain:
  for +r: Nat
  for +c: Nat
  for +m: M_${t}
  {fits_${read.def.name}_fits(r, c, m) == cell_defined(cell_read(r, c, m)) : Bool}
def cell_domain(r, c, m):
  match r c m:
${["0n 0n", "0n 1n+q", "1n+p 0n", "1n+p 1n+q"].map(p =>
    `    case ${p} M_${one.tag}{x}: {==}\n    case ${p} M_${two.tag}{x, y}: {==}`).join("\n")}

law cell_client_fits:
  for +r: Nat
  for +c: Nat
  for x: U32
  {fits_${use.def.name}_fits(r, c, B.u32_to_bin(x)) == True{} : Bool}
def cell_client_fits(r, c, x):
  match r c:
    case 0n 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: {==}

law dec_enc_${t}:
  for +a0: Nat
  for +a1: Nat
  for a2: ${F}(a0, a1)
  {dec_${t}(a0, a1, enc_${t}(a0, a1, a2)) == Some{a2} : Maybe<&2, ${F}(a0, a1)>}
def dec_enc_${t}(a0, a1, a2):
${cellCases(s, first, both)}

law cell_apply:
  for +a0: Nat
  for +a1: Nat
  for a2: ${F}(a0, a1)
  {val_to_bin(cell_read(a0, a1, enc_${t}(a0, a1, a2))) == Ok{Big{}, B.u32_to_bin(${read.callee}(a0, a1, a2))} : Val}
def cell_apply(a0, a1, a2):
  Equal.cong(Maybe<&2, ${F}(a0, a1)>, Val, m => val_to_bin(cell_result(a0, a1, m)),
    dec_${t}(a0, a1, enc_${t}(a0, a1, a2)), Some{a2}, dec_enc_${t}(a0, a1, a2))
`;
}

export function cellMeaning(s: Cells, name: string) {
  const { target: t, one, make, use, read } = s;
  const header = `def mean_${name}(a0, a1, a2):\n`;
  if (name === make.def.name) {
    return header + `  match a0 a1:
    case 0n 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 0n:
      Equal.cong(B.Bin, Val, z => Ok{T_${t}{}, M_${one.tag}{z}},
        B.bin_mod(B.bin_add(B.u32_to_bin(a2), B.bin_one()), B.bin_pow2(32n)), B.u32_to_bin(U32.inc(a2)),
        Equal.sym(B.Bin, B.u32_to_bin(U32.inc(a2)), B.bin_mod(B.bin_add(B.u32_to_bin(a2), B.bin_one()), B.bin_pow2(32n)), UL.u32_inc_bin(a2)))
    case 1n+p 1n+q: {==}
`;
  }
  if (name === read.def.name) {
    const a = "B.u32_to_bin(U32.add(x, y))";
    const b = "B.bin_mod(B.bin_add(B.u32_to_bin(x), B.u32_to_bin(y)), B.bin_pow2(32n))";
    return header + cellCases(s, "{==}",
      `Equal.cong(B.Bin, Val, z => Ok{Big{}, z}, ${b}, ${a}, Equal.sym(B.Bin, ${a}, ${b}, UL.u32_add_bin(x, y)))`) + "\n";
  }
  // Keep both indices neutral. A swap must not disappear by reducing
  // (successor, zero) and (zero, successor) to the same record type.
  const x = "B.u32_from_bin(B.u32_to_bin(a2))";
  const result = (z: string) => `Ok{Big{}, B.u32_to_bin(${use.callee}(a0, a1, ${z}))}`;
  const made = `${make.callee}(a0, a1, ${x})`;
  return header + `  Equal.trans(Val,
    val_to_bin(cell_read(a0, a1, enc_${t}(a0, a1, ${made}))),
    ${result(x)}, ${result("a2")},
    cell_apply(a0, a1, ${made}),
    Equal.cong(U32, Val, z => ${result("z")}, ${x}, a2, UL.u32_from_to_bin(a2)))
`;
}
