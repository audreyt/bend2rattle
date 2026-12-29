// not Bend: b2r's proof emitter binds source names and mirror constructors.
// Bend checks the equations over arbitrary handles AND their affine interpretation.
import type { Catalog } from "../catalog.ts";
import type { Term } from "../book.ts";
import type { CrateModel } from "./effects_core.ts";
import { quote } from "./spec_common.ts";

// The slots stand for positions, not copies of A. A result consumes the
// corresponding prefix of the original list, rejecting any other handle.
const table = `def hv_take(xs: M_ListHidden, n: Nat) -> M_ListHidden:
  match xs n:
    case M_NilHidden{} _: M_NilHidden{}
    case M_ConHidden{_, _} 0n: M_NilHidden{}
    case M_ConHidden{h, t} 1n+p: M_ConHidden{h, hv_take(t, p)}
`;

const restore = `def hv_slots(-A: Type, xs: List<&1, A>, +i: Nat) -> M_ListHidden:
  match xs:
    case Nil{}: M_NilHidden{}
    case Con{_, t}: M_ConHidden{M_HiddenHandle{i}, hv_slots(A, t, 1n+i)}

def hv_put(-A: Type, ok: Bool, h: A, rest: Maybe<&1, List<&1, A>>) -> Maybe<&1, List<&1, A>>:
  match ok rest:
    case True{} Some{ys}: Some{Con{h, ys}}
    case _ _: None{}

def hv_decode(-A: Type, ys: M_ListHidden, xs: List<&1, A>, +i: Nat) -> Maybe<&1, List<&1, A>>:
  match ys xs:
    case M_NilHidden{} _: Some{Nil{}}
    case M_ConHidden{_, _} Nil{}: None{}
    case M_ConHidden{M_HiddenHandle{j}, r} Con{h, t}:
      hv_put(A, Nat.is_eq(i, j), h, hv_decode(A, r, t, 1n+i))

law hv_same:
  for +i: Nat
  {Nat.is_eq(i, i) == True{} : Bool}
def hv_same(i):
  match i:
    case 0n: {==}
    case 1n+p: hv_same(p)

law hv_restore:
  for -A: Type
  for xs: List<&1, A>
  for n: Nat
  for +i: Nat
  {hv_decode(A, hv_take(hv_slots(A, xs, i), n), xs, i) == Some{List.take(&1, A, xs, n)} : Maybe<&1, List<&1, A>>}
def hv_restore(A, xs, n, i):
  match xs n:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{h, t} 1n+p:
      %hv_same(i) : {hv_put(A, Nat.is_eq(i, i), h, hv_decode(A, hv_take(hv_slots(A, t, 1n+i), p), t, 1n+i)) == hv_put(A, _, h, Some{List.take(&1, A, t, p)}) : Maybe<&1, List<&1, A>>}
      %hv_restore(A, t, p, 1n+i) : {hv_put(A, Nat.is_eq(i, i), h, hv_decode(A, hv_take(hv_slots(A, t, 1n+i), p), t, 1n+i)) == hv_put(A, Nat.is_eq(i, i), h, _) : Maybe<&1, List<&1, A>>}
      {==}
`;

// The pinned book may retain a literal or expose its constructor spine.
function smallNat(c: Catalog, arg: Term | undefined): string | undefined {
  let offset = 0;
  while (arg?.$ === "Ann" || arg?.$ === "Ctr" && arg.k === "Succ") {
    if (arg.$ === "Ann") arg = arg.x;
    else {
      if (++offset > 256) return;
      arg = arg.x[0];
    }
  }
  if (arg?.$ === "Ctr" && arg.k === "Zero") return `${offset}n`;
  if (arg?.$ !== "Lit") return;
  const lit = c.source.show(arg);
  if (!/^\d+n$/.test(lit)) return;
  const n = offset + Number(lit.slice(0, -1));
  return n <= 256 ? `${n}n` : undefined;
}

export function hiddenPrefix(c: Catalog, types: CrateModel["typeByAnTT"]) {
  if (c.functions.size !== 2 || c.generated.size || c.omitted.size) return;
  const take = [...c.functions.values()].find(f => f.key === "List.take");
  const wrap = [...c.functions.values()].find(f => f.key.startsWith("K:"));
  const param = wrap?.params[0];
  const boxName = wrap?.def.types[0];
  if (!take || !wrap || !param || !boxName || take.frame || wrap.frame || take.caseWrap || wrap.caseWrap ||
      take.prefix.length || wrap.prefix.length || wrap.fixed.size || wrap.params.length !== 1 ||
      param.erased || param.proof || param.type !== wrap.result) return;
  const decl = c.source.book.tlds[wrap.key];
  if (decl?.$ !== "Def" || decl.u || decl.i) return;
  const [q, a, xs, n] = take.params;
  if (!q || !a || !xs || !n || take.params.length !== 4 || take.fixed.size !== 1 ||
      take.fixed.get(q.name) !== "&1" || !a.erased || xs.type !== `List<&1, ${a.name}>` ||
      take.result !== xs.type || n.type !== "Nat" || take.def.types.join() !== "ListHidden,ℕ,ListHidden") return;
  const hidden = c.data.get("Hidden");
  const list = c.data.get("ListHidden");
  if (hidden?.size !== 1 || hidden.get("HiddenHandle")?.join() !== "ℕ" ||
      list?.size !== 2 || list.get("NilHidden")?.length !== 0 || list.get("ConHidden")?.join() !== "Hidden,ListHidden" ||
      types.get("ListHidden")?.kind !== "std" || !types.get("ListHidden")?.mirrored) return;
  const box = types.get(boxName);
  const v = box?.variants[0];
  if (!box || !v || box.kind !== "std" || !box.mirrored || box.bend !== wrap.result ||
      box.variants.length !== 1 || wrap.def.types.join() !== `${box.antt},${box.antt}`) return;
  const [ty, field] = v.allFields;
  if (!ty?.erased || !["Type", "Kind(&1)"].includes(ty.type) || !field || v.allFields.length !== 2 ||
      field.type !== `List<&1, ${ty.name}>` || v.liveFieldAnTTs.join() !== "ListHidden") return;

  // Only try a literal prefix from the original book. Check the source
  // shape before committing to this proof strategy, then tie it to run below.
  const calls = c.calls.get(take.key);
  if (calls?.length !== 1) return;
  const bound = smallNat(c, calls[0]?.[3]);
  if (!bound) return;
  const source = `${wrap.callee}(${v.bend}{A, xs})`;
  if (c.source.tryLaw(`law hv_shape:
  for -A: Type
  for xs: List<&1, A>
  {${source} == ${v.bend}{A, List.take(&1, A, xs, ${bound})} : ${box.bend}}
def hv_shape(A, xs):
  {==}
`)) return;

  const helper = take.def.name;
  const caller = wrap.def.name;
  const pack = (value: string) => `Ok{${box.code}{}, M_${v.antt}{${value}}}`;
  const run = (value: string) => `run(d_${caller}(), ${quote(caller)}, [${pack(value)}])`;
  const slotInput = "hv_slots(A, xs, 0n)";
  const proofs = new Map([
    [helper, `law mean_${helper}:
  for +xs: M_ListHidden
  for +n: Nat
  {run(d_${helper}(), ${quote(helper)}, [Ok{Num{}, n}, Ok{T_ListHidden{}, xs}]) == Ok{T_ListHidden{}, hv_take(xs, n)} : Val}
def mean_${helper}(xs, n):
  match xs n:
    case M_NilHidden{} 0n: {==}
    case M_NilHidden{} 1n+p: {==}
    case M_ConHidden{h, t} 0n: {==}
    case M_ConHidden{h, t} 1n+p: {==}
`],
    [caller, `${restore}
law hv_handles:
  for +ys: M_ListHidden
  {${run("ys")} == ${pack(`hv_take(ys, ${bound})`)} : Val}
def hv_handles(ys):
  {==}

def hv_wrap(-A: Type, r: Maybe<&1, List<&1, A>>) -> Maybe<&1, ${box.bend}>:
  match r:
    case None{}: None{}
    case Some{ys}: Some{${v.bend}{A, ys}}

def hv_unpack(-A: Type, value: Val, xs: List<&1, A>) -> Maybe<&1, ${box.bend}>:
  match value:
    case ${pack("ys")}: hv_wrap(A, hv_decode(A, ys, xs, 0n))
    case _: None{}

law mean_${caller}:
  for -A: Type
  for xs: List<&1, A>
  {hv_unpack(A, ${run(slotInput)}, xs) == Some{${source}} : Maybe<&1, ${box.bend}>}
def mean_${caller}(A, xs):
  %hv_restore(A, xs, ${bound}, 0n) : {hv_unpack(A, ${run(slotInput)}, xs) == hv_wrap(A, _) : Maybe<&1, ${box.bend}>}
  {==}
`],
  ]);
  return { helper, table, proofs };
}
