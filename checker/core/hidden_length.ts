// not Bend: b2r's untrusted proof emitter binds crate-specific names and types.
// The equations, source bridges and exact guard recurrence are checked in Bend.
import { expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { select } from "../clauses.ts";
import type { CrateModel } from "./effects_core.ts";
import { quote } from "./spec_common.ts";

// The observation available on *every* hidden spine is length, not a
// decoder for its elements. Keep this interpretation local to a closed
// chain of unary Nat observations; never install a general Hidden decoder.
export function hiddenLength(model: CrateModel, catalog: Catalog) {
  const hide = model.hides[0];
  if (!hide || model.hides.length !== 1 || model.fns.length !== 3 ||
      model.fns.some(f => f.argCodes.length !== 1 || f.resultBend !== "Nat" || f.resultCode !== "Num" ||
        f.frame || f.prefix.length || f.catFn.caseWrap)) return;
  const list = model.typeByAnTT.get(hide.dstAnTT);
  const input = model.typeByAnTT.get(hide.srcAnTT);
  if (!list?.mirrored || !input?.encName || input.bend !== `List<&1, ${hide.itemAnTT}>` ||
      model.typeByAnTT.get(hide.itemAnTT)?.mirrored !== false ||
      model.typeByAnTT.get("Hidden")?.handleCtorAnTT !== "HiddenHandle") return;
  const len = model.fns.find(f => f.argCodes[0] === list.code && f.catFn.key === "List.length");
  const caller = model.fns.find(f => f.argCodes[0] === input.code);
  const consume = model.fns.find(f => f !== len && f !== caller);
  const pack = model.typeByCode.get(consume?.argCodes[0] ?? "");
  const ctor = pack?.variants[0];
  if (!len || !caller || !consume || !pack?.mirrored || pack.kind !== "std" ||
      pack.variants.length !== 1 || !ctor || ctor.liveFieldAnTTs.join() !== list.antt ||
      ctor.allFields.length !== 2 || !ctor.allFields[0]?.erased ||
      consume.params.length !== 1 || caller.params.length !== 1 ||
      consume.liveParamTypes[0] !== pack.bend || caller.liveParamTypes[0] !== input.bend) return;
  const guard = (owner: string) => model.guards.find(g => g.target === owner)?.antt;
  const lg = guard(len.antt), cg = guard(consume.antt), pg = guard(caller.antt);
  if (!lg || !cg || !pg) return;

  // Do not replace the normal path for another Nat computation with these
  // signatures. In particular a recursive table entry is for the tail only.
  const xs = expr("#xs");
  const entry = caller.catFn.def.clauses[0];
  if (caller.catFn.def.clauses.length !== 1 || !entry?.patterns[0] ||
      catalog.byCtor.has(entry.patterns[0].head)) return;
  const outer = select(catalog, caller.catFn.def, [xs]);
  const box = outer.args[0], conversion = box?.args[0];
  if (outer.head !== consume.antt || box?.head !== ctor.antt ||
      conversion?.head !== hide.antt || conversion.args[0]?.head !== xs.head) return;
  const inner = select(catalog, consume.catFn.def, [expr(ctor.antt, xs)]);
  if (inner.head !== len.antt || inner.args[0]?.head !== xs.head) return;
  const step = select(catalog, len.catFn.def, [expr("ConHidden", expr("#x"), xs)]);
  if (step.head !== "+" || step.args[0]?.head !== len.antt || step.args[0]?.args[0]?.head !== xs.head ||
      step.args[1]?.args.length || select(catalog, len.catFn.def, [expr("NilHidden")]).args.length) return;

  const mk = `M_${ctor.antt}`;
  const convert = `${hide.antt}_fn`;
  const calls = new Map([
    [len.antt, "hl_length"], [consume.antt, "hl_consume"], [caller.antt, "hl_caller"],
  ]);
  const definitions = `def hl_length(xs: M_ListHidden) -> Nat:
  match xs:
    case M_NilHidden{}: 0n
    case M_ConHidden{_, r}: 1n+hl_length(r)

def hl_consume(p: ${pack.elType}) -> Nat:
  match p:
    case ${mk}{xs}: hl_length(xs)

def hl_caller(xs: ${input.elType}) -> Nat:
  hl_length(${convert}(xs))
`;

  // Prove run on the *entire* mirror domains, including arbitrary handles
  // and mixtures of local tags. The table does not assume a Bool payload.
  const mean = (name: string, domain: CrateModel["types"][number], proof: string) =>
    `law hl_table_${name}:
  for +xs: ${domain.elType}
  {name(${quote(name)}, [Ok{${domain.code}{}, xs}]) == Ok{Num{}, ${calls.get(name)}(xs)} : Val}
def hl_table_${name}(xs):
  {==}

law mean_${name}:
  for +xs: ${domain.elType}
  {run(d_${name}(), ${quote(name)}, [Ok{${domain.code}{}, xs}]) == Ok{Num{}, ${calls.get(name)}(xs)} : Val}
def mean_${name}(xs):
  ${proof}
`;
  const meanings = new Map([
    [len.antt, mean(len.antt, list, `match xs:
    case M_NilHidden{}: {==}
    case M_ConHidden{_, +r}:
      %succ(hl_length(r)) : {Ok{Num{}, Nat.add(hl_length(r), 1n)} == Ok{Num{}, _} : Val}
      {==}`)],
    [consume.antt, mean(consume.antt, pack, `match xs:
    case ${mk}{_}: {==}`)],
    [caller.antt, mean(caller.antt, input, "{==}")],
  ]);

  // External values get distinct opaque positions. Locally packed values
  // must instead use the actual recursively proved conversion and encoder.
  const bridges = `def hl_positions(-A: Type, xs: List<&1, A>, +i: Nat) -> M_ListHidden:
  match xs:
    case Nil{}: M_NilHidden{}
    case Con{_, r}: M_ConHidden{M_HiddenHandle{i}, hl_positions(A, r, 1n+i)}

law hl_source_length:
  for -A: Type
  for xs: List<&1, A>
  for i: Nat
  {hl_length(hl_positions(A, xs, i)) == List.length(&1, A, xs) : Nat}
def hl_source_length(A, xs, i):
  match xs:
    case Nil{}: {==}
    case Con{_, r}:
      %hl_source_length(A, r, 1n+i) : {1n+hl_length(hl_positions(A, r, 1n+i)) == 1n+_ : Nat}
      {==}

law hl_source_consume:
  for -A: Type
  for xs: List<&1, A>
  {hl_consume(${mk}{hl_positions(A, xs, 0n)}) == ${consume.bend}(${ctor.bend}{A, xs}) : Nat}
def hl_source_consume(A, xs):
  hl_source_length(A, xs, 0n)

law hl_source_caller:
  for xs: ${input.bend}
  {hl_caller(${input.encName}(xs)) == ${caller.bend}(xs) : Nat}
def hl_source_caller(xs):
  match xs:
    case Nil{}: {==}
    case Con{_, r}:
      %hl_source_caller(r) : {1n+hl_caller(${input.encName}(r)) == 1n+_ : Nat}
      {==}
`;

  // guards_ok excludes spurious preconditions, but alone would also
  // permit true. Require the recursive check and both forwarding steps.
  const guards = `def hl_required() -> {all_str_in([${[lg, cg, pg].map(quote).join(", ")}], required(kernel())) == True{} : Bool}:
  {==}

def hl_bound(+n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p: Bool.and(hl_bound(p), B.fits_u64(Nat.add(p, 1n)))

law hl_guard:
  for +xs: M_ListHidden
  {hl_bound(hl_length(xs)) == fits_${lg}(xs) : Bool}
def hl_guard(xs):
  match xs:
    case M_NilHidden{}: {==}
    case M_ConHidden{_, +r}:
      %hl_guard(r) : {hl_bound(1n+hl_length(r)) == Bool.and(_, B.fits_u64(Nat.add(hl_length(r), 1n))) : Bool}
      {==}

law hl_consume_guard:
  for +xs: M_ListHidden
  {hl_bound(hl_length(xs)) == fits_${cg}(${mk}{xs}) : Bool}
def hl_consume_guard(xs):
  hl_guard(xs)

law hl_caller_guard:
  for +xs: ${input.elType}
  {hl_bound(hl_caller(xs)) == fits_${pg}(xs) : Bool}
def hl_caller_guard(xs):
  hl_guard(${convert}(xs))
`;
  return { definitions, calls, meanings, bridges, guards };
}
