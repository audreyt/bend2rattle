// not Bend: b2r proof emitter; Bend checks the actual run and name equations.
import { expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { select } from "../clauses.ts";
import { match } from "../primitives.ts";
import { arrow, live, unparen } from "../types.ts";
import { typed } from "./ranges.ts";
import { quote } from "./spec_common.ts";

// A closed producer, a consumer specialized at the leaf arrow, and two
// *different* local dispatchers. No encoding of an arbitrary function.
export function arrayApplication(c: Catalog, name: string) {
  if (c.generated.size !== 2 || c.functions.size !== 4 || c.effects.size || c.specs.guards.size ||
      [...c.generated.values()].some(origin => !origin.startsWith("apply."))) return;
  const fns = [...c.functions.values()];
  if (fns.some(f => f.frame || f.caseWrap || f.prefix.length || !f.key.startsWith("K:"))) return;
  const add = c.functions.get(name);
  const make = fns.find(f => f.result.startsWith("Array<"));
  const walk = fns.find(f => f.params[1]?.type.startsWith("Array<"));
  const caller = fns.find(f => f.params.length === 1 && f.result === "U32");
  const array = make?.def.types[1], outer = walk?.def.types[1];
  const typeParam = walk?.params[0];
  const fixed = typeParam && walk?.fixed.get(typeParam.name);
  if (!add || !make || !walk || !caller || !array || !outer || !fixed || !typeParam?.erased ||
      add.result !== "U32" || add.params.length !== 2 || walk.result !== "U32" ||
      walk.params.length !== 3 || walk.fixed.size !== 1 || !walk.params.slice(1).every(live) ||
      walk.def.types[0] !== array || make.params.length !== 1 ||
      [add, make, caller].some(f => f.fixed.size || !f.params.every(p => live(p) && p.type === "U32"))) return;

  const variants = c.variants(make.result, array);
  const leaf = variants.find(v => v.key === "ALeaf")?.tag;
  const node = variants.find(v => v.key === "ANode")?.tag;
  const schema = c.data.get(array);
  const closure = leaf && schema?.get(leaf)?.[0];
  const innerType = unparen(fixed);
  const consumer = walk.params[2]?.type;
  if (!leaf || !node || !closure || closure === outer || schema?.get(node)?.join() !== `${array},${array}` ||
      !innerType.startsWith("@") || arrow(innerType).inputs.join() !== "U32" || arrow(innerType).result !== "U32" ||
      !consumer?.startsWith("@") || arrow(consumer).inputs.join() !== innerType || arrow(consumer).result !== "U32") return;
  const innerTags = c.data.get(closure), outerTags = c.data.get(outer);
  const capture = innerTags?.keys().next().value, invoke = outerTags?.keys().next().value;
  if (!capture || !invoke || innerTags?.size !== 1 || outerTags?.size !== 1 ||
      capture === `${closure}Handle` || invoke === `${outer}Handle` ||
      innerTags.get(capture)?.join() !== "ℕ" || outerTags.get(invoke)?.length !== 0) return;
  const defs = [...c.generated.keys()].map(k => c.specs.defs.get(k));
  const apply = defs.find(d => d?.types.join() === `${closure},ℕ,ℕ`);
  const use = defs.find(d => d?.types.join() === `${outer},${closure},ℕ`);
  if (!apply || !use) return;

  // These probes choose an acyclic template only. All six laws below use
  // d_* from the file, never the substituted terms returned by select.
  const n = expr("#n"), x = expr("#x"), f = expr("#f"), g = expr("#g");
  const call = select(c, use, [expr(invoke), g]);
  const k = call.args[1]?.head;
  if (!k || !/^(0|[1-9]\d{0,3})$/.test(k) ||
      !match(expr(apply.name, g, expr(k)), call, new Map()) ||
      !match(expr(name, n, x), select(c, apply, [expr(capture, n), x]), new Map()) ||
      !match(expr("%", expr("+", x, n), expr("4294967296")), select(c, add.def, [n, x]), new Map()) ||
      !match(expr(leaf, expr(capture, n)), select(c, make.def, [n]), new Map()) ||
      !match(expr(use.name, f, g), select(c, walk.def, [expr(leaf, g), f]), new Map()) ||
      !match(expr("0"), select(c, walk.def, [expr(node, expr("#l"), expr("#r")), f]), new Map()) ||
      !match(expr(walk.def.name, expr(make.def.name, n), expr(invoke)), select(c, caller.def, [n]), new Map())) return;
  const shape = { closure, capture, leaf, node, array, dispatch: apply.name, walk: walk.def.name, caller: caller.def.name };
  return { ...shape, application: { ...shape, add, make, entry: caller, consume: walk, fixed, outer, invoke, use: use.name, k } };
}

type Application = NonNullable<ReturnType<typeof arrayApplication>>["application"];

export function applicationProofs(p: Application) {
  const { array, closure, capture, leaf, node, outer, invoke, dispatch, use, add, make, consume, entry, fixed } = p;
  const out: string[] = [];
  const types = [add, make, consume, entry].map(f => {
    const params = f.params.filter(live).map((b, i) => ({ ...b, name: `a${i}` }));
    const args = [...f.fixed.values(), ...params.map(b => b.name)];
    return typed(f.def.name, "rg_needs", params, f.result, `${f.callee}(${args.join(", ")})`);
  });
  // Both operands are arbitrary mirror fields. Do not assume an inverse
  // from_bin/to_bin in the wrong direction, even for the captured operand.
  const sum = `${add.callee}(B.u32_from_bin(n), B.u32_from_bin(x))`;
  out.push(`law array_apply_sum:
  for +n: B.Bin
  for +x: B.Bin
  {B.u32_to_bin(${sum}) == B.bin_mod(B.bin_add(x, n), B.bin_pow2(32n)) : B.Bin}
def array_apply_sum(n, x):
  %WL.bin_mod_pow2(32n, B.bin_add(x, n)) : {B.u32_to_bin(${sum}) == _ : B.Bin}
  Equal.cong(Word(32n), B.Bin, w => B.word_to_bin(32n, w),
    Word.add(32n, B.word_from_bin(32n, x), B.word_from_bin(32n, n)),
    B.word_from_bin(32n, B.bin_add(x, n)), WL.word_from_bin_adc(32n, x, n, False{}))

law array_apply_order:
  for +l: M_${array}
  for +r: M_${array}
  {dec_${array}(M_${node}{l, r}) == ANode{dec_${array}(l), dec_${array}(r)} : Array<(U32 -> U32)>}
def array_apply_order(l, r):
  {==}

law array_apply_source:
  for +n: B.Bin
  {dec_${array}(M_${leaf}{M_${capture}{n}}) == ${make.callee}(B.u32_from_bin(n)) : Array<(U32 -> U32)>}
def array_apply_source(n):
  {==}
`);
  const word = (value: string) => `Ok{Big{}, B.u32_to_bin(${value})}`;
  const meanings: {
    readonly name: string;
    readonly inputs: Readonly<Record<string, string>>;
    readonly result?: string;
    readonly rhs: string;
    readonly proof?: string;
  }[] = [
    { name: add.def.name, inputs: { n: "Big", x: "Big" }, rhs: word(sum),
      proof: `%array_apply_sum(n, x) : {Ok{Big{}, _} == ${word(sum)} : Val}\n  {==}` },
    { name: make.def.name, inputs: { n: "Big" }, result: `T_${array}`,
      rhs: `Ok{T_${array}{}, M_${leaf}{M_${capture}{n}}}` },
    { name: dispatch, inputs: { g: `T_${closure}`, x: "Big" },
      rhs: word(`dec_${closure}(g)(B.u32_from_bin(x))`), proof: `match g:\n    case M_${capture}{n}: {==}` },
    { name: use, inputs: { f: `T_${outer}`, g: `T_${closure}` },
      rhs: word(`dec_${outer}(f)(dec_${closure}(g))`), proof: `match f:\n    case M_${invoke}{}: {==}` },
    { name: consume.def.name, inputs: { a: `T_${array}`, f: `T_${outer}` },
      rhs: word(`${consume.callee}(${fixed}, dec_${array}(a), dec_${outer}(f))`),
      proof: `match a:\n    case M_${leaf}{g}: {==}\n    case M_${node}{l, r}: {==}` },
    { name: entry.def.name, inputs: { n: "Big" }, rhs: word(`${entry.callee}(B.u32_from_bin(n))`) },
  ];
  for (const { name, inputs, result, rhs, proof } of meanings) {
    const key = quote(name);
    const codes = Object.values(inputs).map(code => `${code}{}`).join(", ");
    const vars = Object.keys(inputs).join(", ");
    const binders = Object.entries(inputs).map(([v, code]) =>
      `  for +${v}: ${code === "Big" ? "B.Bin" : code.replace(/^T_/, "M_")}`).join("\n");
    const values = Object.entries(inputs).map(([v, code]) => `Ok{${code}{}, ${v}}`);
    const table = `name(${key}, [${values.join(", ")}])`;
    const run = `run(d_${name}(), ${key}, [${values.reverse().join(", ")}])`;
    // The node returns a small literal (Num); promote it without truncation.
    const lhs = name === p.walk ? `val_to_bin(${run})` : run;
    out.push(`law sig_match_${name}:
  {def_sig(spec(), ${key}) == Some{antt_sig(SigTy{[${codes}], ${result ?? "Big"}{}})} : Maybe<&2, List<&2, String>>}
def sig_match_${name}():
  {==}
law def_eqs_${name}:
  {def_eqs(spec(), ${key}) == d_${name}() : List<&2, Eq>}
def def_eqs_${name}():
  {==}
law mean_${name}:
${binders}
  {${lhs} == ${rhs} : Val}
def mean_${name}(${vars}):
  ${proof ?? "{==}"}
law array_call_${name}:
${binders}
  {${lhs} == ${table} : Val}
def array_call_${name}(${vars}):
  mean_${name}(${vars})
`);
  }
  const start = `run(d_${p.caller}(), ${quote(p.caller)}, [Ok{Big{}, B.u32_to_bin(n)}])`;
  out.push(`law array_apply_entry:
  for +n: U32
  {${start} == ${word(`${entry.callee}(n)`)} : Val}
def array_apply_entry(n):
  %UL.u32_from_to_bin(n) : {${start} == ${word(`${entry.callee}(_)`)} : Val}
  mean_${p.caller}(B.u32_to_bin(n))
`);
  return { out, types, arms: [`${dispatch}:${capture}`, `${use}:${invoke}`], checked: meanings.map(m => m.name) };
}
