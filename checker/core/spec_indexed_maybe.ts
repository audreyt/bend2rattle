// not Bend: b2r's proof generator instantiates the following Bend laws from the checked source and target schema.
import type { Catalog, Function as CatalogFn } from "../catalog.ts";
import type { links } from "../contracts.ts";
import { readerInstance } from "../indexed_instance.ts";
import { args, root, specialize } from "../types.ts";
import { quote, type SpecFileAst } from "./spec_common.ts";

// Only the producer consumes an index. The polymorphic helper must work on
// the entire target carrier AND commute with encoding at every source index.
// In particular it cannot decode an arbitrary argument at a guessed index.
export function indexedMaybe(c: Catalog, sf: SpecFileAst, fields: ReturnType<typeof links>["adtFields"]) {
  if (c.functions.size !== 2 || c.generated.size || c.omitted.size || c.models.size || c.specs.guards.size) return;
  const fns = [...c.functions.values()];
  const producer = fns.find(f => !f.fixed.size);
  const helper = fns.find(f => f.fixed.size === 1);
  const p = producer?.params[0];
  if (!producer || !helper || !p || producer.params.length !== 1 || p.erased || p.proof ||
      !p.type.startsWith("K.") || !producer.result.startsWith("Maybe<&2, ")) return;
  for (const fn of fns) {
    const d = c.source.book.tlds[fn.key];
    if (!fn.key.startsWith("K:") || d?.$ !== "Def" || !d.v || d.i || d.u || d.x ||
        fn.def.types.length !== 2 || fn.frame || fn.caseWrap || fn.prefix.length || fn.typeParamOf) return;
  }
  const inner = args(producer.result)[1];
  if (!inner) return;
  const family = root(inner);
  if (!family.startsWith("K.") || producer.result !== `Maybe<&2, ${family}(${p.name})>`) return;
  const decl = c.source.book.tlds[c.byName.get(family) ?? ""];
  if (decl?.$ !== "Def" || decl.i || decl.u || !decl.v || decl.x) return;
  const sig = c.source.signature(decl.T);
  if (sig.params.length !== 1 || sig.params[0]?.type !== p.type || sig.result !== "Data") return;

  // readerInstance recovers the unique original ADT argument and opens
  // only its final F(variable). Compare the two signatures under a common
  // binder here; at the use site discovery still binds the actual child.
  const generic = readerInstance(c, helper);
  const type = generic.params[0];
  if (generic.fixed.size || !type) return;
  const scoped = readerInstance(c, helper, new Map([[p.name, { text: p.name, type: p.type }]]));
  const input = scoped.params[1]?.type;
  if (input !== `Maybe<&2, ${producer.result}>` || scoped.result !== input) return;
  const index = c.label(p.type), union = c.label(inner), one = c.label(producer.result), two = c.label(input);
  const types = new Set([index, union, one, two]);
  if (types.size !== 4 || [...c.data.keys()].some(t => t !== "Bool" && t !== "ℕ" && !types.has(t)) ||
      producer.def.types[0] !== index || producer.def.types[1] !== one ||
      helper.def.types[0] !== two || helper.def.types[1] !== two ||
      !sf.items.some(it => it.k === "IMutData" && it.ds.length === 2 &&
        it.ds.some(d => d.name === union) && it.ds.some(d => d.name === one))) return;

  const adt = c.source.book.tlds[c.byName.get(p.type) ?? ""];
  if (adt?.$ !== "ADT" || adt.n || adt.c.length !== 2 || c.source.signature(adt.T).result !== "Data") return;
  const variants = c.variants(p.type, index);
  const leaf = variants.find(v => !v.fields.length);
  const step = variants.find(v => v.fields.length === 1 && v.fields[0]?.type === p.type);
  if (!leaf || !step || c.data.get(index)?.get(step.tag)?.join() !== index) return;
  const nat = `${union}Nat`, opt = `${union}${one}`;
  const tags = c.data.get(union);
  if (tags?.size !== 2 || tags.get(nat)?.join() !== "ℕ" || tags.get(opt)?.join() !== one ||
      fields.get(union)?.get(nat)?.join() !== "u64") return;
  for (const [target, payload] of [[one, union], [two, one]] as const) {
    const schema = c.data.get(target);
    if (schema?.size !== 2 || schema.get(`None${payload}`)?.length !== 0 ||
        schema.get(`Some${payload}`)?.join() !== payload) return;
  }
  const fixed = new Map([[type.name, `M_${two}`]]);
  const carrier: CatalogFn = { ...generic, ...specialize(generic, fixed), fixed };
  return {
    producer, generic, carrier, signatures: [p.type, producer.result, input, scoped.result],
    index: p.type, family, leaf: leaf.key, step: step.key, union, one, two, nat, opt,
  };
}

export type IndexedMaybe = NonNullable<ReturnType<typeof indexedMaybe>>;

// Fuse the recursive Some and union tag so recursion is on the smaller
// source index. The total decoder is used only to prove left inverses.
export function indexedMaybeTable(m: IndexedMaybe): string {
  const { index: S, family: F, leaf, step, union, one, two, nat, opt } = m;
  const single = `Maybe<&2, ${F}(i)>`, double = `Maybe<&2, ${single}>`;
  return `type M_${union} is Data:
  M_${nat}{n: Nat}
  M_${opt}{v: M_${one}}
type M_${one} is Data:
  M_None${union}{}
  M_Some${union}{v: M_${union}}
type M_${two} is Data:
  M_None${one}{}
  M_Some${one}{v: M_${one}}

def enc_${one}(s: ${S}, x: Maybe<&2, ${F}(s)>) -> M_${one}:
  match s:
    case ${leaf}{}:
      match x:
        case None{}: M_None${union}{}
        case Some{n}: M_Some${union}{M_${nat}{n}}
    case ${step}{i}:
      match x:
        case None{}: M_None${union}{}
        case Some{v}: M_Some${union}{M_${opt}{enc_${one}(i, v)}}

def dec_${one}(s: ${S}, x: M_${one}) -> Maybe<&2, ${F}(s)>:
  match s x:
    case ${leaf}{} M_Some${union}{M_${nat}{n}}: Some{n}
    case ${leaf}{} _: None{}
    case ${step}{i} M_Some${union}{M_${opt}{v}}: Some{dec_${one}(i, v)}
    case ${step}{_} _: None{}

law dec_enc_${one}:
  for +s: ${S}
  for +x: Maybe<&2, ${F}(s)>
  {dec_${one}(s, enc_${one}(s, x)) == x : Maybe<&2, ${F}(s)>}
def dec_enc_${one}(s, x):
  match s:
    case ${leaf}{}:
      match x:
        case None{}: {==}
        case Some{n}: {==}
    case ${step}{+i}:
      match x:
        case None{}: {==}
        case Some{+v}:
          Equal.cong(${single}, Maybe<&2, ${F}(${step}{i})>, z => Some{z},
            dec_${one}(i, enc_${one}(i, v)), v, dec_enc_${one}(i, v))

def enc_${two}(i: ${S}, x: ${double}) -> M_${two}:
  match x:
    case None{}: M_None${one}{}
    case Some{v}: M_Some${one}{enc_${one}(i, v)}
def dec_${two}(i: ${S}, x: M_${two}) -> ${double}:
  match x:
    case M_None${one}{}: None{}
    case M_Some${one}{v}: Some{dec_${one}(i, v)}

law dec_enc_${two}:
  for +i: ${S}
  for +x: ${double}
  {dec_${two}(i, enc_${two}(i, x)) == x : ${double}}
def dec_enc_${two}(i, x):
  match x:
    case None{}: {==}
    case Some{+v}:
      Equal.cong(${single}, ${double}, z => Some{z},
        dec_${one}(i, enc_${one}(i, v)), v, dec_enc_${one}(i, v))
`;
}

export function indexedMaybeSignature(m: IndexedMaybe): string {
  const name = m.producer.def.name;
  return `def sig_type_${name}() -> fn_type(sig_${name}()):
  a0 =>
    +s = {a0 : ${m.index}}
    enc_${m.one}(s, ${m.producer.callee}(s))
`;
}

export function indexedMaybeMeaning(m: IndexedMaybe, name: string): string {
  if (name === m.producer.def.name) return `def mean_${name}(a0):
  match a0:
    case ${m.leaf}{}: {==}
    case ${m.step}{i}: {==}
`;
  const ty = `Maybe<&2, Maybe<&2, ${m.family}(i)>>`;
  const ok = (v: string) => `Ok{T_${m.two}{}, enc_${m.two}(i, ${v})}`;
  return `def mean_${name}(a0):
  {==}

law mean_indexed_${name}:
  for +i: ${m.index}
  for +x: ${ty}
  {run(d_${name}(), ${quote(name)}, [${ok("x")}]) == ${ok(`${m.generic.callee}(${ty}, x)`)} : Val}
def mean_indexed_${name}(i, x):
  {==}
`;
}
