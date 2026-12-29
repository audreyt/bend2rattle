// not Bend: b2r's own untrusted proof emitter. Bend checks run(d_...) on the original tree.
import { expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { reduce, select } from "../clauses.ts";
import { arrow, live } from "../types.ts";
import { arrayApplication } from "./array_application.ts";
import { quote } from "./spec_common.ts";

// A captured number is an arbitrary Bin in the mirror, NOT necessarily
// u32_to_bin(x). The ordinary u32_add_bin lemma alone would assume too much.
export const captureAddition = `law array_capture_add:
  for +x: B.Bin
  for +n: U32
  {B.u32_to_bin(U32.add(B.u32_from_bin(x), n)) ==
    B.bin_mod(B.bin_add(x, B.u32_to_bin(n)), B.bin_pow2(32n)) : B.Bin}
def array_capture_add(x, n):
  %UL.u32_from_to_bin(n) : {B.u32_to_bin(U32.add(B.u32_from_bin(x), _)) == B.bin_mod(B.bin_add(x, B.u32_to_bin(n)), B.bin_pow2(32n)) : B.Bin}
  %WL.bin_mod_pow2(32n, B.bin_add(x, B.u32_to_bin(n))) : {B.u32_to_bin(U32.add(B.u32_from_bin(x), B.u32_from_bin(B.u32_to_bin(n)))) == _ : B.Bin}
  Equal.cong(Word(32n), B.Bin, w => B.word_to_bin(32n, w),
    Word.add(32n, B.word_from_bin(32n, x), B.word_from_bin(32n, B.u32_to_bin(n))),
    B.word_from_bin(32n, B.bin_add(x, B.u32_to_bin(n))),
    WL.word_from_bin_adc(32n, x, B.u32_to_bin(n), False{}))
`;

export function arrayClosure(c: Catalog, dispatch: string) {
  if (c.generated.size === 2) return arrayApplication(c, dispatch);
  if (c.generated.size !== 1 || !c.generated.get(dispatch)?.startsWith("apply.")) return;
  const apply = c.specs.defs.get(dispatch);
  const closure = apply?.types[0];
  if (!apply || !closure || apply.types.slice(1).join() !== "ℕ,ℕ") return;
  const tags = c.data.get(closure);
  const capture = tags?.keys().next().value;
  if (!tags || tags.size !== 1 || !capture || capture === `${closure}Handle` || tags.get(capture)?.join() !== "ℕ") return;

  // Keep the exception to the wrap fallback local to a closed, first-order
  // caller and a recursive consumer. In particular no host, IO, or other
  // dispatch can acquire an interpretation for its numeric fields here.
  const fns = [...c.functions.values()];
  if (fns.length !== 2 || fns.some(f => f.frame || f.caseWrap || f.fixed.size || f.prefix.length ||
      f.result !== "U32" || f.params.length !== 2 || !f.params.every(live) || f.params[1]?.type !== "U32")) return;
  const walk = fns.find(f => f.params[0]?.type.startsWith("Array<"));
  const caller = fns.find(f => f.params[0]?.type === "U32");
  const array = walk?.def.types[0];
  const source = walk?.params[0]?.type;
  if (!walk || !caller || !array || !source) return;
  const variants = c.variants(source, array);
  const leaf = variants.find(v => v.key === "ALeaf");
  const node = variants.find(v => v.key === "ANode");
  const value = leaf?.fields[0]?.type;
  const schema = c.data.get(array);
  if (!leaf || !node || !value?.startsWith("@") || !schema || schema.get(leaf.tag)?.join() !== closure ||
      schema.get(node.tag)?.join() !== `${array},${array}`) return;
  const { inputs, result } = arrow(value);
  if (inputs.join() !== "U32" || result !== "U32") return;

  // These probes only choose a proof template. No substituted expression
  // or reduced arm is used as the statement of a meaning law.
  const x = expr("#cap"), n = expr("#arg");
  const body = select(c, apply, [expr(capture, x), n]);
  const sum = body.args[0];
  if (body.head !== "%" || body.args[1]?.head !== "4294967296" || sum?.head !== "+" ||
      sum.args[0]?.head !== x.head || sum.args[1]?.head !== n.head) return;
  const atLeaf = select(c, walk.def, [expr(leaf.tag, expr("#f")), n]);
  const atNode = select(c, walk.def, [expr(node.tag, expr("#l"), expr("#r")), n]);
  const entry = select(c, caller.def, [x, n]);
  if (atLeaf.head !== dispatch || atNode.head !== walk.def.name || entry.head !== walk.def.name || !entry.args[0]) return;
  const tree = reduce(c, entry.args[0]);
  if (tree.head !== leaf.tag || !tree.args[0] || reduce(c, tree.args[0]).head !== capture) return;
  return { closure, capture, array, dispatch, walk: walk.def.name, caller: caller.def.name,
    leaf: leaf.tag, node: node.tag, application: undefined };
}

export type ArrayClosure = NonNullable<ReturnType<typeof arrayClosure>>;

export function arrayDecoders({ closure, capture, array, leaf, node, application }: ArrayClosure) {
  const body = application ? `${application.add.callee}(B.u32_from_bin(x), y)` : "U32.add(B.u32_from_bin(x), y)";
  const outer = application ? `def dec_${application.outer}(f: M_${application.outer}) -> (U32 -> U32) -> U32:
  match f:
    case M_${application.invoke}{}: g => g(${application.k})

` : "";
  return `${outer}def dec_${closure}(f: M_${closure}) -> U32 -> U32:
  match f:
    case M_${capture}{x}: y => ${body}

def dec_${array}(a: M_${array}) -> Array<(U32 -> U32)>:
  match a:
    case M_${leaf}{f}: ALeaf{dec_${closure}(f)}
    case M_${node}{l, r}: ANode{dec_${array}(l), dec_${array}(r)}
`;
}

// A one-equation unfolding, like the other recursive entries in name().
// Split the mirror, never the affine Bend array. Even the unselected child
// is universally quantified; the equation is not specialized to the caller.
export function arrayMeaning({ walk, array, leaf, node }: ArrayClosure, callee: string) {
  const run = (a: string) => `run(d_${walk}(), ${quote(walk)}, [Ok{Big{}, B.u32_to_bin(n)}, Ok{T_${array}{}, ${a}}])`;
  const answer = (a: string, n: string) => `Ok{Big{}, B.u32_to_bin(${callee}(dec_${array}(${a}), ${n}))}`;
  const arm = (a: string) =>
    `%UL.u32_from_to_bin(n) : {${run(a)} == ${answer(a, "_")} : Val}\n      {==}`;
  return `law mean_${walk}:
  for +a: M_${array}
  for +n: U32
  {${run("a")} == ${answer("a", "n")} : Val}
def mean_${walk}(a, n):
  match a:
    case M_${leaf}{+f}:
      ${arm(`M_${leaf}{f}`)}
    case M_${node}{+l, +r}:
      ${arm(`M_${node}{l, r}`)}
`;
}
