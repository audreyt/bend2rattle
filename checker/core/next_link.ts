// not Bend: b2r's effects-core adapter instantiates Bend laws with names from the checked book and spec.
import type { Catalog } from "../catalog.ts";
import { arrow, root } from "../types.ts";
import type { CrateModel } from "./effects_core.ts";
import type { Guards } from "./guard_proofs.ts";
import { FallbackReason, quote } from "./spec_common.ts";

// An erased index changes at the recursive edge. One target type represents
// both links. Recover the two payloads from Bend *before* normalizing the
// first occurrence of the family to Nat in the global target map.
export function nextLink(c: Catalog) {
  if (c.functions.size !== 2) return;
  const fns = [...c.functions.values()];
  if (fns.some(f => f.params.length !== 1 || f.fixed.size || f.prefix.length || f.frame || f.caseWrap ||
    f.params[0]!.erased || f.params[0]!.proof || f.result !== "Nat" || f.def.types.length !== 2)) return;
  const consumer = fns.find(f => f.params[0]!.type.endsWith("<False{}>"));
  const caller = fns.find(f => f.params[0]!.type === "Nat");
  if (!consumer || !caller || !c.callers.get(consumer.key)?.has(caller.key)) return;
  const chain = consumer.def.types[0]!;
  const step = consumer.def.types[1]!;
  const layout = c.data.get(chain);
  if (layout?.size !== 2 || !c.data.has(step) || !c.isStep(step) || caller.def.types[1] !== step) return;

  const first = consumer.params[0]!.type;
  const base = root(first);
  const decl = c.source.book.tlds[c.byName.get(base) ?? ""];
  if (decl?.$ !== "ADT" || decl.n !== 1 || decl.c.length !== 2) return;
  const index = c.source.signature(decl.T).params[0];
  if (!index?.erased || index.type !== "Bool") return;
  const tail = `${base}<True{}>`;
  const variants = c.variants(first, chain);
  const end = variants.find(v => !v.fields.length);
  const node = variants.find(v => v.fields.length === 2 && v.fields[1]!.type === tail);
  if (!end || !node || node.fields.some(f => f.erased || f.proof)) return;
  const [family, rec] = layout.get(node.tag)!;
  if (!family || rec !== chain || c.data.get(family)?.size !== 2) return;
  const item = node.fields[0]!.type;
  const next = c.variants(tail, chain).find(v => v.tag === node.tag)!;
  const familyName = root(item);
  if (item !== `${familyName}(False{})` || next.fields[0]!.type !== `${familyName}(True{})`) return;
  if (c.normalize(item, []) !== "Nat") return;
  const fnType = c.normalize(next.fields[0]!.type, []);
  const { inputs, result } = arrow(fnType);
  if (!/^@\w+:/.test(fnType) || inputs.length !== 1 || inputs[0] !== "Nat" || result !== "Nat") return;

  const natTag = family + c.label("Nat");
  const fnTag = family + c.label(fnType);
  const schema = c.data.get(family)!;
  const field = schema.get(fnTag);
  if (schema.get(natTag)?.join() !== "ℕ" || field?.length !== 1) return;
  const callback = field[0]!;
  const constructors = c.data.get(callback);
  const handle = `${callback}Handle`;
  if (!constructors || constructors.size !== 2 || constructors.get(handle)?.join() !== "ℕ") return;
  const local = [...constructors.keys()].find(k => k !== handle);
  if (!local || constructors.get(local)?.length !== 0) return;
  return {
    consumer: consumer.def.name, caller: caller.def.name, step, chain, family, callback,
    end, node, tail, natTag, fnTag, handle, local,
    cases: [
      { idxPat: "False{}", ctorAnTT: natTag, fieldAnTT: "ℕ", fieldBend: "Nat" },
      { idxPat: "True{}", ctorAnTT: fnTag, fieldAnTT: callback, fieldBend: fnType },
    ],
  };
}

export type NextLink = NonNullable<ReturnType<typeof nextLink>>;

// Opening a tagged Nat *inside* a guard call is not a Bool elimination.
// Split the mirror instead. mean_<guard> must prove the proposed value by
// evaluating the actual guard for every branch, including both wrong tags.
export function linkGuardCases(link: NextLink, model: CrateModel) {
  const { end, node, natTag, fnTag, callback } = link;
  const dispatch = model.closures.get(callback)?.dispatchDefName;
  const guard = model.guards.find(g => g.target === dispatch);
  if (!guard) throw new FallbackReason(`missing callback guard for ${link.chain}`);
  const stop = `M_${end.tag}{}`;
  const next = (v: string, xs: string) => `M_${node.tag}{${v}, ${xs}}`;
  const num = `M_${natTag}{n}`;
  const fun = `M_${fnTag}{cb}`;
  const badHead = `M_${fnTag}{_}`;
  const badTail = next(`M_${natTag}{_}`, "_");
  const goodTail = next(fun, "_");
  const branch = (pat: string, bodyCode: string) => ({ pats: [pat], bodyCode });
  return [
    branch(stop, "True{}"),
    branch(next(num, stop), "True{}"),
    branch(next(num, goodTail), `fits_${guard.antt}(cb, n)`),
    branch(next(num, badTail), "False{}"),
    branch(next(badHead, stop), "False{}"),
    branch(next(badHead, goodTail), "False{}"),
    branch(next(badHead, badTail), "False{}"),
  ];
}

// No encoder from an affine function to data. Split by the two constructors
// of the source, then by the two representations of the callback. The tails
// are independently arbitrary: neither program may rely on their contents.
export function linkLaws(link: NextLink, model: CrateModel, fuel: string, guarded: Guards): string[] {
  const { consumer, chain, callback, node, end, tail, natTag, fnTag, handle, local, step } = link;
  const fn = model.fnByAnTT.get(consumer)!;
  const cl = model.closures.get(callback);
  const sm = model.steps.get(step);
  if (!cl?.dispatchDefName || cl.stepAnTT !== step || cl.handleCtor !== handle ||
      cl.argAnTTs.join() !== "ℕ" || cl.retAnTT !== "ℕ" || !sm || sm.isIO || sm.resBend !== "Nat" ||
      !model.guards.some(g => g.target === consumer)) {
    throw new FallbackReason(`unsupported callback in recursive link ${chain}`);
  }
  const mEnd = `M_${end.tag}{}`;
  const mHead = (rest: string) => `M_${node.tag}{M_${natTag}{n}, ${rest}}`;
  const two = (cb: string) => mHead(`M_${node.tag}{M_${fnTag}{${cb}}, xs}`);
  const arg = (x: string) => `Ok{T_${chain}{}, ${x}}`;
  const raw = (x: string) => `run(d_${consumer}(), ${quote(consumer)}, [${arg(x)}])`;
  const run = (x: string, slot = "None{}") => `dec_${step}(${fuel}, ${raw(x)}, ${slot})`;
  const source = (g: string) => `Some{${fn.bend}(${node.key}{n, ${node.key}{${g}, rest}})}`;
  const result = "Maybe<&1, Nat>";
  const laws: string[] = [];
  function prove(key: string, binders: string[], lhs: string, rhs: string, type = result) {
    const name = `mean_${consumer}_${key}`;
    const params = binders.map(b => b.split(":")[0]!.replace(/^\+/, ""));
    laws.push(`law ${name}:`, ...binders.map(b => `  for ${b}`),
      `  {${lhs} == ${rhs} : ${type}}`, `def ${name}(${params.join(", ")}):\n  {==}\n`);
  }
  const ns = ["+n: Nat"];
  const suffix = [...ns, `rest: ${tail}`, `+xs: M_${chain}`];
  prove("empty", [], run(mEnd), `Some{${fn.bend}(${end.key}{})}`);
  prove("single", ns, run(mHead(mEnd)), `Some{${fn.bend}(${node.key}{n, ${end.key}{}})}`);
  // Even before decoding with slot zero, forward the exact callback (any
  // handle ID or local constructor) and the preceding payload, in that order.
  const apply = cl.dispatchDefName;
  prove("forward", [...ns, `+cb: M_${callback}`, `+xs: M_${chain}`], raw(two("cb")),
    `Ok{TC_${apply}{}, MkCall_${apply}{cb, n}}`, "Val");
  const request = sm.actions.find(a => a.kind === "call_handle" && a.handleAnTT === callback);
  const after = request?.afterAnTT && model.afters.get(request.afterAnTT);
  const emit = sm.actions.find(a => a.kind === "emit");
  if (!request || !after || !emit || after.stepAnTT !== step || after.ansAnTT !== "ℕ" ||
      after.constructors.length !== 1 || after.constructors[0]!.fieldAnTTs.length) {
    throw new FallbackReason(`unsupported callback continuation in ${chain}`);
  }
  const cont = `M_${after.constructors[0]!.tag}{}`;
  const host = `M_${handle}{id}`;
  const resume = after.resumeDefName;
  prove("request", [...ns, "+id: Nat"],
    `run(d_${apply}(), ${quote(apply)}, [Ok{Num{}, n}, Ok{T_${callback}{}, ${host}}])`,
    `Ok{T_${step}{}, M_${request.ctorAnTT}{${host}, n, ${cont}}}`, "Val");
  prove("reply", ns,
    `run(d_${resume}(), ${quote(resume)}, [Ok{Num{}, n}, Ok{T_${after.afterAnTT}{}, ${cont}}])`,
    `Ok{T_${step}{}, M_${emit.ctorAnTT}{n}}`, "Val");
  prove("host", [...suffix, "g: Nat -> Nat"], run(two(`M_${handle}{0n}`), "Some{g}"), source("g"));
  const localValue = `M_${local}{}`;
  prove("local", suffix, run(two(localValue)),
    `maybe_bind(Nat -> Nat, ${result}, dec_${callback}(${localValue}, None{}), _ => None{}, g => ${source("g")})`);

  // Cover all correctly tagged prefixes (even arbitrary callback IDs) in
  // the usual no_false proof. Wrong tags still require the rejection proofs.
  if (guarded.of(consumer)) {
    const prefix = `link_${consumer}`;
    const vars = ["a", "b", "n", "cb", "xs"];
    const params = ["Bool", "Bool", "Nat", `M_${callback}`, `M_${chain}`].map((ty, i) => `+${vars[i]}: ${ty}`);
    laws.push(`def ${prefix}(${params.join(", ")}) -> M_${chain}:
  match a b:
    case False{} _: ${mEnd}
    case True{} False{}: ${mHead(mEnd)}
    case True{} True{}: ${two("cb")}
`);
    laws.push(guarded.show(consumer, params.map(p => `  for ${p}\n`).join(""), vars, arg(`${prefix}(${vars.join(", ")})`),
      `  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}`));
  }
  return laws;
}
