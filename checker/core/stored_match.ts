// not Bend: b2r's own proof generator proposes a decoder. Bend checks both
// the returned record and the dispatch of the actual AnTT equations.
import { expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { arms, reduce, select, type obligation } from "../clauses.ts";
import { arrow, live } from "../types.ts";
import type { CrateModel } from "./effects_core.ts";

// A stuck named match does not convert to an anonymous eliminator. For a
// closed tag, try an omitted helper with an identity witness for its first
// (endomorphism) argument. Never read the source body or infer branch results.
export function storedMatchLink(c: Catalog, model: CrateModel, entry: CrateModel["fns"][number],
  goal: ReturnType<typeof obligation>, name: string): string | undefined {
  const fn = entry.catFn;
  if (goal.scope.size || fn.params.length || fn.frame || fn.caseWrap || fn.def.clauses.length !== 1) return;
  const clause = fn.def.clauses[0];
  const resultType = model.typeByAnTT.get(entry.resultAnTT);
  if (!clause || resultType?.kind !== "std") return;
  const record = reduce(c, clause.body);
  if (record.args.length !== 1 || !record.args[0]) return;
  const tag = reduce(c, record.args[0]);
  if (tag.args.length) return;
  const variant = resultType.variants.find((v) => v.antt === record.head);
  const field = variant?.liveFieldAnTTs[0];
  if (!variant || variant.allFields.length !== 1 || !field) return;
  const cl = model.closures.get(field);
  if (!cl?.dispatchDefName || cl.isIO || cl.stepAnTT || cl.hasHandle ||
      cl.argBends.length !== 1 || cl.argBends[0] !== "Bool" || cl.retBend !== "Bool" ||
      cl.argAnTTs.length !== 1 || cl.argAnTTs[0] !== "Bool" || cl.retAnTT !== "Bool") return;
  const local = cl.localCtors.find((lc) => lc.tag === tag.head);
  const dispatch = c.specs.defs.get(cl.dispatchDefName);
  if (!local || local.fieldAnTTs.length || !dispatch) return;
  const selected = select(c, dispatch, [tag, expr("arg0")]);
  const test = selected.args[0];
  if (selected.head !== "elim" || test?.head !== "arg0" || test.args.length || arms(c.specs, selected).type !== "Bool") return;

  for (const [key, generic] of c.omitted) {
    if (generic || !c.callers.get(key)?.has(fn.key)) continue;
    const decl = c.source.book.tlds[key];
    if (decl?.$ !== "Def" || decl.u || decl.n !== 2) continue;
    const { params, result } = c.source.signature(decl.T);
    const first = params[0];
    if (!first || params.length !== 2 || !params.every(live) || params[1]?.type !== "Bool" || result !== "Bool") continue;
    const callback = arrow(first.type);
    if (callback.inputs.length !== 1 || callback.inputs[0] !== callback.result) continue;
    const decoder = `${c.source.name(key)}(v => v)`;
    if (local.boolDecoder && local.boolDecoder !== decoder) continue;
    const link = goal.law(name, `${variant.bend}{${decoder}}`);
    if (c.source.tryLaw(link)) continue;
    // Only a hint. mean_apply must still reduce run on *both* inputs,
    // using the very same decoder that mean_<caller> uses for the record.
    local.boolDecoder = decoder;
    return link;
  }
}
