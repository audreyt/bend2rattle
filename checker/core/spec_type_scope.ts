// not Bend: select a b2r proof generator from the checked book and the AnTT schema.
import type { Catalog } from "../catalog.ts";

// A Step can also contain requests, frames and callbacks. Only use the ordinary
// affine ADT mirror for a standalone identity on Base's three terminal cases.
// Do not inspect the target RHS: it still has to satisfy back_* and mean_*.
function directOpTarget(catalog: Catalog): string | undefined {
  if (catalog.functions.size !== 1 || catalog.generated.size || catalog.effects.size) return;
  const [fn] = catalog.functions.values();
  if (!fn || !fn.key.startsWith("K:") || fn.params.length !== 1 || fn.fixed.size || fn.prefix.length ||
      fn.params[0]?.type !== "IO.OP<Nat>" || fn.result !== "IO.OP<Nat>") return;
  const [target, result] = fn.def.types;
  if (target !== "StepNat" || result !== target || fn.def.types.length !== 2 || catalog.byTarget.get(target) !== fn.result) return;
  const tags = catalog.data.get(target);
  if (tags?.size !== 3 || tags.get("EmitNat")?.join() !== "ℕ" ||
      tags.get("HaltNat")?.join() !== "ℕ,Text" || tags.get("ExitNat")?.join() !== "ℕ") return;

  const { source } = catalog;
  if (source.book.order.some(key => key !== fn.key && !Object.hasOwn(source.engine.base.tlds, key))) return;
  const decl = source.book.tlds[fn.key];
  if (decl?.$ !== "Def" || !decl.v || decl.u || decl.i || decl.x) return;
  const body = source.bend.term_lower(decl.v);
  if (body.$ === "Lam" && body.f.$ === "Var" && body.f.i === 0) return target;
}

export function specTypeScope(catalog: Catalog) {
  const direct = directOpTarget(catalog);
  function mentionsExcludedType(t: string): string | null {
    if (direct && t === "IO.OP<Nat>") return null;
    if (t.startsWith("IO(") || t.startsWith("IO.OP<")) return "IO effect";
    if (t.startsWith("@")) return "closure / higher-order function";
    return null;
  }
  return {
    mentionsExcludedType,
    isEffectStep: (target: string) => target !== direct && catalog.isStep(target),
  };
}
