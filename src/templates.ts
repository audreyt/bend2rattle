import type { LoadedBendBundle, LTerm } from "./loader.ts";
import { qualifyPrefix } from "./ir.ts";
import type { Definition } from "./specialize.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

// Bend checks a template once for each list of closed arguments. The instance
// is an ordinary definition without them.
export function instances(bundle: LoadedBendBundle, all = false): ReadonlyMap<string, Definition> {
  const result = new Map<string, Definition>();
  const prefix = qualifyPrefix(bundle.kernelNamespace);
  for (const [template, uses] of Object.entries(bundle.book.tmps)) {
    // Only structural mode translates the rest of Base.
    if (!all && bundle.baseNames.has(template) && !/^List\.(map|filter|foldl|foldr|all|any)$/.test(template)) continue;
    if (!all && !bundle.baseNames.has(template) && !template.startsWith(prefix)) continue;
    for (const name of uses.values()) {
      const def = bundle.book.tlds[name];
      // The checker also tries a template on placeholders, which nothing calls.
      if (def?.$ !== "Def" || !def.v) continue;
      result.set(name, { name, type: bundle.bend.term_lower(def.T), body: bundle.bend.term_lower(def.v) });
    }
  }
  return result;
}

/** The closed arguments that made an instance, as Bend wrote them down. */
export function templateArguments(bundle: LoadedBendBundle, name: string): readonly LTerm[] {
  for (const uses of Object.values(bundle.book.tmps)) {
    for (const [key, instance] of uses) if (instance === name) return key.split("\n").map((line) => JSON.parse(line) as LTerm);
  }
  return [];
}

// AnTT definitions must follow their callees. Bend's template instances
// can be ordered after the first caller, even though the source is acyclic.
export function dependencyOrder<T extends { readonly shortName: string; readonly calls: ReadonlySet<string> }>(
  defs: readonly T[],
): T[] {
  const byName = new Map(defs.map(d => [d.shortName, d]));
  const done = new Set<string>();
  const result: T[] = [];
  function visit(d: T): void {
    if (done.has(d.shortName)) return;
    done.add(d.shortName);
    for (const name of d.calls) {
      const callee = byName.get(name);
      if (callee) visit(callee);
    }
    result.push(d);
  }
  for (const d of defs) visit(d);
  return result;
}

/** What the templates of Base above are written with. They take a function, or are generic, so each call expands them. */
const HELPERS = new Set(["List.filter.put", "List.any.if", "List.all.if"]);
export const isTemplateHelper = (name: string): boolean => HELPERS.has(name);

export function templateHelper(bundle: LoadedBendBundle, name: string): LTerm {
  const def = bundle.book.tlds[name];
  if (def?.$ !== "Def" || !def.b || !def.v) throw new Bend2RattleUnsupportedError(name, "expected a helper of Base");
  return bundle.bend.term_lower(def.v);
}
