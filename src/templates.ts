import type { LoadedBendBundle, LTerm } from "./loader.ts";
import type { Definition } from "./specialize.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

// The pinned Bend checker has already substituted each closed template
// argument in both the body and the signature. Drop *its* erased prefix
// at both ends of the call, retaining the checked specialized recursion.
export interface Instance extends Definition {
  readonly erased: number;
}

export function isInstance(name: string): boolean {
  return /~\d+$/.test(name) && !name.startsWith("List.contains~");
}

export function instances(bundle: LoadedBendBundle, all = false): ReadonlyMap<string, Instance> {
  const result = new Map<string, Instance>();
  const prefix = bundle.kernelNamespace ? `${bundle.kernelNamespace}.` : "";
  for (const name of bundle.book.order) {
    if (all ? !/~\d+$/.test(name) : !isInstance(name)) continue;
    if (bundle.baseNames.has(name)) continue;
    const local = name.startsWith(prefix) && !name.startsWith("List.");
    if (!all && !local && !/^List\.(map|filter|foldl|foldr|all|any)~\d+$/.test(name)) continue;
    const def = bundle.book.tlds[name];
    if (def?.$ !== "Def" || !def.v) {
      throw new Bend2RattleUnsupportedError(name, "missing template body");
    }
    let type = bundle.bend.term_lower(def.T);
    let body = bundle.bend.term_lower(def.v);
    let erased = 0;
    while (type.$ === "All" && type.q.$ === "None") {
      if (body.$ !== "Lam") throw new Bend2RattleUnsupportedError(name, "missing template binder");
      type = type.B;
      body = body.f;
      erased++;
    }
    if (!erased) throw new Bend2RattleUnsupportedError(name, "unrecognized template instance");
    result.set(name, { name, type, body, erased });
  }
  return result;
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

export function filterPut(bundle: LoadedBendBundle): LTerm {
  const put = bundle.book.tlds["List.filter.put"];
  if (put?.$ !== "Def" || !put.b || !put.v) {
    throw new Bend2RattleUnsupportedError("List.filter", "expected Base filter helper");
  }
  return bundle.bend.term_lower(put.v);
}
