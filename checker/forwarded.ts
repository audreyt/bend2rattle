// not Bend: b2r reads static arguments from the pinned Bend compiler's term representation.
import type { Source, Term } from "./book.ts";

export const typeLevel = (t: string) => /^(Data$|Type$|Kind\()/.test(t);
const imported = (key: string) => key.includes(":") && !/^[KL]:/.test(key);

// A Base wrapper can pass an imported type on to another generic definition.
// Follow the actual checked body, never a helper inferred from a name suffix.
export function forwarded(source: Source, key: string, actual: readonly Term[]) {
  const decl = source.book.tlds[key];
  if (decl?.$ !== "Def" || !decl.v || decl.i || decl.u) return;
  const base = decl === source.engine.base.tlds[key];
  if (!imported(key) && !(base && actual.some(a => (a.$ === "Ref" || a.$ === "ADT") && imported(a.k)))) return;

  const fixed = new Map<number, Term>();
  let importedType = false;
  for (const [i, p] of source.signature(decl.T).params.entries()) {
    if (p.type !== "Quant" && !typeLevel(p.type)) continue;
    const a = actual[i];
    if (a?.$ === "Qua" || a?.$ === "Ref" || a?.$ === "ADT") fixed.set(i, a);
    if (!base) continue;
    if (p.type === "Quant") {
      if (a?.$ !== "Qua") return;
    } else {
      if (a?.$ !== "Ref" && a?.$ !== "ADT") return;
      const type = source.book.tlds[a.k];
      if (type?.$ !== "ADT" || type.n !== 0) return;
      if (imported(a.k)) importedType = true;
    }
  }
  if (base && !importedType) return;
  return { fixed, body: decl.v };
}
