// not Bend: b2r's untrusted proof generator connects parsed helpers to
// the pinned book. The normal Bend signature, range and meaning goals apply.
import type { Catalog } from "../catalog.ts";
import type { links } from "../contracts.ts";
import { reject } from "../source.ts";

// proofParts in src/ir.ts factors repeated operations out of a wide
// self-call. A manifest suffix alone is not a source declaration.
export function* wideParts(c: Catalog, key: "U32.add" | "F32.mul") {
  const callers = c.callers.get(key);
  if (!c.generated.size || !callers) return;
  const parents = new Map([...c.functions.values()]
    .filter(fn => callers.has(fn.key) && (key === "F32.mul" || (!fn.frame && !fn.caseWrap)))
    .map(fn => [fn.key, fn.def] as const));
  const suffix = `.${key}`;
  const minimum = key === "U32.add" ? 8 : 1;
  for (const [name, origin] of c.generated) {
    const full = key === "F32.mul" ? origin.replace(/ \d+$/, "") : origin;
    if (!full.endsWith(suffix) || c.models.has(name)) continue;
    const parent = parents.get(`K:${full.slice(0, -suffix.length)}`);
    if (!parent || !parent.clauses.some(({ body }) => body.head === parent.name &&
      body.args.filter(arg => arg.head === name && arg.args.length === 2).length >= minimum)) continue;
    const def = c.specs.defs.get(name);
    if (def && !def.typeParams?.length && def.clauses.length === 1) yield { name, parent, def };
  }
}

/** Only on the spec core's private catalog. Leave reader expansion and
 * auxiliary accounting alone if the core falls back. */
export function bindWideAdds(c: Catalog, targets: ReturnType<typeof links>): void {
  const key = "U32.add";
  const add = c.source.book.tlds[key];
  if (add?.$ !== "Def" || !add.v || add.i || add.u) return;
  for (const { name, def } of wideParts(c, key)) {
    if (def.types.join() !== "ℕ,ℕ,ℕ") continue;
    // Keep the helper proof independent of the proposed table entry:
    // no calls, only its own parameters and a numeric modulus. Do not
    // substitute a known-good expression for the actual equation.
    const [clause] = def.clauses;
    if (!clause) continue;
    const { patterns, body } = clause;
    const [sum, modulus] = body.args;
    if (body.head !== "%" || sum?.head !== "+" || !modulus || modulus.args.length || !/^\d+$/.test(modulus.head)) continue;
    if (!sum.args.every(x => !x.args.length && patterns.some(p => !p.args.length && p.head === x.head))) continue;

    // ℕ alone does not distinguish a u32 contract from a u64 one.
    const rust = targets.signatures.get(name);
    if (!rust || rust.params.join() !== "u32,u32" || rust.ret !== "u32") reject(`wrong U32.add contract for ${name}`);
    c.functions.set(name, {
      ...c.source.signature(add.T), def, key, callee: c.source.name(key), prefix: [], fixed: new Map(),
    });
    c.generated.delete(name);
  }
}
