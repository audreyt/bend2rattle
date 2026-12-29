// not Bend: b2r's own TS assembles proof text from the pinned source book.
import type { Catalog, Function as CatalogFn } from "../catalog.ts";
import { root } from "../types.ts";

interface Index {
  bend: string;
  mirrored: boolean;
  isData: boolean;
  variants: { bend: string; allFields: readonly unknown[] }[];
}

// Only f(i: I) -> F(i), with I an ordinary, nonempty enumeration.
// A neutral F(i) need not reduce. Check every closed fibre, then let
// Bend check the same conversion in both directions in the proof file.
export function uniformBool(catalog: Catalog, fn: CatalogFn, index: Index | undefined) {
  const [p] = fn.params;
  if (!p || fn.params.length !== 1 || p.erased || p.proof || fn.fixed.size || fn.prefix.length ||
      fn.caseWrap || fn.frame || !fn.key.startsWith("K:") || fn.def.types.at(-1) !== "Bool") return;
  if (!index || index.bend !== p.type || !index.isData || index.mirrored || !index.variants.length ||
      index.variants.some(v => v.allFields.length)) return;
  const family = root(fn.result);
  if (!family.startsWith("K.") || fn.result !== `${family}(${p.name})`) return;
  const patterns = index.variants.map(v => `${v.bend}{}`);
  if (!patterns.every(pat => catalog.normalize(`${family}(${pat})`, []) === "Bool")) return;

  const name = `uniform_${fn.def.name}`;
  const cases = (body: (pat: string) => string) =>
    patterns.map(pat => `    case ${pat}: ${body(pat)}`).join("\n");
  // No AnTT RHS or sample value here. Each closed application is the
  // original function at that constructor. The inverse is the identity
  // on every Bool, not a reconstruction from the function's answers.
  const proof = `def ${name}(i: ${p.type}) -> Bool:
  match i:
${cases(pat => `${fn.callee}(${pat})`)}

def restore_${name}(i: ${p.type}, value: Bool) -> ${family}(i):
  match i:
${cases(() => "value")}

law recover_${name}:
  for +i: ${p.type}
  {restore_${name}(i, ${name}(i)) == ${fn.callee}(i) : ${family}(i)}
def recover_${name}(i):
  match i:
${cases(() => "{==}")}
`;
  return { name, patterns, proof };
}
