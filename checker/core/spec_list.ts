// not Bend: b2r's proof writer proposes short witnesses from the AnTT tree.
// Bend checks each proposal against run, its lookup, and the original function.
import { args, root } from "../types.ts";
import { peelPa, quote, type DefAst } from "./spec_common.ts";

interface ListModel {
  readonly bend: string;
  readonly antt: string;
  readonly encName: string | null;
  readonly variants: readonly { readonly bend: string; readonly antt: string }[];
}

interface Chunk {
  readonly definition: string;
  readonly valExpr: string;
}

// Closed list suffixes, tail first. Budget both the number of references and
// the work between references, independently of the emitter's chunk size.
const MAX_PARTS = 32;
const MAX_ITEMS = 24;

export function u32Pool(defs: readonly DefAst[], model: ListModel | undefined) {
  if (!model?.encName || root(model.bend) !== "List" || args(model.bend).at(-1) !== "U32") return;
  if (defs.length < 2 || defs.length > MAX_PARTS) return;
  const nil = model.variants.find(v => v.bend === "Nil")?.antt;
  const cons = model.variants.find(v => v.bend === "Con")?.antt;
  if (!nil || !cons) return;
  const chunks = new Map<string, Chunk>();
  const tails = new Map([[nil, "Nil{}"]]);
  for (const d of defs) {
    const eq = d.eqs[0];
    if (!eq || d.sig[0] !== model.antt || !d.name.startsWith("lit_")) return;
    let node = peelPa(eq.r);
    const heads: string[] = [];
    while (node.k === "Ap") {
      const left = peelPa(node.f);
      if (left.k !== "Ap" || heads.length >= MAX_ITEMS) return;
      const ctor = peelPa(left.f);
      const item = peelPa(left.x);
      if (ctor.k !== "Nm" || ctor.s !== cons || item.k !== "Nu") return;
      if (!/^(0|[1-9]\d{0,9})$/.test(item.s) || Number(item.s) > 0xffff_ffff) return;
      heads.push(item.s);
      node = peelPa(node.x);
    }
    if (!heads.length || node.k !== "Nm") return;
    // Follow the actual edge, even if it skips a part or ends early. Bend
    // must compare that shorter value to the source, not fall back on shape.
    const rest = tails.get(node.s);
    if (!rest) return;
    // Only the local prefix occurs here. In particular, encoding the tail
    // reduces to the same closed term that the previous lookup returned.
    const call = `pool_${chunks.size}()`;
    const body = heads.reduceRight((xs, h) => `Con{${h}, ${xs}}`, rest);
    chunks.set(d.name, {
      definition: `def ${call} -> ${model.bend}:\n  ${body}\n`,
      valExpr: `${model.encName}(${call})`,
    });
    tails.set(d.name, call);
  }
  return chunks;
}

// The next equation evaluates its tail via name, not by unfolding d_*.
// Prove that lookup denotes the checked equation, not merely a table entry.
export function poolLink(name: string): string {
  return `law pool_link_${name}:
  {run(d_${name}(), ${quote(name)}, Nil{}) == name(${quote(name)}, Nil{}) : Val}
def pool_link_${name}():
  mean_${name}()
`;
}
