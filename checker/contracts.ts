import { reject } from "./source.ts";

export type Link = { bend_name: string; antt_name: string; rust_name: string };

// Every row must agree with the actual function contract. Missing rows are
// checked in the other direction as well, including the original Bend book.
export function links(text: string, kernel: string) {
  const manifest: unknown = JSON.parse(text);
  if (!manifest || typeof manifest !== "object" || !("runtime_defs" in manifest) || !Array.isArray(manifest.runtime_defs)) reject("missing runtime_defs");
  const contracts = new Map<string, string>();
  const guarded = new Set<string>();
  const contract = /\bpub\s+fn\s+(\w+)\s*\(([^)]*)\)[^{;]*(?:requires\s+fits\s*\{[^{}]*\}\s*)?ensures\s+def_eq\s*\{\s*result\s*≡\s*specs\.(\w+)\b([^{}]*)\}/g;
  for (const [text, rust, params, target, values] of kernel.replace(/\/\/[^\n]*/g, "").matchAll(contract)) {
    if (contracts.has(rust!)) reject(`duplicate contract ${rust}`);
    const names = [...params!.matchAll(/(\w+)\s*:(?!:)/g)].map((m) => `(${m[1]})`).join("");
    if (names !== values!.replace(/\s+/g, "")) reject(`wrong contract arguments of ${rust}`);
    if (target && text.replace(/\s+/g, "").includes(`requiresfits{specs.${target}_fits${names}≡true}`)) guarded.add(target);
    contracts.set(rust!, target!);
  }
  const seen = new Set<string>();
  const sources = new Set<string>();
  const rows: Link[] = [];
  for (const row of manifest.runtime_defs) {
    const { bend_name, rust_name, antt_name } = row;
    if (typeof bend_name !== "string" || typeof rust_name !== "string" || typeof antt_name !== "string" ||
        seen.has(antt_name) || sources.has(bend_name) || contracts.get(rust_name) !== antt_name) reject(`wrong contract for ${bend_name}`);
    seen.add(antt_name);
    sources.add(bend_name);
    contracts.delete(rust_name);
    rows.push({ bend_name, rust_name, antt_name });
  }
  if (contracts.size) reject(`unmapped runtime function ${[...contracts.keys()].join(", ")}`);
  const effects = new Map<string, string>();
  if ("foreign_effects" in manifest) {
    const foreign = manifest.foreign_effects;
    if (!foreign || typeof foreign !== "object" || Array.isArray(foreign)) reject("invalid foreign effects");
    for (const [tag, action] of Object.entries(foreign)) {
      if (typeof action !== "string") reject(`bad action for ${tag}`);
      effects.set(tag, action);
    }
  }
  return { rows, effects, guarded };
}
