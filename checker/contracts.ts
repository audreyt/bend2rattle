import { expr, parseLaw, type Claim, type Expr, type Specs, type Statement } from "./antt.ts";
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

/**
 * The laws as Rattle proves them, by their names in LAWS.bend. Each is a function without a
 * body, and its contract is the law. A name of the specs is imported, or written with `specs.`.
 */
export function lawStatements(manifest: string, specs: Specs, read: (path: string) => string): Map<string, Statement> {
  const { laws = [] }: { laws?: { name: string; placement: string; rattle_fn: string }[] } = JSON.parse(manifest);
  const known = new Set([...specs.defs.keys(), ...[...specs.data].flatMap(([type, tags]) => ["Bool", "ℕ"].includes(type) ? [] : [type, ...tags.keys()])]);
  const files = new Map<string, Map<string, Statement>>();
  const load = (path: string) => {
    const text = read(path).replace(/\/\/[^\n]*/g, "");
    const imported = new Set([...text.matchAll(/\bfrom\s+Rattle\.\w+\.specs\s+use\s+([^}]*)\}/g)].flatMap((m) => m[1]!.split(",").map((s) => s.trim())));
    const found = new Map<string, Statement>();
    for (const [, name, body] of text.matchAll(/\bpub\s+fn\s+(\w+)\(\)\s+ensures\s+(?:\w+\s+)?\{([^{}]*)\}\s*\{\s*\}/g)) {
      if (found.has(name!)) reject(`duplicate law ${name}`);
      found.set(name!, resolve(parseLaw(body!), known, imported));
    }
    return found;
  };
  const result = new Map<string, Statement>();
  for (const { name, placement, rattle_fn } of laws) {
    const module = placement === "laws_module";
    if (!module && placement !== "pure_lemma_witness") reject(`cannot read a law in ${placement}`);
    if (module && !/\bmod\s+laws;/.test(read("src/lib.rt"))) reject("Rattle does not read src/laws.rt");
    const path = module ? "src/laws.rt" : "src/kernel.rt";
    const file = files.get(path) ?? load(path);
    files.set(path, file);
    const fn = rattle_fn.replace(/^laws::/, "");
    result.set(name, file.get(fn) ?? reject(`no law ${fn} in ${path}`));
    file.delete(fn);
  }
  for (const [path, file] of files) if (file.size) reject(`${path} has a law that LAWS.bend does not have: ${[...file.keys()].join(", ")}`);
  return result;
}

// Keep a variable of the law apart from a function with the same name.
function resolve({ given, says }: Statement, known: ReadonlySet<string>, imported: ReadonlySet<string>): Statement {
  const variables = new Set<string>();
  const name = (text: string) => {
    if (text.startsWith("specs.")) return text.slice(6);
    if (known.has(text) && !imported.has(text)) reject(`${text} is not imported`);
    return text;
  };
  const term = (e: Expr): Expr => expr(variables.has(e.head) ? `law.${e.head}` : name(e.head), ...e.args.map(term));
  const claim = (c: Claim): Claim => c.op === "⊎" ? { op: c.op, parts: [claim(c.parts[0]), claim(c.parts[1])] } : { op: c.op, sides: [term(c.sides[0]), term(c.sides[1])] };
  const read = given.map((g) => {
    if ("op" in g) return claim(g);
    if (variables.has(g.name)) reject(`${g.name} is bound twice`);
    variables.add(g.name);
    return { name: g.name, type: name(g.type) };
  });
  return { given: read, says: claim(says) };
}
