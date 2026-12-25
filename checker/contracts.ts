import { expr, isImport, parseLaw, type Claim, type Data, type Expr, type Specs, type Statement } from "./antt.ts";
import { reject } from "./source.ts";

export type Link = { bend_name: string; antt_name: string; rust_name: string };

// Rust code as Rattle reads it: without comments, and with nothing in its texts. The
// translator writes no block comment and no raw text.
function code(text: string): string {
  return text.replace(/\/\/[^\n]*|\/\*|\br#*"|"(?:[^"\\]|\\[^])*"|'(?:[^'\\\n]|\\.[^'\n]*)'/g, (m) =>
    m.startsWith("//") ? "" : m.startsWith('"') ? '""' : m.startsWith("'") ? "''" : reject("a block comment or a raw text in Rust code"));
}

/** Every item of a Rust file, on one line each and with its attributes. */
function items(text: string): string[] {
  const found: string[] = [];
  for (let rest = code(text).replace(/\s+/g, " ").trim(); rest;) {
    // The clauses of a contract come before the body, and have braces too.
    let at = /^[^{;]*?(?:(?:requires|ensures) (?:\w+ )?\{[^{}]*\} ?)*(?=[{;]|$)/.exec(rest)![0].length;
    let depth = 0;
    do depth += Number(rest[at] === "{") - Number(rest[at] === "}");
    while (++at < rest.length && depth);
    if (rest[at] === ";") at++;
    found.push(rest.slice(0, at));
    rest = rest.slice(at).trim();
  }
  return found;
}

const LAW = /^#\[total\] pub fn (\w+)\(\) ensures (?:\w+ )?\{ ([^{}]*) \} \{ ?\}$/;

/** Rattle reads src/kernel.rt and src/laws.rt only if src/lib.rt says so. */
export function crateName(manifest: string, read: (path: string) => string): string {
  const { crate_name: name, laws = [] }: { crate_name?: unknown; laws?: { placement: string }[] } = JSON.parse(manifest);
  const lib = /^(?:#!\[targets\(""\)\] )?pub mod kernel;( pub mod laws;)?$/.exec(items(read("src/lib.rt")).join(" "));
  if (!lib || (!lib[1] && laws.some((l) => l.placement === "laws_module"))) reject("src/lib.rt does not have the modules of this crate");
  const built = [...read("BUILD.bazel").replace(/#.*/g, "").matchAll(/\bname\s*=\s*["']([^"']+)["']/g)].map((m) => m[1]);
  if (typeof name !== "string" || built.join() !== name) reject("the manifest and BUILD.bazel name different crates");
  return name;
}

// How a Rust type stands for one of the specs. Its values have to be built in the same way.
function model(item: string, types: ReadonlyMap<string, string>, data: Data) {
  const [, type, value, rest] = /^impl Model for (\w+) \{ ghost Value = \{ specs\.(\w+) \}; (.*) \}$/.exec(item) ?? reject(`cannot read ${item.slice(0, 60)}`);
  const body = types.get(type!) ?? reject(`${type} has a model and no definition`);
  const declared = body.startsWith("struct")
    ? [{ name: type!, fields: [...body.matchAll(/\bpub (\w+): (?!Infallible)/g)].map((m) => m[1]!) }]
    : body.slice(5).split(/,(?![^({]*[)}])/).filter((v) => v.trim()).map((v) => ({ name: /\w+/.exec(v)![0], fields: undefined }));
  // A type without a value holds something that Rust cannot make either. `any` stands for a
  // value that is gone, for example after a move.
  const never = /^struct ?pub never: Infallible,? ?$/.test(body);
  const built = rest!.split(/(?<=;) /).filter((line) => line !== `ghost any = { specs.b2r_any_${value} };`).map((line) => {
    const [, name, given = "", tag, args] = /^ghost (\w+) = \{ (?:λ ([\w ]+)\. )?specs\.(\w+)((?: \w+)*) \};$/.exec(line) ?? reject(`cannot read the model of ${type}`);
    const params = never ? "" : given;
    if (args!.trim() !== params) reject(`the model of ${type} changes the fields of ${name}`);
    return { name: name!, tag: tag!, fields: params ? params.split(" ") : [] };
  });
  const tags = [...data.get(value!) ?? reject(`${type} stands for ${value}, which the specs do not have`)];
  const same = built.length === tags.length && built.length === declared.length && built.every(({ name, tag, fields }, i) =>
    tag === tags[i]![0] && fields.length === tags[i]![1].length && name === declared[i]!.name && (declared[i]!.fields ?? fields).join() === fields.join());
  if (!same) reject(`${type} in src/kernel.rt is not ${value} in the specs`);
}

/** The functions that src/kernel.rt has for others, each with what Rattle proves about it. */
export function contracts(kernel: string) {
  const found = new Map<string, string>();
  const guarded = new Map<string, string>();
  const types = new Map<string, string>();
  const models: string[] = [];
  for (const item of items(kernel)) {
    const [, kind, type, body] = /^(?:#\[derive\([\w, ]+\)\] )?(?:#\[total\] )?pub (struct|enum) (\w+) ?(\{.*\}|;)$/.exec(item) ?? [];
    if (type) types.set(type, `${kind}${body!.replace(/^\{|\}$/g, "")}`);
    else if (item.startsWith("impl Model for ")) models.push(item);
    else if (/^#\[total\] pub fn \w+\([^)]*\)(?: -> [^{}]+)? (?:requires \w+|ensures def_eq) \{/.test(item)) {
      const [, rust, params, guard, given, target, args] = /^#\[total\] pub fn (\w+)\(([^)]*)\)(?: -> [^{}]+)? (?:requires fits \{ specs\.(\w+)((?: \(\w+\))*) ≡ true \} )?ensures def_eq \{ result ≡ specs\.(\w+)((?: \(\w+\))*) \} \{/.exec(item) ?? reject(`cannot read the contract ${item.slice(0, 90)}`);
      const names = [...params!.matchAll(/(\w+)\s*:(?!:)/g)].map((m) => ` (${m[1]})`).join("");
      if (names !== args || (guard && (names !== given || !new RegExp(`^${target}_fits(?:_here)*$`).test(guard)))) reject(`wrong contract arguments of ${rust}`);
      if (found.has(rust!)) reject(`duplicate contract ${rust}`);
      if (guard) guarded.set(target!, guard);
      found.set(rust!, target!);
    } else if (!LAW.test(item) && !/^use core::(?:marker::Model|num::MaybeNan|num::casts::FloatCast|convert::Infallible);$|^impl Clone for \w+ \{|^(?:#\[total\] )?fn \w+\(/.test(item)) {
      reject(`cannot read "${item.slice(0, 60)}" in src/kernel.rt`);
    }
  }
  return { found, guarded, check: (data: Data) => { for (const item of models) model(item, types, data); } };
}

// Every row must agree with the actual function contract. Missing rows are
// checked in the other direction as well, including the original Bend book.
export function links(text: string, kernel: string) {
  const manifest: unknown = JSON.parse(text);
  if (!manifest || typeof manifest !== "object" || !("runtime_defs" in manifest) || !Array.isArray(manifest.runtime_defs)) reject("missing runtime_defs");
  const { found, guarded, check } = contracts(kernel);
  const seen = new Set<string>();
  const sources = new Set<string>();
  const rows: Link[] = [];
  for (const row of manifest.runtime_defs) {
    const { bend_name, rust_name, antt_name } = row;
    if (typeof bend_name !== "string" || typeof rust_name !== "string" || typeof antt_name !== "string" ||
        seen.has(antt_name) || sources.has(bend_name) || found.get(rust_name) !== antt_name) reject(`wrong contract for ${bend_name}`);
    seen.add(antt_name);
    sources.add(bend_name);
    found.delete(rust_name);
    rows.push({ bend_name, rust_name, antt_name });
  }
  if (found.size) reject(`unmapped runtime function ${[...found.keys()].join(", ")}`);
  const effects = new Map<string, string>();
  if ("foreign_effects" in manifest) {
    const foreign = manifest.foreign_effects;
    if (!foreign || typeof foreign !== "object" || Array.isArray(foreign)) reject("invalid foreign effects");
    for (const [tag, action] of Object.entries(foreign)) {
      if (typeof action !== "string") reject(`bad action for ${tag}`);
      effects.set(tag, action);
    }
  }
  return { rows, effects, guarded, check };
}

/**
 * The laws as Rattle proves them, by their names in LAWS.bend. Each is a function without a
 * body, and its contract is the law. A name of the specs is imported, or written with `specs.`.
 */
export function lawStatements(manifest: string, specs: Specs, read: (path: string) => string): Map<string, Statement> {
  const { laws = [] }: { laws?: { name: string; placement: string; rattle_fn: string }[] } = JSON.parse(manifest);
  const crate = crateName(manifest, read);
  const known = new Set([...specs.defs.keys(), ...[...specs.data].flatMap(([type, tags]) => ["Bool", "ℕ"].includes(type) ? [] : [type, ...tags.keys()])]);
  const files = new Map<string, Map<string, Statement>>();
  const load = (path: string) => {
    const imported = new Set<string>();
    const found = new Map<string, Statement>();
    for (const item of items(read(path))) {
      const [, name, body] = LAW.exec(item) ?? [];
      const [, line] = /^ghost \{ (.+) \};$/.exec(item) ?? [];
      const [, from, names] = /^from Rattle\.(\w+)\.specs use ([\w, ]+)$/.exec(line ?? "") ?? [];
      if (name) {
        if (found.has(name)) reject(`duplicate law ${name}`);
        found.set(name, resolve(parseLaw(body!), known, imported));
      } else if (names && from === crate) {
        for (const n of names.split(", ")) imported.add(/^\w+$/.test(n) ? n : reject(`${n} gets another name in ${path}`));
      } else if (path !== "src/kernel.rt" && !(line && isImport(line))) reject(`cannot read "${item.slice(0, 60)}" in ${path}`);
    }
    return found;
  };
  // Always inspect src/kernel.rt, and src/laws.rt whenever src/lib.rt exposes it, so
  // unlisted laws cannot sit outside manifest.laws unchecked.
  files.set("src/kernel.rt", load("src/kernel.rt"));
  if (/\bpub mod laws;/.test(items(read("src/lib.rt")).join(" "))) files.set("src/laws.rt", load("src/laws.rt"));
  const result = new Map<string, Statement>();
  for (const { name, placement, rattle_fn } of laws) {
    const module = placement === "laws_module";
    if (!module && placement !== "pure_lemma_witness") reject(`cannot read a law in ${placement}`);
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
  const term = (e: Expr): Expr => {
    if (e.head === "let" || e.head === "elim") reject("a law with a let or a case split");
    return expr(variables.has(e.head) ? `law.${e.head}` : name(e.head), ...e.args.map(term));
  };
  const claim = (c: Claim): Claim => c.op === "⊎" ? { op: c.op, parts: [claim(c.parts[0]), claim(c.parts[1])] } : { op: c.op, sides: [term(c.sides[0]), term(c.sides[1])] };
  const read = given.map((g) => {
    if ("op" in g) return claim(g);
    if (variables.has(g.name)) reject(`${g.name} is bound twice`);
    variables.add(g.name);
    return { name: g.name, type: name(g.type) };
  });
  return { given: read, says: claim(says) };
}
