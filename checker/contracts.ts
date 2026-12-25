import { expr, isImport, parseLaw, type Claim, type Data, type Definition, type Expr, type Specs, type Statement } from "./antt.ts";
import { reject } from "./source.ts";

export type Link = { bend_name: string; antt_name: string; rust_name: string };
export type RustSignature = { params: string[]; ret: string };
export type ManifestAdt = {
  name: string;
  constructors: string[];
  bendName?: string;
  bendConstructors?: ReadonlyMap<string, string>;
};

// Rust code as Rattle reads it: without comments, and with nothing in its texts. The
// translator writes no block comment and no raw text.
export function stripRustCode(text: string): string {
  return text.replace(/\/\/[^\n]*|\/\*|\br#*"|"(?:[^"\\]|\\[^])*"|'(?:[^'\\\n]|\\.[^'\n]*)'/g, (m) =>
    m.startsWith("//") ? "" : m.startsWith('"') ? '""' : m.startsWith("'") ? "''" : reject("a block comment or a raw text in Rust code"));
}

/** Every item of a Rust file, on one line each and with its attributes. */
function items(text: string): string[] {
  const found: string[] = [];
  for (let rest = stripRustCode(text).replace(/\s+/g, " ").trim(); rest;) {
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

/** Normalized ensures body of each law item, using the exact same Rust lexer as contracts.ts. */
export function lawItemBodies(text: string): Map<string, string> {
  const bodies = new Map<string, string>();
  for (const item of items(text)) {
    const m = LAW.exec(item);
    if (!m) continue;
    const [, name, body] = m;
    if (bodies.has(name!)) reject(`duplicate law ${name}`);
    bodies.set(name!, body!.trim());
  }
  return bodies;
}

/** Rattle reads src/kernel.rt and src/laws.rt only if src/lib.rt says so. */
export function crateName(manifest: string, read: (path: string) => string): string {
  const { crate_name: name, laws = [] }: { crate_name?: unknown; laws?: { placement: string }[] } = JSON.parse(manifest);
  const lib = /^(?:#!\[targets\(""\)\] )?pub mod kernel;( pub mod laws;)?$/.exec(items(read("src/lib.rt")).join(" "));
  if (!lib || (!lib[1] && laws.some((l) => l.placement === "laws_module"))) reject("src/lib.rt does not have the modules of this crate");
  const built = [...read("BUILD.bazel").replace(/#.*/g, "").matchAll(/\bname\s*=\s*["']([^"']+)["']/g)].map((m) => m[1]);
  if (typeof name !== "string" || built.join() !== name) reject("the manifest and BUILD.bazel name different crates");
  return name;
}

const RUST_TYPE = /^[A-Za-z_]\w*(?:<[A-Za-z_]\w*>)?$/;

export function unwrapBox(ty: string): string {
  const m = /^Box<([A-Za-z_]\w*)>$/.exec(ty);
  return m ? m[1]! : ty;
}

function rustMatchesAntt(rustType: string, anttType: string, models: ReadonlyMap<string, string>, allowBox: boolean): boolean {
  let ty = rustType;
  if (allowBox && /^Box<([A-Za-z_]\w*)>$/.test(ty)) {
    ty = unwrapBox(ty);
    if (!models.has(ty)) return false;
  }
  if (anttType === "Bool") return ty === "bool";
  if (anttType === "b2r_float.Float") return ty === "MaybeNan<f32>";
  if (anttType === "ℕ") return ty === "u64" || ty === "u32";
  return models.get(ty) === anttType;
}

function parseStructFields(body: string, type: string): { fields: string[]; fieldTypes: string[] } {
  const inner = body.slice(6).trim();
  if (!inner) return { fields: [], fieldTypes: [] };
  const fields: string[] = [];
  const fieldTypes: string[] = [];
  for (const part of inner.split(",").map((s) => s.trim()).filter(Boolean)) {
    const m = /^pub (\w+): (.+)$/.exec(part) ?? reject(`cannot read field "${part}" of ${type}`);
    if (m[2]!.trim() === "Infallible") continue;
    const ty = m[2]!.trim();
    if (!RUST_TYPE.test(ty)) reject(`unsupported Rust field type "${ty}" in ${type}`);
    fields.push(m[1]!);
    fieldTypes.push(ty);
  }
  return { fields, fieldTypes };
}

function parseEnumVariants(body: string, type: string): { name: string; fieldTypes: string[] }[] {
  const inner = body.slice(4).trim();
  if (!inner) return [];
  return inner.split(/,(?![^(]*\))/).map((s) => s.trim()).filter(Boolean).map((v) => {
    const m = /^(\w+)(?:\(([^)]*)\))?$/.exec(v) ?? reject(`cannot read variant "${v}" of ${type}`);
    const raw = m[2]?.trim() ?? "";
    const fieldTypes = raw ? raw.split(",").map((t) => {
      const ty = t.trim();
      if (!RUST_TYPE.test(ty)) reject(`unsupported Rust field type "${ty}" in ${type}`);
      return ty;
    }) : [];
    return { name: m[1]!, fieldTypes };
  });
}

// How a Rust type stands for one of the specs. Its values have to be built in the same way.
function model(
  item: string,
  types: ReadonlyMap<string, string>,
  data: Data,
  models: ReadonlyMap<string, string>,
  adtFields: Map<string, Map<string, string[]>>,
) {
  const [, type, value, rest] = /^impl Model for (\w+) \{ ghost Value = \{ specs\.(\w+) \}; (.*) \}$/.exec(item) ?? reject(`cannot read ${item.slice(0, 60)}`);
  const body = types.get(type!) ?? reject(`${type} has a model and no definition`);
  const declared = body.startsWith("struct")
    ? [{ name: type!, ...parseStructFields(body, type!) }]
    : parseEnumVariants(body, type!).map((v) => ({ name: v.name, fields: undefined as string[] | undefined, fieldTypes: v.fieldTypes }));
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
  const fieldMap = new Map<string, string[]>();
  const same = built.length === tags.length && built.length === declared.length && built.every(({ name, tag, fields }, i) => {
    const decl = declared[i]!;
    const anttFields = tags[i]![1];
    if (tag !== tags[i]![0] || fields.length !== anttFields.length || name !== decl.name ||
        (decl.fields ?? fields).join() !== fields.join() || decl.fieldTypes.length !== anttFields.length) return false;
    if (!decl.fieldTypes.every((ft, j) => rustMatchesAntt(ft, anttFields[j]!, models, true))) return false;
    fieldMap.set(tag, decl.fieldTypes.map(unwrapBox));
    return true;
  });
  if (!same) reject(`${type} in src/kernel.rt is not ${value} in the specs`);
  adtFields.set(value!, fieldMap);
}

function extractRustLetOps(body: string): { ops: Set<string>; calls: Set<string> } {
  const ops = new Set<string>();
  const calls = new Set<string>();
  for (let i = 0; i < body.length; i++) {
    if (!/\blet\s+[A-Za-z_]\w*(?:\s*:\s*[^=;]+)?\s*=/.test(body.slice(i, i + 40))) continue;
    const m = /^let\s+[A-Za-z_]\w*(?:\s*:\s*[^=;]+)?\s*=\s*/.exec(body.slice(i));
    if (!m || (i > 0 && /\w/.test(body[i - 1]!))) continue;
    const start = i + m[0].length;
    let depth = 0;
    let end = start;
    for (; end < body.length; end++) {
      const ch = body[end]!;
      if ("({[".includes(ch)) depth++;
      else if (")}]".includes(ch)) depth--;
      else if (ch === ";" && depth === 0) break;
    }
    const rhs = body.slice(start, end);
    if (/[\w)\]]\s*\+\s*[\w(]/.test(rhs)) ops.add("+");
    if (/[\w)\]]\s*\*\s*[\w(]/.test(rhs)) ops.add("*");
    for (const cm of rhs.matchAll(/\b([A-Za-z_]\w*)\s*\(/g)) calls.add(cm[1]!);
  }
  return { ops, calls };
}

/** The functions that src/kernel.rt has for others, each with what Rattle proves about it. */
export function contracts(kernel: string) {
  const found = new Map<string, string>();
  const guarded = new Map<string, string>();
  const signatures = new Map<string, RustSignature>();
  const rawLetOps = new Map<string, { ops: Set<string>; calls: Set<string> }>();
  const types = new Map<string, string>();
  const modelItems: string[] = [];
  const models = new Map<string, string>();
  const adtFields = new Map<string, Map<string, string[]>>();
  for (const item of items(kernel)) {
    const [, kind, type, body] = /^(?:#\[derive\([\w, ]+\)\] )?(?:#\[total\] )?pub (struct|enum) (\w+) ?(\{.*\}|;)$/.exec(item) ?? [];
    if (type) types.set(type, `${kind}${body!.replace(/^\{|\}$/g, "")}`);
    else if (item.startsWith("impl Model for ")) {
      const m = /^impl Model for (\w+) \{ ghost Value = \{ specs\.(\w+) \};/.exec(item) ?? reject(`cannot read ${item.slice(0, 60)}`);
      if (models.has(m[1]!)) reject(`duplicate Model for ${m[1]}`);
      models.set(m[1]!, m[2]!);
      modelItems.push(item);
    } else if (/^#\[total\] pub fn \w+\([^)]*\)(?: -> [^{}]+)? (?:requires \w+|ensures def_eq) \{/.test(item)) {
      const hm = /^#\[total\] pub fn (\w+)\(([^)]*)\)(?: -> ([^{}]+?))? (?:requires fits \{ specs\.(\w+)((?: \(\w+\))*) ≡ true \} )?ensures def_eq \{ result ≡ specs\.(\w+)((?: \(\w+\))*) \} \{/.exec(item) ??
        reject(`cannot read the contract ${item.slice(0, 90)}`);
      const [, rust, params, ret, guard, given, target, args] = hm;
      const fnBody = item.slice(hm[0].length, item.endsWith("}") ? -1 : undefined);
      rawLetOps.set(target!, extractRustLetOps(fnBody));
      const paramTypes: string[] = [];
      const paramNames: string[] = [];
      if (params!.trim()) {
        for (const p of params!.split(",").map((s) => s.trim()).filter(Boolean)) {
          const pm = /^(\w+)\s*:\s*(.+)$/.exec(p) ?? reject(`cannot read parameter "${p}" of ${rust}`);
          const ty = pm[2]!.trim();
          if (!RUST_TYPE.test(ty)) reject(`unsupported Rust parameter type "${ty}" in ${rust}`);
          paramNames.push(pm[1]!);
          paramTypes.push(ty);
        }
      }
      const retType = (ret ?? "").trim();
      if (!retType || !RUST_TYPE.test(retType)) reject(`unsupported Rust return type "${retType}" in ${rust}`);
      const names = paramNames.map((n) => ` (${n})`).join("");
      if (names !== args || (guard && (names !== given || !new RegExp(`^${target}_fits(?:_here)*$`).test(guard)))) reject(`wrong contract arguments of ${rust}`);
      if (found.has(rust!)) reject(`duplicate contract ${rust}`);
      if (guard) guarded.set(target!, guard);
      found.set(rust!, target!);
      signatures.set(target!, { params: paramTypes, ret: retType });
    } else if (!LAW.test(item) && !/^use core::(?:marker::Model|num::MaybeNan|num::casts::FloatCast|convert::Infallible);$|^impl Clone for \w+ \{|^(?:#\[total\] )?fn \w+\(/.test(item)) {
      reject(`cannot read "${item.slice(0, 60)}" in src/kernel.rt`);
    }
  }
  const check = (data: Data, defs?: ReadonlyMap<string, Definition>) => {
    for (const item of modelItems) model(item, types, data, models, adtFields);
    if (defs) {
      for (const [target, sig] of signatures) {
        const def = defs.get(target);
        if (!def) continue;
        if (def.types.length !== sig.params.length + 1) reject(`wrong Rust arity for ${target}`);
        for (let i = 0; i < sig.params.length; i++) {
          if (!rustMatchesAntt(sig.params[i]!, def.types[i]!, models, false)) {
            reject(`Rust parameter type ${sig.params[i]} does not match ${def.types[i]} in ${target}`);
          }
        }
        if (!rustMatchesAntt(sig.ret, def.types.at(-1)!, models, false)) {
          reject(`Rust return type ${sig.ret} does not match ${def.types.at(-1)} in ${target}`);
        }
      }
    }
  };
  const letOps = new Map<string, Set<string>>();
  for (const [target, { ops, calls }] of rawLetOps) {
    const resolved = new Set(ops);
    for (const c of calls) {
      const antt = found.get(c);
      if (antt) resolved.add(antt);
    }
    if (resolved.size) letOps.set(target, resolved);
  }
  return { found, guarded, signatures, models, adtFields, letOps, check };
}

// Every row must agree with the actual function contract. Missing rows are
// checked in the other direction as well, including the original Bend book.
export function links(text: string, kernel: string) {
  const manifest: unknown = JSON.parse(text);
  if (!manifest || typeof manifest !== "object" || !("runtime_defs" in manifest) || !Array.isArray(manifest.runtime_defs)) reject("missing runtime_defs");
  const { found, guarded, signatures, models, adtFields, letOps, check: checkContracts } = contracts(kernel);
  const adts = new Map<string, ManifestAdt>();
  if ("adts" in manifest) {
    if (!Array.isArray(manifest.adts)) reject("invalid manifest adts");
    for (const row of manifest.adts) {
      if (!row || typeof row !== "object") reject("invalid manifest adt");
      const { name, constructors, bend_name, bend_constructors } = row as Record<string, unknown>;
      if (typeof name !== "string" || !name || adts.has(name) || !Array.isArray(constructors) || !constructors.every((c) => typeof c === "string")) {
        reject(`invalid manifest adt ${String(name)}`);
      }
      if (bend_name !== undefined && (typeof bend_name !== "string" || !bend_name)) reject(`invalid bend_name for ${name}`);
      let bendConstructors: Map<string, string> | undefined;
      if (bend_constructors !== undefined) {
        if (!Array.isArray(bend_constructors) || bend_constructors.length !== constructors.length || !bend_constructors.every((c) => typeof c === "string" && c)) {
          reject(`invalid bend_constructors for ${name}`);
        }
        bendConstructors = new Map(constructors.map((c, i) => [c as string, bend_constructors[i] as string]));
      }
      adts.set(name, {
        name,
        constructors: constructors as string[],
        ...(bend_name !== undefined ? { bendName: bend_name } : {}),
        ...(bendConstructors ? { bendConstructors } : {}),
      });
    }
  }
  const check = (data: Data, defs?: ReadonlyMap<string, Definition>) => {
    checkContracts(data, defs);
    for (const [name, entry] of adts) {
      const schema = data.get(name);
      if (!schema) reject(`manifest ADT ${name} is not in specs`);
      const tags = [...schema.keys()];
      if (entry.constructors.length === 0) {
        if (tags.length !== 0 && !(tags.length === 1 && new RegExp(`^${name}Never\\d*$`).test(tags[0]!))) {
          reject(`manifest constructors for ${name} do not match specs`);
        }
      } else if (entry.constructors.length !== tags.length || !entry.constructors.every((c, i) => tags[i] === c)) {
        reject(`manifest constructors for ${name} do not match specs`);
      }
    }
  };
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
  return { rows, effects, guarded, signatures, models, adtFields, letOps, adts, check };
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
