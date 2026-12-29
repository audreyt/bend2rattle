// not Bend: resolve crate imports and lexical names; only the Bend core checks annotated law lets.
import { expr, isImport, MODEL_IMPORTS, parseLaw, typeArguments, typeHead, type Claim, type Data, type Definition, type Expr, type Specs, type Statement } from "./antt.ts";
import { crateName } from "./crate.ts";
import { reject } from "./source.ts";

export type Link = { bend_name: string; antt_name: string; rust_name: string };
export type RustSignature = { readonly typeParams: readonly string[]; params: string[]; ret: string };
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
const KERNEL_USE = /^use core::(?:marker::Model|num::MaybeNan|num::casts::FloatCast|convert::Infallible);$/;
const MODEL_GHOSTS = new Map(Object.entries(MODEL_IMPORTS).map(([alias, mod]) => [`ghost { use ${mod} as ${alias} };`, alias]));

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

function splitTopCommas(text: string): string[] {
  if (!text.trim()) return [];
  const parts: string[] = [];
  let start = 0, depth = 0;
  for (let i = 0; i < text.length; i++) {
    const ch = text[i];
    if (ch === "(" || ch === "<") depth++;
    else if (ch === ")" || ch === ">") {
      if (--depth < 0) reject(`unbalanced Rust type ${text}`);
    } else if (ch === "," && depth === 0) {
      parts.push(text.slice(start, i).trim());
      start = i + 1;
    }
  }
  if (depth) reject(`unbalanced Rust type ${text}`);
  parts.push(text.slice(start).trim());
  return parts;
}

export function rustArgs(ty: string): string[] {
  const open = ty.indexOf("<");
  return open < 0 ? [] : splitTopCommas(ty.slice(open + 1, -1));
}

function rustType(ty: string): boolean {
  if (/^[A-Za-z_]\w*$/.test(ty)) return true;
  if (!/^[A-Za-z_]\w*<.+>$/.test(ty)) return false;
  const args = rustArgs(ty);
  return args.length > 0 && args.every(rustType);
}

export function unwrapBox(ty: string): string {
  return ty.startsWith("Box<") && rustArgs(ty).length === 1 ? ty.slice(4, -1) : ty;
}

function rustMatchesAntt(rust: string, anttType: string, models: ReadonlyMap<string, string>, params: readonly string[], allowBox = false): boolean {
  const ty = allowBox ? unwrapBox(rust) : rust;
  const base = ty.split("<", 1)[0]!;
  if (ty !== rust && !models.has(base)) return false;
  if (params.includes(base)) return ty === base && anttType === base;
  if (anttType === "Bool") return ty === "bool";
  if (anttType === "b2r_float.Float") return ty === "MaybeNan<f32>";
  if (anttType === "ℕ") return ty === "u64" || ty === "u32";
  if (models.get(base) !== typeHead(anttType)) return false;
  const args = rustArgs(ty), want = typeArguments(anttType);
  return args.length === want.length && args.every((arg, i) => rustMatchesAntt(arg, want[i]!, models, params));
}

function parseStructFields(body: string, type: string): { fields: string[]; fieldTypes: string[] } {
  const inner = body.slice(6).trim();
  if (!inner) return { fields: [], fieldTypes: [] };
  const fields: string[] = [];
  const fieldTypes: string[] = [];
  for (const part of splitTopCommas(inner).filter(Boolean)) {
    const m = /^pub (\w+): (.+)$/.exec(part) ?? reject(`cannot read field "${part}" of ${type}`);
    if (m[2]!.trim() === "Infallible") continue;
    const ty = m[2]!.trim();
    if (!rustType(ty)) reject(`unsupported Rust field type "${ty}" in ${type}`);
    fields.push(m[1]!);
    fieldTypes.push(ty);
  }
  return { fields, fieldTypes };
}

function parseEnumVariants(body: string, type: string): { name: string; fieldTypes: string[] }[] {
  const inner = body.slice(4).trim();
  if (!inner) return [];
  return splitTopCommas(inner).filter(Boolean).map((v) => {
    const m = /^(\w+)(?:\(([^)]*)\))?$/.exec(v) ?? reject(`cannot read variant "${v}" of ${type}`);
    const raw = m[2]?.trim() ?? "";
    const fieldTypes = raw ? splitTopCommas(raw).map((t) => {
      const ty = t.trim();
      if (!rustType(ty)) reject(`unsupported Rust field type "${ty}" in ${type}`);
      return ty;
    }) : [];
    return { name: m[1]!, fieldTypes };
  });
}

// How a Rust type stands for one of the specs. Its values have to be built in the same way.
function model(
  item: string,
  types: ReadonlyMap<string, { body: string; params: string[] }>,
  data: Data,
  models: ReadonlyMap<string, string>,
  adtFields: Map<string, Map<string, string[]>>,
  dataParams: Specs["dataParams"],
) {
  const [, tps = "", type, typeTps = "", value, specTps = "", rest] =
    /^impl(?:<([^>]+)>)? Model for (\w+)(?:<([^>]+)>)? \{ ghost Value = \{ specs\.(\w+)((?: \w+::Value)*) \}; (.*) \}$/.exec(item)
      ?? reject(`cannot read ${item.slice(0, 60)}`);
  const implNames = tps ? tps.split(",").map((s) => s.trim().replace(/: Model$/, "")) : [];
  const typeNames = typeTps ? typeTps.split(",").map((s) => s.trim()) : [];
  const specNames = specTps ? specTps.trim().split(" ").map((s) => s.replace(/::Value$/, "")) : [];
  const { body, params } = types.get(type!) ?? reject(`${type} has a model and no definition`);
  if (new Set(params).size !== params.length || params.join() !== implNames.join() ||
      implNames.join() !== typeNames.join() || typeNames.join() !== specNames.join() ||
      (dataParams && (dataParams.get(value!) ?? []).join() !== specNames.join())) {
    reject(`mismatched type parameters in the model of ${type}`);
  }
  const declared = body.startsWith("struct")
    ? [{ name: type!, ...parseStructFields(body, type!) }]
    : parseEnumVariants(body, type!).map((v) => ({ ...v, fields: undefined }));
  // A type without a value holds something that Rust cannot make either. `any` stands for a
  // value that is gone, for example after a move.
  const never = /^struct ?pub never: Infallible,? ?$/.test(body);
  const built = rest!.split(/(?<=;) /).filter((line) => line !== `ghost any = { specs.b2r_any_${value} };`).map((line) => {
    const [, name, given = "", tag, args] = /^ghost (\w+) = \{ (?:λ ([\w ]+)\. )?specs\.(\w+)((?: \w+)*) \};$/.exec(line) ?? reject(`cannot read the model of ${type}`);
    const params = never ? "" : given;
    const fields = params ? params.split(" ") : [];
    if (args!.trim() !== params || new Set(fields).size !== fields.length) reject(`the model of ${type} changes the fields of ${name}`);
    return { name: name!, tag: tag!, fields };
  });
  const tags = [...data.get(value!) ?? reject(`${type} stands for ${value}, which the specs do not have`)];
  const fieldMap = new Map<string, string[]>();
  const same = built.length === tags.length && built.length === declared.length && built.every(({ name, tag, fields }, i) => {
    const decl = declared[i]!;
    const anttFields = tags[i]![1];
    if (tag !== tags[i]![0] || fields.length !== anttFields.length || name !== decl.name ||
        (decl.fields ?? fields).join() !== fields.join() || decl.fieldTypes.length !== anttFields.length) return false;
    if (!decl.fieldTypes.every((ft, j) => rustMatchesAntt(ft, anttFields[j]!, models, params, true))) return false;
    fieldMap.set(tag, decl.fieldTypes.map(unwrapBox));
    return true;
  });
  if (!same) reject(`${type} in src/kernel.rt is not ${value} in the specs`);
  adtFields.set(value!, fieldMap);
}

/** The functions that src/kernel.rt has for others, each with what Rattle proves about it. */
export function contracts(kernel: string) {
  const found = new Map<string, string>();
  const guarded = new Map<string, string>();
  const signatures = new Map<string, RustSignature>();
  const types = new Map<string, { body: string; params: string[] }>();
  const modelItems: string[] = [];
  const models = new Map<string, string>();
  const adtFields = new Map<string, Map<string, string[]>>();
  const modelImports: string[] = [];
  const lawModels = new Set<string>();
  let header = true;
  for (const item of items(kernel)) {
    if (KERNEL_USE.test(item) && !modelImports.length) continue;
    const imported = MODEL_GHOSTS.get(item);
    if (header && imported !== undefined) {
      modelImports.push(imported);
      continue;
    }
    header = false;
    const [, kind, type, paramsText = "", body] = /^(?:#\[derive\([\w, ]+\)\] )?(?:#\[total\] )?pub (struct|enum) (\w+)(?:<([^>]+)>)? ?(\{.*\}|;)$/.exec(item) ?? [];
    if (type) types.set(type, { body: `${kind}${body!.replace(/^\{|\}$/g, "")}`, params: splitTopCommas(paramsText) });
    else if (/^impl(?:<[^>]+>)? Model for /.test(item)) {
      const m = /^impl(?:<[^>]+>)? Model for (\w+)(?:<[^>]+>)? \{ ghost Value = \{ specs\.(\w+)(?: \w+::Value)* \};/.exec(item) ?? reject(`cannot read ${item.slice(0, 60)}`);
      if (models.has(m[1]!)) reject(`duplicate Model for ${m[1]}`);
      models.set(m[1]!, m[2]!);
      modelItems.push(item);
    } else if (/^#\[total\] pub fn \w+(?:<[^>]+>)?\([^)]*\)(?: -> [^{}]+)? (?:requires \w+|ensures def_eq) \{/.test(item)) {
      const [, rust, generics = "", params, ret, guard, given, target, args] =
        /^#\[total\] pub fn (\w+)(?:<([^>]+)>)?\(([^)]*)\)(?: -> ([^{}]+?))? (?:requires fits \{ specs\.(\w+)((?: (?:\w+::Value|\(\w+\)))*) ≡ true \} )?ensures def_eq \{ result ≡ specs\.(\w+)((?: (?:\w+::Value|\(\w+\)))*) \} \{/.exec(item) ??
        reject(`cannot read the contract ${item.slice(0, 90)}`);
      const typeParams = splitTopCommas(generics).filter((s) => !/^'\w+$/.test(s)).map((s) => s.replace(/: Clone$/, ""));
      if (new Set(typeParams).size !== typeParams.length) reject(`duplicate type parameter of ${rust}`);
      const paramTypes: string[] = [];
      const paramNames: string[] = [];
      if (params!.trim()) {
        for (const p of splitTopCommas(params!).filter(Boolean)) {
          const pm = /^(\w+)\s*:\s*(.+)$/.exec(p) ?? reject(`cannot read parameter "${p}" of ${rust}`);
          const ty = pm[2]!.trim();
          if (!rustType(ty)) reject(`unsupported Rust parameter type "${ty}" in ${rust}`);
          paramNames.push(pm[1]!);
          paramTypes.push(ty);
        }
      }
      const retType = (ret ?? "").trim();
      if (!rustType(retType)) reject(`unsupported Rust return type "${retType}" in ${rust}`);
      const names = typeParams.map((s) => ` ${s}::Value`).join("") + paramNames.map((n) => ` (${n})`).join("");
      if (names !== args || (guard && (names !== given || !new RegExp(`^${target}_fits(?:_here)*$`).test(guard)))) reject(`wrong contract arguments of ${rust}`);
      if (found.has(rust!)) reject(`duplicate contract ${rust}`);
      if (guard) guarded.set(target!, guard);
      found.set(rust!, target!);
      signatures.set(target!, { typeParams, params: paramTypes, ret: retType });
    } else {
      const lawBody = LAW.exec(item)?.[2];
      if (lawBody !== undefined) {
        for (const alias of lawBody.match(/(?<![\w.-])(?:specs\.)?b2r_\w+(?=\.\w)/g) ?? []) {
          // `specs.` names local definitions; it cannot stand in for a pinned ghost alias.
          if (alias.startsWith("specs.") && Object.hasOwn(MODEL_IMPORTS, alias.slice(6))) {
            reject(`qualified ghost model "${alias}" in src/kernel.rt`);
          }
          lawModels.add(alias);
        }
      } else if (!/^impl(?:<[^>]+>)? Clone for \w+(?:<[^>]+>)? \{|^(?:#\[total\] )?fn \w+(?:<[^>]+>)?\(/.test(item)) {
        reject(`cannot read "${item.slice(0, 60)}" in src/kernel.rt`);
      }
    }
  }
  // Match the exact subset used by the inline claims, in the writer's order.
  const expectedImports = Object.keys(MODEL_IMPORTS).filter((alias) => lawModels.has(alias));
  if (modelImports.join() !== expectedImports.join()) reject(`wrong ghost imports in src/kernel.rt: expected [${expectedImports.join(", ")}], found [${modelImports.join(", ")}]`);
  const check = (data: Data, defs?: ReadonlyMap<string, Definition>, dataParams?: Specs["dataParams"]) => {
    for (const item of modelItems) model(item, types, data, models, adtFields, dataParams);
    if (defs) {
      for (const [target, sig] of signatures) {
        const def = defs.get(target);
        if (!def) continue;
        if (sig.typeParams.join() !== (def.typeParams ?? []).join()) reject(`wrong Rust type parameters for ${target}`);
        if (def.types.length !== sig.params.length + 1) reject(`wrong Rust arity for ${target}`);
        for (let i = 0; i < sig.params.length; i++) {
          if (!rustMatchesAntt(sig.params[i]!, def.types[i]!, models, sig.typeParams)) {
            reject(`Rust parameter type ${sig.params[i]} does not match ${def.types[i]} in ${target}`);
          }
        }
        if (!rustMatchesAntt(sig.ret, def.types.at(-1)!, models, sig.typeParams)) {
          reject(`Rust return type ${sig.ret} does not match ${def.types.at(-1)} in ${target}`);
        }
      }
    }
  };
  return { found, guarded, signatures, models, adtFields, check };
}

function rustMatchesTarget(rust: string, target: string, rusts: ReadonlySet<string>, targets: ReadonlySet<string>): boolean {
  const snake = (s: string) => s.replace(/([a-z0-9])([A-Z])/g, "$1_$2").toLowerCase();
  const stem = (r: string, b: string) => r === b ||
    (r.startsWith(`${b}_`) && /^\d+$/.test(r.slice(b.length + 1)) && !targets.has(rust)) ||
    (b.startsWith(`${r}_`) && /^\d+$/.test(b.slice(r.length + 1)) && !rusts.has(target));
  const bases = target.startsWith("k_") ? [snake(target), snake(target.slice(2))] : [snake(target)];
  const names = rust.startsWith("b_") ? [rust, rust.slice(2)] : [rust];
  return bases.some((b) => names.some((r) => stem(r, b)));
}

// Every row must agree with the actual function contract. Missing rows are
// checked in the other direction as well, including the original Bend book.
export function links(text: string, kernel: string) {
  const manifest: unknown = JSON.parse(text);
  if (!manifest || typeof manifest !== "object" || !("runtime_defs" in manifest) || !Array.isArray(manifest.runtime_defs)) reject("missing runtime_defs");
  const { found, guarded, signatures, models, adtFields, check: checkContracts } = contracts(kernel);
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
  const check = (data: Data, defs?: ReadonlyMap<string, Definition>, dataParams?: Specs["dataParams"]) => {
    checkContracts(data, defs, dataParams);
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
  const allRust = new Set(found.keys());
  const allTargets = new Set(found.values());
  const seen = new Set<string>();
  const sources = new Set<string>();
  const rows: Link[] = [];
  for (const row of manifest.runtime_defs) {
    const { bend_name, rust_name, antt_name } = row;
    if (typeof bend_name !== "string" || typeof rust_name !== "string" || typeof antt_name !== "string" ||
        seen.has(antt_name) || sources.has(bend_name) || found.get(rust_name) !== antt_name ||
        !rustMatchesTarget(rust_name, antt_name, allRust, allTargets)) reject(`wrong contract for ${bend_name}`);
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
  return { rows, effects, guarded, signatures, models, adtFields, adts, check };
}

// The legacy Expr omits let annotations. Never send such a statement to
// the legacy reader: the core re-parses the complete contract as a T.
type ResolvedLaw = Statement & { readonly hasLet: boolean };

/**
 * The laws as Rattle proves them, by their names in LAWS.bend. Each is a function without a
 * body, and its contract is the law. A name of the specs is imported, or written with `specs.`.
 */
export function lawStatements(manifest: string, specs: Specs, read: (path: string) => string): Map<string, ResolvedLaw> {
  const { laws = [] }: { laws?: { name: string; placement: string; rattle_fn: string }[] } = JSON.parse(manifest);
  const crate = crateName(manifest, read);
  const known = new Set([...specs.defs.keys(), ...(specs.predicates?.keys() ?? []), ...[...specs.data].flatMap(([type, tags]) => ["Bool", "ℕ"].includes(type) ? [] : [type, ...tags.keys()])]);
  const files = new Map<string, Map<string, ResolvedLaw>>();
  const load = (path: string) => {
    const imported = new Set<string>();
    const found = new Map<string, ResolvedLaw>();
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
  const result = new Map<string, ResolvedLaw>();
  for (const { name, placement, rattle_fn } of laws) {
    if (result.has(name)) reject(`duplicate law ${name}`);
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
function resolve({ given, says }: Statement, known: ReadonlySet<string>, imported: ReadonlySet<string>): ResolvedLaw {
  const variables = new Set<string>();
  const typeVars = new Set<string>();
  let hasLet = false;
  const name = (text: string) => {
    if (text.startsWith("specs.")) return text.slice(6);
    if (known.has(text) && !imported.has(text)) reject(`${text} is not imported`);
    return text;
  };
  const typeExpr = (text: string): string => {
    if (text === "Type 0") return text;
    return text.replace(/(?:specs\.)?[a-zA-Z_ℕ][\w.]*(?:-[a-zA-Z_]\w*)*/gu, (tok) =>
      typeVars.has(tok) ? tok : name(tok));
  };
  const term = (e: Expr): Expr => {
    if (e.head === "elim") reject("a law with a case split");
    if (e.head === "let") {
      hasLet = true;
      const [binder, value, body] = e.args;
      const key = binder!.head;
      if (!/^[A-Za-z]\w*$/.test(key) || variables.has(key) || typeVars.has(key) || known.has(key) || imported.has(key)) {
        reject(`ambiguous law local ${key}`);
      }
      const init = term(value!);
      variables.add(key);
      const rest = term(body!);
      variables.delete(key);
      return expr("let", expr(`law.${key}`), init, rest);
    }
    return expr(variables.has(e.head) ? `law.${e.head}` : typeVars.has(e.head) ? e.head : name(e.head), ...e.args.map(term));
  };
  const claim = (c: Claim): Claim => {
    if (c.op === "⊥" || c.op === "⊤") return c;
    if (c.op === "pred") return { op: "pred", expr: term(c.expr) };
    if ("parts" in c) return { op: c.op, parts: [claim(c.parts[0]), claim(c.parts[1])] };
    if ("binder" in c) {
      if (variables.has(c.binder.name) || typeVars.has(c.binder.name)) reject(`${c.binder.name} is bound twice`);
      variables.add(c.binder.name);
      const body = claim(c.body);
      variables.delete(c.binder.name);
      return { op: c.op, binder: { name: c.binder.name, type: typeExpr(c.binder.type) }, body };
    }
    return { op: c.op, sides: [term(c.sides[0]), term(c.sides[1])] };
  };
  const read = given.map((g) => {
    if ("op" in g) return claim(g);
    if (variables.has(g.name) || typeVars.has(g.name)) reject(`${g.name} is bound twice`);
    if (g.type === "Type 0") {
      typeVars.add(g.name);
      return { name: g.name, type: g.type };
    }
    variables.add(g.name);
    return { name: g.name, type: typeExpr(g.type) };
  });
  const conclusion = claim(says);
  return { given: read, says: conclusion, hasLet };
}
