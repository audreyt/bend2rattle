// not Bend: b2r's TypeScript adapter matches manifest names against the checked Bend book.
import { typeArguments, typeHead, type Data, type Specs } from "./antt.ts";
import { subst, type Source, type Signature, type Param } from "./book.ts";
import type { ManifestAdt } from "./contracts.ts";
import { reject } from "./source.ts";

// Bend prints types with explicit quantities and fully applied parameters.
export function split(text: string, sep: string): string[] {
  const parts: string[] = [];
  let at = 0, depth = 0;
  for (let i = 0; i < text.length; i++) {
    if (depth === 0 && text.startsWith(sep, i)) {
      parts.push(text.slice(at, i).trim());
      at = i + sep.length;
      i = at - 1;
    } else if ("({<".includes(text[i]!)) depth++;
    else if (")}".includes(text[i]!) || (text[i] === ">" && !["-", "="].includes(text[i - 1]!))) depth--;
  }
  if (text) parts.push(text.slice(at).trim());
  return parts;
}
export const root = (t: string) => t.split(/[<(]/, 1)[0]!;
export const args = (t: string) => split(t.slice(root(t).length + 1, -1), ",");
export const io = (t: string) => t.startsWith("IO(") ? t.slice(3, -1) : undefined;
export function arrow(t: string) {
  const parts = split(t, " -> ");
  const result = parts.pop() ?? reject("empty type");
  return { inputs: parts.map((p) => p.replace(/^@[-+]?\w+:/, "").replace(/^\((.*)\)$/, "$1")), result };
}
export function isStaticParam(raw: string): boolean {
  const t = unparen(raw);
  const res = t.startsWith("@") ? unparen(arrow(t).result) : t;
  return res === "Quant" || /^(?:Data$|Type$|Kind\()/.test(res);
}
export const live = (p: Param) => !p.proof && !p.erased && !isStaticParam(p.type);
export function unparen(t: string): string {
  let s = t.trim();
  while (s.startsWith("(") && s.endsWith(")")) {
    let depth = 0;
    let balanced = true;
    for (let i = 0; i < s.length - 1; i++) {
      if (s[i] === "(") depth++;
      else if (s[i] === ")" && --depth === 0) { balanced = false; break; }
    }
    if (!balanced) break;
    s = s.slice(1, -1).trim();
  }
  return s;
}
export function specialize(sig: Signature, fixes: ReadonlyMap<string, string>): Signature {
  const clean = new Map([...fixes].map(([k, v]) => [k, unparen(v)]));
  const nested = new Map([...clean].map(([k, v]) => [k, v.startsWith("@") ? `(${v})` : v]));
  const resolve = (t: string) => clean.get(t) ?? subst(t, nested);
  return { params: sig.params.map((p) => ({ ...p, type: resolve(p.type) })), result: resolve(sig.result) };
}
export function label(raw: string): string {
  const type = unparen(raw);
  if (type.startsWith("@")) {
    const { inputs, result } = arrow(type);
    return `Fn${inputs.map(label).join("")}To${label(result)}`;
  }
  const base = root(type).replace(/^[KL]\./, "");
  if (base === "Sigma") return "Pair" + args(type).slice(-2).map((x) => label(x.replace(/^_ => /, ""))).join("");
  const name = base === "String" ? "Text" : base === "Sigma" ? "Pair" : base === "IO.OP" ? "Step" : base.replaceAll(".", "_");
  const params = args(type).filter((x) => !x.startsWith("&") && !/^\d/.test(x) && !/^(?:True|False)\{\}$/.test(x));
  if (/^[KL]\./.test(type) && type.includes("(")) return base;
  return name + (base === "Word" ? "" : params.map(label).join(""));
}
export type Field = { name: string; type: string; erased?: boolean; proof?: boolean };
export type Variant = { key: string; tag: string; fields: Field[] };

const SYNTH_PREFIX = /^(?:Pair|List|Maybe|Either|Result|Array|Map|Step|After|Frames|Fn|IO|Cells|Text|Word|Hidden|Chan|Poll)/;

function validRename(target: string, bend: string, prefixes: string): boolean {
  const alias = bend === "String" ? "Text" : bend === "IO.OP" ? "Step" : bend === "Sigma" ? "Pair" : undefined;
  const full = bend.replaceAll(/[^\w]/g, "_");
  const stem = bend.split(/[:/]/).at(-1)!.replaceAll(/[^\w]/g, "_");
  const tail = bend.split(/[.:/]/).at(-1)!.replaceAll(/[^\w]/g, "_");
  const pats = [...new Set([alias, full, stem, tail].filter(Boolean) as string[])]
    .map((s) => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"));
  return pats.length > 0 && new RegExp(`^(?:${prefixes})?(?:${pats.join("|")})`).test(target);
}

export class Types {
  readonly byName = new Map<string, string>();
  readonly byTarget = new Map<string, string>();
  readonly byCtor = new Map<string, string>();
  readonly manifestAdts: ReadonlyMap<string, ManifestAdt>;
  readonly adtBend = new Map<string, string>();
  readonly bendToAdt = new Map<string, string>();
  readonly ctorBend = new Map<string, string>();
  readonly data: Data;
  constructor(readonly source: Source, readonly specs: Specs, manifestAdts: ReadonlyMap<string, ManifestAdt> = new Map()) {
    this.data = specs.data;
    this.manifestAdts = manifestAdts;
    for (const k of Object.keys(source.book.tlds)) this.byName.set(source.name(k), k);
    for (const [t, ctors] of this.data) for (const tag of ctors.keys()) this.byCtor.set(tag, t);
    for (const [name, entry] of manifestAdts) {
      if (entry.bendName) {
        const b = entry.bendName;
        const key = this.byName.get(b) ?? this.byName.get(`K.${b}`) ?? this.byName.get(`L.${b}`) ?? (b in source.book.tlds ? b : undefined);
        if (!key && !SYNTH_PREFIX.test(b)) reject(`manifest names unknown Bend type ${b} for ${name}`);
        if (!validRename(name, b, "Own")) reject(`manifest bend_name ${b} does not match ${name}`);
        this.adtBend.set(name, b);
        const tld = key ? source.book.tlds[key] : undefined;
        if (!(tld?.$ === "ADT" && tld.n > 0) && !this.bendToAdt.has(b)) this.bendToAdt.set(b, name);
      }
      if (entry.bendConstructors) {
        for (const [specCtor, bendCtor] of entry.bendConstructors) {
          if (!validRename(specCtor, bendCtor, "Mk|Own")) reject(`manifest bend_constructor ${bendCtor} does not match ${specCtor}`);
          this.ctorBend.set(specCtor, bendCtor);
        }
      }
    }
    for (const name of this.data.keys()) {
      if (!name.startsWith("Own") || this.adtBend.has(name)) continue;
      const base = name.slice(3);
      if (!base || this.byName.has(name) || this.byName.has(`K.${name}`) || this.byName.has(`L.${name}`)) continue;
      if (this.byName.has(`K.${base}`) || this.byName.has(`L.${base}`)) {
        this.adtBend.set(name, base);
        if (!this.bendToAdt.has(base)) this.bendToAdt.set(base, name);
      }
    }
  }

  ctorBendName(target: string, tag: string): string | undefined {
    return this.manifestAdts.get(target)?.bendConstructors?.get(tag) ?? this.ctorBend.get(tag);
  }

  private matchesBendName(claimed: string, bendType: string): boolean {
    const base = root(bendType);
    const local = base.replace(/^[KL]\./, "");
    const key = this.byName.get(base);
    if (claimed === "Sigma" && local === "Pair") return true;
    if (claimed === "Either" && local === "Or") return true;
    if (claimed === "Map" && local === "Set") return true;
    return claimed === base || claimed === local || (key !== undefined && claimed === key) || label(bendType) === claimed;
  }

  label(type: string): string {
    if (type.startsWith("@")) {
      const { inputs, result } = arrow(type);
      return `Fn${inputs.map((x) => this.label(x)).join("")}To${this.label(result)}`;
    }
    const base = root(type).replace(/^[KL]\./, "");
    if (base === "Sigma") {
      const built = "Pair" + args(type).slice(-2).map((x) => this.label(x.replace(/^_ => /, ""))).join("");
      return this.bendToAdt.get(built) ?? built;
    }
    if (/^[KL]\./.test(type) && type.includes("(")) {
      return this.bendToAdt.get(base) ?? base;
    }
    const params = args(type).filter((x) => !x.startsWith("&") && !/^\d/.test(x) && !/^(?:True|False)\{\}$/.test(x));
    if (!params.length) {
      const mapped = this.bendToAdt.get(base);
      if (mapped && (/^[KL]\./.test(type) || !["Nat", "U32", "Char", "Bool", "F32", "String", "Unit", "Empty"].includes(base))) {
        return mapped;
      }
    }
    const name = base === "String" ? "Text" : base === "IO.OP" ? "Step" : base.replaceAll(".", "_");
    const built = name + (base === "Word" ? "" : params.map((x) => this.label(x)).join(""));
    return this.bendToAdt.get(built) ?? built;
  }

  normalize(t: string, bound: string[]): string {
    const name = this.byName.get(root(t));
    const d = name && this.source.book.tlds[name];
    if (!d || d.$ !== "Def" || !d.v || !name || !/^[KL]:/.test(name) || d.u) return t;
    return this.source.normalize(t, bound);
  }

  // A numeric alias must select the same representation as its definition.
  // Keep all other source spellings, in particular indexed type families.
  numericType(t: string, bound: string[]): string {
    const normalized = this.normalize(t, bound);
    return normalized === "Nat" || normalized === "U32" || normalized === "Char" ? normalized : t;
  }

  // A tag is redundant only if Bend computes which of the arms it is.
  choice(t: string, tag: string, bound: string[]) {
    const normalized = this.normalize(t, bound);
    if (normalized === t || tag === "true" || tag === "false" || tag === "suc" || tag === "zero") return;
    const target = this.byCtor.get(tag);
    const targetBend = target ? (this.adtBend.get(target) ?? target) : undefined;
    const localBase = root(t).replace(/^[KL]\./, "");
    if (!target || (targetBend !== localBase && target.replace(/\d+$/, "") !== localBase && root(this.byTarget.get(target) ?? "") !== root(t))) return;
    const fields = this.data.get(target)!;
    const choice = target + this.label(normalized);
    if (fields.get(choice)?.length === 1) return { choice, normalized };
    const d = this.source.book.tlds[this.byName.get(normalized) ?? ""];
    if (d?.$ === "ADT" && !d.n && d.c.length === 1) {
      const decl = d.c[0]!;
      const local = decl.k.split(/[.:]/).at(-1)!;
      const direct = [...fields.keys()].find((k) => k === local || k === `Mk${local}` || this.ctorBendName(target, k) === local);
      if (direct && fields.get(direct)?.length === decl.n) return { choice: direct, normalized, direct: true };
    }
    if (!normalized.startsWith("Sigma<")) reject(`indeterminate choice ${t} as ${normalized}`);
  }

  // Only type parameters survive in AnTT. Quantities and value indices do not.
  typeArgs(ty: string): string[] | undefined {
    const base = root(ty);
    if (base === "Sigma" || base === "Pair") return args(ty).slice(-2).map((x) => unparen(x.replace(/^_ => /, "")));
    if (base === "Or") return args(ty).map(unparen);
    const adt = this.source.book.tlds[this.byName.get(base) ?? ""];
    if (adt?.$ === "ADT") {
      const sig = this.source.signature(adt.T);
      const xs = args(ty);
      return sig.params.flatMap((p, i) => /^(?:Data$|Type$|Kind\()/.test(p.type) && xs[i] ? [unparen(xs[i]!)] : []);
    }
  }

  register(t: string, target: string) {
    if (t === "Nat" || t === "U32" || t === "Char" || t === "Bool" || t === "F32") {
      const repr = t === "Bool" ? "Bool" : t === "F32" ? "b2r_float.Float" : "ℕ";
      if (target !== repr) reject(`type mismatch ${t} vs ${target}`);
      return;
    }
    const head = typeHead(target);
    if (/^[A-Za-z_]\w*$/.test(t) && !this.byName.has(t)) {
      if (target === t) return;
      if (!(head === "Hidden" && this.data.get("Hidden")?.has("HiddenHandle"))) {
        reject(`unknown target type ${target} for ${t}`);
      }
    }
    if (!this.data.has(head)) reject(`unknown target type ${target} for ${t}`);
    const claimed = this.manifestAdts.get(head)?.bendName;
    if (claimed && !this.matchesBendName(claimed, t)) reject(`manifest names ${claimed} for ${head}, not ${t}`);
    const old = this.byTarget.get(head);
    if (old && root(old) !== root(t) && ![old, t].includes("Set")) reject(`conflicting types for ${head}: ${old} and ${t}`);
    this.byTarget.set(head, t);
    const targetArgs = typeArguments(target);
    if (targetArgs.length !== (this.specs.dataParams?.get(head)?.length ?? 0)) reject(`type mismatch ${t} vs ${target}`);
    if (targetArgs.length) {
      const sourceArgs = this.typeArgs(t) ?? this.typeArgs(this.normalize(t, []));
      if (!sourceArgs || sourceArgs.length !== targetArgs.length) reject(`type mismatch ${t} vs ${target}`);
      sourceArgs.forEach((s, i) => this.register(s, targetArgs[i]!));
    }
  }

  target(t: string): string {
    if (["Nat", "U32", "Char"].includes(t)) return "ℕ";
    if (t === "F32") return "b2r_float.Float";
    if (t === "Bool") return "Bool";
    if (/^[A-Za-z_]\w*$/.test(t) && !this.byName.has(t) && !this.data.has(t)) return t;
    for (const [name, ty] of this.byTarget) {
      if (ty === t && !this.specs.dataParams?.has(name)) return name;
    }
    const base = root(t);
    const polyHead = [...(this.specs.dataParams?.keys() ?? [])].find((name) => {
      const mapped = this.byTarget.get(name);
      if (mapped && root(mapped) === base) return true;
      const simpleBase = base.replace(/^[KL]\./, "");
      const canon = simpleBase === "Sigma" ? "Pair" : simpleBase === "String" ? "Text" : simpleBase;
      return name === canon || name === `Own${canon}`;
    });
    if (polyHead) {
      const rawArgs = this.typeArgs(t);
      if (rawArgs && rawArgs.length === this.specs.dataParams?.get(polyHead)?.length) {
        const rendered = rawArgs.map((a) => {
          const r = this.target(a);
          return r.includes(" ") ? `(${r})` : r;
        });
        return `${polyHead} ${rendered.join(" ")}`;
      }
    }
    return this.label(t);
  }

  // Constructor order and field types come from Bend, not the manifest.
  variants(t: string, target = this.target(t), formals?: readonly string[]): Variant[] {
    if (t === "Nat") return [{ key: "Zero", tag: "zero", fields: [] }, { key: "Succ", tag: "suc", fields: [{ name: "p", type: "Nat" }] }];
    if (t === "Bool") return [{ key: "True", tag: "true", fields: [] }, { key: "False", tag: "false", fields: [] }];
    const head = typeHead(target);
    const schema = this.data.get(head) ?? reject(`no datatype ${target} for ${t}`);
    let base = root(t);
    let xs = args(t);
    if (base === "Set") { base = "Map"; xs = ["&2", "Unit"]; }
    if (base === "Word") {
      const width = xs[0]!.replace(/^\((.*)\)$/, "$1");
      if (schema.size !== 2 || schema.get("WNil")?.length !== 0 || schema.get("WCon")?.join() !== "Bool,Word") reject("invalid Word representation");
      if (width === "0n") return [{ key: "WNil", tag: "WNil", fields: [] }];
      const tail = width.startsWith("1n+") ? width.slice(3) : /^[1-9]\d*n$/.test(width) ? `${Number(width.slice(0, -1)) - 1}n` : reject(`open width ${width}`);
      return [{ key: "WNil", tag: "WNil", fields: [] }, { key: "WCon", tag: "WCon", fields: [{ name: "head", type: "Bool" }, { name: "tail", type: `Word(${tail})` }] }];
    }
    const exists = /^&(\w+):(.+?) -> (.+)$/.exec(t);
    if (exists) {
      const tag = [...schema.keys()][0]!;
      const proof = exists[3]?.startsWith("{");
      if (schema.size !== 1 || !tag.startsWith("Tuple") || schema.get(tag)?.length !== (proof ? 1 : 2)) reject(`bad witness ${target}`);
      return [{ key: "Tuple", tag, fields: [{ name: exists[1]!, type: exists[2]! }, { name: "snd", type: exists[3]!, proof }] }];
    }
    if (base === "Pair" || base === "Sigma") {
      const [left, right] = formals ?? xs.slice(-2).map((x) => x.replace(/^_ => /, ""));
      if (!left || !right || right.includes("=>")) reject(`dependent pair ${t}`);
      const tag = [...schema.keys()][0]!;
      const fields = [{ name: "fst", type: left }, { name: "snd", type: right }].map((f) => ({ ...f, proof: f.type.startsWith("{") }));
      if (schema.size !== 1 || !/^(Mk)?Tuple/.test(tag) || schema.get(tag)?.length !== fields.filter((f) => !f.proof).length) reject(`bad pair ${target}`);
      return [{ key: "Tuple", tag, fields }];
    }
    if (base === "Or") { base = "Either"; xs = ["&1", "&1", ...xs]; }
    const key = this.byName.get(base) ?? reject(`unknown source type ${base}`);
    const adt = this.source.book.tlds[key];
    if (adt?.$ !== "ADT") reject(`type family ${t}`);
    if (adt.c.length !== schema.size || xs.length !== adt.n) reject(`datatype shape ${t}`);
    const manifestEntry = this.manifestAdts.get(head);
    if (manifestEntry?.bendName && !this.matchesBendName(manifestEntry.bendName, t)) {
      reject(`manifest names ${manifestEntry.bendName} for ${target}, not ${t}`);
    }
    const tags = [...schema.keys()];
    if (manifestEntry?.bendConstructors) {
      for (let i = 0; i < adt.c.length; i++) {
        // Only ':' separates the book namespace. Http.Hit and Cache.Hit are distinct local names.
        const local = adt.c[i]!.k.split(":").at(-1)!;
        const claimed = manifestEntry.bendConstructors.get(tags[i]!);
        if (claimed !== local && claimed !== adt.c[i]!.k && claimed !== this.source.name(adt.c[i]!.k)) {
          reject(`manifest names wrong constructor ${claimed ?? "(missing)"} for ${tags[i]} in ${t} (expected ${local})`);
        }
      }
    } else {
      // What follows the name is the same for all of them, such as Nat in NilNat and ConNat. With
      // Foo and FooBar in Bend, FooBar and FooBar2 would otherwise pass for them.
      const endings = adt.c.map((c, i) => ["", "Mk", "Own"].map((s) => s + c.k.split(/[.:]/).at(-1)!)
        .filter((s) => tags[i]!.startsWith(s)).map((s) => tags[i]!.slice(s.length)));
      if (endings.length && !endings[0]!.some((e) => endings.every((xs) => xs.includes(e)))) reject(`wrong constructors ${tags.join(", ")} for ${t}`);
    }
    return adt.c.map((c, i) => {
      const tag = tags[i]!;
      const tel = this.source.signature(c.T);
      // A model describes the declaration, not whichever instantiation was
      // seen last. Keep quantity and value indices in their original slots.
      let next = 0;
      const bindings = new Map(tel.params.slice(0, adt.n).map((p, n) => {
        const arg = formals && /^(?:Data$|Type$|Kind\()/.test(p.type) ? formals[next++] : xs[n];
        return [p.name, arg ?? reject(`missing type argument of ${head}`)];
      }));
      if (formals && next !== formals.length) reject(`type parameter arity of ${head}`);
      const fields = specialize(tel, bindings).params.slice(adt.n);
      if (fields.filter(live).length !== schema.get(tag)!.length) reject(`wrong fields of ${tag}`);
      return { key: this.source.name(c.k), tag, fields };
    });
  }

  /** The value itself, and each field that it can have in it at any depth, as Bend declares them. */
  inside(t: string, bound: string[]): Field[] {
    const found = new Map<string, Field>();
    const visit = (field: Field, names: string[]) => {
      const type = unparen(this.normalize(field.type, names));
      const f = { ...field, type, proof: field.proof || type.startsWith("{") };
      const key = `${f.erased ?? false} ${type}`;
      if (found.has(key)) return;
      found.set(key, f);
      if (f.erased || f.proof || type.startsWith("@") || io(type) || ["U32", "Char", "F32", "Word"].includes(root(type))) return;
      const exists = /^&\w+:(.+?) -> (.+)$/.exec(type);
      for (const x of exists?.slice(1) ?? args(type)) visit({ name: "it", type: x.replace(/^\w+ => /, "") }, names);
      const adt = this.source.book.tlds[this.byName.get(root(type)) ?? ""];
      if (adt?.$ !== "ADT") return;
      for (const c of adt.c) {
        const { params } = this.source.signature(c.T);
        for (const x of params.slice(adt.n)) visit(x, params.map((p) => p.name));
      }
    };
    visit({ name: "it", type: t }, bound);
    return [...found.values()];
  }

  variant(t: string, tag: string): Variant {
    const target = this.byCtor.get(tag) ?? reject(`unknown constructor ${tag}`);
    const actual = this.byTarget.get(target);
    if (actual && root(actual) !== root(t)) {
      if (t.startsWith("Sigma<")) {
        const free = [...actual.matchAll(/\b([a-z]\w*)\b/g)].map((m) => m[1]!);
        if (this.normalize(actual, free).startsWith("Sigma<")) {
          return this.variants(t, target).find((v) => v.tag === tag) ?? reject(`not a ${t}: ${tag}`);
        }
      }
      const d = this.source.book.tlds[this.byName.get(t) ?? ""];
      const single = d?.$ === "ADT" && !d.n && d.c.length === 1 && d.c[0];
      const local = single ? single.k.split(/[.:]/).at(-1)! : undefined;
      if (single && ([this.label(t), `Mk${this.label(t)}`].includes(tag) || this.ctorBendName(target, tag) === local)) {
        return { key: this.source.name(single.k), tag, fields: this.source.signature(single.T).params };
      }
    }
    this.register(t, this.specs.dataParams?.has(target) ? this.target(t) : target);
    return this.variants(t, target).find((c) => c.tag === tag) ?? reject(`not a ${t}: ${tag}`);
  }
}
