import type { Data, Specs } from "./antt.ts";
import { subst, type Source, type Signature, type Param } from "./book.ts";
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
export const live = (p: Param) => !p.proof && !p.erased;
export function specialize(sig: Signature, fixes: ReadonlyMap<string, string>): Signature {
  const nested = new Map([...fixes].map(([k, v]) => [k, v.startsWith("@") ? `(${v})` : v]));
  const resolve = (t: string) => fixes.get(t) ?? subst(t, nested);
  return { params: sig.params.map((p) => ({ ...p, type: resolve(p.type) })), result: resolve(sig.result) };
}
export function label(type: string): string {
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

export class Types {
  readonly byName = new Map<string, string>();
  readonly byTarget = new Map<string, string>();
  readonly byCtor = new Map<string, string>();
  readonly data: Data;
  constructor(readonly source: Source, readonly specs: Specs) {
    this.data = specs.data;
    for (const k of Object.keys(source.book.tlds)) this.byName.set(source.name(k), k);
    for (const [t, ctors] of this.data) for (const tag of ctors.keys()) this.byCtor.set(tag, t);
  }

  normalize(t: string, bound: string[]): string {
    const name = this.byName.get(root(t));
    const d = name && this.source.book.tlds[name];
    if (!d || d.$ !== "Def" || !d.v || !name || !/^[KL]:/.test(name) || d.u) return t;
    return this.source.normalize(t, bound);
  }

  // A tag is redundant only if Bend computes which of the arms it is.
  choice(t: string, tag: string, bound: string[]) {
    const normalized = this.normalize(t, bound);
    if (normalized === t || tag === "true" || tag === "false" || tag === "suc" || tag === "zero") return;
    const target = this.byCtor.get(tag);
    if (!target || (target.replace(/\d+$/, "") !== root(t).replace(/^[KL]\./, "") && root(this.byTarget.get(target) ?? "") !== root(t))) return;
    const fields = this.data.get(target)!;
    const choice = target + label(normalized);
    if (fields.get(choice)?.length === 1) return { choice, normalized };
    const d = this.source.book.tlds[this.byName.get(normalized) ?? ""];
    if (d?.$ === "ADT" && !d.n && d.c.length === 1) {
      const decl = d.c[0]!;
      const local = decl.k.split(/[.:]/).at(-1)!;
      const direct = [...fields.keys()].find((k) => k === local || k === `Mk${local}`);
      if (direct && fields.get(direct)?.length === decl.n) return { choice: direct, normalized, direct: true };
    }
    if (!normalized.startsWith("Sigma<")) reject(`indeterminate choice ${t} as ${normalized}`);
  }

  register(t: string, target: string) {
    if (t === "Nat" || t === "U32" || t === "Char" || t === "Bool" || t === "F32") {
      const repr = t === "Bool" ? "Bool" : t === "F32" ? "b2r_float.Float" : "ℕ";
      if (target !== repr) reject(`type mismatch ${t} vs ${target}`);
      return;
    }
    if (!this.data.has(target)) reject(`unknown target type ${target} for ${t}`);
    const old = this.byTarget.get(target);
    if (old && root(old) !== root(t) && ![old, t].includes("Set")) reject(`conflicting types for ${target}: ${old} and ${t}`);
    this.byTarget.set(target, t);
  }

  target(t: string) {
    if (["Nat", "U32", "Char"].includes(t)) return "ℕ";
    if (t === "F32") return "b2r_float.Float";
    for (const [name, ty] of this.byTarget) if (ty === t) return name;
    return label(t);
  }

  // Constructor order and field types come from Bend, not the manifest.
  variants(t: string, target = this.target(t)): Variant[] {
    if (t === "Nat") return [{ key: "Zero", tag: "zero", fields: [] }, { key: "Succ", tag: "suc", fields: [{ name: "p", type: "Nat" }] }];
    if (t === "Bool") return [{ key: "True", tag: "true", fields: [] }, { key: "False", tag: "false", fields: [] }];
    const schema = this.data.get(target) ?? reject(`no datatype ${target} for ${t}`);
    let base = root(t);
    let xs = args(t);
    if (base === "Set") { base = "Map"; xs = ["&2", "Unit"]; }
    if (base === "Word") {
      const width = xs[0]!.replace(/^\((.*)\)$/, "$1");
      const tail = width.startsWith("1n+") ? width.slice(3) : /^\d+n$/.test(width) ? `${Number(width.slice(0, -1)) - 1}n` : reject(`open width ${width}`);
      if (schema.size !== 2 || schema.get("WNil")?.length !== 0 || schema.get("WCon")?.join() !== "Bool,Word") reject("invalid Word representation");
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
      const [left, right] = xs.slice(-2).map((x) => x.replace(/^_ => /, ""));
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
    const tags = [...schema.keys()];
    // What follows the name is the same for all of them, such as Nat in NilNat and ConNat. With
    // Foo and FooBar in Bend, FooBar and FooBar2 would otherwise pass for them.
    const endings = adt.c.map((c, i) => ["", "Mk", "Own"].map((s) => s + c.k.split(/[.:]/).at(-1)!)
      .filter((s) => tags[i]!.startsWith(s)).map((s) => tags[i]!.slice(s.length)));
    if (endings.length && !endings[0]!.some((e) => endings.every((xs) => xs.includes(e)))) reject(`wrong constructors ${tags.join(", ")} for ${t}`);
    return adt.c.map((c, i) => {
      const tag = tags[i]!;
      const tel = this.source.signature(c.T);
      const bindings = new Map(tel.params.slice(0, adt.n).map((p, n) => [p.name, xs[n]!]));
      const fields = specialize(tel, bindings).params.slice(adt.n);
      if (fields.filter(live).length !== schema.get(tag)!.length) reject(`wrong fields of ${tag}`);
      return { key: this.source.name(c.k), tag, fields };
    });
  }

  /** The value itself, and each field that it can have in it at any depth, as Bend declares them. */
  inside(t: string, bound: string[]): Field[] {
    const found = new Map<string, Field>();
    const visit = (field: Field, names: string[]) => {
      const type = this.normalize(field.type, names);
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
      if (t.startsWith("Sigma<") && this.normalize(actual, []) === t) {
        return this.variants(t, target).find((v) => v.tag === tag) ?? reject(`not a ${t}: ${tag}`);
      }
      const d = this.source.book.tlds[this.byName.get(t) ?? ""];
      const single = d?.$ === "ADT" && !d.n && d.c.length === 1 && d.c[0];
      if (single && [label(t), `Mk${label(t)}`].includes(tag)) {
        return { key: this.source.name(single.k), tag, fields: this.source.signature(single.T).params };
      }
    }
    this.register(t, target);
    return this.variants(t, target).find((c) => c.tag === tag) ?? reject(`not a ${t}: ${tag}`);
  }
}
