import { cover, type Definition, type Specs } from "./antt.ts";
import { type Signature, type Source, type Term } from "./book.ts";
import { args, arrow, io, label, live, specialize, Types } from "./types.ts";
import { model, type Model } from "./words.ts";
import type { links } from "./contracts.ts";
import { reject } from "./source.ts";

export type Function = Signature & {
  frame?: { answer: string; result: string; target: string };
  def: Definition; key: string; callee: string; prefix: string[]; fixed: Map<string, string>;
};
export type Problem = { name: string; reason: string };
export const message = (e: unknown) => e instanceof Error ? e.message : String(e);
export const typeLevel = (t: string) => /^(Data$|Type$|Kind\()/.test(t);
const simple = (name: string) => name.replace(/^[KL]:|^(?:\.\.\/)+|^0x[0-9a-f]+\//, "");
const stem = (name: string) => simple(name).replace(/\W/g, "_");
const matches = (key: string, name: string) => {
  const plain = stem(key);
  return [plain, `k_${plain}`].some((s) => name === s || (name.startsWith(s + "_") && /^\d+$/.test(name.slice(s.length + 1))));
};

// Closed type arguments are evidence in the original calls. Never paste
// terms from a manifest into a law.
function calls(source: Source, callers: Map<string, Set<string>>) {
  const found = new Map<string, Term[][]>();
  let caller: string | undefined;
  function reference(key: string) {
    if (!caller) return;
    const users = callers.get(key) ?? new Set<string>();
    users.add(caller);
    callers.set(key, users);
  }
  function visit(node: unknown): void {
    if (!node || typeof node !== "object") return;
    if ("$" in node && node.$ === "Ref" && "k" in node && typeof node.k === "string") {
      reference(node.k);
      return;
    }
    if ("$" in node && node.$ === "App") {
      const xs: Term[] = [];
      let h = node as Term;
      while (h.$ === "App") { xs.unshift(h.x); h = h.f; }
      if (h.$ === "Ref") {
        reference(h.k);
        const rows = found.get(h.k) ?? [];
        rows.push(xs);
        found.set(h.k, rows);
      } else visit(h);
      xs.forEach(visit);
    } else Object.values(node).forEach(visit);
  }
  for (const [key, d] of Object.entries(source.book.tlds)) {
    if (!/^[KL]:/.test(key) || d.$ !== "Def") continue;
    // A law shows type arguments too, but it proves nothing about what it calls.
    const law = key.startsWith("L:") && d.l;
    caller = law ? undefined : key;
    const term = law ? d.T : d.v;
    if (term) visit(JSON.parse(source.bend.term_key(source.bend.term_lower(term))));
  }
  return found;
}

export class Catalog extends Types {
  readonly models = new Map<string, Model>();
  readonly functions = new Map<string, Function>();
  readonly errors: Problem[] = [];
  readonly outside: Problem[] = [];
  readonly callers = new Map<string, Set<string>>();
  readonly omitted = new Map<string, boolean>();
  readonly generated = new Map<string, string>();
  readonly instances = new Map<string, string[]>();
  readonly calls;
  private readonly arguments = new Map<string, string>();
  readonly effects = new Map<string, string>();
  constructor(source: Source, specs: Specs, targets: ReturnType<typeof links>) {
    super(source, specs);
    for (const [tag, action] of targets.effects) {
      const key = source.book.tlds[`K:${action}`] ? `K:${action}` : action;
      const d = source.book.tlds[key];
      if (d?.$ !== "Def" || !d.i || !key.includes(":") || !this.byCtor.get(tag)?.startsWith("Step")) reject(`invalid foreign action ${tag}`);
      this.effects.set(tag, key);
    }
    this.calls = calls(source, this.callers);
    const shared = specs.data.get("Cells");
    if (shared?.has("NoCells") && shared.has("MoreCells") &&
        targets.rows.some((row) => row.antt_name.endsWith("_with_cells") && specs.defs.get(row.antt_name)?.types.includes("Cells"))) {
      this.outside.push({ name: "cells", reason: "the runtime shares array writes; Bend's Array.fork computes two copies" });
    }
    const collect = (t: string) => {
      if (!t || t.startsWith("@") || t.startsWith("{") || t.startsWith("&")) return;
      this.arguments.set(label(t), t);
      args(t).forEach(collect);
    };
    // Type arguments nested inside other specializations need not occur
    // verbatim in a kernel signature. Recover them from the data declarations.
    this.arguments.set("Text", "String");
    this.arguments.set("Bool", "Bool");
    this.arguments.set("Unit", "Unit");
    for (const [name, cs] of this.data) {
      const field = (k: string, suffix: string) => k === "ℕ" && ["Nat", "Char", "U32"].includes(suffix) ? suffix : this.arguments.get(k);
      const some = [...cs].find(([c]) => c.startsWith("Some"))?.[1];
      if (name.startsWith("Maybe") && some?.length === 1) {
        const t = field(some[0]!, name.slice(5));
        if (t) this.arguments.set(name, `Maybe<&2, ${t}>`);
      }
      const pair = [...cs].find(([c]) => c.startsWith("Tuple"))?.[1];
      if (name.startsWith("Pair") && pair?.length === 2) {
        const left = field(pair[0]!, name.slice(4, -pair[1]!.length));
        const right = left && field(pair[1]!, name.slice(4 + label(left).length));
        if (left && right) this.arguments.set(name, `Pair(${left}, ${right})`);
      }
    }
    const required = new Set<string>();
    for (const [key, d] of Object.entries(source.book.tlds)) {
      if (!key.startsWith("K:") || d.$ !== "Def" || d.i || !d.v || d.x) continue;
      const sig = source.signature(d.T);
      if (typeLevel(sig.result) || sig.result.startsWith("{")) continue;
      collect(sig.result);
      for (const p of sig.params) if (live(p)) collect(p.type);
      required.add(key);
    }
    for (const table of Object.values(source.book.tmps)) for (const [args, key] of table) {
      this.instances.set(key, args.split("\n").map((a) => `~(${source.show(JSON.parse(a))})`));
    }
    for (const row of targets.rows) {
      const def = specs.defs.get(row.antt_name)!;
      try {
        cover(this.data, def.types.slice(0, -1), def.clauses.map((c) => c.patterns), def.name);
        const decl = source.engine.base.tlds[row.bend_name];
        if (decl?.$ === "Def" && !decl.v && !source.book.tlds[`K:${row.bend_name}`] &&
            /^(?:F32\.(?:show|read)|Array\.atomic\.\w+)$/.test(row.bend_name) && matches(row.bend_name, def.name)) {
          this.outside.push({ name: row.bend_name, reason: "Base only declares it; the implementation is in src/runtime.bend" });
          continue;
        }
        const fn = this.resolve(row.bend_name, def);
        if (!fn) { this.generated.set(def.name, row.bend_name); continue; }
        required.delete(fn.key);
        this.functions.set(def.name, fn);
      } catch (e) { this.errors.push({ name: def.name, reason: message(e) }); }
    }
    for (const [name, d] of specs.defs) {
      if (this.functions.has(name)) continue;
      const m = model(d);
      if (m) this.models.set(name, m);
    }
    for (const [name, sourceName] of this.generated) {
      const m = /^(.*)\.into\.(\w+)(?: \d+)?$/.exec(sourceName);
      if (!m) continue;
      const f = [...this.functions.values()].find((fn) => simple(fn.key) === m[1]);
      const def = specs.defs.get(name)!;
      const answer = f && (io(f.result) ?? f.result);
      const result = [...this.functions.values()].map((g) => io(g.result) ?? g.result).find((t) => t && label(t) === m[2]);
      const target = def.types.at(-2);
      if (!f || !answer || !result || !target?.startsWith("Frames") || def.types.length !== f.def.types.length + 1) continue;
      this.functions.set(name, { ...f, def, frame: { answer, result, target } });
      this.generated.delete(name);
    }
    for (const key of required) {
      const sig = source.signature(source.book.tlds[key]!.T);
      const generic = sig.params.some((p) => typeLevel(p.type) || p.type === "Quant");
      const names = sig.params.map((p) => p.name);
      const takesCode = () => sig.params.some((p) => this.inside(p.type, names).some((f) => f.type.startsWith("@") || io(f.type)));
      if (generic || takesCode() || this.normalize(sig.result, names).startsWith("@")) {
        this.omitted.set(key, generic);
      } else this.errors.push({ name: source.name(key), reason: "no matching definition" });
    }
  }

  /** Whether a datatype holds the steps of an IO program. A kernel can have a Step of its own. */
  isStep(target: string): boolean {
    return target.startsWith("Step") && !![...this.data.get(target)!.keys()][0]?.startsWith("Emit");
  }

  private resolve(name: string, def: Definition): Function | undefined {
    const book = this.source.book;
    const base = name.replace(/ \d+$/, "");
    const beside = book.tlds[`L:${name}`];
    if (beside && !(beside.$ === "Def" && beside.l) && book.tlds[`K:${name}`]) reject(`the kernel and LAWS.bend both define ${name}`);
    const keys = [`K:${name}`, name, ...Object.keys(book.tlds).filter((k) => k.includes(":") && simple(k) === name)];
    let key = keys.find((k) => book.tlds[k]?.$ === "Def");
    const fixed = new Map<string, string>();
    if (!key) {
      // A suffix on an instance records the type parameters but not quantities.
      for (let cut = base.lastIndexOf("."); cut > 0; cut = base.lastIndexOf(".", cut - 1)) {
        const head = base.slice(0, cut);
        const k = [`K:${head}`, `L:${head}`, head].find((x) => book.tlds[x]?.$ === "Def");
        if (!k) continue;
        const sig = this.source.signature(book.tlds[k]!.T);
        const types = sig.params.filter((p) => typeLevel(p.type));
        if (!types.length) continue;
        const suffix = base.slice(cut + 1).split(".");
        if (types.length !== suffix.length) continue;
        for (const [i, p] of types.entries()) {
          const want = suffix[i]!;
          const args = this.calls.get(k)?.find((xs) => types.every((t, j) => {
            const x = xs[sig.params.indexOf(t)];
            return x && (label(this.source.show(x)) === suffix[j] ||
              (suffix[j] === "Fn0" && x.$ === "All" && x.B.$ === "Eql"));
          }));
          if (want === "Hidden" && this.data.get("Hidden")?.has("HiddenHandle")) {
            const q = sig.params.find((v) => v.type === "Quant");
            if (q) fixed.set(q.name, "&1");
          } else if (args) {
            sig.params.forEach((v, n) => { if ((typeLevel(v.type) || v.type === "Quant") && args[n]) fixed.set(v.name, this.source.argument(args[n]!)); });
          } else if (this.byName.has(want)) fixed.set(p.name, want);
          else if (this.byName.has(`K.${want}`)) fixed.set(p.name, `K.${want}`);
          else if (this.byName.has(`L.${want}`)) fixed.set(p.name, `L.${want}`);
          else fixed.set(p.name, this.arguments.get(want) ?? reject(`unknown instance argument ${want}`));
        }
        for (const p of sig.params) if (p.type === "Quant" && !fixed.has(p.name)) fixed.set(p.name, "&2");
        key = k;
        break;
      }
    }
    if (!matches(base, def.name)) reject(`misnamed specification ${name}`);
    if (!key) return;
    const d = book.tlds[key];
    if (d?.$ !== "Def" || !d.v || d.x) reject(`no checked body for ${key}`);
    const sig = specialize(this.source.signature(d.T), fixed);
    if (sig.params.filter(live).length + 1 > def.types.length) {
      const uses = this.calls.get(key) ?? [];
      for (const [i, p] of sig.params.entries()) {
        const arg = uses[0]?.[i];
        if (!p.type.startsWith("@") || arg?.$ !== "Ref") continue;
        if (uses.every((xs) => xs[i]?.$ === "Ref" && xs[i].k === arg.k)) fixed.set(p.name, this.source.name(arg.k));
      }
    }
    if (sig.params.filter(live).length + 1 < def.types.length) {
      const alias = this.normalize(sig.result, sig.params.map((p) => p.name));
      if (alias.startsWith("@")) {
        const { inputs, result } = arrow(alias);
        for (const type of inputs) sig.params.push({ name: `arg${sig.params.length}`, type, proof: false, erased: false });
        sig.result = result;
      }
    }
    const params = sig.params.filter((p) => live(p) && !fixed.has(p.name));
    if (params.length + 1 !== def.types.length) reject(`arity of ${key}`);
    params.forEach((p, i) => this.register(p.type, def.types[i]!));
    const ret = def.types.at(-1)!;
    const answer = io(sig.result);
    const step = this.data.get(ret);
    const emitted = step && [...step][0];
    if (step && this.isStep(ret) && emitted?.[1].length === 1) {
      this.register(answer ?? sig.result, emitted[1][0]!);
    } else {
      if (answer) reject(`expected a step for ${key}`);
      this.register(sig.result, ret);
    }
    return { ...sig, def, key, fixed, callee: this.source.name(key.replace(/~\d+$/, "")), prefix: this.instances.get(key) ?? [] };
  }
}
