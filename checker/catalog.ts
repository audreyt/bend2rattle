import { cover, type Definition, type Specs } from "./antt.ts";
import { type Signature, type Source, subst, type Term } from "./book.ts";
import { args, arrow, io, label, live, root, specialize, Types } from "./types.ts";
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

// Ops/calls inside unused (or erased-only) bindings of a Bend function body.
function bendDeadOps(
  source: Source,
  key: string,
  keyToSpecs: ReadonlyMap<string, Set<string>>,
): Set<string> {
  const out = new Set<string>();
  const visitedDefs = new Set<string>();
  const sigCache = new Map<string, boolean[]>();
  const erasedMask = (k: string): boolean[] => {
    let m = sigCache.get(k);
    if (!m) {
      const d = source.book.tlds[k];
      m = d?.$ === "Def" ? source.signature(d.T).params.map((p) => p.erased || p.proof) : [];
      sigCache.set(k, m);
    }
    return m;
  };
  function liveVars(node: unknown, outVars: Set<number>): void {
    if (!node || typeof node !== "object") return;
    const n = node as Record<string, unknown>;
    switch (n.$) {
      case "Var":
        if (typeof n.i === "number") outVars.add(n.i);
        return;
      case "Lam": {
        const inner = new Set<number>();
        liveVars(n.f, inner);
        if (typeof n.i === "number") inner.delete(n.i);
        for (const v of inner) outVars.add(v);
        return;
      }
      case "Let": {
        const ids = n.i as number[];
        const vals = n.v as unknown[];
        const inner = new Set<number>();
        liveVars(n.f, inner);
        for (let j = ids.length - 1; j >= 0; j--) {
          if (inner.has(ids[j]!)) {
            inner.delete(ids[j]!);
            liveVars(vals[j], inner);
          }
        }
        for (const v of inner) outVars.add(v);
        return;
      }
      case "App": {
        const xs: unknown[] = [];
        let h: Record<string, unknown> = n;
        while (h.$ === "App") { xs.unshift(h.x); h = h.f as Record<string, unknown>; }
        if (h.$ === "Ref" && typeof h.k === "string") {
          const mask = erasedMask(h.k);
          xs.forEach((x, idx) => { if (!mask[idx]) liveVars(x, outVars); });
        } else {
          liveVars(h, outVars);
          xs.forEach((x) => liveVars(x, outVars));
        }
        return;
      }
      default:
        for (const [k, v] of Object.entries(n)) if (k !== "$" && k !== "T") liveVars(v, outVars);
    }
  }
  function ignoresAllBinders(node: unknown): boolean {
    if (!node || typeof node !== "object") return false;
    const n = node as Record<string, unknown>;
    if (n.$ === "Lam") {
      const inner = new Set<number>();
      liveVars(n.f, inner);
      return !inner.has(n.i as number) && (n.f as Record<string, unknown>)?.$ !== "Lam" ? true
        : !inner.has(n.i as number) && ignoresAllBinders(n.f);
    }
    if (n.$ === "Mat") return ignoresAllBinders(n.h) && ((n.m as Record<string, unknown>)?.$ === "Efq" || ignoresAllBinders(n.m));
    if (n.$ === "Use") return ignoresAllBinders(n.f);
    return false;
  }
  function walk(node: unknown, inDead: boolean): void {
    if (!node || typeof node !== "object") return;
    const n = node as Record<string, unknown>;
    if (inDead) {
      if (n.$ === "Ref" && typeof n.k === "string") {
        const k = n.k;
        if (k === "Nat.add" || k === "Nat.double" || k === "Nat.Succ") out.add("+");
        else if (k === "Nat.mul" || k === "Nat.square") out.add("*");
        const specs = keyToSpecs.get(k);
        if (specs) for (const s of specs) out.add(s);
        else if (!visitedDefs.has(k)) {
          visitedDefs.add(k);
          const d = source.book.tlds[k];
          if (d?.$ === "Def" && d.v) walk(JSON.parse(source.bend.term_key(source.bend.term_lower(d.v))), true);
        }
        return;
      }
      if (n.$ === "Ctr" && (n.k === "Succ" || n.k === "Nat.Succ")) out.add("+");
    }
    if (n.$ === "Let") {
      const ids = n.i as number[];
      const vals = n.v as unknown[];
      const used = new Set<number>();
      liveVars(n.f, used);
      const deadFlags = new Array<boolean>(ids.length).fill(false);
      for (let j = ids.length - 1; j >= 0; j--) {
        if (inDead || !used.has(ids[j]!)) deadFlags[j] = true;
        else { used.delete(ids[j]!); liveVars(vals[j], used); }
      }
      for (let j = 0; j < ids.length; j++) walk(vals[j], deadFlags[j]!);
      walk(n.f, inDead);
      return;
    }
    if (n.$ === "App") {
      const f = n.f as Record<string, unknown>;
      const deadArg = inDead || ignoresAllBinders(f);
      walk(f, inDead);
      walk(n.x, deadArg);
      return;
    }
    for (const [k, v] of Object.entries(n)) if (k !== "$" && k !== "T") walk(v, inDead);
  }
  const d = source.book.tlds[key];
  if (d?.$ === "Def" && d.v) {
    visitedDefs.add(key);
    walk(JSON.parse(source.bend.term_key(source.bend.term_lower(d.v))), false);
  }
  return out;
}

export class Catalog extends Types {
  readonly models = new Map<string, Model>();
  readonly functions = new Map<string, Function>();
  readonly deadOps = new Map<string, Set<string>>();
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
    super(source, specs, targets.adts);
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
      this.arguments.set(this.label(t), t);
      args(t).forEach(collect);
    };
    // Type arguments nested inside other specializations need not occur
    // verbatim in a kernel signature. Recover them from the data declarations.
    this.arguments.set("Text", "String");
    this.arguments.set("Bool", "Bool");
    this.arguments.set("Unit", "Unit");
    for (const [name, bendName] of this.adtBend) {
      if (this.byName.has(`K.${bendName}`)) this.arguments.set(name, `K.${bendName}`);
      else if (this.byName.has(`L.${bendName}`)) this.arguments.set(name, `L.${bendName}`);
      else if (this.byName.has(bendName)) this.arguments.set(name, bendName);
    }
    for (const [name, cs] of this.data) {
      const field = (k: string, suffix: string) => k === "ℕ" && ["Nat", "Char", "U32"].includes(suffix) ? suffix : this.arguments.get(k);
      const some = [...cs].find(([c]) => c.startsWith("Some"))?.[1];
      if (name.startsWith("Maybe") && some?.length === 1) {
        const t = field(some[0]!, name.slice(5));
        if (t) this.arguments.set(name, `Maybe<&2, ${t}>`);
      }
      const cons = [...cs].find(([c]) => c.startsWith("Con"))?.[1];
      if (name.startsWith("List") && cons?.length === 2 && cons[1] === name) {
        const t = field(cons[0]!, name.slice(4));
        if (t) this.arguments.set(name, `List<&1, ${t}>`);
      }
      const pair = [...cs].find(([c]) => c.startsWith("Tuple"))?.[1];
      if (name.startsWith("Pair") && pair?.length === 2) {
        const left = field(pair[0]!, name.slice(4, -pair[1]!.length));
        const right = left && field(pair[1]!, name.slice(4 + this.label(left).length));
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
      const result = [...this.functions.values()].map((g) => io(g.result) ?? g.result).find((t) => t && this.label(t) === m[2]);
      const target = def.types.at(-2);
      if (!f || !answer || !result || !target?.startsWith("Frames") || def.types.length !== f.def.types.length + 1) continue;
      this.functions.set(name, { ...f, def, frame: { answer, result, target } });
      this.generated.delete(name);
    }
    targets.check(specs.data, specs.defs);
    for (const [name, fn] of this.functions) {
      const rustSig = targets.signatures.get(name);
      if (!rustSig) continue;
      try {
        this.checkFunctionRustTypes(name, fn, rustSig, targets.models, targets.adtFields);
      } catch (e) { this.errors.push({ name, reason: message(e) }); }
    }
    this.checkAdtRustFields(targets.models, targets.adtFields);
    const keyToSpecs = new Map<string, Set<string>>();
    for (const [specName, fn] of this.functions) {
      const set = keyToSpecs.get(fn.key) ?? new Set<string>();
      set.add(specName);
      keyToSpecs.set(fn.key, set);
    }
    const crateBendDead = new Set<string>();
    const perKeyDead = new Map<string, Set<string>>();
    for (const fn of this.functions.values()) {
      if (perKeyDead.has(fn.key)) continue;
      const ops = bendDeadOps(source, fn.key, keyToSpecs);
      perKeyDead.set(fn.key, ops);
      for (const op of ops) crateBendDead.add(op);
    }
    for (const [specName, rustOps] of targets.letOps) {
      const fn = this.functions.get(specName);
      const bendOps = fn ? perKeyDead.get(fn.key) : crateBendDead;
      if (!bendOps?.size) continue;
      const both = new Set([...rustOps].filter((op) => bendOps.has(op)));
      if (both.size) this.deadOps.set(specName, both);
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

  private checkRustBendType(rustType: string, bendType: string, anttType: string, models: ReadonlyMap<string, string>, bound: string[], where: string) {
    const norm = this.normalize(bendType, bound);
    const expected = norm === "Nat" ? "u64" : norm === "U32" || norm === "Char" ? "u32"
      : norm === "Bool" ? "bool" : norm === "F32" ? "MaybeNan<f32>" : undefined;
    if (expected) {
      if (rustType !== expected) reject(`Rust type ${rustType} does not match Bend ${norm} (expected ${expected}) in ${where}`);
      return;
    }
    if (anttType === "ℕ") reject(`Rust type ${rustType} does not match Bend ${norm} in ${where}`);
    if (anttType === "Bool") {
      if (rustType !== "bool") reject(`Rust type ${rustType} does not match Bool in ${where}`);
      return;
    }
    if (anttType === "b2r_float.Float") {
      if (rustType !== "MaybeNan<f32>") reject(`Rust type ${rustType} does not match F32 in ${where}`);
      return;
    }
    if (models.get(rustType) !== anttType) reject(`Rust type ${rustType} does not model ${anttType} in ${where}`);
  }

  private checkFunctionRustTypes(
    name: string,
    fn: Function,
    rustSig: { params: string[]; ret: string },
    models: ReadonlyMap<string, string>,
    adtFields: ReadonlyMap<string, ReadonlyMap<string, string[]>>,
  ) {
    const bound = fn.params.map((p) => p.name);
    const liveParams = fn.params.filter((p) => live(p) && !fn.fixed.has(p.name));
    const expectedLen = liveParams.length + (fn.frame ? 1 : 0);
    if (rustSig.params.length !== expectedLen) reject(`wrong Rust parameter count for ${name}`);
    for (let i = 0; i < liveParams.length; i++) {
      this.checkRustBendType(rustSig.params[i]!, liveParams[i]!.type, fn.def.types[i]!, models, bound, name);
    }
    if (fn.frame) {
      const frameAntt = fn.def.types.at(-2)!;
      if (models.get(rustSig.params.at(-1)!) !== frameAntt) reject(`Rust frame type ${rustSig.params.at(-1)} does not model ${frameAntt} in ${name}`);
    }
    const retAntt = fn.def.types.at(-1)!;
    if (this.data.has(retAntt) && this.isStep(retAntt)) {
      if (models.get(rustSig.ret) !== retAntt) reject(`Rust return type ${rustSig.ret} does not model ${retAntt} in ${name}`);
      const emitted = [...this.data.get(retAntt)!][0];
      const rustFields = emitted && adtFields.get(retAntt)?.get(emitted[0]);
      if (emitted && emitted[1].length === 1 && rustFields?.length === 1) {
        const unwrapIo = (t: string) => io(t) ?? (root(t) === "IO.OP" ? args(t)[0] : undefined);
        const answerBend = fn.frame ? fn.frame.result : (unwrapIo(fn.result) ?? fn.result);
        this.checkRustBendType(rustFields[0]!, answerBend, emitted[1][0]!, models, bound, `${retAntt}.${emitted[0]}`);
      }
    } else {
      const retBend = fn.frame ? fn.frame.result : fn.result;
      this.checkRustBendType(rustSig.ret, retBend, retAntt, models, bound, name);
    }
  }

  private checkAdtRustFields(models: ReadonlyMap<string, string>, adtFields: ReadonlyMap<string, ReadonlyMap<string, string[]>>) {
    const queue: [string, string][] = [...this.byTarget.entries()];
    const visited = new Set<string>();
    while (queue.length) {
      const [anttName, bendType] = queue.shift()!;
      if (visited.has(anttName)) continue;
      visited.add(anttName);
      const rustByTag = adtFields.get(anttName);
      const schema = this.data.get(anttName);
      if (!rustByTag || !schema) continue;
      const base = root(bendType);
      if (this.isStep(anttName) || anttName.startsWith("Frames") || anttName.startsWith("Fn") ||
          anttName === "Hidden" || base === "Word" || base === "Set" || base.startsWith("@") || io(bendType)) continue;
      let vs;
      try { vs = this.variants(bendType, anttName); } catch { continue; }
      for (const v of vs) {
        const rustFields = rustByTag.get(v.tag);
        const anttFields = schema.get(v.tag);
        if (!rustFields || !anttFields) continue;
        const liveFields = v.fields.filter((f) => !f.erased && !f.proof);
        if (liveFields.length !== rustFields.length) continue;
        const bound = v.fields.map((f) => f.name);
        for (let i = 0; i < liveFields.length; i++) {
          const ft = subst(liveFields[i]!.type, new Map());
          const anttField = anttFields[i]!;
          const isAdt = this.data.has(anttField) && !["ℕ", "Bool", "b2r_float.Float"].includes(anttField);
          try {
            if (isAdt) {
              if (models.get(rustFields[i]!) !== anttField) {
                reject(`Rust type ${rustFields[i]} does not model ${anttField} in ${anttName}.${v.tag}`);
              }
            } else {
              this.checkRustBendType(rustFields[i]!, ft, anttField, models, bound, `${anttName}.${v.tag}`);
            }
          } catch (e) { this.errors.push({ name: anttName, reason: message(e) }); }
          if (isAdt && !visited.has(anttField)) {
            queue.push([anttField, ft]);
          }
        }
      }
    }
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
            return x && (this.label(this.source.show(x)) === suffix[j] ||
              (suffix[j] === "Fn0" && x.$ === "All" && x.B.$ === "Eql"));
          }));
          const renamed = this.adtBend.get(want);
          if (want === "Hidden" && this.data.get("Hidden")?.has("HiddenHandle")) {
            const q = sig.params.find((v) => v.type === "Quant");
            if (q) fixed.set(q.name, "&1");
          } else if (args) {
            sig.params.forEach((v, n) => { if ((typeLevel(v.type) || v.type === "Quant") && args[n]) fixed.set(v.name, this.source.argument(args[n]!)); });
          } else if (this.byName.has(want)) fixed.set(p.name, want);
          else if (this.byName.has(`K.${want}`)) fixed.set(p.name, `K.${want}`);
          else if (this.byName.has(`L.${want}`)) fixed.set(p.name, `L.${want}`);
          else if (renamed && this.byName.has(renamed)) fixed.set(p.name, renamed);
          else if (renamed && this.byName.has(`K.${renamed}`)) fixed.set(p.name, `K.${renamed}`);
          else if (renamed && this.byName.has(`L.${renamed}`)) fixed.set(p.name, `L.${renamed}`);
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
