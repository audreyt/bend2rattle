import { typeLevel, type Catalog, type Function as CheckedFunction } from "../catalog.ts";
import type { Source } from "../book.ts";
import { io, live } from "../types.ts";
import { FallbackReason } from "./spec_common.ts";
import type { BT } from "./law_transport.ts";

type Call = Extract<BT, { tag: "BCall" }>;

function importKey(source: Source, name: string) {
  const dot = name.indexOf(".");
  if (dot < 1) return;
  const alias = name.slice(0, dot);
  const ns = source.lawImport(alias);
  if (!ns || ns === "K" || ns === "L") return;
  return { alias, key: `${ns}:${name.slice(dot + 1)}` };
}

// Only an actual source telescope can distinguish an erased type argument
// from a run-time identifier. Never infer this split from the target arity.
export function staticPrefix(source: Source, name: string) {
  const ref = importKey(source, name);
  const decl = ref && source.book.tlds[ref.key];
  if (decl?.$ !== "Def") return [];
  const prefix: { template: boolean; quantity: boolean }[] = [];
  for (const p of source.signature(decl.T).params) {
    if (p.type !== "Quant" && !typeLevel(p.type)) break;
    prefix.push({ template: prefix.length < decl.x, quantity: p.type === "Quant" });
  }
  return prefix;
}

function operation(fn: CheckedFunction, values: readonly string[]) {
  if (fn.typeParamOf || io(fn.result) || fn.result.startsWith("@")) return;
  const expected = [...fn.prefix];
  const vars: string[] = [];
  for (const p of fn.params) {
    if (live(p)) {
      if (fn.fixed.has(p.name) || p.type.startsWith("@")) return;
      vars.push(`v${vars.length}`);
    } else {
      const fixed = fn.fixed.get(p.name);
      if (!fixed || vars.length || (p.type !== "Quant" && !typeLevel(p.type))) return;
      expected.push(fixed);
    }
  }
  if (!vars.length || expected.length !== values.length || expected.some((v, i) => v !== values[i])) return;
  if (!values.length) return fn.callee;
  return `${vars.join(" => ")} => ${fn.callee}(${[...expected, ...vars].join(", ")})`;
}

// Index by the source declaration, not the flattened Rattle spelling. Distinct
// imported definitions must remain distinct operations even if both compute
// the same result. Bend checks the concrete application at real_ops().
export class LawImports {
  readonly targets = new Map<string, { readonly bendKey: string; readonly realExpr: string }>();
  readonly calls = new Map<string, string>();
  private readonly byKey = new Map<string, CheckedFunction[]>();
  private readonly aliases = new Map<string, string>();

  constructor(private readonly catalog: Catalog) {
    for (const fn of catalog.functions.values()) {
      const group = this.byKey.get(fn.key) ?? [];
      group.push(fn);
      this.byKey.set(fn.key, group);
    }
  }

  // The law spells the import M.Item; the copied proof may call it ops.Item.
  // Keep those spellings separate, including inside List and Maybe.
  note(alias: string): boolean {
    const source = this.catalog.source;
    const ns = source.lawImport(alias);
    if (!ns || ns === "K" || ns === "L") return false;
    const local = Object.keys(source.aliases).find(a => source.aliases[a] === ns);
    if (!local) return false;
    this.aliases.set(alias, local);
    return true;
  }

  // Rename the kernel and the imports in one pass. LAWS.bend may call another
  // module K, and a second pass would take the renamed kernel for that module.
  qualify(text: string, kernel?: string): string {
    return text.replace(/(?<![\w.])(\w+)\./g, (prefix, alias: string) =>
      this.aliases.has(alias) ? `${this.aliases.get(alias)}.` : alias === kernel ? "K." : prefix);
  }

  spelling(text: string, kernel: string): string {
    return text.replace(/(?<![\w.])(\w+)\./g, (prefix, local: string) => {
      if (local === "K") return `${kernel}.`;
      const pair = [...this.aliases].find(([, name]) => name === local);
      return pair ? `${pair[0]}.` : prefix;
    });
  }

  data(target: string) {
    const type = this.catalog.byTarget.get(target);
    if (!type || type.startsWith("K.") || type.startsWith("L.")) return;
    const key = this.catalog.byName.get(type);
    if (!key?.includes(":")) return;
    const decl = this.catalog.source.book.tlds[key];
    if (decl?.$ !== "ADT" || decl.n) return;
    const variants = this.catalog.variants(type, target);
    if (variants.some(v => v.fields.some(p => p.erased || p.proof))) {
      throw new FallbackReason(`erased field in imported ${type}`);
    }
    return { type, variants };
  }

  resolve(call: Call): boolean {
    const ref = importKey(this.catalog.source, call.name);
    if (!ref || call.args.tag === "BTNil") return false;
    const { key, alias } = ref;
    this.note(alias);
    const decl = this.catalog.source.book.tlds[key];
    if (decl?.$ !== "Def" || !decl.v || decl.i || decl.u || decl.l) return false;
    if (call.inst.tag !== "StaticArgs" && (call.inst.tag !== "Templates" || call.inst.ts.length)) return false;
    const raw = call.inst.tag === "StaticArgs" ? call.inst.values : [];
    const values = raw.map(v => {
      const qualifier = /^~?(\w+)\./.exec(v)?.[1];
      if (qualifier === this.catalog.source.kernelAlias && qualifier) return v.replace(`${qualifier}.`, "K.");
      if (qualifier) this.note(qualifier);
      return this.qualify(v, this.catalog.source.kernelAlias);
    });
    const matches = (this.byKey.get(key) ?? []).flatMap(fn => {
      const realExpr = operation(fn, values);
      return realExpr ? [{ fn, realExpr }] : [];
    });
    const match = matches[0];
    if (!match || matches.length !== 1) {
      if (raw.length) throw new FallbackReason(`no unique checked specialization for ${call.name}(${raw.join(", ")})`);
      return false;
    }
    const { fn, realExpr } = match;
    const bendKey = call.name + raw.map(v => `#${v}`).join("");
    const target = fn.def.name;
    const prior = this.targets.get(target);
    if (prior && prior.bendKey !== bendKey) throw new FallbackReason(`multiple aliases for ${key}`);
    this.targets.set(target, { bendKey, realExpr });
    this.calls.set(call.name, fn.callee);
    return true;
  }
}
