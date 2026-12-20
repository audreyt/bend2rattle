import { emitRattleCrate } from "./emit_rattle.ts";
import type { IrDef, IrModule, IrParam } from "./ir.ts";
import { toAnttIdent, toSnakeIdent } from "./ir.ts";
import type { LoadedBendBundle } from "./loader.ts";
import { dependencyOrder } from "./templates.ts";
import { Layouts, stored } from "./dependent-layout.ts";
import type { Layout } from "./dependent-layout.ts";
import { Lower } from "./dependent-lower.ts";
import { bool, close, Terms, unsupported, variable } from "./dependent-terms.ts";
import type { Entry, Value } from "./dependent-terms.ts";
import { checkedImplementation } from "./dependent-callback.ts";

export interface Boundary {
  readonly entry: Entry;
  readonly def: IrDef;
  readonly domains: readonly Layout[];
  readonly args: readonly Value[];
  readonly result: Layout;
}

function signature(layouts: Layouts, entry: Entry): Boundary {
  const params: IrParam[] = [];
  const args: Value[] = [];
  const domains: Layout[] = [];
  const env = new Map<number, Value>();
  for (const p of entry.params) {
    const domain = layouts.binder(p.q.$ === "None", close(p.A, new Map(env)));
    domains.push(domain);
    const name = `arg${p.i}`;
    let value: Value;
    if (stored(domain)) {
      value = { expr: variable(name), layout: domain };
      params.push({ name: p.k, rustName: name, type: domain.repr, quant: p.q.$ });
      layouts.recoverIndex(value);
    } else {
      value = { erased: p.k };
    }
    args.push(value);
    env.set(p.i, value);
  }
  const result = layouts.of(close(entry.result, env));
  const inner = stored(result) ? result.repr : bool;
  const rustName = toSnakeIdent(entry.name);
  if (!/^[a-z][a-z0-9_]*$/.test(rustName)) unsupported(entry.name, "invalid target name");
  const def: IrDef = {
    fullName: entry.name, shortName: entry.name, rustName, anttName: `dep_${toAnttIdent(entry.name)}`,
    params, returnType: { kind: "Maybe", inner }, calls: new Set(), recursive: false,
    body: { kind: "NoneLit", inner },
  };
  return { entry, def, domains, args, result };
}

function compile(terms: Terms) {
  const layouts = new Layouts(terms);
  const signatures = new Map<string, Boundary>();
  const names = new Set<string>();
  for (const [name, entry] of terms.entries) {
    if (terms.helpers.has(name) || terms.aliases.has(name)) continue;
    const sig = signature(layouts, entry);
    if (names.has(sig.def.rustName)) unsupported(name, "target name collision");
    names.add(sig.def.rustName);
    signatures.set(name, sig);
  }
  if (!signatures.size) unsupported("dependent", "no concrete entry points");
  for (const sig of signatures.values()) {
    const def = sig.def;
    def.body = new Lower(terms, signatures, sig).body();
    def.recursive = def.calls.has(def.shortName);
    if (def.recursive && (def.body.kind !== "Match" || sig.domains.some(d => d.kind !== "plain"))) {
      unsupported(def.shortName, "recursion requires a plain first-argument structural match");
    }
  }
  for (const helper of terms.helpers) {
    if (!terms.specialized.has(helper)) unsupported(helper, "open definition has no concrete caller");
  }
  const defs = dependencyOrder([...signatures.values()].map(s => s.def));
  const adts = [...layouts.records.values()];
  const ir: IrModule = {
    defs, defByName: new Map(defs.map(d => [d.shortName, d])),
    adts, adtByName: layouts.records, ctorToAdt: new Map(),
    erasedTypeDefs: [...terms.aliases], specialized: [...terms.specialized],
    recursiveGroups: defs.filter(d => d.recursive).map(d => [d.shortName]),
    laws: [], stringLiterals: new Map(), usesListLastStr: false,
    usesListContainsStr: false, listGetElems: new Set(), ownedMode: true,
  };
  return { ir, signatures };
}

export function emitDependent(bundle: LoadedBendBundle, crateName: string, wire?: string, implementation?: string) {
  const terms = new Terms(bundle);
  const { ir, signatures } = compile(terms);
  const emitted = emitRattleCrate(bundle, ir, { crateName, wireSource: wire });
  const callback = implementation === undefined ? undefined :
    checkedImplementation(signatures.get(implementation) ?? unsupported(implementation, "unknown implementation entry"));
  if (callback) {
    const root = emitted.files.find(f => f.relPath === (wire ? "src/main.rt" : "src/lib.rt"));
    if (!root) unsupported(implementation ?? "dependent", "missing crate root");
    root.content += wire ? "mod callbacks;\n" : "pub mod callbacks;\n";
    emitted.files.push({ relPath: "src/callbacks.rt", content: callback.content });
  }
  const boundaries = [...signatures.values()].map(({ entry, def, domains, result }) => ({
    source: entry.name, target: def.rustName,
    parameters: entry.params.map((p, i) => ({
      name: p.k, quantity: p.q.$, layout: domains[i]?.kind, type: bundle.bend.term_show(p.A),
    })),
    result: bundle.bend.term_show(entry.result), layout: result.kind,
  }));
  const metadata = {
    format: "bend2rattle-dependent-v1", boundaries,
    rejected: "None", evidence: "checked Bend terms; no target proof claimed",
    callback: callback && { implementation, entry: callback.entry, pointer: callback.pointer },
    families: bundle.book.order.filter(k => !bundle.baseNames.has(k) && bundle.book.tlds[k]?.$ === "ADT"),
    type_level: [...terms.aliases], specialized: [...terms.specialized],
  };
  emitted.files.push({ relPath: "dependent.json", content: JSON.stringify(metadata, null, 2) + "\n" });
  return emitted;
}
