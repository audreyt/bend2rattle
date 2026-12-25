import type { IrAdt, IrAdtCtor, IrDef, IrExpr, IrModule, IrParam, IrType } from "./ir.ts";
import { components } from "./graph.ts";
import { mentions } from "./preconditions.ts";
import { decreasingParameter, layoutAdts } from "./recursive.ts";
import type { StructuralTypes } from "./structural.ts";
import { dependencyOrder } from "./templates.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

export const nat: IrType = { kind: "Nat" };
export const ref = (name: string): IrExpr => ({ kind: "Var", name });
export const call = (fn: string, ...args: IrExpr[]): IrExpr => ({ kind: "Call", fn, args });
export const type = (name: string): IrType => ({ kind: "Adt", name });
export const label = (t: IrType) => t.kind === "Adt" ? t.name : t.kind;
export const param = (rustName: string, type: IrType): IrParam => ({ name: rustName, rustName, type, quant: "Lone" });
export const make = (a: IrAdt, ...args: IrExpr[]): IrExpr => ({ kind: "Ctor", adt: a.shortName, ctor: first(a).shortName, args });
export const first = <T>(xs: { readonly ctors: readonly T[] }): T => at(xs.ctors, 0);
export function at<T>(xs: readonly T[], i: number): T {
  const x = xs[i];
  if (x === undefined) throw new TypeError(`missing field ${i}`);
  return x;
}
export const arm = (a: IrAdt, c: IrAdtCtor, binds: string[], body: IrExpr) =>
  ({ pattern: { kind: "Ctor", adt: a.shortName, ctor: c.shortName, binds } as const, body });
export const unpack = (a: IrAdt, value: IrExpr, binds: string[], body: IrExpr): IrExpr =>
  ({ kind: "Match", scrutinee: value, arms: [arm(a, first(a), binds, body)] });

// Blocks of different types can share a list. Indices count from the
// front, so adding at the end never changes an existing handle.
export class Store {
  readonly cells: IrAdt;
  readonly empty: IrExpr;
  readonly defs: IrDef[] = [];
  private readonly block: IrType;
  private readonly tags = new Map<string, IrAdtCtor>();
  private readonly results = new Map<string, IrAdt>();
  private readonly functions = new Map<string, string>();

  constructor(readonly types: StructuralTypes, trees: readonly IrAdt[]) {
    const blocks = trees.map((a) => type(a.shortName));
    if (trees.length === 1) this.block = at(blocks, 0);
    else {
      const sum = this.data("Block", "enum");
      for (const t of blocks) this.tags.set(label(t), this.ctor(sum, `Block${label(t)}`, { tree: t }));
      this.block = type(sum.shortName);
    }
    this.cells = this.data("Cells", "enum");
    this.ctor(this.cells, "NoCells", {});
    this.ctor(this.cells, "MoreCells", { block: this.block, rest: this.state });
    this.empty = make(this.cells);
  }

  get state() { return type(this.cells.shortName); }

  private data(base: string, kind: IrAdt["kind"] = "struct"): IrAdt {
    const shortName = this.types.names.specs.claim(base, "", 2, this.types.names.rust);
    const a: IrAdt = { shortName, fullName: shortName, kind, ctors: [] };
    this.types.adtByName.set(shortName, a);
    return a;
  }

  private ctor(a: IrAdt, base: string, fields: Record<string, IrType>): IrAdtCtor {
    const shortName = this.types.claim(base);
    const c = { shortName, fullName: shortName, fields: Object.entries(fields).map(([name, t]) => param(name, t)) };
    a.ctors.push(c);
    return c;
  }

  result(t: IrType): IrAdt {
    const key = label(t);
    const old = this.results.get(key);
    if (old) return old;
    const a = this.data(`With${key}`);
    this.ctor(a, `Return${key}`, { value: t, cells: this.state });
    this.results.set(key, a);
    return a;
  }

  impossible(t: IrType): IrExpr {
    const value = this.types.inhabitant(t);
    if (!value) throw new Bend2RattleUnsupportedError(label(t), "no model value for an invalid array handle");
    return { kind: "Impossible", value, resultType: t };
  }

  define(base: string, params: IrParam[], returnType: IrType, body: (name: string) => IrExpr): string {
    const known = this.functions.get(base);
    if (known) return known;
    const shortName = this.types.names.generated(`cells ${base}`, base);
    this.functions.set(base, shortName);
    const names = this.types.names.fn(`cells ${base}`, shortName);
    this.defs.push({ shortName, fullName: shortName, ...names, params, returnType, body: body(shortName), calls: new Set(), recursive: false });
    return shortName;
  }

  private wrap(tree: IrAdt, value: IrExpr): IrExpr {
    const tag = this.tags.get(tree.shortName);
    return tag ? { kind: "Ctor", adt: label(this.block), ctor: tag.shortName, args: [value] } : value;
  }

  private cons(block: IrExpr, rest: IrExpr): IrExpr {
    return { kind: "Ctor", adt: this.cells.shortName, ctor: at(this.cells.ctors, 1).shortName, args: [block, rest] };
  }

  private split(end: IrExpr, more: IrExpr): IrExpr {
    return { kind: "Match", scrutinee: ref("cells"), arms: [
      arm(this.cells, first(this.cells), [], end),
      arm(this.cells, at(this.cells.ctors, 1), ["head", "rest"], more),
    ] };
  }

  add(tree: IrAdt, value: IrExpr, cells: IrExpr): IrExpr {
    const pair = this.result(nat);
    const fn = this.define("allocate", [param("block", this.block), param("cells", this.state)], type(pair.shortName), (name) =>
      this.split(make(pair, { kind: "NatLit", value: 0n }, this.cons(ref("block"), this.empty)),
        unpack(pair, call(name, ref("block"), ref("rest")), ["index", "tail"],
          make(pair, { kind: "Prim", op: "Nat.add", args: [ref("index"), { kind: "NatLit", value: 1n }] },
            this.cons(ref("head"), ref("tail"))))));
    return call(fn, this.wrap(tree, value), cells);
  }

  // Remove just this block. Its index is also the place to put it back.
  take(tree: IrAdt, index: IrExpr, cells: IrExpr): IrExpr {
    const pair = this.result(this.block);
    const out = type(pair.shortName);
    const fn = this.define("take_block", [param("index", nat), param("cells", this.state)], out, (name) =>
      this.split(this.impossible(out), { kind: "Match", scrutinee: ref("index"), arms: [
        { pattern: { kind: "NatZero" }, body: make(pair, ref("head"), ref("rest")) },
        { pattern: { kind: "NatSucc", bind: "before" }, body:
          unpack(pair, call(name, ref("before"), ref("rest")), ["found", "tail"], make(pair, ref("found"), this.cons(ref("head"), ref("tail")))) },
      ] }));
    const tag = this.tags.get(tree.shortName);
    if (!tag) return call(fn, index, cells);
    const result = this.result(type(tree.shortName));
    const typed = this.define(`take.${tree.shortName}`, [param("index", nat), param("cells", this.state)], type(result.shortName), () =>
      unpack(pair, call(fn, ref("index"), ref("cells")), ["found", "rest"], {
        kind: "Match", scrutinee: ref("found"), arms: [
          { pattern: { kind: "Ctor", adt: label(this.block), ctor: tag.shortName, binds: ["tree"] }, body: make(result, ref("tree"), ref("rest")) },
          { pattern: { kind: "Wildcard" }, body: this.impossible(type(result.shortName)) },
        ],
      }));
    return call(typed, index, cells);
  }

  put(tree: IrAdt, index: IrExpr, value: IrExpr, cells: IrExpr): IrExpr {
    const fn = this.define("put_block", [param("index", nat), param("block", this.block), param("cells", this.state)], this.state,
      (name) => ({ kind: "Match", scrutinee: ref("index"), arms: [
        { pattern: { kind: "NatZero" }, body: this.cons(ref("block"), ref("cells")) },
        { pattern: { kind: "NatSucc", bind: "before" }, body: this.split(this.impossible(this.state),
          this.cons(ref("head"), call(name, ref("before"), ref("block"), ref("rest")))) },
      ] }));
    return call(fn, index, this.wrap(tree, value), cells);
  }

  read(tree: IrAdt, index: IrExpr, cells: IrExpr): IrExpr {
    const t = type(tree.shortName);
    const fn = this.define(`read.${tree.shortName}`, [param("index", nat), param("cells", this.state)], t, () =>
      unpack(this.result(t), this.take(tree, ref("index"), ref("cells")), ["tree", "rest"], ref("tree")));
    return call(fn, index, cells);
  }

  finish(ir: IrModule): IrModule {
    const adtByName = this.types.adtByName;
    const layout = layoutAdts(adtByName, "mutual", this.types.names.specs);
    const defByName = new Map<string, IrDef>();
    const recursiveGroups: string[][] = [];
    for (const d of this.defs) {
      d.calls = new Set();
      mentions(d.body, (e) => {
        if (e.kind === "Call") d.calls.add(e.fn);
        return false;
      });
      d.recursive = d.calls.has(d.shortName);
      if (d.recursive) {
        d.decreasing = decreasingParameter(d);
        if (d.decreasing === undefined) throw new Bend2RattleUnsupportedError(d.shortName, "array handles hide structural descent");
        recursiveGroups.push([d.shortName]);
      }
      defByName.set(d.shortName, d);
    }
    for (const group of components(defByName.keys(), (name) => defByName.get(name)?.calls ?? [])) {
      if (group.length > 1) throw new Bend2RattleUnsupportedError(group.join(", "), "mutual recursion through shared array conversions");
    }
    return {
      ...ir,
      ...layout,
      cellStore: {
        cells: this.cells.shortName,
        block: this.block,
        allocate: this.functions.get("allocate"),
        take: this.functions.get("take_block"),
        put: this.functions.get("put_block"),
      },
      adtByName,
      defs: dependencyOrder(this.defs),
      defByName,
      recursiveGroups,
    };
  }
}
