import type { IrAdt, IrDef, IrExpr, IrParam, IrType } from "./ir.ts";
import { arm, at, call, label, make, param, ref, Store, type, unpack } from "./cell_store.ts";
import type { CellTypes } from "./cell_types.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

type Then = (values: IrExpr[], cells: IrExpr) => IrExpr;

export class Boundary {
  private readonly frames = new Map<string, IrAdt>();
  private readonly dispatchers = new Set<string>();

  constructor(private readonly layout: CellTypes, private readonly store: Store) {
    for (const program of layout.ir.programs ?? []) {
      const step = layout.original(program.step);
      for (const request of program.requests) {
        const c = step.ctors.find((c) => c.shortName === request.ctor);
        const next = c?.fields.at(-1);
        if (!c || !next) throw new TypeError("missing continuation");
        const frame = store.result(layout.inner(next.type));
        this.frames.set(request.resume, frame);
        c.fields[c.fields.length - 1] = { ...next, type: type(frame.shortName) };
      }
    }
    for (const adt of layout.ir.adts) {
      if (adt.given?.start) this.dispatchers.add(adt.given.start);
      if (adt.given?.apply) this.dispatchers.add(adt.given.apply);
    }
  }

  exported(d: IrDef) { return this.frames.has(d.shortName) || this.dispatchers.has(d.shortName); }

  entry(d: IrDef, worker: string, reader: number) {
    const { store, layout } = this;
    const frame = this.frames.get(d.shortName);
    const names = store.types.names.locals(d.params.map((p) => p.rustName));
    const value = names.claim("value");
    const cells = names.claim("cells");
    const params: IrParam[] = [...d.params];
    const invoke = (args: IrExpr[], next: IrExpr) =>
      unpack(store.result(layout.inner(d.returnType)), call(worker, ...args, next), [value, cells],
        this.output(d.returnType, ref(value), ref(cells)));
    const start = (i: number, args: IrExpr[], next: IrExpr): IrExpr => {
      const p = d.params[i];
      if (!p) return invoke(args, next);
      const after = names.claim("cells");
      const arg = names.claim("arg");
      const input = this.input(p.type, ref(p.rustName), next, i === reader);
      return input ? unpack(input.pair, input.expr, [arg, after], start(i + 1, [...args, ref(arg)], ref(after)))
        : start(i + 1, [...args, ref(p.rustName)], next);
    };
    if (frame) params[0] = { ...at(params, 0), type: type(frame.shortName) };
    const frameVar = frame ? names.claim("frame") : "";
    const savedVar = frame ? names.claim("saved") : "";
    const body = frame ? unpack(frame, ref(at(params, 0).rustName), [frameVar, savedVar], start(1, [ref(frameVar)], ref(savedVar)))
      : start(0, [], store.empty);
    store.defs.push({ ...d, params, body, decreasing: undefined });
  }

  private input(t: IrType, v: IrExpr, cells: IrExpr, asTree = false): { pair: IrAdt; expr: IrExpr } | undefined {
    const { layout, store } = this;
    const tree = layout.trees.get(label(t));
    const target = tree ?? layout.inside.get(label(t));
    if (!target) return;
    const local = type(target.shortName);
    if (tree && !asTree) {
      const pair = store.result(layout.inner(t));
      const converted = this.input(t, ref("input"), ref("cells"), true);
      if (!converted) return { pair, expr: store.add(tree, v, cells) };
      const fn = store.define(`store.${label(t)}`, [param("input", t), param("cells", store.state)], type(pair.shortName), () =>
        unpack(converted.pair, converted.expr, ["block", "remaining"], store.add(tree, ref("block"), ref("remaining"))));
      return { pair, expr: call(fn, v, cells) };
    }
    if (label(t) === target.shortName) return;
    const a = layout.original(label(t));
    const pair = store.result(local);
    const fn = store.define(`load.${a.shortName}`, [param("input", t), param("cells", store.state)], type(pair.shortName), () => ({
      kind: "Match", scrutinee: ref("input"), arms: a.ctors.map((c, i) => {
        const binds = c.fields.map((_, n) => `field${n}`);
        const done: Then = (args, next) => make(pair, { kind: "Ctor", adt: target.shortName, ctor: at(target.ctors, i).shortName, args }, next);
        const field = (n: number, args: IrExpr[], next: IrExpr): IrExpr => {
          const f = c.fields[n];
          if (!f) return done(args, next);
          const x = ref(at(binds, n));
          const converted = this.input(f.type, x, next, !!tree && i === 1);
          return converted ? unpack(converted.pair, converted.expr, [`part${n}`, `cells${n}`],
            field(n + 1, [...args, ref(`part${n}`)], ref(`cells${n}`))) : field(n + 1, [...args, x], next);
        };
        return arm(a, c, binds, field(0, [], ref("cells")));
      }),
    }));
    return { pair, expr: call(fn, v, cells) };
  }

  private output(t: IrType, v: IrExpr, cells: IrExpr, asTree = false): IrExpr {
    const { layout, store } = this;
    const tree = layout.trees.get(label(t));
    const local = tree ?? layout.inside.get(label(t));
    if (!local) return v;
    if (tree && !asTree) return this.output(t, store.read(tree, v, cells), cells, true);
    if (local.shortName === label(t)) return v;
    const a = layout.original(label(t));
    const fn = store.define(`save.${a.shortName}`, [param("output", type(local.shortName)), param("cells", store.state)], t, () => ({
      kind: "Match", scrutinee: ref("output"), arms: local.ctors.map((c, i) => {
        const original = at(a.ctors, i);
        const request = layout.ir.programs?.find((p) => p.step === a.shortName)?.requests.find((r) => r.ctor === original.shortName);
        const binds = c.fields.map((_, n) => `field${n}`);
        const args = original.fields.map((f, n) => {
          const x = ref(at(binds, n));
          if (request && n === binds.length - 1) {
            const frame = this.frames.get(request.resume);
            if (!frame) throw new Bend2RattleUnsupportedError(request.resume, "no frame for shared cells");
            return make(frame, x, ref("cells"));
          }
          return this.output(f.type, x, ref("cells"), !!tree && i === 1);
        });
        return arm(local, c, binds, { kind: "Ctor", adt: a.shortName, ctor: original.shortName, args });
      }),
    }));
    return call(fn, v, cells);
  }
}
