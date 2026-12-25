import type { IrAdt, IrDef, IrExpr, IrModule, IrType } from "./ir.ts";
import { at, call, first, label, make, nat, param, ref, Store, type, unpack } from "./cell_store.ts";
import { CellTypes } from "./cell_types.ts";
import { Boundary } from "./cell_boundary.ts";
import type { Names } from "./names.ts";
import { mentions } from "./preconditions.ts";
import { takesApart } from "./recursive.ts";
import { copiedArray, treeClones } from "./recursive_ownership.ts";
import type { StructuralTypes } from "./structural.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

interface Sources {
  readonly entries: ReadonlySet<string>;
  readonly source: (name: string) => string;
}

export function shareArrays(ir: IrModule, types: StructuralTypes, sources: Sources): IrModule {
  if (!ir.adts.some((a) => a.fullName === "Array")) return ir;
  const origin = (d: IrDef) => sources.source(d.fullName);
  if (!ir.defs.some((d) => ["Array.fork", "Array.join"].includes(origin(d)) ||
    copiedArray(ir, treeClones(ir, d.params, d.body)))) return ir;
  if (ir.laws.length) throw new Bend2RattleUnsupportedError("shared arrays", "laws do not carry the cells between calls");
  // Below, the cells go from one value of a let to the next, so no let stays parallel.
  // Keep the module as it is now. It gets its own definitions, because finish()
  // counts the calls again in those that it takes over.
  const defs = ir.defs.map((d) => ({ ...d }));
  const shared: IrModule = { ...ir, defs, defByName: new Map(defs.map((d) => [d.shortName, d])) };
  const layout = new CellTypes(ir, types);
  const store = new Store(types, [...layout.trees.values()]);
  const boundary = new Boundary(layout, store);
  const workers = new Map<string, Worker>();
  const onTrees = (d: IrDef) => /^Array\.(new|size|set|swap|get|get_unchecked|clone|atomic)(\.|$)/.test(origin(d));
  const used = new Set(ir.defs.filter((d) => !onTrees(d)).flatMap((d) => [...d.calls]));
  for (const d of ir.defs) {
    const source = origin(d);
    const raw = onTrees(d);
    if (raw) {
      store.defs.push(layout.base(d));
      if (!used.has(d.shortName)) continue;
      if (!/^Array\.(new|size|set|set\.fin|swap|get|get_unchecked|clone|atomic\.\w+)$/.test(source)) {
        throw new Bend2RattleUnsupportedError(source, "an inner tree helper cannot be called on shared handles");
      }
    }
    if (!raw && ![...d.params.map((p) => p.type), d.returnType].some((t) => layout.inner(t) !== t) &&
        !mentions(d.body, (e) => (e.kind === "Call" && workers.has(e.fn)) || (e.kind === "Ctor" && layout.trees.has(e.adt)))) {
      store.defs.push(d);
      continue;
    }
    const locals = types.names.locals(d.params.map((p) => p.rustName));
    mentions(d.body, (e) => {
      if (e.kind === "Var") locals.claim(e.name);
      return false;
    });
    const cells = locals.claim("cells");
    const reader = raw ? -1 : d.params.findIndex((p, i) => layout.trees.has(label(p.type)) && takesApart(d, i) &&
      (!d.recursive || d.decreasing === i) && d.body.kind === "Match" &&
      !mentions(d.body.arms, (e) => e.kind === "Var" && e.name === p.rustName));
    const params = d.params.map((p, i) => ({ ...p, type: i === reader ? layout.raw(p.type) : layout.inner(p.type) }));
    const result = store.result(layout.inner(d.returnType));
    const worker = store.define(`${d.shortName}.with_cells`, [...params, param(cells, store.state)], type(result.shortName), (name) => {
      workers.set(d.shortName, { name, result, reader });
      if (raw && source !== "Array.set.fin") return lift(d, source, layout, store, ref(cells), result, locals);
      return sequence({ layout, store, workers, locals, result, reader, d }, ref(cells));
    });
    if (sources.entries.has(d.fullName) || boundary.resuming(d)) boundary.entry(d, worker, reader);
  }
  return { ...store.finish(ir), shared };
}

interface Worker {
  readonly name: string;
  readonly result: IrAdt;
  readonly reader: number;
}

function lift(d: IrDef, source: string, layout: CellTypes, store: Store, cells: IrExpr, result: IrAdt, locals: Names): IrExpr {
  const args = d.params.map((p) => ref(p.rustName));
  const block = layout.trees.get(label(source === "Array.new" ? d.returnType : at(d.params, 0).type));
  if (!block) throw new Bend2RattleUnsupportedError(source, "expected an array block");
  if (source === "Array.new") return store.add(block, call(d.shortName, ...args), cells);
  const handle = at(args, 0);
  const tree = locals.claim("tree");
  const rest = locals.claim("rest");
  const updated = locals.claim("updated");
  const old = locals.claim("old");
  const change = call(d.shortName, ref(tree), ...args.slice(1));
  const put = (v: IrExpr) => store.put(block, handle, v, ref(rest));
  const apply = (): IrExpr => {
    if (source === "Array.set") return make(result, handle, put(change));
    const pair = store.types.adtByName.get(label(layout.raw(d.returnType)));
    const inner = layout.inside.get(label(d.returnType));
    if (!pair || !inner) throw new Bend2RattleUnsupportedError(source, "expected an array and an answer");
    const answer = (v: IrExpr, next: IrExpr) => make(result, make(inner, handle, v), next);
    const copy = locals.claim("copy");
    const after = locals.claim("after");
    const body = source === "Array.clone"
      ? unpack(store.result(nat), store.add(block, ref(old), put(ref(updated))), [copy, after], answer(ref(copy), ref(after)))
      : answer(ref(old), put(ref(updated)));
    return unpack(pair, change, [updated, old], body);
  };
  return unpack(store.result(type(block.shortName)), store.take(block, handle, cells), [tree, rest], apply());
}

interface Scope {
  readonly layout: CellTypes;
  readonly store: Store;
  readonly workers: ReadonlyMap<string, Worker>;
  readonly locals: Names;
  readonly result: IrAdt;
  readonly reader: number;
  readonly d: IrDef;
}

type Then = (value: IrExpr, cells: IrExpr) => IrExpr;

function patternBinds(p: Extract<IrExpr, { kind: "Match" }>["arms"][number]["pattern"]): string[] {
  switch (p.kind) {
    case "Wildcard": return p.bind ? [p.bind] : [];
    case "Some": case "NatSucc": return [p.bind];
    case "ListCons": return [p.head, p.tail];
    case "Ctor": return p.binds;
    default: return [];
  }
}

// Bend counts uses in every arm and every live argument, but not in
// the value of another unused let. Do this before introducing cells.
function liveLets(body: IrExpr) {
  type Binding = Extract<IrExpr, { kind: "Let" }>["bindings"][number];
  const used = new Set<Binding>();
  function visit(e: IrExpr, scope: ReadonlyMap<string, Binding>): void {
    const walk = (x: IrExpr) => visit(x, scope);
    switch (e.kind) {
      case "Var": {
        const binding = scope.get(e.name);
        if (binding) used.add(binding);
        return;
      }
      case "Let": {
        const inner = new Map(scope);
        for (const b of e.bindings) inner.set(b.name, b);
        visit(e.body, inner);
        if (e.parallel) {
          for (const b of e.bindings) if (e.strict || used.has(b)) { used.add(b); visit(b.value, scope); }
        } else {
          for (const b of e.bindings.toReversed()) {
            if (scope.has(b.name)) inner.set(b.name, scope.get(b.name)!);
            else inner.delete(b.name);
            if (e.strict || used.has(b)) { used.add(b); visit(b.value, inner); }
          }
        }
        return;
      }
      case "Match":
        walk(e.scrutinee);
        return e.arms.forEach((a) => {
          const names = patternBinds(a.pattern);
          if (!names.length) return walk(a.body);
          const arm = new Map(scope);
          for (const n of names) arm.delete(n);
          visit(a.body, arm);
        });
      case "If": walk(e.cond); walk(e.thenBranch); return walk(e.elseBranch);
      case "Prim": case "Call": case "Ctor": return e.args.forEach(walk);
      default: return;
    }
  }
  visit(body, new Map());
  return used;
}

function sequence({ layout, store, workers, locals, result, reader, d }: Scope, initial: IrExpr): IrExpr {
  const live = liveLets(d.body);
  const finish: Then = (value, cells) => make(result, value, cells);
  const direct = new WeakMap<Then, IrAdt>([[finish, result]]);
  const bind = (pair: IrAdt, effect: IrExpr, then: Then): IrExpr => {
    if (direct.get(then) === pair) return effect;
    const value = locals.claim("value");
    const cells = locals.claim("cells");
    return unpack(pair, effect, [value, cells], then(ref(value), ref(cells)));
  };
  const subtrees = new Map<string, IrAdt>();
  if (reader >= 0) {
    const p = at(d.params, reader);
    const tree = layout.trees.get(label(p.type));
    if (tree) subtrees.set(p.rustName, tree);
  }
  const pure = (x: IrExpr): boolean => !mentions(x, (y) =>
    (y.kind === "Call" && workers.has(y.fn)) ||
    (y.kind === "Ctor" && layout.trees.has(y.adt)) ||
    (y.kind === "Match" && y.arms[0]?.pattern.kind === "Ctor" && layout.trees.has(y.arms[0].pattern.adt)) ||
    (y.kind === "Var" && subtrees.has(y.name)) ||
    y.kind === "Impossible");
  const visit = (e: IrExpr, cells: IrExpr, then: Then, target: IrAdt = result): IrExpr => {
    const each = (args: IrExpr[], done: (xs: IrExpr[], state: IrExpr) => IrExpr, xs: IrExpr[] = [], state = cells): IrExpr => {
      const arg = args[xs.length];
      if (!arg) return done(xs, state);
      if (e.kind === "Call" && e.fn === d.shortName && reader === xs.length && arg.kind === "Var" && subtrees.has(arg.name)) {
        return each(args, done, [...xs, arg], state);
      }
      return visit(arg, state, (value, next) => each(args, done, [...xs, value], next), target);
    };
    switch (e.kind) {
      case "Var": {
        if (subtrees.has(e.name)) throw new Bend2RattleUnsupportedError(d.shortName, "a recursive subtree is also used as an array handle");
        return then(e, cells);
      }
      case "Call": return each(e.args, (args, next) => {
        const worker = workers.get(e.fn);
        if (!worker) return then({ ...e, args }, next);
        if (worker.reader >= 0 && e.fn !== d.shortName) {
          const callee = layout.ir.defByName.get(e.fn);
          const tree = callee && layout.trees.get(label(at(callee.params, worker.reader).type));
          if (!tree) throw new TypeError(`missing tree for ${e.fn}`);
          args[worker.reader] = store.read(tree, at(args, worker.reader), next);
        }
        return bind(worker.result, { ...e, fn: worker.name, args: [...args, next] }, then);
      });
      case "Prim": return each(e.args, (args, next) => then({ ...e, args }, next));
      case "Ctor": return each(e.args, (args, next) => {
        const tree = layout.trees.get(e.adt);
        if (!tree) return then({ ...layout.variant(e), args }, next);
        const values = e.ctor === first(layout.original(e.adt)).shortName ? args : args.map((v) => store.read(tree, v, next));
        return bind(store.result(nat), store.add(tree, { ...layout.variant(e, true), args: values }, next), then);
      });
      case "Let": {
        const step = (i: number, state: IrExpr): IrExpr => {
          const b = e.bindings[i];
          if (!b) return visit(e.body, state, then, target);
          if (!live.has(b)) return step(i + 1, state);
          return visit(b.value, state, (value, next) => ({
            kind: "Let", bindings: [{ name: b.name, value, type: b.type && layout.inner(b.type) }], body: step(i + 1, next),
          }), target);
        };
        return step(0, cells);
      }
      // Bool.pick is a call. Its arguments run before its match on the
      // boolean. Any other If (literal match, cmp, divmod) only runs its taken branch.
      case "If": {
        if (e.strict) {
          return each([e.cond, e.thenBranch, e.elseBranch], (args, next) => then({
            kind: "If", cond: at(args, 0), resultType: layout.inner(e.resultType),
            thenBranch: at(args, 1), elseBranch: at(args, 2), strict: true,
          }, next));
        }
        if (pure(e.thenBranch) && pure(e.elseBranch)) {
          return visit(e.cond, cells, (cond, next) => then({
            kind: "If", cond, resultType: layout.inner(e.resultType), ...(e.literal && { literal: true }),
            thenBranch: visit(e.thenBranch, next, (v) => v, target),
            elseBranch: visit(e.elseBranch, next, (v) => v, target),
          }, next), target);
        }
        const pair = direct.get(then) ?? store.result(layout.inner(e.resultType));
        let done: Then;
        if (direct.get(then) === pair) done = then;
        else {
          done = (value, next) => make(pair, value, next);
          direct.set(done, pair);
        }
        const build = (x: Extract<IrExpr, { kind: "If" }>, state: IrExpr): IrExpr =>
          visit(x.cond, state, (cond, next) => ({
            kind: "If", cond, resultType: type(pair.shortName), ...(x.literal && { literal: true }),
            thenBranch: visit(x.thenBranch, next, done, pair),
            elseBranch: x.elseBranch.kind === "If" && !x.elseBranch.strict
              ? build(x.elseBranch, next)
              : visit(x.elseBranch, next, done, pair),
          }), pair);
        return bind(pair, build(e, cells), then);
      }
      case "Match": {
        const direct = e.scrutinee.kind === "Var" && subtrees.has(e.scrutinee.name);
        const pattern = e.arms[0]?.pattern;
        const tree = pattern?.kind === "Ctor" && layout.trees.get(pattern.adt);
        const match: Then = (value, next) => ({
          kind: "Match", scrutinee: tree && !direct ? store.read(tree, value, next) : value,
          arms: e.arms.map(({ pattern: p, body }) => {
            if (p.kind !== "Ctor") {
              if (tree && p.kind === "Wildcard" && p.bind) {
                if (!direct) return { pattern: { kind: "Wildcard" } as const, body: {
                  kind: "Let" as const, bindings: [{ name: p.bind, value }], body: visit(body, next, then, target),
                } };
                if (mentions(body, (x) => x.kind === "Var" && x.name === p.bind)) {
                  const part = locals.claim("part");
                  const after = locals.claim("cells");
                  return { pattern: { ...p, bind: part }, body: unpack(store.result(nat), store.add(tree, ref(part), next),
                    [p.bind, after], visit(body, ref(after), then, target)) };
                }
              }
              return { pattern: p, body: visit(body, next, then, target) };
            }
            const mapped = layout.variant(p, !!tree);
            if (tree && p.ctor !== first(layout.original(p.adt)).shortName) {
              // A half is fresh once per match, not once per use. Leave
              // recursive calls on the actual child for structural descent.
              const binds = [...p.binds];
              const half = (i: number, state: IrExpr): IrExpr => {
                const name = p.binds[i];
                if (!name) return visit(body, state, then, target);
                if (!mentions(body, (x) => x.kind === "Var" && x.name === name)) return half(i + 1, state);
                if (direct && mentions(body, (x) => {
                  const arg = x.kind === "Call" && x.fn === d.shortName && x.args[reader];
                  return !!arg && arg.kind === "Var" && arg.name === name;
                })) {
                  subtrees.set(name, tree);
                  return half(i + 1, state);
                }
                const part = locals.claim("part");
                const after = locals.claim("cells");
                binds[i] = part;
                return unpack(store.result(nat), store.add(tree, ref(part), state), [name, after], half(i + 1, ref(after)));
              };
              return { pattern: { ...mapped, binds }, body: half(0, next) };
            }
            return { pattern: mapped, body: visit(body, next, then, target) };
          }),
        });
        return direct ? match(e.scrutinee, cells) : visit(e.scrutinee, cells, match, target);
      }
      case "Impossible": return store.impossible(type(target.shortName));
      case "NatLit": case "BoolLit": case "U32Lit": case "F32Lit": return then(e, cells);
      default: throw new Bend2RattleUnsupportedError(d.shortName, `cannot sequence ${e.kind} with shared arrays`);
    }
  };
  return visit(d.body, initial, finish);
}
