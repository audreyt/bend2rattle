import type { BendDef, LoadedBendBundle, LTerm } from "./loader.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";
import { filterPut, instances } from "./templates.ts";
import { freshBinder, needsReduction } from "./applications.ts";

export interface Definition {
  readonly name: string;
  readonly type: LTerm;
  readonly body: LTerm;
}

// Indices from term_lower are lexical depths, not globally unique IDs.
// Keep each argument in the caller's environment until we consume it.
interface Suspension {
  readonly term: LTerm;
  readonly scope: ReadonlyMap<number, Suspension>;
}

function app(f: LTerm, x: LTerm): LTerm {
  return { $: "App", f, x };
}

function signature(type: LTerm): { readonly arity: number; readonly open: boolean } {
  let arity = 0;
  let current = type;
  let open = false;
  while (current.$ === "All") {
    open ||= current.A.$ === "All" || current.q.$ === "None";
    current = current.B;
    arity++;
  }
  return { arity, open };
}

function suspend(term: LTerm): Suspension {
  return { term, scope: new Map() };
}

// No generated target function accepts a function pointer. A callback must
// reduce at a concrete use site; a residual open argument is an error.
class Specializer {
  private readonly used = new Set<string>();
  private readonly templates;
  private readonly special;
  private readonly reserved = new Set<string>();
  readonly pending = new Set<Definition>();
  private remaining = 100_000;
  private next = 0;

  constructor(
    private readonly helpers: ReadonlyMap<string, Definition>,
    private readonly curried: ReadonlyMap<string, Definition>,
    private readonly bundle: LoadedBendBundle,
  ) {
    this.templates = instances(bundle);
    this.special = new Set([...helpers.keys(), ...curried.keys(), ...this.templates.keys()]);
  }

  private fresh() {
    const result = freshBinder(this.reserved, this.next);
    this.next = result.next;
    return result;
  }

  // Push applications of a runtime-selected callback into its alternatives,
  // but leave each constructor's payload binders outside the application.
  private cases(node: Suspension, tail: readonly Suspension[], depth: number): LTerm {
    const { term, scope } = node;
    if (term.$ === "Efq") return term;
    const branch = (handler: LTerm, fields: number): LTerm =>
      this.casesWithFields({ term: handler, scope }, fields, tail, depth);
    if (term.$ === "Lam") return branch(term, 1);
    if (term.$ !== "Mat") throw new Bend2RattleUnsupportedError("match", term.$);
    const ctor = this.bundle.book.ctrs[term.k];
    if (!ctor) throw new Bend2RattleUnsupportedError("constructor", term.k);
    return { ...term, h: branch(term.h, ctor.n), m: this.cases({ term: term.m, scope }, tail, depth) };
  }

  private casesWithFields(node: Suspension, count: number, tail: readonly Suspension[], depth: number): LTerm {
    if (!count) return this.reduce(node, tail, depth + 1);
    const { term, scope } = node;
    if (term.$ !== "Lam") throw new Bend2RattleUnsupportedError("match", "missing field");
    const { i, k } = this.fresh();
    const inner = new Map(scope);
    inner.set(term.i, suspend({ $: "Var", k, i }));
    const f = this.casesWithFields({ term: term.f, scope: inner }, count - 1, tail, depth);
    return { ...term, k, i, f };
  }

  private reduce(node: Suspension, args: readonly Suspension[], depth: number): LTerm {
    if (--this.remaining < 0 || depth > 512) {
      throw new Bend2RattleUnsupportedError("specialization", "expansion limit exceeded");
    }
    const { term, scope } = node;
    const visit = (child: LTerm) => this.reduce({ term: child, scope }, [], depth + 1);
    const proceed = (value: LTerm) => args.reduce<LTerm>(
      (fn, argument) => app(fn, this.reduce(argument, [], depth + 1)), value,
    );
    switch (term.$) {
      case "App":
        return this.reduce({ term: term.f, scope }, [{ term: term.x, scope }, ...args], depth + 1);
      case "Var": {
        const bound = scope.get(term.i);
        return bound ? this.reduce(bound, args, depth + 1) : proceed(term);
      }
      case "Ref": {
        const instance = this.templates.get(term.k);
        if (instance) {
          if (args.length < instance.erased) {
            throw new Bend2RattleUnsupportedError(term.k, "partial template prefix");
          }
          this.used.add(term.k);
          this.pending.add(instance);
          return args.slice(instance.erased).reduce<LTerm>(
            (fn, arg) => app(fn, this.reduce(arg, [], depth + 1)), term,
          );
        }
        if (term.k === "List.filter.put") {
          return this.reduce(suspend(filterPut(this.bundle)), args, depth + 1);
        }
        const helper = this.helpers.get(term.k) ?? this.curried.get(term.k);
        if (helper) {
          this.used.add(term.k);
          return this.reduce(suspend(helper.body), args, depth + 1);
        }
        const [domain, cond, yes, no, ...tail] = args;
        if (term.k === "Bool.pick" && domain && cond && yes && no && tail.length) {
          let result = this.reduce(domain, [], depth + 1);
          for (const _arg of tail) {
            if (result.$ !== "All") {
              throw new Bend2RattleUnsupportedError(term.k, "unknown callback result type");
            }
            result = result.B;
          }
          return [result, this.reduce(cond, [], depth + 1), this.reduce(yes, tail, depth + 1),
            this.reduce(no, tail, depth + 1)].reduce<LTerm>(app, term);
        }
        return proceed(term);
      }
      case "Ann":
        return args.length || term.T.$ === "All"
          ? this.reduce({ term: term.x, scope }, args, depth + 1)
          : { ...term, T: visit(term.T), x: visit(term.x) };
      case "Let": {
        const inner = new Map(scope);
        for (const [j, x] of term.v.entries()) {
          const index = term.i[j];
          if (index === undefined) throw new TypeError("missing let binder");
          inner.set(index, { term: x, scope });
        }
        return this.reduce({ term: term.f, scope: inner }, args, depth + 1);
      }
      case "Lam":
      case "All": {
        const inner = new Map(scope);
        if (term.$ === "Lam" && args[0]) {
          inner.set(term.i, args[0]);
          return this.reduce({ term: term.f, scope: inner }, args.slice(1), depth + 1);
        }
        // Fresh levels and distinct printed pattern names avoid both kinds
        // of capture, even if a helper and its caller both bind `x`.
        const binder = this.fresh();
        const i = binder.i;
        const k = term.$ === "Lam" ? binder.k : term.k;
        inner.set(term.i, suspend({ $: "Var", k, i }));
        if (term.$ === "All") {
          return { ...term, k, i, A: visit(term.A), B: this.reduce({ term: term.B, scope: inner }, [], depth + 1) };
        }
        return { ...term, k, i, f: this.reduce({ term: term.f, scope: inner }, [], depth + 1) };
      }
      case "Mat":
        if (args[0]) return app(this.cases(node, args.slice(1), depth), this.reduce(args[0], [], depth + 1));
        return proceed({ ...term, h: visit(term.h), m: visit(term.m) });
      case "ADT":
      case "Ctr":
        return proceed({ ...term, x: term.x.map(visit) });
      case "Eql":
        return { ...term, a: visit(term.a), b: visit(term.b), T: visit(term.T) };
      case "Efq":
      case "Qua":
      case "Qnt":
        return proceed(term);
      default:
        throw new Bend2RattleUnsupportedError("specialization", `cannot specialize ${term.$}`);
    }
  }

  normalize(term: LTerm): LTerm {
    if (!needsReduction(term, this.special)) return term;
    return this.reduce(suspend(term), [], 0);
  }

  entry(def: Definition): LTerm {
    this.reserved.clear();
    for (let t = def.type; t.$ === "All"; t = t.B) {
      this.reserved.add(t.k.replaceAll("_", "").toLowerCase());
    }
    if (!this.curried.has(def.name)) return this.normalize(def.body);
    // Eta-expand a function-valued result even when a match or a partial
    // application, rather than a lambda, supplies the returned function.
    const args: Suspension[] = [];
    let type = def.type;
    while (type.$ === "All") {
      args.push(suspend({ $: "Var", k: type.k, i: type.i }));
      type = type.B;
    }
    const result = this.reduce(suspend(def.body), args, 0);
    return args.reduceRight<LTerm>((f, { term }) => {
      if (term.$ !== "Var") throw new TypeError("invalid parameter");
      return { $: "Lam", k: term.k, i: term.i, f };
    }, result);
  }

  finish(): readonly string[] {
    for (const name of this.helpers.keys()) {
      if (!this.used.has(name)) {
        throw new Bend2RattleUnsupportedError(name, "open higher-order or generic definition has no concrete caller");
      }
    }
    return [...this.used].sort();
  }
}

export function prepareDefinitions(
  bundle: LoadedBendBundle,
  raw: readonly (readonly [string, BendDef])[],
) {
  const roots: Definition[] = [];
  const helpers = new Map<string, Definition>();
  const curried = new Map<string, Definition>();
  for (const [name, source] of raw) {
    const type = bundle.bend.term_lower(source.T, 0);
    const body = bundle.bend.term_lower(source.v, 0);
    const sig = signature(type);
    const def = { name, type, body };
    if (sig.open) helpers.set(name, def);
    else {
      if (sig.arity > source.n) curried.set(name, def);
      roots.push(def);
    }
  }
  const pass = new Specializer(helpers, curried, bundle);
  const definitions = roots.map(d => ({ ...d, body: pass.entry(d) }));
  // Iterating the set visits newly discovered instances once, even when
  // an instance references itself or another instance.
  for (const instance of pass.pending) {
    definitions.push({ ...instance, body: pass.entry(instance) });
  }
  return {
    definitions,
    normalize: (term: LTerm) => pass.normalize(term),
    finish: () => pass.finish(),
  };
}
