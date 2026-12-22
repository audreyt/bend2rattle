import type { BendDef, LoadedBendBundle, LTerm } from "./loader.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";
import { filterPut, instances } from "./templates.ts";
import { freshBinder, needsReduction } from "./applications.ts";
import { decodeU32Lit } from "./string-literals.ts";
import { fromWord, toWord, WORD_DEFINITIONS } from "./words.ts";
import { apply, hasVariable, isNative, StructuralTypes, substitute, telescope } from "./structural.ts";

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
  private readonly opened = new Map<string, Definition>();
  /** Kernel functions that return an IO program, which each caller continues in its own way. */
  readonly programs = new Map<string, Definition>();
  /** The source name of each opened definition, and of the one being entered. */
  private readonly origin = new Map<string, string>();
  private readonly references = new Map<string, ReadonlySet<string>>();
  private header = "";
  private remaining = 100_000;
  private next = 0;

  constructor(
    private readonly helpers: ReadonlyMap<string, Definition>,
    private readonly curried: ReadonlyMap<string, Definition>,
    private readonly bundle: LoadedBendBundle,
    private readonly structural?: StructuralTypes,
    /** Helpers that cannot recurse on their own, so every call expands them. */
    private readonly expanded: ReadonlySet<string> = new Set(),
  ) {
    this.templates = instances(bundle, structural !== undefined);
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
    if (term.$ !== "Lam") {
      if (!this.structural) throw new Bend2RattleUnsupportedError("match", "missing field");
      // The handler takes its fields without naming them, for example by
      // matching on the first one. Name them here.
      const binders = Array.from({ length: count }, () => this.fresh());
      const fields = binders.map(({ i, k }) => suspend({ $: "Var", k, i }));
      return binders.reduceRight<LTerm>((f, { i, k }) => ({ $: "Lam", k, i, f }),
        this.reduce(node, [...fields, ...tail], depth + 1));
    }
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
        const effect = this.structural?.effect(term.k);
        if (effect && args.length === telescope(effect).binders.length + 2) {
          // Name the answer, so that the rest of the program is a function of it.
          const { i, k } = this.fresh();
          const rest = this.reduce(args.at(-1)!, [suspend({ $: "Var", k, i })], depth + 1);
          return app(args.slice(0, -1).reduce<LTerm>((fn, arg) => app(fn, this.reduce(arg, [], depth + 1)), term), { $: "Lam", k, i, f: rest });
        }
        const generic = this.structural && this.callable(term.k);
        if (generic) return this.open(generic, args, depth);
        if (!this.structural && term.k === "List.filter.put") {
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
        if (this.structural) return this.shareLet(term, scope, args, depth);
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
        if (this.structural && args[0] && (term.k === "U32" || term.k === "F32")) {
          // The handler takes the word of the number's bits. Compute it once.
          const v = this.reduce(suspend(toWord(term.k, this.reduce(args[0], [], depth + 1))), [], depth + 1);
          const { i, k } = this.fresh();
          const f = this.reduce({ term: term.h, scope }, [suspend({ $: "Var", k, i }), ...args.slice(1)], depth + 1);
          return { $: "Let", k: [k], i: [i], q: [{ $: "Many" }], v: [v], f };
        }
        if (args[0]) return app(this.cases(node, args.slice(1), depth), this.reduce(args[0], [], depth + 1));
        return proceed({ ...term, h: visit(term.h), m: visit(term.m) });
      case "ADT":
      case "Ctr": {
        const built = { ...term, x: term.x.map(visit) };
        if (this.structural && built.$ === "Ctr" && (built.k === "U32" || built.k === "F32") && decodeU32Lit(built, built.k) === null) {
          return this.reduce(suspend(fromWord(built.k, built.x[0]!)), args, depth + 1);
        }
        return proceed(built);
      }
      case "Eql":
        return { ...term, a: visit(term.a), b: visit(term.b), T: visit(term.T) };
      case "Efq":
      case "Qua":
      case "Qnt":
        return proceed(term);
      case "Rwt":
        // A rewrite changes the type of its body, not the value.
        if (this.structural) return this.reduce({ term: term.f, scope }, args, depth + 1);
        throw new Bend2RattleUnsupportedError("specialization", `cannot specialize ${term.$}`);
      case "Rfl":
      case "Typ":
      case "Min":
        if (this.structural) return proceed(term);
        throw new Bend2RattleUnsupportedError("specialization", `cannot specialize ${term.$}`);
      default:
        throw new Bend2RattleUnsupportedError("specialization", `cannot specialize ${term.$}`);
    }
  }

  // A definition to expand at this call, unless it has a native operation or
  // is an ordinary function of the kernel.
  private callable(name: string): Definition | undefined {
    const word = WORD_DEFINITIONS.find((d) => d.name === name);
    if (word) return word;
    const helper = this.helpers.get(name) ?? this.programs.get(name);
    if (helper) return helper;
    if (!this.bundle.baseNames.has(name) || isNative(name)) return;
    const def = this.bundle.book.tlds[name];
    if (def?.$ !== "Def" || !def.v || this.structural!.isTypeLevel(name)) return;
    const { term_lower } = this.bundle.bend;
    return { name, type: term_lower(def.T, 0), body: term_lower(def.v, 0) };
  }

  // Fix the erased arguments. A function that still takes or returns another
  // function is inlined; any other becomes one ordinary definition per type.
  private open(def: Definition, args: readonly Suspension[], depth: number): LTerm {
    const types = this.structural!;
    const { binders } = telescope(def.type);
    const inline = (): LTerm => {
      if (this.reaches(def.name, def.name) && !this.helps(def.name) && !this.expanded.has(def.name)) {
        throw new Bend2RattleUnsupportedError(def.name, "recursive function that takes or returns a function");
      }
      this.used.add(def.name);
      return this.inline(def, binders, args, depth);
    };
    // Base writes some recursion as a function and helpers that call it back.
    // Fold the helpers into the function that is being entered.
    if (args.length < binders.length || this.helps(def.name) || this.expanded.has(def.name)) return inline();
    let type = def.type;
    let label = def.name;
    const fixed: (LTerm | undefined)[] = [];
    for (const [n] of binders.entries()) {
      if (type.$ !== "All") throw new TypeError("telescope changed length");
      if (type.q.$ !== "None") {
        if (types.isFunction(type.A)) return inline();
        fixed.push(undefined);
        type = type.B;
        continue;
      }
      const value = this.reduce(args[n]!, [], depth + 1);
      if (telescope(type.A).result.$ === "Typ") {
        if (hasVariable(value)) throw new Bend2RattleUnsupportedError(def.name, "type argument is not closed");
        // Name a type family by its body: Sigma's second type, for example.
        const family = telescope(type.A).binders.reduce<LTerm>((t) => (t.$ === "Lam" ? t.f : t), value);
        label += `.${types.isFunction(family) ? `Fn${n}` : types.name(family, def.name)}`;
      }
      fixed.push(value);
      type = substitute(type.B, type.i, value);
    }
    if (types.isFunction(type)) return inline();
    this.used.add(def.name);
    if (!this.opened.has(label)) {
      // Rebuild the signature without its erased binders.
      const rebuild = (t: LTerm, n: number): LTerm => {
        if (n === binders.length || t.$ !== "All") return t;
        const value = fixed[n];
        return value ? rebuild(substitute(t.B, t.i, value), n + 1) : { ...t, B: rebuild(t.B, n + 1) };
      };
      const signature = rebuild(def.type, 0);
      const live = telescope(signature).binders;
      let next = 0;
      const actual = fixed.map((value) => value ?? { $: "Var", k: live[next]!.k, i: live[next++]!.i } as LTerm);
      const body = live.reduceRight<LTerm>((f, b) => ({ $: "Lam", k: b.k, i: b.i, f }), apply(def.body, actual));
      const opened = { name: label, type: signature, body };
      this.opened.set(label, opened);
      this.origin.set(label, def.name);
      this.pending.add(opened);
    }
    const live = args.filter((_, n) => n >= binders.length || !fixed[n]);
    return live.reduce<LTerm>((f, x) => app(f, this.reduce(x, [], depth + 1)), { $: "Ref", k: label });
  }

  // Bind each argument that is not trivial, so that it is computed once.
  private inline(
    def: Definition, binders: readonly Extract<LTerm, { $: "All" }>[], args: readonly Suspension[], depth: number,
  ): LTerm {
    const kept: { readonly k: string; readonly i: number; readonly v: LTerm }[] = [];
    let type = def.type;
    const actual = args.map((arg, n): Suspension => {
      const binder = binders[n];
      const v = this.reduce(arg, [], depth + 1);
      const expected = type.$ === "All" ? type.A : undefined;
      if (type.$ === "All") type = type.q.$ === "None" ? substitute(type.B, type.i, v) : type.B;
      if (!binder || binder.q.$ === "None" || v.$ === "Var" || isConstant(v) || this.isFunctionValue(v)) return suspend(v);
      const { i, k } = this.fresh();
      // A constructor alone does not say which copy of its datatype it builds.
      kept.push({ k, i, v: v.$ === "Ctr" && expected ? { $: "Ann", x: v, T: expected } : v });
      return suspend({ $: "Var", k, i });
    });
    const f = this.reduce(suspend(def.body), actual, depth + 1);
    if (kept.length === 0) return f;
    return { $: "Let", k: kept.map((b) => b.k), i: kept.map((b) => b.i), q: kept.map(() => ({ $: "Many" })), v: kept.map((b) => b.v), f };
  }

  private helps(name: string): boolean {
    return this.header !== "" && name !== this.header && this.reaches(name, this.header) && this.reaches(this.header, name);
  }

  /** Whether a call of `from` can lead to a call of `to`. */
  private reaches(from: string, to: string): boolean {
    const seen = new Set<string>();
    const queue = [from];
    for (let name = queue.pop(); name !== undefined; name = queue.pop()) {
      for (const next of this.callees(name)) {
        if (next === to) return true;
        if (!seen.has(next)) {
          seen.add(next);
          queue.push(next);
        }
      }
    }
    return false;
  }

  private callees(name: string): ReadonlySet<string> {
    const known = this.references.get(name);
    if (known) return known;
    const found = new Set<string>();
    const def = this.bundle.book.tlds[name];
    if (def?.$ === "Def" && def.v && !isNative(name)) collectNames(this.bundle.bend.term_lower(def.v, 0), found);
    this.references.set(name, found);
    return found;
  }

  // Keep a let that names a first-order value, so that it is computed once.
  private shareLet(
    term: Extract<LTerm, { $: "Let" }>, scope: Suspension["scope"], args: readonly Suspension[], depth: number,
  ): LTerm {
    const inner = new Map(scope);
    const kept: { readonly k: string; readonly i: number; readonly q: (typeof term.q)[number]; readonly v: LTerm }[] = [];
    for (const [j, x] of term.v.entries()) {
      const v = this.reduce({ term: x, scope }, [], depth + 1);
      if (isConstant(v) || this.isFunctionValue(v)) {
        inner.set(term.i[j]!, suspend(v));
        continue;
      }
      const binder = this.fresh();
      inner.set(term.i[j]!, suspend({ $: "Var", k: binder.k, i: binder.i }));
      kept.push({ k: binder.k, i: binder.i, q: term.q[j]!, v });
    }
    const f = this.reduce({ term: term.f, scope: inner }, args, depth + 1);
    if (kept.length === 0) return f;
    return { $: "Let", k: kept.map((b) => b.k), i: kept.map((b) => b.i), q: kept.map((b) => b.q), v: kept.map((b) => b.v), f };
  }

  private isFunctionValue(term: LTerm): boolean {
    if (term.$ === "Lam" || term.$ === "Mat") return true;
    let head: LTerm = term;
    let count = 0;
    while (head.$ === "App") {
      head = head.f;
      count++;
    }
    if (head.$ !== "Ref") return false;
    const type = this.opened.get(head.k)?.type ?? this.templates.get(head.k)?.type ?? this.typeOf(head.k);
    if (!type) return false;
    const { binders, result } = telescope(type);
    return binders.length > count || (this.structural !== undefined && binders.length === count && this.structural.isFunction(result));
  }

  private typeOf(name: string): LTerm | undefined {
    const def = this.bundle.book.tlds[name];
    return def?.$ === "Def" ? this.bundle.bend.term_lower(def.T, 0) : undefined;
  }

  normalize(term: LTerm): LTerm {
    if (!this.structural && !needsReduction(term, this.special)) return term;
    return this.reduce(suspend(term), [], 0);
  }

  entry(def: Definition): LTerm {
    this.header = this.structural ? this.origin.get(def.name) ?? def.name : "";
    this.reserved.clear();
    for (let t = def.type; t.$ === "All"; t = t.B) {
      this.reserved.add(t.k.replaceAll("_", "").toLowerCase());
    }
    if (!this.structural && !this.curried.has(def.name)) return this.normalize(def.body);
    // Eta-expand a function-valued result even when a match or a partial
    // application, rather than a lambda, supplies the returned function.
    const args: Suspension[] = [];
    let type = def.type;
    while (type.$ === "All") {
      args.push(suspend({ $: "Var", k: type.k, i: type.i }));
      type = type.B;
    }
    // Run an IO program with a last step that only gives its result.
    const value = this.structural?.program(type);
    const finish: Suspension[] = value
      ? [suspend(value), suspend({ $: "Lam", k: "value", i: 0, f: { $: "Ctr", k: "Emit", x: [{ $: "Var", k: "value", i: 0 }] } })] : [];
    const result = this.reduce(suspend(def.body), [...args, ...finish], 0);
    return args.reduceRight<LTerm>((f, { term }) => {
      if (term.$ !== "Var") throw new TypeError("invalid parameter");
      return { $: "Lam", k: term.k, i: term.i, f };
    }, result);
  }

  source(name: string): string {
    return this.origin.get(name) ?? name;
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

/** Built from constructors only, so there is nothing to compute. */
function isConstant(term: LTerm): boolean {
  return term.$ === "Ref" || (term.$ === "Ctr" && term.x.every(isConstant));
}

function collectNames(term: unknown, found: Set<string>): void {
  if (Array.isArray(term)) return term.forEach((t) => collectNames(t, found));
  if (typeof term !== "object" || term === null) return;
  if ("$" in term && term.$ === "Ref" && "k" in term && typeof term.k === "string") found.add(term.k);
  Object.values(term).forEach((t) => collectNames(t, found));
}

export function prepareDefinitions(
  bundle: LoadedBendBundle,
  raw: readonly (readonly [string, BendDef])[],
  structural?: StructuralTypes,
  expanded?: ReadonlySet<string>,
) {
  const roots: Definition[] = [];
  const helpers = new Map<string, Definition>();
  const curried = new Map<string, Definition>();
  for (const [name, source] of raw) {
    const type = bundle.bend.term_lower(source.T, 0);
    const body = bundle.bend.term_lower(source.v, 0);
    const sig = signature(type);
    const def = { name, type, body };
    // An erased index, such as a length, needs no caller to fix it.
    const open = structural
      ? telescope(type).binders.some((b) => telescope(b.A).result.$ === "Typ" || structural.isFunction(b.A))
      : sig.open;
    if (open) helpers.set(name, def);
    else {
      if (sig.arity > source.n) curried.set(name, def);
      roots.push(def);
    }
  }
  const pass = new Specializer(helpers, curried, bundle, structural, expanded);
  for (const def of roots) if (structural?.program(telescope(def.type).result)) pass.programs.set(def.name, def);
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
    /** The Base or kernel definition behind a generated name. */
    source: (name: string) => pass.source(name),
  };
}
