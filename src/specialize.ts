// not Bend: b2r specializes the pinned compiler's lowered terms before emitting structural IR.
import type { BendDef, LoadedBendBundle, LTerm } from "./loader.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";
import { instances, isTemplateHelper, templateHelper } from "./templates.ts";
import { freshBinder, needsReduction } from "./applications.ts";
import { decodeU32Lit } from "./string-literals.ts";
import { literalCases } from "./literal-patterns.ts";
import { isNatTableAllowed, NAT_TABLE_MAX } from "../checker/policy/base_unsafe_policy.ts";
import { spelling } from "./names.ts";
import { NAN_BITS } from "./f32.ts";
import { components } from "./graph.ts";
import { bits32, fromWord, match, toWord, WORD_DEFINITIONS } from "./words.ts";
import { apply, claimTypeParam, collectNames, freeVariables, hasTypeVar, isNative, isStatic, mentions, StructuralTypes, substitute, telescope, typeVar, unapply, witnesses } from "./structural.ts";

/** Retry without expanding higher-order calls. */
export class NeedsClosures extends Bend2RattleUnsupportedError {}

export interface Definition {
  readonly name: string;
  readonly type: LTerm;
  readonly body: LTerm;
  /** Canonical type parameter names when this definition is polymorphic. */
  readonly typeParams?: readonly string[];
  /** A copy that gives its answer to the caller instead of emitting it. */
  readonly frame?: { readonly answer: LTerm; readonly result: LTerm; readonly under: Extract<LTerm, { $: "Var" }> };
}

// Indices from term_lower are lexical depths, not globally unique IDs.
// Keep each argument in the caller's environment until we consume it.
interface Suspension {
  readonly term: LTerm;
  readonly scope: ReadonlyMap<number, Suspension>;
  /** Already reduced once, so refs to opened definitions keep their stripped arity. */
  readonly reduced?: boolean;
}

/** What follows an IO program: `last`, as a function of the variable `i`. */
interface Rest {
  readonly rest: LTerm;
  readonly last: LTerm;
  readonly i: number;
}

function app(f: LTerm, x: LTerm): LTerm {
  return { $: "App", f, x };
}

// Both rewraps rebuild the input, not an observation of its NaN payload.
// Keep the original multiplication and avoid introducing a trip through bits.
function squareProduct(body: LTerm, input: LTerm): LTerm | undefined {
  if (input.$ !== "Var" || body.$ !== "Mat" || body.k !== "F32" || body.m.$ !== "Efq" || body.h.$ !== "Lam") return;
  const { i, f } = body.h;
  const { head, args } = unapply(f);
  if (head.$ !== "Ref" || head.k !== "F32.mul" || args.length !== 2) return;
  for (const operand of args) {
    if (operand.$ !== "Ctr" || operand.k !== "F32" || operand.x.length !== 1) return;
    const [word] = operand.x;
    if (word?.$ !== "Var" || word.i !== i) return;
  }
  return apply(head, [input, input]);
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

/** Marks an IO program that is a value, for the host to run. */
export const PROGRAM = "IO program";
/** Marks branches that go on in the same way: the type of the answer, what follows it, and the branches. */
export const JOIN = "IO join";

// What an IO(A) is applied to when nothing follows it: give the result.
function finish(result: LTerm): Suspension[] {
  return [suspend(result), suspend({ $: "Lam", k: "value", i: 0, f: { $: "Ctr", k: "Emit", x: [{ $: "Var", k: "value", i: 0 }] } })];
}

function suspend(term: LTerm): Suspension {
  return { term, scope: new Map() };
}

function ready(term: LTerm): Suspension {
  return { term, scope: new Map(), reduced: true };
}

/** Enough for any program that a person writes, and a stop for one that never ends. */
const LIMIT = 100_000;
const DEPTH = 2_048;
/** How many copies of a callback one definition may get before it is kept as data. */
const COPIES = 64;

// Try to eliminate callbacks first. Only keep them as data if that fails.
class Specializer {
  private readonly used = new Set<string>();
  private readonly templates;
  private readonly special;
  private readonly reserved = new Set<string>();
  readonly pending = new Set<Definition>();
  private readonly opened = new Map<string, Definition>();
  private readonly workers = new Set<string>();
  private frame: Definition["frame"];
  /** Kernel functions that return an IO program, which each caller continues in its own way. */
  readonly programs = new Map<string, Definition>();
  /** The types of variables that hold a function or an IO program. */
  private readonly functions = new Map<number, LTerm>();
  private readonly proofs = new Set<number>();
  private sequenced = false;
  /** The variables that stand for what follows a branch. */
  private readonly joins = new Set<number>();
  /** The source name of each opened definition, and of the one being entered. */
  private readonly origin = new Map<string, string>();
  private readonly references = new Map<string, ReadonlySet<string>>();
  private readonly groups = new Map<string, readonly string[]>();
  /** The functions that have others folded into them. */
  readonly folds = new Set<string>();
  /** The names after `!` in calls that were expanded where they stood. */
  readonly lostMarks = new Set<string>();
  private header = "";
  private polymorphic = false;
  /** How many steps are left to expand the definition being entered. */
  private remaining = LIMIT;
  /** How often each callback was called in it. */
  private readonly copies = new Map<LTerm, number>();
  private readonly constantDefs = new Map<string, boolean>();
  private readonly arrayDefs = new Map<string, boolean>();
  private readonly directArrayCtors = new Set<string>();
  private readonly arrayCtors: ReadonlySet<string>;
  private next = 0;

  constructor(
    private readonly helpers: ReadonlyMap<string, Definition>,
    private readonly curried: ReadonlyMap<string, Definition>,
    private readonly bundle: LoadedBendBundle,
    private readonly structural?: StructuralTypes,
    /** Of functions that call each other, those that leave it to another one to take the argument apart. */
    private readonly relays: ReadonlySet<string> = new Set(),
    private readonly closures = false,
  ) {
    this.templates = instances(bundle, structural !== undefined);
    this.special = new Set([...helpers.keys(), ...curried.keys(), ...this.templates.keys()]);
    const array = bundle.book.tlds.Array;
    this.arrayCtors = new Set(array?.$ === "ADT" ? array.c.map((c) => c.k) : []);
  }

  private fresh() {
    const result = freshBinder(this.reserved, this.next);
    this.next = result.next;
    return result;
  }

  // The body takes the place of the call, so nothing is left to carry its `!`.
  private expanded(ref: Extract<LTerm, { $: "Ref" }>): void {
    if (ref.b) this.lostMarks.add(ref.k);
  }

  // A call can be folded back into its caller only inside one cycle.
  // Walking the whole chain for each call would be quadratic.
  indexCalls(sources: readonly { name: string; body: LTerm }[]): void {
    for (const { name, body } of sources) this.references.set(name, collectNames(body));
    this.index(this.references.keys());
  }

  // What was indexed before does not lead to a new name, or that would have been
  // indexed with it. So a cycle through a new name has only new names.
  private index(names: Iterable<string>): void {
    for (const group of components(names, (name) => [...this.callees(name)].filter((c) => !this.groups.has(c)))) {
      for (const name of group) this.groups.set(name, group);
    }
  }

  /** The functions that call each other in a cycle through this one. */
  private group(name: string): readonly string[] {
    if (!this.groups.has(name)) this.index([name]);
    return this.groups.get(name)!;
  }

  // A constructor or match can have the same spelling at several types.
  // Keep Bend's choice under the same substitution as the term.
  private note({ term, scope }: Suspension): (() => LTerm) | undefined {
    const read = this.bundle.bend.notes.get(term);
    if (!read || !scope.size) return read;
    const close = (value: Suspension): LTerm => freeVariables(value.term, (i) => {
      const arg = value.scope.get(i);
      return arg && close(arg);
    });
    return () => close({ term: read(), scope });
  }

  private noted(node: Suspension, result: LTerm): LTerm {
    const read = this.note(node);
    if (read) this.bundle.bend.notes.set(result, read);
    return result;
  }

  // Push applications of a runtime-selected callback into its alternatives,
  // but leave each constructor's payload binders outside the application.
  private cases(node: Suspension, tail: readonly Suspension[], depth: number): LTerm {
    const { term, scope, reduced } = node;
    const sub = (t: LTerm): Suspension => ({ term: t, scope, ...(reduced && { reduced }) });
    if (term.$ === "Efq") return term;
    const branch = (handler: LTerm, fields: number): LTerm =>
      this.casesWithFields(sub(handler), fields, tail, depth);
    if (term.$ === "Lam") return branch(term, 1);
    if (term.$ !== "Mat") {
      if (this.structural) return branch(term, 1);
      throw new Bend2RattleUnsupportedError("match", term.$);
    }
    const ctor = this.bundle.book.ctrs[term.k];
    if (!ctor) throw new Bend2RattleUnsupportedError("constructor", term.k);
    const note = this.structural && ctor.n ? this.note(node)?.() : undefined;
    const domain = note?.$ === "All" && this.structural?.normalize(note.A);
    const binders = this.structural ? this.structural.fields(ctor, domain && domain.$ === "ADT" ? domain.x : []) : [];
    const known = this.structural ? witnesses(binders) : [];
    const fields = binders.map((b, n) => ({ type: b.A, witness: known[n] }));
    return { ...term, h: this.casesWithFields(sub(term.h), ctor.n, tail, depth, fields), m: this.cases(sub(term.m), tail, depth) };
  }

  private casesWithFields(
    node: Suspension, count: number, tail: readonly Suspension[], depth: number,
    types: readonly { type: LTerm; witness: LTerm | undefined }[] = [],
  ): LTerm {
    if (!count) return this.reduce(node, tail, depth + 1);
    const { term, scope, reduced } = node;
    if (term.$ !== "Lam") {
      if (!this.structural) throw new Bend2RattleUnsupportedError("match", "missing field");
      // The handler takes its fields without naming them, for example by
      // matching on the first one. Name them here.
      const binders = Array.from({ length: count }, () => this.fresh());
      for (const [n, b] of binders.entries()) this.noteFunction(b.i, types[n]?.type);
      const fields = binders.map(({ i, k }, n) => suspend(types[n]?.witness ?? { $: "Var", k, i }));
      return binders.reduceRight<LTerm>((f, { i, k }) => ({ $: "Lam", k, i, f }),
        this.reduce(node, [...fields, ...tail], depth + 1));
    }
    const { i, k } = this.fresh();
    const inner = new Map(scope);
    inner.set(term.i, suspend(types[0]?.witness ?? { $: "Var", k, i }));
    this.noteFunction(i, types[0]?.type);
    const f = this.casesWithFields({ term: term.f, scope: inner, ...(reduced && { reduced }) }, count - 1, tail, depth, types.slice(1));
    return { ...term, k, i, f };
  }

  private reduce(node: Suspension, args: readonly Suspension[], depth: number): LTerm {
    // The head of a term needs no level of its own, which a long program would run out of.
    for (;;) {
      const next = this.step(node, args, depth);
      if ("$" in next) return next;
      ({ node, args } = next);
    }
  }

  private step(node: Suspension, args: readonly Suspension[], depth: number): LTerm | { readonly node: Suspension; readonly args: readonly Suspension[] } {
    if (--this.remaining < 0 || depth > DEPTH) {
      throw new NeedsClosures(this.header || "specialization", `expansion limit exceeded: more than ${depth > DEPTH ? `${DEPTH} levels` : `${LIMIT} steps`}`);
    }
    const { term, scope, reduced } = node;
    const sub = (t: LTerm, s = scope): Suspension => ({ term: t, scope: s, ...(reduced && { reduced }) });
    const visit = (child: LTerm) => this.reduce(sub(child), [], depth + 1);
    const proceed = (value: LTerm) => args.reduce<LTerm>(
      (fn, argument) => app(fn, this.reduce(argument, [], depth + 1)), value,
    );
    switch (term.$) {
      case "App":
        // Hand on what a variable stands for. A chain of them would grow with the program.
        return { node: sub(term.f), args: [(term.x.$ === "Var" && scope.get(term.x.i)) || sub(term.x), ...args] };
      case "Var": {
        const bound = scope.get(term.i);
        if (bound) {
          if (args.length > 0 && this.structural && !this.closures) {
            const copies = (this.copies.get(bound.term) ?? 0) + 1;
            this.copies.set(bound.term, copies);
            if (copies > COPIES) throw new NeedsClosures(this.header, "a callback is called too often to expand it");
          }
          return { node: bound, args };
        }
        if (this.proofs.has(term.i)) return { $: "Rfl" };
        const type = this.functions.get(term.i);
        const known = type && telescope(type);
        if (known && this.structural!.program(known.result) && args.length === known.binders.length + 2) return this.request(term, args, depth);
        return proceed(term);
      }
      case "Ref": {
        const program = this.tailCall(term, args, depth);
        if (program) return program;
        const instance = this.templates.get(term.k);
        if (instance) {
          this.useInstance(instance);
          return proceed(term);
        }
        const effect = this.structural?.effect(term.k);
        if (effect && args.length === telescope(effect).binders.length + 2) {
          return this.request(term, args, depth);
        }
        if (this.structural && reduced && this.opened.has(term.k)) return proceed(term);
        const generic = this.structural && this.callable(term.k);
        if (generic) return this.open(generic, args, depth, term.b ? term.k : undefined);
        if (!this.structural && isTemplateHelper(term.k)) {
          this.expanded(term);
          return { node: suspend(templateHelper(this.bundle, term.k)), args };
        }
        // Curried roots already have an entry with all their arguments.
        const helper = this.helpers.get(term.k) ?? (this.closures ? undefined : this.curried.get(term.k));
        if (helper) {
          // Keep a call that only passes back a handle. Expand it if the
          // caller goes on to apply that handle.
          if (this.structural && this.curried.has(term.k)) {
            const { binders, result } = telescope(helper.type);
            if (args.length === binders.length && this.structural.arrows(result).$ === "All") return proceed(term);
          }
          this.used.add(term.k);
          this.expanded(term);
          return { node: suspend(helper.body), args };
        }
        const [domain, cond, yes, no, ...tail] = args;
        if (term.k === "Bool.pick" && domain && cond && yes && no && tail.length) {
          let result = this.reduce(domain, [], depth + 1);
          const answer = this.structural?.program(result);
          const [outer, next] = tail;
          if (answer && outer && next) {
            this.expanded(term);
            return this.goOn(answer, this.rest(next, depth), depth, (rest) => app(
              match([["True", this.reduce(yes, [outer, rest], depth + 1)], ["False", this.reduce(no, [outer, rest], depth + 1)]]),
              this.reduce(cond, [], depth + 1)));
          }
          if (this.structural) result = this.structural.arrows(result);
          if (!this.structural) {
            for (const _arg of tail) {
              if (result.$ !== "All") {
                throw new Bend2RattleUnsupportedError(term.k, "unknown callback result type");
              }
              result = result.B;
            }
            return [result, this.reduce(cond, [], depth + 1), this.reduce(yes, tail, depth + 1),
              this.reduce(no, tail, depth + 1)].reduce<LTerm>(app, term);
          }
          const kept: { readonly k: string; readonly i: number; readonly v: LTerm }[] = [];
          const condVal = this.reduce(cond, [], depth + 1);
          let condArg: LTerm = condVal;
          const tailArgs: Suspension[] = [];
          for (const arg of tail) {
            if (result.$ !== "All") {
              throw new Bend2RattleUnsupportedError(term.k, "unknown callback result type");
            }
            const expected = result.A;
            const erased = result.q.$ === "None" || isStatic(expected);
            if (!erased && this.structural.isFunction(expected)) {
              result = result.B;
              tailArgs.push(arg);
              continue;
            }
            const v = this.reduce(arg, [], depth + 1);
            result = erased ? substitute(result.B, result.i, v) : result.B;
            if (erased || v.$ === "Var" || this.isProofValue(v) || this.isConstant(v) || this.isFunctionValue(v)) {
              tailArgs.push(suspend(v));
              continue;
            }
            const { i, k } = this.fresh();
            kept.push({ k, i, v: v.$ === "Ctr" || matches(v) ? { $: "Ann", x: v, T: expected } : v });
            tailArgs.push(suspend({ $: "Var", k, i }));
          }
          if (kept.length > 0 && condVal.$ !== "Var" && !this.isConstant(condVal)) {
            const { i, k } = this.fresh();
            kept.unshift({ k, i, v: condVal });
            condArg = { $: "Var", k, i };
          }
          this.expanded(term);
          const body = app(
            match([["True", this.reduce(yes, tailArgs, depth + 1)], ["False", this.reduce(no, tailArgs, depth + 1)]]),
            condArg,
          );
          if (kept.length === 0) return body;
          return { $: "Let", k: kept.map((b) => b.k), i: kept.map((b) => b.i), q: kept.map(() => ({ $: "Many" })), v: kept.map((b) => b.v), f: body, e: true };
        }
        return proceed(term);
      }
      case "Ann":
        return args.length || term.T.$ === "All" || this.structural?.arrows(term.T).$ === "All"
          ? { node: sub(term.x), args }
          : { ...term, T: visit(term.T), x: visit(term.x) };
      case "Let": {
        if (this.structural) return this.shareLet(term, scope, args, depth, reduced);
        const inner = new Map(scope);
        for (const [j, x] of term.v.entries()) {
          const index = term.i[j];
          if (index === undefined) throw new TypeError("missing let binder");
          inner.set(index, sub(x));
        }
        return { node: sub(term.f, inner), args };
      }
      case "Lam":
      case "All": {
        const inner = new Map(scope);
        if (term.$ === "Lam" && args[0]) {
          if (this.structural && term.q?.$ !== "None" && !this.deferArg(args[0]) &&
              (uses(term.f, term.i) > 1 || this.touchesArray(args[0]))) {
            const v = this.reduce(args[0], [], depth + 1);
            if (v.$ !== "Var" && !this.isConstant(v) && !this.isTypeTerm(v) && !this.isProofValue(v) && !this.isFunctionValue(v) &&
                !matches(v) && (v.$ !== "Ctr" || this.arrayCtors.has(v.k))) {
              const { i, k } = this.fresh();
              inner.set(term.i, suspend({ $: "Var", k, i }));
              const f = this.reduce({ term: term.f, scope: inner }, args.slice(1), depth + 1);
              if (this.isTypeTerm(f)) return substitute(f, i, v);
              return { $: "Let", k: [k], i: [i], q: [{ $: "Many" }], v: [v], f, e: true };
            }
            inner.set(term.i, suspend(v));
            return { node: { term: term.f, scope: inner }, args: args.slice(1) };
          }
          inner.set(term.i, args[0]);
          return { node: sub(term.f, inner), args: args.slice(1) };
        }
        // Fresh levels and distinct printed pattern names avoid both kinds
        // of capture, even if a helper and its caller both bind `x`.
        const binder = this.fresh();
        const i = binder.i;
        const k = term.$ === "Lam" ? binder.k : term.k;
        inner.set(term.i, suspend({ $: "Var", k, i }));
        if (this.joins.has(term.i)) this.joins.add(i);
        if (term.$ === "All") {
          return { ...term, k, i, A: visit(term.A), B: this.reduce(sub(term.B, inner), [], depth + 1) };
        }
        return { ...term, k, i, f: this.reduce(sub(term.f, inner), [], depth + 1) };
      }
      case "Switch":
        return { ...term, rows: term.rows.map((r) => ({ test: visit(r.test), body: this.reduce(sub(r.body), args, depth + 1) })),
          fallback: this.reduce(sub(term.fallback), args, depth + 1) };
      case "Mat":
        if (this.structural && args[0]) {
          const { k: label, i: index } = freshBinder(this.reserved, this.next);
          const held = { $: "Var", k: label, i: index } as const;
          const cases = literalCases(term, held);
          if (cases) {
            this.fresh();
            const input = this.reduce(args[0], [], depth + 1);
            const value = input.$ === "Var" ? input : held;
            const inner = new Map(scope).set(index, suspend(value));
            const branch = (body: LTerm) => this.reduce(sub(body, inner), args.slice(1), depth + 1);
            const bindings = input === value ? [] : [{ i: index, k: label, v: input }];
            let subject: LTerm = value;
            if (term.k === "Succ" || term.k === "Zero") {
              const maxRow = cases.rows.reduce((m, r) => (typeof r.value === "number" && r.value > m ? r.value : m), -1);
              if (maxRow >= 0 && !isNatTableAllowed(maxRow + 1)) {
                throw new Bend2RattleUnsupportedError(this.header, `natural table too deep (limit ${NAT_TABLE_MAX})`);
              }
            }
            if (term.k === "F32") {
              for (const { value: bits } of cases.rows) {
                if (typeof bits !== "number" || (bits & 0x7fffffff) <= 0x7f800000 || bits === NAN_BITS) continue;
                throw new Bend2RattleUnsupportedError(this.header, `a case for the NaN 0x${bits.toString(16)}: the target has only 0x${NAN_BITS.toString(16)}`);
              }
              const { i, k } = this.fresh();
              bindings.push({ i, k, v: app({ $: "Ref", k: "F32.bits" }, value) });
              subject = { $: "Var", i, k };
            }
            const rows = cases.rows.map((r) => {
              let test: LTerm;
              if (typeof r.value !== "number") {
                test = this.reduce(suspend({ $: "Ref", k: "String.eq" }), [suspend(subject), suspend(r.value)], depth + 1);
              } else {
                const bits = bits32("U32", r.value);
                const nat = term.k === "Succ" || term.k === "Zero";
                const literal = nat ? app({ $: "Ref", k: "U32.to_nat" }, bits) : bits;
                test = apply({ $: "Ref", k: nat ? "Nat.is_eq" : "U32.is_eq" }, [subject, literal]);
              }
              return { test, body: branch(r.body) };
            });
            const result: LTerm = { $: "Switch", rows, fallback: branch(cases.fallback) };
            return bindings.reduceRight<LTerm>((f, { k, i, v }) => ({ $: "Let", k: [k], i: [i], q: [{ $: "Many" }], v: [v], f }), result);
          }
        }
        if (this.structural && args[0] && (term.k === "U32" || term.k === "F32")) {
          // The handler takes the word of the number's bits. Compute it once.
          const arg = this.fresh();
          const v = this.reduce({ term: toWord(term.k, { $: "Var", ...arg }), scope: new Map([[arg.i, args[0]]]) }, [], depth + 1);
          const { i, k } = this.fresh();
          const f = this.reduce(sub(term.h), [suspend({ $: "Var", k, i }), ...args.slice(1)], depth + 1);
          return { $: "Let", k: [k], i: [i], q: [{ $: "Many" }], v: [v], f };
        }
        if (this.structural && args[0]) {
          // Data that holds a function has no target value. Take it apart here.
          let known = this.reduce(args[0], [], depth + 1);
          if (known.$ === "Ann") known = known.x;
          if (known.$ === "Ctr" && (this.closures || this.isFunctionValue(known))) {
            let arm: LTerm = term;
            while (arm.$ === "Mat" && arm.k !== known.k) arm = arm.m;
            const given = arm.$ === "Mat" ? known.x.map(ready) : [ready(known)];
            return this.reduce(sub(arm.$ === "Mat" ? arm.h : arm), [...given, ...args.slice(1)], depth + 1);
          }
        }
        if (args[0]) return app(this.noted(node, this.cases(node, args.slice(1), depth)), this.reduce(args[0], [], depth + 1));
        return proceed({ ...term, h: visit(term.h), m: visit(term.m) });
      case "ADT":
      case "Ctr": {
        if (this.isLiteral(term)) return term;
        const built = { ...term, x: term.x.map(visit) };
        if (term.$ === "ADT" && term.k === "Sigma") {
          const orig = term.x.at(-1);
          const next = built.x.at(-1);
          if (orig?.$ === "Lam" && next?.$ === "Lam") built.x[built.x.length - 1] = { ...next, k: orig.k };
        }
        if (this.structural && built.$ === "Ctr" && (built.k === "U32" || built.k === "F32") && decodeU32Lit(built, built.k) === null) {
          const arg = this.fresh();
          return substitute(this.reduce(suspend(fromWord(built.k, { $: "Var", ...arg })), args, depth + 1), arg.i, built.x[0]!);
        }
        return proceed(this.noted(node, built));
      }
      case "Eql":
        return { ...term, a: visit(term.a), b: visit(term.b), T: visit(term.T) };
      case "Efq":
        return proceed(this.noted(node, { ...term }));
      case "Text":
      case "Values":
      case "Qua":
      case "Qnt":
        return proceed(term);
      case "Rwt":
        // A rewrite changes the type of its body, not the value.
        if (this.structural) return { node: sub(term.f), args };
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

  // Name the answer, so that the rest of the program is a function of it.
  private request(action: LTerm, args: readonly Suspension[], depth: number): LTerm {
    const { i, k } = this.fresh();
    const rest = this.reduce(args.at(-1)!, [suspend({ $: "Var", k, i })], depth + 1);
    let type = action.$ === "Ref" ? this.structural!.effect(action.k) : undefined;
    const values = args.slice(0, -1).map((arg) => {
      const value = this.reduce(arg, [], depth + 1);
      if (type?.$ !== "All") return value;
      const result = this.structural!.program(type.A);
      type = type.q.$ === "None" || isStatic(type.A) ? substitute(type.B, type.i, value) : type.B;
      const { head } = unapply(value);
      if (!result || value.$ === "Var" || (head.$ === "Ref" && head.k === PROGRAM)) return value;
      // The host is to run this one. Expand it up to its own last step.
      return app({ $: "Ref", k: PROGRAM }, this.reduce(ready(value), finish(result), depth + 1));
    });
    return app(apply(action, values), { $: "Lam", k, i, f: rest });
  }

  // One number is a word of 32 bits, so a program can hold very many of these.
  private readonly literals = new WeakMap<LTerm, boolean>();
  private isLiteral(term: LTerm): boolean {
    if (term.$ !== "Ctr") return false;
    let known = this.literals.get(term);
    if (known === undefined) this.literals.set(term, known = term.x.every((x) => this.isLiteral(x)));
    return known;
  }

  private noteFunction(i: number, type: LTerm | undefined): void {
    if (!type || !this.structural) return;
    if (this.structural.isProof(type)) this.proofs.add(i);
    const signature = this.structural.arrows(type);
    if (signature.$ === "All" || this.structural.program(signature)) this.functions.set(i, signature);
  }

  // A function that calls one from outside has to wait for the answer. Turn it
  // into an IO program: do the calls in order, then give the result to `then`.
  private sequence(term: LTerm, then: (value: LTerm) => LTerm): LTerm {
    if (!this.callsGiven(term)) return then(term);
    if (term.$ === "Switch") return { ...term,
      rows: term.rows.map((r) => ({ ...r, body: this.sequence(r.body, then) })), fallback: this.sequence(term.fallback, then) };
    const { head, args } = unapply(term);
    if (head.$ === "Var" && (this.joins.has(head.i) || head.i === this.frame?.under.i)) return this.each(args, (values) => then(apply(head, values)));
    if (args.length > 0 && head.$ === "Var") {
      const type = this.functions.get(head.i);
      if (!type) throw new Bend2RattleUnsupportedError("call", "function value of unknown type");
      const { binders, result } = telescope(type);
      if (args.length !== binders.length) throw new NeedsClosures("call", "partial application of a function from outside");
      return this.each(args, (values) => {
        const { i, k } = this.fresh();
        return apply(head, [...values, result, { $: "Lam", k, i, f: then({ $: "Var", k, i }) }]);
      });
    }
    if (args.length > 0 && head.$ === "Ref") return this.each(args, (values) => then(apply(head, values)));
    if (args.length === 1 && head.$ === "Mat") return this.sequence(args[0]!, (value) => app(this.sequenceArms(head, (t) => this.sequence(t, then)), value));
    if (term.$ === "Ctr") return this.each(term.x, (x) => then(this.noted(suspend(term), { ...term, x })));
    if (term.$ === "Ann") return this.sequence(term.x, (x) => then({ ...term, x }));
    if (term.$ === "Let") return this.each(term.v, (v) => ({ ...term, v, f: this.sequence(term.f, then) }));
    throw new NeedsClosures("call", `function from outside called inside ${term.$}`);
  }

  // The same for the steps of an IO program, whose parts can call one too.
  private settle(term: LTerm): LTerm {
    if (!this.callsGiven(term)) return term;
    if (term.$ === "Switch") return { ...term,
      rows: term.rows.map((r) => ({ ...r, body: this.settle(r.body) })), fallback: this.settle(term.fallback) };
    const { head, args } = unapply(term);
    if (args.length > 0 && head.$ === "Mat") return this.sequence(args[0]!, (value) => app(this.sequenceArms(head, (t) => this.settle(t)), value));
    if (head.$ === "Ref" && head.k === "Bool.pick") {
      const [type, cond, yes, no] = args;
      return this.sequence(cond!, (c) => apply(head, [type!, c, this.settle(yes!), this.settle(no!)]));
    }
    if (head.$ === "Ref" && head.k === JOIN) {
      return apply(head, args.map((arg) => (arg.$ === "Lam" ? { ...arg, f: this.settle(arg.f) } : arg)));
    }
    if (term.$ === "Let") return this.each(term.v, (v) => ({ ...term, v, f: this.settle(term.f) }));
    const rest = args.at(-1);
    if (rest?.$ === "Lam") return this.each(args.slice(0, -1), (values) => apply(head, [...values, { ...rest, f: this.settle(rest.f) }]));
    return this.sequence(term, (t) => t);
  }

  private each(terms: readonly LTerm[], done: (values: LTerm[]) => LTerm, values: LTerm[] = []): LTerm {
    return terms.length === 0 ? done(values) : this.sequence(terms[0]!, (v) => this.each(terms.slice(1), done, [...values, v]));
  }

  private sequenceArms(term: LTerm, leaf: (term: LTerm) => LTerm): LTerm {
    if (term.$ === "Mat") {
      const under = (t: LTerm, fields: number): LTerm => {
        if (fields === 0) return leaf(t);
        if (t.$ !== "Lam") throw new Bend2RattleUnsupportedError("match", "missing field");
        return { ...t, f: under(t.f, fields - 1) };
      };
      return this.noted(suspend(term), { ...term, h: under(term.h, this.bundle.book.ctrs[term.k]!.n), m: this.sequenceArms(term.m, leaf) });
    }
    return term.$ === "Lam" ? { ...term, f: leaf(term.f) } : term;
  }

  private callsGiven(node: unknown): boolean {
    if (typeof node !== "object" || node === null) return false;
    const term = node as LTerm;
    if (term.$ === "App") {
      const { head } = unapply(term);
      const type = head.$ === "Var" ? this.functions.get(head.i) : undefined;
      if (type && !this.structural!.program(telescope(type).result)) return true;
    }
    return Object.values(node).some((child) => this.callsGiven(child));
  }

  // An IO program that ends with a call of another, or of itself, goes on as
  // that program does. Expand other calls unless that would unfold a loop.
  private tailCall(ref: Extract<LTerm, { $: "Ref" }>, args: readonly Suspension[], depth: number): LTerm | undefined {
    if (!this.structural) return;
    const name = ref.k;
    const instance = this.templates.get(name);
    const def = instance ?? this.programs.get(name);
    if (!def) return;
    const { binders, result } = telescope(def.type);
    const value = this.structural.program(result);
    if (!value || args.length > binders.length + 2) return;
    const call = (given: readonly Suspension[]) => {
      if (instance) this.useInstance(instance);
      return given.reduce<LTerm>((fn, arg) => app(fn, this.reduce(arg, [], depth + 1)), ref);
    };
    // What comes after is not known yet. Decide when this is reduced again.
    if (args.length < binders.length + 2) return call(args);
    const next = this.rest(args.at(-1)!, depth);
    const { rest, last, i } = next;
    const ready = [...args.slice(0, -1), suspend(rest)];
    const answer = last.$ === "Ctr" && last.k === "Emit" ? last.x[0] : undefined;
    if (answer?.$ !== "Var" || answer.i !== i) {
      let head = last;
      while (head.$ === "App") head = head.f;
      const returns = head.$ === "Var" && head.i === this.frame?.under.i;
      const known = head.$ === "Var" && (returns || this.joins.has(head.i) || this.functions.has(head.i));
      if (last.$ === "App" && head.$ === "Var" && !known) return call(ready);
      // A tail call passes the stack on. Otherwise the lambda makes a frame.
      const tail = returns && last.$ === "App" && last.f === head && last.x.$ === "Var" && last.x.i === i;
      if (tail || this.reaches(name, name)) {
        const outer = this.reduce(args.at(-2)!, [], depth + 1);
        // Inside a still open bind, neither the result nor the rest is fixed.
        if (outer.$ === "Var") return call(ready);
        const resultName = this.structural.name(outer, name);
        const worker = this.structural.names.generated(`worker ${name} ${resultName}`, `${name}.into.${resultName}`);
        if (!this.workers.has(worker)) {
          const binder = this.fresh();
          const frame = { answer: value, result: outer, under: { $: "Var", i: binder.i, k: binder.k } } as const;
          this.workers.add(worker);
          this.origin.set(worker, name);
          this.pending.add({ ...def, name: worker, frame });
        }
        const inputs = args.slice(0, -2).map((a) => this.reduce(a, [], depth + 1));
        return apply({ ...ref, k: worker }, [...inputs, tail ? head : rest]);
      }
      if (!instance) this.used.add(name);
      this.expanded(ref);
      return this.inline(def, binders, args, depth, next);
    }
    return call(args.slice(0, -2));
  }

  private useInstance(instance: Definition): void {
    this.used.add(instance.name);
    this.pending.add(instance);
  }

  private definition(name: string): BendDef | undefined {
    const def = this.bundle.implemented.get(name) ?? this.bundle.book.tlds[name];
    return def?.$ === "Def" ? def : undefined;
  }

  // A definition to expand at this call, unless it has a native operation or
  // is an ordinary function of the kernel that does not call this one back.
  private callable(name: string): Definition | undefined {
    const word = WORD_DEFINITIONS.find((d) => d.name === name);
    if (word) return word;
    const helper = this.helpers.get(name) ?? this.programs.get(name);
    if (helper) return helper;
    const inLibrary = this.bundle.libraryNames.has(name) || this.bundle.implemented.has(name);
    if (!(inLibrary || this.helps(name)) || isNative(name)) return;
    const def = this.definition(name);
    if (!def?.v || this.structural!.isTypeLevel(name)) return;
    const { term_lower } = this.bundle.bend;
    const type = term_lower(def.T, 0);
    // Whatever holds an equality proof is dropped later, so it needs no definition;
    // compound proposition helpers stay callable on demand if a runtime def uses them.
    return this.structural!.isProof(telescope(type).result) ? undefined : { name, type, body: term_lower(def.v, 0) };
  }

  // Fix the erased arguments. A function that still takes or returns another
  // function is inlined; any other becomes one ordinary definition per type.
  // `bang` is the name after `!`, if the call has one.
  private open(def: Definition, args: readonly Suspension[], depth: number, bang?: string): LTerm {
    const types = this.structural!;
    const { binders, result } = telescope(def.type);
    const mark = bang !== undefined && { b: true };
    if (this.closures && result.$ === "Var" && this.reaches(def.name, def.name)) {
      const product = this.product(def, binders, result.i, args, depth, bang);
      if (product) return product;
    }
    // An alias can expose a callback before the IO result. It needs the
    // same tail calls and frame workers as other recursive programs.
    if (this.closures && !this.programs.has(def.name) && types.program(result) &&
        !binders.some((b) => b.q.$ === "None" || isStatic(b.A)) && this.reaches(def.name, def.name)) {
      this.used.add(def.name);
      this.programs.set(def.name, def);
      this.pending.add(def);
      const call = this.tailCall({ $: "Ref", k: def.name, ...mark }, args, depth);
      if (call) return call;
    }
    const inline = (): LTerm => {
      if (this.reaches(def.name, def.name) && !this.helps(def.name)) {
        throw new NeedsClosures(def.name, "recursive function that takes or returns a function");
      }
      this.used.add(def.name);
      if (bang !== undefined) this.lostMarks.add(bang);
      return this.inline(def, binders, args, depth);
    };
    // Some recursion is written as a function and helpers that call it back.
    // Fold the helpers into the function that is being entered.
    if (this.helps(def.name)) {
      this.folds.add(this.header);
      return inline();
    }
    // Defunctionalization creates monomorphic closure types, so inside a
    // polymorphic definition non-recursive higher-order helpers must still inline.
    const keep = this.closures && !types.program(result) && (!this.polymorphic || this.reaches(def.name, def.name));
    // No type has to escape the caller when a callback forces expansion.
    if (!keep && (args.length < binders.length || binders.some((b) => b.q.$ !== "None" && b.A.$ === "All" && !isStatic(b.A)))) return inline();
    let type = def.type;
    const parts: string[] = [];
    const fixed: (LTerm | undefined)[] = [];
    const polyTypes: { readonly name: string; readonly actual: LTerm }[] = [];
    const tpScope = types.names.typeParams();
    for (const [n] of binders.entries()) {
      if (type.$ !== "All") throw new TypeError("telescope changed length");
      if (type.q.$ !== "None" && !isStatic(type.A)) {
        if (!keep && types.takesCallback(type.A)) return inline();
        // A polymorphic consumer only has a calling convention at its
        // use site. Expose the result type before building closures.
        if (keep && !this.reaches(def.name, def.name)) {
          const { result, binders } = telescope(types.arrows(type.A));
          if (result.$ === "Var" && binders.some((b) => b.A.$ === "Typ" && b.i === result.i)) return inline();
        }
        fixed.push(undefined);
        type = type.B;
        continue;
      }
      const arg = args[n];
      if (!arg) return inline();
      // Check the self-call before replacing A by this instance's type.
      if (this.header === def.name && type.A.$ === "Typ" && types.grows(arg.term, type.i)) {
        throw new Bend2RattleUnsupportedError(def.name, `type argument ${type.k} grows in a recursive call; infinitely many specializations`);
      }
      let value = this.reduce(arg, [], depth + 1);
      if (telescope(type.A).result.$ === "Typ") {
        // A value can choose between types, but the target type is the same for
        // every value. A variable that stands for a type itself has no name.
        if (types.isOpen(value) && types.isFunction(value) && !this.reaches(def.name, def.name)) return inline();
        value = types.withoutValues(value, def.name);
        if (type.A.$ === "Typ" && hasTypeVar(value)) {
          const tp = claimTypeParam(type.k, tpScope);
          const canonical = typeVar(tp);
          polyTypes.push({ name: tp, actual: value });
          parts.push(`*${n}`);
          fixed.push(canonical);
          type = substitute(type.B, type.i, canonical);
          continue;
        }
        // Name a type family by its body: Sigma's second type, for example.
        const family = types.familyBody(type.A, value);
        parts.push(!this.closures && types.isFunction(family) ? `Fn${n}` : types.name(family, def.name));
      } else if (type.q.$ === "None" && types.isFunction(type.A)) {
        parts.push(value.$ === "Ref" ? spelling(value.k) : `Fn${n}`);
      }
      fixed.push(value);
      type = substitute(type.B, type.i, value);
    }
    if (types.isFunction(type)) return inline();
    // Share the supplied arguments of a partial call. In particular, the
    // next application of twice descends into its captured function.
    if (args.length < binders.length && !this.reaches(def.name, def.name)) {
      this.used.add(def.name);
      if (bang !== undefined) this.lostMarks.add(bang);
      return this.expand(def, binders, args, depth, true);
    }
    this.used.add(def.name);
    const allPoly = polyTypes.length > 0 && parts.every((p) => p.startsWith("*"));
    const keyParts = allPoly ? [`*poly:${polyTypes.length}`] : parts;
    const visibleParts = parts.filter((p) => !p.startsWith("*"));
    const original = allPoly || (!parts.length && (this.bundle.libraryNames.has(def.name) || keep && fixed.every((v) => !v)));
    const label = original && !def.name.includes(" ") ? def.name
      : types.names.generated(JSON.stringify([def.name, ...keyParts]), [spelling(def.name), ...visibleParts].join("."));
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
      const product = def.name === "F32.square" && this.bundle.baseNames.has(def.name) &&
        actual.length === 1 && actual[0] ? squareProduct(def.body, actual[0]) : undefined;
      const body = live.reduceRight<LTerm>((f, b) => ({ $: "Lam", k: b.k, i: b.i, f }), product ?? apply(def.body, actual));
      const opened: Definition = {
        name: label,
        type: signature,
        body,
        ...(polyTypes.length > 0 && { typeParams: polyTypes.map((p) => p.name) }),
      };
      this.opened.set(label, opened);
      this.origin.set(label, def.name);
      this.pending.add(opened);
    }
    const live = args.filter((_, n) => n >= binders.length || !fixed[n]);
    return [...polyTypes.map((p) => p.actual), ...live.map((x) => this.reduce(x, [], depth + 1))]
      .reduce<LTerm>((f, x) => app(f, x), { $: "Ref", k: label, ...mark });
  }

  /** Open a purely parametric kernel definition with canonical type variables. */
  openPolymorphic(def: Definition): Definition | undefined {
    const types = this.structural!;
    const tld = this.bundle.book.tlds[def.name];
    if (tld?.$ === "Def" && tld.u) return;
    const { binders, result } = telescope(def.type);
    if (types.isFunction(result) || types.takesCallback(result)) return;
    let hasTyp = false;
    for (const b of binders) {
      if (b.A.$ === "Qnt") continue;
      if (b.A.$ === "Typ") {
        hasTyp = true;
        continue;
      }
      if (telescope(b.A).result.$ === "Typ" || types.takesCallback(b.A) || types.isFunction(b.A)) return;
      if (types.isProof(b.A) || types.isProposition(b.A)) return;
      if (b.q.$ === "None" && !isStatic(b.A)) return;
    }
    if (!hasTyp) return;
    const normResult = types.normalize(result);
    if (types.isProposition(result) || types.isPredicate(normResult)) return;
    if (normResult.$ === "Ref" || normResult.$ === "App") {
      const { head } = unapply(normResult);
      if (head.$ === "Ref" && types.isTypeLevel(head.k) && types.isNonData(normResult)) return;
    }
    const unsupported = (node: unknown, inMatFallback = false): boolean => {
      if (Array.isArray(node)) return node.some((x) => unsupported(x));
      if (typeof node !== "object" || node === null) return false;
      if ("$" in node) {
        if (node.$ === "Rwt" || (node.$ === "Efq" && !inMatFallback)) return true;
        if (node.$ === "Mat" && "h" in node && "m" in node) return unsupported(node.h) || unsupported(node.m, true);
        if ("k" in node && typeof node.k === "string") {
          if (node.$ === "ADT") {
            const adt = this.bundle.book.tlds[node.k];
            if (adt?.$ === "ADT" && adt.c.length === 0) return true;
          }
          if (node.$ === "Ref" && ["Empty", "Empty.absurd", "Array.fork", "Array.join", "Array.get_unchecked"].includes(node.k)) return true;
        }
      }
      return Object.values(node).some((x) => unsupported(x));
    };
    if (unsupported(def.type) || unsupported(def.body)) return;
    const tpScope = types.names.typeParams();
    const args: Suspension[] = binders.map((b) => {
      if (b.A.$ === "Qnt") return suspend({ $: "Qua", q: { $: "Many" } });
      if (b.A.$ === "Typ") return suspend(typeVar(claimTypeParam(b.k, tpScope)));
      return suspend({ $: "Var", k: b.k, i: b.i });
    });
    const call = this.open(def, args, 0);
    const { head } = unapply(call);
    return head.$ === "Ref" ? this.opened.get(head.k) : undefined;
  }

  // A result of the form forall R. (A -> B -> ... -> R) -> R is a
  // product. Recur at one layout rather than specializing on the type and
  // continuation of each consumer. Only the indices may depend on a field.
  private product(
    def: Definition, binders: readonly Extract<LTerm, { $: "All" }>[], result: number,
    args: readonly Suspension[], depth: number, bang?: string,
  ): LTerm | undefined {
    const r = binders.at(-2);
    const k = binders.at(-1);
    if (r?.A.$ !== "Typ" || r.i !== result || !k || !this.bundle.libraryNames.has("Pair")) return;
    const { binders: fields, result: ret } = telescope(k.A);
    if (ret.$ !== "Var" || ret.i !== result || fields.length < 2 ||
        fields.some((b) => isStatic(b.A) || b.q.$ === "None" || mentions(b.A, result))) return;
    const prefix = binders.slice(0, -2);
    if (args.length < prefix.length) return;
    const variable = ({ k, i }: { k: string; i: number }): LTerm => ({ $: "Var", k, i });
    const params = fields.map(() => this.fresh());
    const pair = (xs: LTerm[], type: boolean) => xs.reduceRight((tail, x): LTerm => type
      ? app(app({ $: "Ref", k: "Pair" }, x), tail)
      : { $: "Ctr", k: "Tuple", x: [x, tail] });
    const layout = pair(fields.map((b) => b.A), true);
    const pack = params.reduceRight<LTerm>((f, b) => ({ $: "Lam", ...b, f }), pair(params.map(variable), false));
    const type = prefix.reduceRight<LTerm>((B, b) => ({ ...b, B }), layout);
    const body = apply(def.body, [...prefix.map(variable), layout, pack]);
    const packed = prefix.reduceRight<LTerm>((f, { k, i }) => ({ $: "Lam", k, i, f }), body);
    // Reducing the consumer revisits the call. Give the packed producer
    // its own name so it cannot be mistaken for the original helper.
    const name = this.structural!.names.generated(`product ${def.name}`, `${spelling(def.name)}.product`);
    this.used.add(def.name);
    const value = this.open({ name, type, body: packed }, args.slice(0, prefix.length), depth + 1, bang);
    const consumer = this.fresh();
    const unpack = (x: LTerm, n: number): LTerm => {
      const last = n === params.length - 2;
      const rest = last ? params[n + 1]! : this.fresh();
      const f = last ? apply(variable(consumer), params.map(variable)) : unpack(variable(rest), n + 1);
      const h: LTerm = { $: "Lam", ...params[n]!, f: { $: "Lam", ...rest, f } };
      return app({ $: "Mat", k: "Tuple", h, m: { $: "Efq" } }, x);
    };
    const held = this.fresh();
    const use: LTerm = { $: "Lam", ...this.fresh(), f: { $: "Lam", ...consumer, f: unpack(variable(held), 0) } };
    return this.reduce({ term: use, scope: new Map([[held.i, ready(value)]]) }, args.slice(prefix.length), depth + 1);
  }

  /** What follows an IO program, as a function of its answer. */
  private rest(next: Suspension, depth: number): Rest {
    const { i, k } = this.fresh();
    const last = this.reduce(next, [suspend({ $: "Var", k, i })], depth + 1);
    return { rest: { $: "Lam", k, i, f: last }, last, i };
  }

  // Every branch of an IO program goes on with what follows it. If that has
  // branches of its own, a copy in each would double the output at every step.
  // Then keep one copy, and let the branches refer to it.
  private goOn(answer: LTerm, { rest, last }: Rest, depth: number, program: (rest: Suspension) => LTerm): LTerm {
    if (!branches(last) || this.structural!.isFunction(answer)) return program(ready(rest));
    const { i, k } = this.fresh();
    this.joins.add(i);
    const body = program(suspend({ $: "Var", k, i }));
    if (uses(body, i) > 1) return apply({ $: "Ref", k: JOIN }, [answer, rest, { $: "Lam", k, i, f: body }]);
    return this.reduce({ term: body, scope: new Map([[i, ready(rest)]]), reduced: true }, [], depth + 1);
  }

  private inline(
    def: Definition, binders: readonly Extract<LTerm, { $: "All" }>[], args: readonly Suspension[], depth: number, next?: Rest,
  ): LTerm {
    const answer = args.length === binders.length + 2 && this.structural!.program(this.resultOf(def, args, depth));
    if (!answer) return this.expand(def, binders, args, depth);
    return this.goOn(answer, next ?? this.rest(args.at(-1)!, depth), depth, (rest) => this.expand(def, binders, [...args.slice(0, -1), rest], depth));
  }

  /** The type of a call, once its erased arguments are known. */
  private resultOf(def: Definition, args: readonly Suspension[], depth: number): LTerm {
    let type = def.type;
    for (let n = 0; type.$ === "All"; n++) type = type.q.$ === "None" ? substitute(type.B, type.i, this.reduce(args[n]!, [], depth + 1)) : type.B;
    return type;
  }

  // Bind each argument that is not trivial, so that it is computed once.
  private expand(
    def: Definition, binders: readonly Extract<LTerm, { $: "All" }>[], args: readonly Suspension[], depth: number,
    capture = false,
  ): LTerm {
    const kept: { readonly k: string; readonly i: number; readonly v: LTerm }[] = [];
    let type = def.type;
    const actual = args.map((arg, n): Suspension => {
      if (this.structural && type.$ !== "All") type = this.structural.arrows(type);
      const binder = type.$ === "All" ? type : binders[n];
      const expected = type.$ === "All" ? type.A : undefined;
      // Expand a function where it is called.
      if (!expected || (!capture && binder?.q.$ !== "None" && this.structural!.isFunction(expected))) {
        if (type.$ === "All") type = type.B;
        return arg;
      }
      const v = this.reduce(arg, [], depth + 1);
      if (type.$ === "All") type = type.q.$ === "None" || isStatic(type.A) ? substitute(type.B, type.i, v) : type.B;
      if (!binder || binder.q.$ === "None" || isStatic(binder.A) || v.$ === "Var" || this.isProofValue(v) || (!capture && (this.isConstant(v) || this.isFunctionValue(v)))) return ready(v);
      const { i, k } = this.fresh();
      if (capture) this.noteFunction(i, expected);
      // A constructor alone does not say which copy of its datatype it builds.
      kept.push({ k, i, v: expected && (capture || v.$ === "Ctr" || matches(v)) ? { $: "Ann", x: v, T: expected } : v });
      return suspend({ $: "Var", k, i });
    });
    const f = this.reduce(suspend(def.body), actual, depth + 1);
    if (kept.length === 0) return f;
    return { $: "Let", k: kept.map((b) => b.k), i: kept.map((b) => b.i), q: kept.map(() => ({ $: "Many" })), v: kept.map((b) => b.v), f, e: true };
  }

  /** Whether this function and the one being entered call each other, and this is the one to fold. */
  private helps(name: string): boolean {
    // Folding a direct self-call into another definition expands it forever.
    if (this.closures && name !== this.header && this.callees(name).has(name)) return false;
    return this.header !== "" && name !== this.header && (this.relays.has(name) || !this.relays.has(this.header))
      && this.group(name) === this.group(this.header);
  }

  /** Whether a call of `from` can lead to a call of `to`. */
  private reaches(from: string, to: string): boolean {
    if (from === to) return this.group(from).length > 1 || this.callees(from).has(from);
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
    const def = this.definition(name);
    const body = def?.v && !isNative(name) ? this.bundle.bend.term_lower(def.v, 0) : undefined;
    const found = collectNames(body);
    if (body && this.hasArrayCtor(body)) this.directArrayCtors.add(name);
    this.references.set(name, found);
    return found;
  }

  // Keep a let that names a first-order value, so that it is computed once.
  private shareLet(
    term: Extract<LTerm, { $: "Let" }>, scope: Suspension["scope"], args: readonly Suspension[], depth: number, reduced?: boolean,
  ): LTerm {
    const inner = new Map(scope);
    const kept: { readonly k: string; readonly i: number; readonly q: (typeof term.q)[number]; readonly v: LTerm }[] = [];
    for (const [j, x] of term.v.entries()) {
      // Nothing at run time uses an erased let. Its value may not even end.
      if (term.q[j]!.$ === "None") {
        inner.set(term.i[j]!, { term: x, scope, ...(reduced && { reduced }) });
        continue;
      }
      const node: Suspension = { term: x, scope, ...(reduced && { reduced }) };
      const v = this.reduce(node, [], depth + 1);
      const T = x.$ === "App" ? this.note(node)?.() : undefined;
      if (this.isConstant(v) || this.isTypeTerm(v) || this.isFunctionValue(v) || this.isProofValue(v) || (T && this.structural?.arrows(T).$ === "All")) {
        inner.set(term.i[j]!, ready(v));
        continue;
      }
      const binder = this.fresh();
      inner.set(term.i[j]!, suspend({ $: "Var", k: binder.k, i: binder.i }));
      // There may be no live arm from which to infer the result.
      kept.push({ k: binder.k, i: binder.i, q: term.q[j]!, v: T && matches(v) ? { $: "Ann", x: v, T } : v });
    }
    const f = this.reduce({ term: term.f, scope: inner, ...(reduced && { reduced }) }, args, depth + 1);
    if (kept.length === 0) return f;
    // The values were reduced where the let stands, so they still do not see each other.
    return { $: "Let", k: kept.map((b) => b.k), i: kept.map((b) => b.i), q: kept.map((b) => b.q), v: kept.map((b) => b.v), f,
      ...(term.p && { p: true }) };
  }

  /** Whether `term` stands for a type or quantity rather than a run-time value. */
  private isTypeTerm(term: LTerm): boolean {
    if (term.$ === "ADT" || term.$ === "All" || term.$ === "Typ" || term.$ === "Qnt" || term.$ === "Qua" || term.$ === "Min" || term.$ === "Eql") return true;
    if (term.$ === "Ann") return this.isTypeTerm(term.x);
    const { head } = unapply(term);
    return head.$ === "Ref" && (head.k.startsWith("#") || this.bundle.book.tlds[head.k]?.$ === "ADT" || this.structural?.isTypeLevel(head.k) === true);
  }

  private hasArrayCtor(term: unknown): boolean {
    if (this.arrayCtors.size === 0 || typeof term !== "object" || term === null) return false;
    if ("$" in term && term.$ === "Ctr" && "k" in term && typeof term.k === "string" && this.arrayCtors.has(term.k)) return true;
    return Object.values(term).some((t) => this.hasArrayCtor(t));
  }

  private defTouchesArray(name: string): boolean {
    const known = this.arrayDefs.get(name);
    if (known !== undefined) return known;
    const seen = new Set<string>();
    const queue = [name];
    for (let cur = queue.pop(); cur !== undefined; cur = queue.pop()) {
      if (cur.startsWith("Array.")) {
        this.arrayDefs.set(name, true);
        return true;
      }
      if (seen.has(cur)) continue;
      seen.add(cur);
      const cached = this.arrayDefs.get(cur);
      if (cached === true) {
        this.arrayDefs.set(name, true);
        return true;
      }
      if (cached === false) continue;
      const nexts = this.callees(cur);
      if (this.directArrayCtors.has(cur)) {
        this.arrayDefs.set(name, true);
        return true;
      }
      for (const next of nexts) if (!seen.has(next)) queue.push(next);
    }
    this.arrayDefs.set(name, false);
    return false;
  }

  private touchesArray({ term, scope }: Suspension, seen = new Set<Suspension>()): boolean {
    if (this.arrayCtors.size === 0) return false;
    switch (term.$) {
      case "Ref":
        return this.defTouchesArray(term.k);
      case "Ctr":
        return this.arrayCtors.has(term.k) || term.x.some((x) => this.touchesArray({ term: x, scope }, seen));
      case "Var": {
        const bound = scope.get(term.i);
        if (!bound || seen.has(bound)) return false;
        seen.add(bound);
        return this.touchesArray(bound, seen);
      }
      case "App":
        return this.touchesArray({ term: term.f, scope }, seen) || this.touchesArray({ term: term.x, scope }, seen);
      case "Ann":
        return this.touchesArray({ term: term.x, scope }, seen);
      case "Let":
        return term.v.some((v) => this.touchesArray({ term: v, scope }, seen)) || this.touchesArray({ term: term.f, scope }, seen);
      case "Switch":
        return term.rows.some((r) => this.touchesArray({ term: r.test, scope }, seen) || this.touchesArray({ term: r.body, scope }, seen)) ||
          this.touchesArray({ term: term.fallback, scope }, seen);
      case "Mat":
        return this.touchesArray({ term: term.h, scope }, seen) || this.touchesArray({ term: term.m, scope }, seen);
      default:
        return false;
    }
  }

  /** Built from non-array constructors, literals, static types, or pure constant 0-arg defs. */
  private isConstant(term: LTerm): boolean {
    if (term.$ === "Text" || term.$ === "Values") return true;
    if (term.$ === "Ref") {
      if (term.b) return false;
      if (this.isTypeTerm(term)) return true;
      return this.isConstantDef(term.k);
    }
    if (term.$ === "Ctr") {
      if (this.arrayCtors.has(term.k)) return false;
      return term.x.every((x) => this.isConstant(x));
    }
    return false;
  }

  private isConstantDef(name: string): boolean {
    const known = this.constantDefs.get(name);
    if (known !== undefined) return known;
    this.constantDefs.set(name, false);
    const def = this.definition(name);
    if (!def?.v || def.n !== 0 || def.i) return false;
    let body = this.bundle.bend.term_lower(def.v, 0);
    while (body.$ === "Ann") body = body.x;
    const constant = this.isConstant(body);
    this.constantDefs.set(name, constant);
    return constant;
  }

  /** Whether a lambda argument should stay suspended rather than being evaluated into a let. */
  private deferArg({ term, scope }: Suspension): boolean {
    if (term.$ === "Var") return !scope.has(term.i);
    if (term.$ === "Lam" || term.$ === "Mat" || term.$ === "Efq" || term.$ === "Rfl" || term.$ === "Text" || term.$ === "Values") return true;
    return this.isTypeTerm(term) || this.isFunctionValue(term);
  }

  private isProofValue(term: LTerm): boolean {
    if (term.$ === "Ann") return this.structural!.isProof(term.T) || this.isProofValue(term.x);
    if (term.$ === "Rfl") return true;
    const { head, args } = unapply(term);
    const type = head.$ === "Ref" ? this.typeOf(head.k) : undefined;
    if (!type) return false;
    const { binders, result } = telescope(type);
    return binders.length === args.length && this.structural!.isProof(result);
  }

  private isFunctionValue(term: LTerm): boolean {
    if (term.$ === "Lam" || term.$ === "Mat" || term.$ === "Efq") return true;
    let head: LTerm = term;
    let count = 0;
    const args: LTerm[] = [];
    while (head.$ === "App") {
      args.unshift(head.x);
      head = head.f;
      count++;
    }
    if (term.$ === "Ctr") return term.x.some((x) => this.isFunctionValue(x));
    if (term.$ === "Ann") return this.isFunctionValue(term.x);
    if (term.$ === "Let") return this.isFunctionValue(term.f);
    if (head.$ === "Ref" && head.k === "Bool.pick" && count === 4 && this.structural) {
      return this.structural.isFunction(args[0]!) || this.structural.program(args[0]!) !== undefined;
    }
    // A match in function position can still return a function. In
    // particular, the two arguments that run an IO program go to each arm.
    if (this.closures && head.$ === "Mat" && count === 1) {
      let body = head.h;
      for (let n = this.bundle.book.ctrs[head.k]!.n; n > 0 && body.$ === "Lam"; n--) body = body.f;
      return this.isFunctionValue(body);
    }
    if (head.$ !== "Ref" && head.$ !== "Var") return false;
    const type = head.$ === "Var" ? this.functions.get(head.i) : this.opened.get(head.k)?.type ?? this.templates.get(head.k)?.type ?? this.typeOf(head.k);
    if (!type) return false;
    const { binders, result } = telescope(type);
    return binders.length > count || (this.structural !== undefined && binders.length === count && this.structural.isFunction(result));
  }

  private typeOf(name: string): LTerm | undefined {
    const def = this.definition(name);
    return def && this.bundle.bend.term_lower(def.T, 0);
  }

  normalize(term: LTerm): LTerm {
    if (!this.structural && !needsReduction(term, this.special)) return term;
    return this.reduce(suspend(term), [], 0);
  }

  // Stored closures are opened later, after the last definition has been
  // expanded. Lexical levels must still refer to their own parameters.
  scope(def: Definition): void {
    this.remaining = LIMIT;
    this.copies.clear();
    this.functions.clear();
    this.proofs.clear();
    this.header = this.structural ? this.source(def.name) : "";
    this.polymorphic = Boolean(def.typeParams?.length);
    this.frame = def.frame;
    this.reserved.clear();
    for (let t = def.type; t.$ === "All"; t = t.B) {
      this.reserved.add(t.k.replaceAll("_", "").toLowerCase());
      this.noteFunction(t.i, t.A);
    }
  }

  /** The definition with everything expanded. If it calls a function from outside, it becomes an IO program. */
  enter(def: Definition): Definition {
    this.scope(def);
    this.sequenced = false;
    const body = this.entry(def);
    if (!this.sequenced) return { ...def, body };
    const program = (type: LTerm): LTerm => type.$ === "All" ? { ...type, B: program(type.B) } : app({ $: "Ref", k: "IO" }, type);
    return { ...def, type: program(def.type), body };
  }

  isUsed(name: string): boolean {
    return this.used.has(name);
  }

  use(name: string): void {
    this.used.add(name);
  }

  entry(def: Definition): LTerm {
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
    const end = def.frame ? [suspend(def.frame.result), suspend(def.frame.under)] : value ? finish(value) : [];
    let result = this.reduce(suspend(def.body), [...args, ...end], 0);
    if (this.structural && !this.closures && this.callsGiven(result)) {
      this.sequenced = !value;
      result = value ? this.settle(result) : this.sequence(result, (x) => ({ $: "Ctr", k: "Emit", x: [x] }));
    }
    return args.reduceRight<LTerm>((f, { term }) => {
      if (term.$ !== "Var") throw new TypeError("invalid parameter");
      return { $: "Lam", k: term.k, i: term.i, f };
    }, result);
  }

  // The field type tells us how many arguments a stored value still needs.
  invoke(term: LTerm, type: LTerm) {
    const types = this.structural!;
    const { binders, result } = telescope(types.arrows(type));
    const args = binders.map((b) => {
      const { i, k } = this.fresh();
      this.noteFunction(i, b.A);
      return { $: "Var", i, k } as const;
    });
    const answer = types.program(result);
    const body = this.reduce(ready(term), [...args.map(suspend), ...(answer ? finish(answer) : [])], 0);
    return { args, body };
  }

  source(name: string): string {
    return this.origin.get(name) ?? name;
  }

  /** The open definitions that no caller closes. */
  uncalled(): string[] {
    return [...this.helpers.keys()].filter((name) => !this.used.has(name));
  }

  finish(): readonly string[] {
    const [name] = this.uncalled();
    if (name && !this.structural) {
      throw new Bend2RattleUnsupportedError(name, "open higher-order or generic definition has no concrete caller");
    }
    return [...this.used].map(spelling).sort();
  }
}

function matches(term: LTerm): boolean {
  if (term.$ === "Let") return matches(term.f);
  const { head } = unapply(term);
  return head.$ === "Mat" || head.$ === "Efq";
}

/** Whether a program can go one of several ways here. */
function branches(term: unknown): boolean {
  if (typeof term !== "object" || term === null) return false;
  const t = term as LTerm;
  return (t.$ === "Mat" && t.m.$ !== "Efq") || Object.values(term).some(branches);
}

/** How often a term uses a variable. */
function uses(term: unknown, i: number): number {
  if (typeof term !== "object" || term === null) return 0;
  const t = term as LTerm;
  return t.$ === "Var" ? Number(t.i === i) : Object.values(term).reduce<number>((n, x) => n + uses(x, i), 0);
}

export function prepareDefinitions(
  bundle: LoadedBendBundle,
  raw: readonly (readonly [string, BendDef])[],
  structural?: StructuralTypes,
  relays?: ReadonlySet<string>,
  closures = false,
  laws: readonly { readonly name: string; readonly type: LTerm; readonly typeParams?: readonly string[] }[] = [],
) {
  const roots: Definition[] = [];
  const helpers = new Map<string, Definition>();
  const curried = new Map<string, Definition>();
  // A named arrow can already have a representation: a handle from outside.
  // Do not add parameters to a definition that only passes handles on.
  const forwards = (term: LTerm, n: number): boolean => {
    if (term.$ === "Ann") return forwards(term.x, n);
    if (term.$ === "Let") return forwards(freeVariables(term.f, (i) => term.v[term.i.indexOf(i)]), n);
    if (term.$ === "Lam") return n > 0 && forwards(term.f, n - 1);
    if (term.$ === "Mat") return n > 0 && forwards(term.h, n - 1 + bundle.book.ctrs[term.k]!.n) && forwards(term.m, n);
    if (term.$ === "Efq") return true;
    if (term.$ === "Var") return n === 0;
    const { head, args } = unapply(term);
    if (head.$ === "Mat") return forwards(head, n + args.length);
    if (head.$ !== "Ref") return false;
    if (head.k === "Bool.pick" && args.length === 4) return forwards(args[2]!, n) && forwards(args[3]!, n);
    const def = curried.get(head.k);
    return def !== undefined && telescope(def.type).binders.length === n + args.length;
  };
  const called = new Set<string>();
  const sources = raw.map(([name, source]) => {
    const body = bundle.bend.term_lower(source.v, 0);
    if (structural) collectNames(body, called);
    return { name, source, body };
  });
  for (const { name, source, body } of sources) {
    const declared = bundle.bend.term_lower(source.T, 0);
    const expanded = structural ? structural.arrows(declared) : declared;
    const sig = signature(expanded);
    const arity = telescope(declared).binders.length;
    const type = sig.arity > arity && forwards(body, arity) ? declared : expanded;
    const def = { name, type, body };
    // A record supplied only by the host already holds callback handles.
    // Only a local caller can put a lambda into one.
    const open = structural
      ? telescope(type).binders.some((b) => telescope(b.A).result.$ === "Typ" ||
        (called.has(name) ? structural.takesCallback(b.A) : structural.isFunction(b.A)))
      : sig.open;
    if (open) helpers.set(name, def);
    else {
      if (sig.arity > source.n) curried.set(name, def);
      roots.push(def);
    }
  }
  const pass = new Specializer(helpers, curried, bundle, structural, relays, closures);
  if (structural) pass.indexCalls(sources);
  for (const def of roots) if (structural?.program(telescope(def.type).result)) pass.programs.set(def.name, def);
  const definitions = roots.map(d => pass.enter(d));
  const entries = new Set(roots.map((d) => d.name));
  // Nothing here gives these their function arguments, so the host will.
  if (structural) {
    for (const [name, def] of helpers) {
      if (pass.isUsed(name) || telescope(def.type).binders.some((b) => telescope(b.A).result.$ === "Typ")) continue;
      pass.use(name);
      entries.add(name);
      definitions.push(pass.enter(def));
    }
  }
  // A law can be the only one to mention a function.
  for (const { name, type, typeParams } of laws) {
    pass.scope({ name, type, body: type, ...(typeParams?.length && { typeParams }) });
    pass.normalize(type);
  }
  // Open purely parametric kernel definitions that nothing called at a concrete type.
  if (structural) {
    for (const [name, def] of helpers) {
      if (pass.isUsed(name)) continue;
      const opened = pass.openPolymorphic(def);
      if (opened) entries.add(opened.name);
    }
  }
  const entered = new Set(definitions.map((d) => d.name));
  // Iterating the set visits newly discovered instances once, even when
  // an instance references itself or another instance.
  for (const instance of pass.pending) {
    if (!entered.has(instance.name)) {
      entered.add(instance.name);
      definitions.push(pass.enter(instance));
    }
  }
  return {
    definitions,
    entries,
    scope: (def: Definition) => pass.scope(def),
    invoke: (term: LTerm, type: LTerm) => pass.invoke(term, type),
    normalize: (term: LTerm) => pass.normalize(term),
    finish: () => pass.finish(),
    uncalled: () => pass.uncalled(),
    /** The Base or kernel definition behind a generated name. */
    source: (name: string) => pass.source(name),
    folds: (source: string) => pass.folds.has(source),
    lostMarks: (): ReadonlySet<string> => pass.lostMarks,
  };
}
