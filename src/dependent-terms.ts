import type { IrExpr, IrType } from "./ir.ts";
import type { LoadedBendBundle, LTerm } from "./loader.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";
import type { Layout } from "./dependent-layout.ts";

export function unsupported(context: string, reason: string): never {
  throw new Bend2RattleUnsupportedError(context, reason);
}

export function at<T>(xs: readonly T[], i: number): T {
  return xs[i] ?? unsupported("dependent", `missing argument ${i}`);
}

export type Scope = ReadonlyMap<number, Value>;
export interface Closure {
  readonly term: LTerm;
  readonly env: Scope;
}
export interface Live {
  readonly expr: IrExpr;
  readonly layout: Layout;
}
export type Value = Closure | Live | { readonly erased: string };
export interface Spine extends Closure {
  readonly args: readonly Value[];
}
export interface Entry {
  readonly name: string;
  readonly body: LTerm;
  readonly params: readonly Extract<LTerm, { $: "All" }>[];
  readonly result: LTerm;
}

export const nat: IrType = { kind: "Nat" };
export const bool: IrType = { kind: "Bool" };
export const variable = (name: string): IrExpr => ({ kind: "Var", name });
export const close = (term: LTerm, env: Scope = new Map()): Closure => ({ term, env });

export function strip(term: LTerm): LTerm {
  let t = term;
  while (t.$ === "Ann") t = t.x;
  return t;
}

// Only reduce compile-time definitions. Ordinary calls stay in the IR so
// recursive functions keep their own structural equations and checked ABI.
export class Terms {
  readonly entries = new Map<string, Entry>();
  readonly aliases = new Set<string>();
  readonly helpers = new Set<string>();
  readonly specialized = new Set<string>();
  readonly recovered = new Map<Value, Live>();
  private steps = 0;
  private id = 0;

  constructor(readonly bundle: LoadedBendBundle) {
    if (bundle.book.hols || bundle.lawsNamespace !== null) {
      unsupported("dependent", "expected a closed kernel without separate law or proof files");
    }
    for (const name of new Set(bundle.book.order)) {
      if (bundle.baseNames.has(name)) continue;
      const def = bundle.book.tlds[name];
      if (def?.$ !== "Def") continue;
      if (!def.e || def.u || def.i) unsupported(name, "expected checked Bend definition");
      const params = [];
      let result = bundle.bend.term_lower(def.T);
      while (result.$ === "All") {
        params.push(result);
        result = result.B;
      }
      if (result.$ === "Typ" || result.$ === "Qnt") this.aliases.add(name);
      else if (params.some(p => p.A.$ === "All" || p.A.$ === "Typ" || p.A.$ === "Qnt")) {
        this.helpers.add(name);
      }
      this.entries.set(name, { name, body: bundle.bend.term_lower(def.v), params, result });
    }
  }

  fresh(): string {
    return `dep${this.id++}`;
  }

  // Levels are local to a telescope. Suspending arguments in their own
  // environments avoids capture under both lambda and constructor binders.
  head(value: Value, pending: readonly Value[] = []): Live | Spine {
    let node = value;
    let args = pending;
    for (;;) {
      if (++this.steps > 100_000 || args.length > 512) {
        unsupported("dependent", "specialization budget exceeded");
      }
      if ("erased" in node) {
        node = this.recovered.get(node) ?? unsupported(node.erased, "erased value required by runtime boundary");
      }
      if ("expr" in node) {
        if (args.length) unsupported("dependent", "runtime function application");
        return node;
      }
      const { term, env }: Closure = node;
      switch (term.$) {
        case "Ann": node = close(term.x, env); continue;
        case "Rwt": node = close(term.f, env); continue;
        case "Var":
          node = env.get(term.i) ?? unsupported(term.k, "unbound level");
          continue;
        case "Let": {
          const inner = new Map(env);
          for (const [i, v] of term.v.entries()) {
            inner.set(at(term.i, i), at(term.q, i).$ === "None" ? { erased: at(term.k, i) } : close(v, env));
          }
          node = close(term.f, inner);
          continue;
        }
        case "App":
          args = [close(term.x, env), ...args];
          node = close(term.f, env);
          continue;
        case "Lam":
          if (!args.length) unsupported(term.k, "open lambda at first-order boundary");
          node = close(term.f, new Map(env).set(term.i, at(args, 0)));
          args = args.slice(1);
          continue;
        case "Ref": {
          if (this.helpers.has(term.k) || this.aliases.has(term.k)) {
            const def = this.entries.get(term.k) ?? unsupported(term.k, "missing checked definition");
            if (this.helpers.has(term.k)) this.specialized.add(term.k);
            node = close(def.body);
            continue;
          }
          if (term.k === "Exists" || term.k === "Pair") {
            const def = this.bundle.book.tlds[term.k];
            if (def?.$ !== "Def" || !def.e) unsupported(term.k, "missing checked Base definition");
            node = close(this.bundle.bend.term_lower(def.v));
            continue;
          }
          break;
        }
      }
      return { term, env, args };
    }
  }
}
