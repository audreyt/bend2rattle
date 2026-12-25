import type { LTerm } from "./loader.ts";
import type { IrAdt, IrDef, IrExpr, IrType } from "./ir.ts";
import { components } from "./graph.ts";
import { runtimeName } from "./names.ts";
import { mentions } from "./preconditions.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";
import { isTemplateHelper } from "./templates.ts";

// A local closure may be the only higher-order value in the whole file.
// Preserve unrelated first-order lets, including shared computations.
export function needsReduction(term: LTerm, special: ReadonlySet<string>): boolean {
  const visit = (x: LTerm) => needsReduction(x, special);
  switch (term.$) {
    case "App": return term.f.$ === "Var" || term.f.$ === "Lam" || term.f.$ === "Ann" ||
      term.f.$ === "Let" || visit(term.f) || visit(term.x);
    case "Ref": return special.has(term.k) || isTemplateHelper(term.k);
    case "Lam": return visit(term.f);
    case "Mat": return visit(term.h) || visit(term.m);
    case "Let": return term.v.some(visit) || visit(term.f);
    case "All": return visit(term.A) || visit(term.B);
    case "Ann": return visit(term.x);
    case "Ctr":
    case "ADT": return term.x.some(visit);
    case "Eql": return visit(term.a) || visit(term.b);
    default: return false;
  }
}

// Generated names use this exact snake_case spelling on both targets.
// Reserve all parameter spellings, including camelCase equivalents.
export function freshBinder(reserved: ReadonlySet<string>, next: number) {
  let index = next;
  while (reserved.has(`b2rlocal${index}`)) index++;
  return { i: -1_000_000 - index, k: runtimeName(`b2r_local${index}`), next: index + 1 };
}

/** A call may need to wait for the host, even through other definitions. */
export function waitingCalls(defs: ReadonlyMap<string, IrDef>, hosts: ReadonlyMap<string, IrAdt>, apply: ReadonlySet<string>) {
  const waiting = new Set(hosts.keys());
  const cycles = new Map<string, readonly string[]>();
  for (const group of components(defs.keys(), (name) => [...defs.get(name)!.calls].filter((n) => defs.has(n)))) {
    if (group.length === 1) continue;
    for (const name of group) if (apply.has(name)) {
      waiting.add(name);
      cycles.set(name, group);
    }
  }
  for (let before = -1; before !== waiting.size;) {
    before = waiting.size;
    for (const def of defs.values()) if ([...def.calls].some((name) => waiting.has(name))) waiting.add(def.shortName);
  }
  return { waiting, cycles };
}

type Then = (value: IrExpr) => IrExpr;
type Scope = ReadonlyMap<string, IrType>;
interface Steps {
  readonly adts: ReadonlyMap<string, IrAdt>;
  readonly waiting: ReadonlySet<string>;
  readonly step: IrType;
  readonly typeOf: (expr: IrExpr) => IrType;
  /** `bang` if the source marks this call with `!`. */
  readonly call: (fn: string, args: IrExpr[], env: Scope, then: Then | undefined, bang: true | undefined) => IrExpr;
  readonly finish: Then;
  readonly impossible: () => IrExpr;
}

// For a stored function we learn whether it can reach a host handle only
// after typing all its constructors. Sequence just the calls that can.
export function sequenceCalls(def: IrDef, steps: Steps): IrExpr {
  const visit = (expr: IrExpr, env: Scope, then?: Then): IrExpr => {
    const done = then ?? steps.finish;
    // No continuation runs in a branch excluded by the source indices.
    if (expr.kind === "Impossible") return steps.impossible();
    if (!mentions(expr, (e) => e.kind === "Call" && steps.waiting.has(e.fn))) return done(expr);
    const each = (args: IrExpr[], build: (values: IrExpr[]) => IrExpr, values: IrExpr[] = []): IrExpr => {
      const arg = args[values.length];
      return arg ? visit(arg, env, (v) => each(args, build, [...values, v])) : build(values);
    };
    switch (expr.kind) {
      case "Call":
        return each(expr.args, (args) => steps.waiting.has(expr.fn)
          ? steps.call(expr.fn, args, env, then, expr.bang) : done({ ...expr, args }));
      case "Ctor":
      case "Prim":
        return each(expr.args, (args) => done({ ...expr, args }));
      case "If":
        return visit(expr.cond, env, (cond) => ({
          ...expr, cond, resultType: steps.step, thenBranch: visit(expr.thenBranch, env, then), elseBranch: visit(expr.elseBranch, env, then),
        }));
      case "Match":
        return visit(expr.scrutinee, env, (scrutinee) => ({
          ...expr, scrutinee, arms: expr.arms.map(({ pattern, body }) => {
            const inner = new Map(env);
            if (pattern.kind === "Ctor") {
              const ctor = steps.adts.get(pattern.adt)?.ctors.find((c) => c.shortName === pattern.ctor);
              if (!ctor) throw new Bend2RattleUnsupportedError(def.shortName, "unknown closure pattern");
              ctor.fields.forEach((f, i) => inner.set(pattern.binds[i]!, f.type));
            }
            if (pattern.kind === "NatSucc") inner.set(pattern.bind, { kind: "Nat" });
            if (pattern.kind === "Wildcard" && pattern.bind) inner.set(pattern.bind, steps.typeOf(expr.scrutinee));
            return { pattern, body: visit(body, inner, then) };
          }),
        }));
      case "Let": {
        // The host answers one call before the next value starts, so these are no longer
        // the values of one parallel let. Each gets a let of its own, without the mark.
        const bind = (n: number, scope: Scope): IrExpr => {
          const binding = expr.bindings[n];
          if (!binding) return visit(expr.body, scope, then);
          const inner = new Map(scope).set(binding.name, steps.typeOf(binding.value));
          return visit(binding.value, scope, (value) => ({
            kind: "Let", bindings: [{ ...binding, value }], body: bind(n + 1, inner),
          }));
        };
        return bind(0, env);
      }
      default: throw new Bend2RattleUnsupportedError(def.shortName, `cannot resume a call inside ${expr.kind}`);
    }
  };
  return visit(def.body, new Map(def.params.map((p) => [p.rustName, p.type])));
}
