// not Bend: reads the translator's IR in memory. Its answer only chooses which hint is
// written. AnTT checks every proof, so a wrong answer can cost a proof, never prove a law.
//
// Before a strategy states a stronger lemma than the law, try that lemma on small values.
import type { IrAdt, IrExpr, IrLaw, IrModule, IrPattern, IrProp, IrType } from "./ir.ts";

type Value = bigint | boolean | { readonly ctor: string; readonly args: readonly Value[] };
type Scope = ReadonlyMap<string, Value>;

/** Nothing is known: an operation without a rule here, or too much work. */
class Unknown extends Error {}

const WORD = 1n << 32n;
const VALUES_PER_TYPE = 6;
const ROUNDS = 8;
const CASES = 300;
const STEPS_PER_CASE = 4000;
const DEPTH = 400;

const natural = (v: Value | undefined): bigint => {
  if (typeof v !== "bigint") throw new Unknown();
  return v;
};
const truth = (v: Value | undefined): boolean => {
  if (typeof v !== "boolean") throw new Unknown();
  return v;
};

function same(a: Value, b: Value): boolean {
  if (typeof a !== "object" || typeof b !== "object") return a === b;
  return a.ctor === b.ctor && a.args.every((x, i) => same(x, b.args[i]!));
}

/** The operations as specs/Lib.antt states them. */
function operation(op: string, args: readonly Value[]): Value {
  const n = (i: number) => natural(args[i]);
  const name = op.replace(/^U32\.(is_)/, "Nat.$1");
  switch (name) {
    case "Bool.and": return truth(args[0]) && truth(args[1]);
    case "Bool.or": return truth(args[0]) || truth(args[1]);
    case "Bool.not": return !truth(args[0]);
    case "Nat.is_eq": return n(0) === n(1);
    case "Nat.is_lt": return n(0) < n(1);
    case "Nat.is_le": return n(0) <= n(1);
    case "Nat.is_gt": return n(0) > n(1);
    case "Nat.is_ge": return n(0) >= n(1);
    case "Nat.max": return n(0) > n(1) ? n(0) : n(1);
    case "Nat.min": return n(0) < n(1) ? n(0) : n(1);
    case "Nat.add": return n(0) + n(1);
    case "Nat.sub": return n(0) > n(1) ? n(0) - n(1) : 0n;
    case "Nat.mul": return n(0) * n(1);
    case "U32.add": return (n(0) + n(1)) % WORD;
    case "U32.sub": return (n(0) + WORD - n(1)) % WORD;
    case "U32.mul": return (n(0) * n(1)) % WORD;
    case "U32.div": return n(1) === 0n ? 0n : n(0) / n(1);
    case "U32.mod": return n(1) === 0n ? n(0) : n(0) % n(1);
    case "U32.and": return n(0) & n(1);
    case "U32.or": return n(0) | n(1);
    case "U32.xor": return n(0) ^ n(1);
    case "U32.not": return WORD - 1n - n(0);
    case "U32.inc": return (n(0) + 1n) % WORD;
    case "U32.to_nat": return n(0);
    case "U32.from_nat": return n(0) % WORD;
    case "Nat.div":
    case "Nat.mod":
      // What the prover's library says about a division by zero is not repeated here.
      if (n(1) === 0n) throw new Unknown();
      return name === "Nat.div" ? n(0) / n(1) : n(0) % n(1);
    default: throw new Unknown();
  }
}

/** The names that a pattern binds if it fits, else undefined. */
function fits(p: IrPattern, v: Value): [string, Value][] | undefined {
  switch (p.kind) {
    case "Wildcard": return p.bind ? [[p.bind, v]] : [];
    case "Bool": return truth(v) === p.value ? [] : undefined;
    case "NatZero": return natural(v) === 0n ? [] : undefined;
    case "NatSucc": return natural(v) > 0n ? [[p.bind, natural(v) - 1n]] : undefined;
    case "Ctor":
      if (typeof v !== "object") throw new Unknown();
      return v.ctor === p.ctor ? p.binds.map((b, i) => [b, v.args[i]!]) : undefined;
    default: throw new Unknown();
  }
}

class Runner {
  private steps = STEPS_PER_CASE;
  constructor(private readonly ir: IrModule) {}

  run(e: IrExpr, scope: Scope, depth = 0): Value {
    if (this.steps-- <= 0 || depth > DEPTH) throw new Unknown();
    const go = (x: IrExpr) => this.run(x, scope, depth + 1);
    switch (e.kind) {
      case "Var": {
        const v = scope.get(e.name);
        if (v === undefined) throw new Unknown();
        return v;
      }
      case "BoolLit":
      case "NatLit": return e.value;
      case "U32Lit": return BigInt(e.value);
      case "Ctor": return { ctor: e.ctor, args: e.args.map(go) };
      case "Prim": return operation(e.op, e.args.map(go));
      case "If": return go(truth(go(e.cond)) ? e.thenBranch : e.elseBranch);
      case "Impossible": return go(e.value);
      case "Let": {
        const inner = new Map(scope);
        for (const b of e.bindings) inner.set(b.name, this.run(b.value, inner, depth + 1));
        return this.run(e.body, inner, depth + 1);
      }
      case "Match": {
        const v = go(e.scrutinee);
        for (const arm of e.arms) {
          const binds = fits(arm.pattern, v);
          if (binds) return this.run(arm.body, new Map([...scope, ...binds]), depth + 1);
        }
        throw new Unknown();
      }
      case "Call": {
        const def = this.ir.defByName.get(e.fn) ?? this.ir.limitDefByName?.get(e.fn);
        if (!def || def.params.length !== e.args.length) throw new Unknown();
        return this.run(def.body, new Map(def.params.map((p, i) => [p.rustName, go(e.args[i]!)])), depth + 1);
      }
      default: throw new Unknown();
    }
  }

  holds(p: IrProp, scope: Scope): boolean {
    switch (p.kind) {
      case "Eq": return same(this.run(p.lhs, scope), this.run(p.rhs, scope)) !== Boolean(p.differs);
      case "And": return this.holds(p.left, scope) && this.holds(p.right, scope);
      case "Or": return this.holds(p.left, scope) || this.holds(p.right, scope);
      case "Implies": return !this.holds(p.premise, scope) || this.holds(p.body, scope);
      case "True": return true;
      case "False": return false;
      default: throw new Unknown();
    }
  }
}

type Values = ReadonlyMap<string, readonly Value[]>;

function valuesOf(type: IrType, known: Values): readonly Value[] {
  switch (type.kind) {
    case "Bool": return [false, true];
    case "Nat":
    case "U32":
    case "Char": return [0n, 1n, 2n];
    case "Adt": return known.get(type.name) ?? [];
    default: return [];
  }
}

/**
 * A few values of each data type that `types` reach, the smallest first. Each round builds on the
 * values of the round before, so a record in a record gets some and a list gets longer ones.
 * A type without a rule here gets none.
 */
function smallValues(types: readonly IrType[], ir: IrModule): Values {
  const reached = new Map<string, IrAdt>();
  const visit = (type: IrType): void => {
    const adt = type.kind === "Adt" && !reached.has(type.name) ? ir.adtByName.get(type.name) : undefined;
    if (type.kind !== "Adt" || !adt || adt.empty || adt.typeParams?.length) return;
    reached.set(type.name, adt);
    for (const ctor of adt.ctors) for (const f of ctor.fields) visit(f.type);
  };
  types.forEach(visit);
  let known: Values = new Map();
  for (let round = 0; round < ROUNDS; round++) {
    known = new Map([...reached].map(([name, adt]): [string, readonly Value[]] => {
      // The end of a list before its cells: then the first values stay small in each round.
      const perCtor = [...adt.ctors].sort((a, b) => a.fields.length - b.fields.length).map((ctor) => {
        const fields = ctor.fields.map((f) => valuesOf(f.type, known));
        if (fields.some((vs) => vs.length === 0)) return [];
        // Move each field at its own pace, so that a few values differ in all of them.
        return Array.from({ length: fields.length ? VALUES_PER_TYPE : 1 }, (_, k) => ({
          ctor: ctor.shortName, args: fields.map((vs, i) => vs[Math.floor(k / (i % 2 + 1)) % vs.length]!),
        }));
      });
      const out: Value[] = [];
      for (let k = 0; out.length < VALUES_PER_TYPE && perCtor.some((vs) => k < vs.length); k++) {
        for (const vs of perCtor) {
          const v = vs[k];
          if (v && !out.some((o) => same(o, v))) out.push(v);
        }
      }
      return [name, out];
    }));
  }
  return known;
}

/** Whether a statement is false for some small values. What cannot be told counts as not false. */
export function failsOnSmallValues(
  law: { readonly binders: IrLaw["binders"]; readonly hypotheses: readonly IrProp[]; readonly conclusion: IrProp },
  ir: IrModule,
): boolean {
  const known = smallValues(law.binders.map((b) => b.type), ir);
  const choices = law.binders.map((b) => valuesOf(b.type, known));
  const total = choices.reduce((n, vs) => n * vs.length, 1);
  // A step without a common factor visits every combination once, if there is time for all.
  const cases = Math.min(total, CASES);
  const divides = (a: number, b: number): number => (b === 0 ? a : divides(b, a % b));
  let stride = Math.max(1, Math.floor(total / cases || 1));
  while (total > 0 && divides(total, stride) !== 1) stride++;
  for (let k = 0; k < cases; k++) {
    let index = (k * stride) % total;
    const scope = new Map<string, Value>();
    law.binders.forEach((b, i) => {
      const vs = choices[i]!;
      scope.set(b.name, vs[index % vs.length]!);
      index = Math.floor(index / vs.length);
    });
    const runner = new Runner(ir);
    try {
      if (law.hypotheses.every((h) => runner.holds(h, scope)) && !runner.holds(law.conclusion, scope)) return true;
    } catch (error) {
      if (!(error instanceof Unknown)) throw error;
    }
  }
  return false;
}
