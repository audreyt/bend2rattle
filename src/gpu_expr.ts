// An expression as WGSL statements. Its value is a list of words, each a name or a
// literal, so a constructor and a match on one constructor cost nothing.
import type { IrExpr } from "./ir.ts";
import { MAX_PARAMS, refuse } from "./gpu_layout.ts";
import type { Plan } from "./gpu_plan.ts";
import { canonical, primitive } from "./gpu_prims.ts";
import type { Call } from "./gpu_terms.ts";

export type Words = readonly string[];
export type Env = ReadonlyMap<string, Words>;
type Arm = Extract<IrExpr, { kind: "Match" }>["arms"][number];

export const bound = (env: Env, name: string, words: Words): Env => new Map(env).set(name, words);
export const zeros = (n: number): string[] => Array<string>(n).fill("0u");

/** One way through a match: when it is taken, what it names, and what it gives. */
export interface Case {
  readonly test: string | undefined;
  readonly binds: readonly (readonly [string, Words])[];
  readonly body: IrExpr;
}

export class Names {
  private count = 0;
  next(prefix: string): string {
    return `${prefix}${this.count++}`;
  }
}

export class Body {
  protected out: string[] = [];

  constructor(protected readonly plan: Plan, protected readonly names: Names) {}

  protected temp(value: string): string {
    const name = this.names.next("t");
    this.out.push(`let ${name} = ${value};`);
    return name;
  }

  /** What `run` writes, apart from the lines around it. */
  protected capture<T>(run: () => T): { lines: string[]; value: T } {
    const around = this.out;
    const lines = this.out = [];
    try {
      return { lines, value: run() };
    } finally {
      this.out = around;
    }
  }

  private one(e: IrExpr, env: Env): string {
    const [word, ...more] = this.expr(e, env);
    if (word === undefined || more.length > 0) throw new Error(`a ${e.kind} of one word has ${more.length + (word ? 1 : 0)}`);
    return word;
  }

  protected test(cond: IrExpr, env: Env): string {
    return `${this.one(cond, env)} != 0u`;
  }

  /** The words of an expression in which no call needs a stack. */
  expr(e: IrExpr, env: Env): Words {
    const { layout } = this.plan;
    switch (e.kind) {
      case "Var": {
        const words = env.get(e.name);
        if (!words) throw new Error(`no value for ${e.name}`);
        return words;
      }
      case "BoolLit": return [e.value ? "1u" : "0u"];
      case "U32Lit": return [`${e.value >>> 0}u`];
      case "F32Lit": return [`${canonical(e.bits)}u`];
      case "NatLit":
        if (e.value <= 0xffffffffn) return [`${e.value}u`];
        this.out.push("fail(1u);");
        return ["0u"];
      case "Impossible":
        this.out.push("fail(7u);");
        return zeros(layout.width(e.resultType));
      case "Ctor": {
        const { tag, width } = layout.ctor(e.adt, e.ctor);
        const words = [...(tag === undefined ? [] : [`${tag}u`]), ...e.args.flatMap((a) => this.expr(a, env))];
        return [...words, ...zeros(width - words.length)];
      }
      case "Prim": return [this.temp(primitive(e.op, e.args.map((a) => this.one(a, env))))];
      case "Call": return this.call(e, env);
      case "If": {
        if (e.strict) {
          const cond = this.one(e.cond, env);
          const yes = this.expr(e.thenBranch, env);
          const no = this.expr(e.elseBranch, env);
          const width = Math.max(yes.length, no.length);
          if (width === 0) return [];
          if (width === 1) return [this.temp(`select(${no[0] ?? "0u"}, ${yes[0] ?? "0u"}, ${cond} != 0u)`)];
          const pick = this.temp(`${cond} != 0u`);
          return Array.from({ length: width }, (_, i) => this.temp(`select(${no[i] ?? "0u"}, ${yes[i] ?? "0u"}, ${pick})`));
        }
        return this.choose([{ test: this.test(e.cond, env), binds: [], body: e.thenBranch }, { test: undefined, binds: [], body: e.elseBranch }], env);
      }
      case "Let": {
        let scope = env;
        for (const b of e.bindings) scope = bound(scope, b.name, this.expr(b.value, e.parallel ? env : scope));
        return this.expr(e.body, scope);
      }
      case "Match": return this.choose(this.cases(e.arms, this.expr(e.scrutinee, env)), env);
      default: return refuse(`it has a ${e.kind}, which has no fixed size`);
    }
  }

  private call(e: Call, env: Env): Words {
    const def = this.plan.ir.defByName.get(e.fn)!;
    const args = e.args.flatMap((a) => this.expr(a, env));
    const op = this.plan.op(def);
    if (op === "max" || op === "min") return [this.temp(`${op}(${args.join(", ")})`)];
    if (op) return this.array(op, args as [string, string, ...string[]]);
    const callee = this.plan.defs.get(e.fn)!;
    if (callee.pauses) throw new Error(`${e.fn} needs a stack, and was not given a name`);
    const passed = args.length > MAX_PARAMS ? `array<u32, ${args.length}>(${args.join(", ")})` : args.join(", ");
    return this.result(`def${callee.index}(${passed})`, this.plan.layout.width(def.returnType));
  }

  private result(call: string, width: number): Words {
    if (width === 0) {
      this.out.push(`${call};`);
      return [];
    }
    const whole = this.temp(call);
    return width === 1 ? [whole] : Array.from({ length: width }, (_, i) => `${whole}[${i}]`);
  }

  /** An array is [where it starts, the logarithm of its length]; Base returns it with each answer. */
  private array(op: string, a: readonly [string, string, ...string[]]): Words {
    const [start, log] = a;
    const all = a.join(", ");
    switch (op) {
      case "new": return [this.temp(`arr_new(${all})`), start];
      case "size": return [start, log, this.temp(`u_shl(1u, ${log})`)];
      case "get": return [start, log, this.temp(`arr_get(${all})`)];
      case "swap": return [start, log, this.temp(`arr_swap(${all})`)];
      case "clone": return [start, log, this.temp(`arr_clone(${all})`), log];
      case "set":
        this.out.push(`arr_set(${all});`);
        return [start, log];
      default:
        // An atomic: its old value is never read, which the plan has checked.
        this.out.push(`arr_${op.slice("atomic.".length)}(${all});`);
        return [start, log, "0u"];
    }
  }

  /** The ways through the arms of a match on `words`. The last needs no test when the arms cover the type. */
  protected cases(arms: readonly Arm[], words: Words): Case[] {
    const { layout } = this.plan;
    const cases: Case[] = [];
    let all = 0;
    const head = words[0] ?? "0u";
    for (const { pattern: p, body } of arms) {
      if (p.kind === "Wildcard") return [...cases, { test: undefined, binds: p.bind ? [[p.bind, words]] : [], body }];
      if (p.kind === "Bool") cases.push({ test: `${head} == ${p.value ? 1 : 0}u`, binds: [], body });
      else if (p.kind === "NatZero") cases.push({ test: `${head} == 0u`, binds: [], body });
      else if (p.kind === "NatSucc") cases.push({ test: `${head} != 0u`, binds: [[p.bind, [`u_sub(${head}, 1u)`]]], body });
      else if (p.kind === "Ctor") {
        const { tag, fields } = layout.ctor(p.adt, p.ctor);
        const binds = p.binds.map((name, i) => [name, words.slice(fields[i]!.at, fields[i]!.at + fields[i]!.width)] as const);
        cases.push({ test: tag === undefined ? undefined : `${head} == ${tag}u`, binds, body });
        all = layout.adt(p.adt).ctors.length;
      } else refuse(`it matches on a ${p.kind}, which has no fixed size`);
      if (p.kind !== "Ctor") all = 2;
    }
    const last = cases.at(-1);
    if (last && new Set(cases.map((c) => c.test)).size === all) cases[cases.length - 1] = { ...last, test: undefined };
    return cases;
  }

  /** The names of a case. A word that is still an expression gets a name here, inside its branch. */
  protected enter(c: Case, env: Env, keep: (words: Words) => Words = (words) => words): Env {
    let scope = env;
    for (const [name, words] of c.binds) scope = bound(scope, name, keep(words.map((w) => (w.endsWith(")") ? this.temp(w) : w))));
    return scope;
  }

  /** `if`, `else if` and `else` around the cases; with no case for some value, that value is an error. */
  protected chain(cases: readonly Case[], each: (c: Case, i: number) => void, missing: () => void = () => {}): void {
    const out = this.out;
    cases.forEach((c, i) => {
      this.out = out;
      if (c.test !== undefined) out.push(`${i > 0 ? "} else " : ""}if (${c.test}) {`);
      else if (i > 0) out.push("} else {");
      each(c, i);
    });
    this.out = out;
    if (cases.at(-1)?.test !== undefined) {
      out.push("} else {", "fail(7u);");
      missing();
    }
    if (cases.length > 1 || cases[0]?.test !== undefined) out.push("}");
  }

  private choose(cases: readonly Case[], env: Env): Words {
    const [first] = cases;
    if (cases.length === 1 && first && first.test === undefined) return this.expr(first.body, this.enter(first, env));
    const done = cases.map((c) => this.capture(() => this.expr(c.body, this.enter(c, env))));
    const width = Math.max(0, ...done.map((d) => d.value.length));
    const result = Array.from({ length: width }, () => this.names.next("r"));
    for (const name of result) this.out.push(`var ${name}: u32;`);
    this.chain(cases, (_, i) => {
      this.out.push(...done[i]!.lines, ...result.map((name, k) => `${name} = ${done[i]!.value[k] ?? "0u"};`));
    });
    return result;
  }

  /** How many words `e` gives, without writing it. */
  width(e: IrExpr, env: Env): number {
    const { layout, ir } = this.plan;
    switch (e.kind) {
      case "Var": return this.expr(e, env).length;
      case "Ctor": return layout.ctor(e.adt, e.ctor).width;
      case "Call": return layout.width(ir.defByName.get(e.fn)!.returnType);
      case "If": case "Impossible": return layout.width(e.resultType);
      case "Let": {
        let scope = env;
        for (const b of e.bindings) scope = bound(scope, b.name, zeros(this.width(b.value, e.parallel ? env : scope)));
        return this.width(e.body, scope);
      }
      case "Match": {
        const cases = this.cases(e.arms, zeros(this.width(e.scrutinee, env)));
        const taken = cases.find((c) => c.body.kind !== "Impossible") ?? cases[0]!;
        return this.width(taken.body, taken.binds.reduce((scope, [name, words]) => bound(scope, name, words), env));
      }
      default: return 1;
    }
  }
}
