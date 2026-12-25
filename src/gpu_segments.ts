// A definition that needs a stack, as segments: pieces of straight code between the
// calls that suspend. A lane runs one segment after another, and the names live in a
// frame of its stack, so a task can stop at a fork and another lane can go on later.
import type { IrExpr } from "./ir.ts";
import { Body, bound, type Case, type Env, type Words } from "./gpu_expr.ts";
import { works, type Planned } from "./gpu_plan.ts";
import { free, type Call, type Let } from "./gpu_terms.ts";

/** A way to start a task: the segment, the constant with the size of its frame, and its words. */
export interface Entry {
  readonly seg: number;
  readonly frame: string;
  readonly args: number;
  readonly answer: number;
}

/** Where a value goes: into names of the frame and on to a segment, or back to the caller. */
type Dest = { readonly slots: Words; readonly next: number } | undefined;

/** The frame: [segment to go back to, frame below, the parameters, the other names]. */
const HEAD = 2;

export class Segments extends Body {
  /** Segment 0 ends a task. */
  readonly segs = new Map<number, string[]>([[0, ["finish();"]]]);
  readonly frames = new Map<string, number>();
  readonly entries: Entry[] = [];
  /** For each fork: the words of its answers, and the frame it is in. */
  readonly forks: { readonly answers: number; readonly frame: string }[] = [];
  private readonly starts = new Map<string, number>();
  private readonly made = new Map<string, number>();
  private readonly waiting: (() => void)[] = [];
  private top = HEAD;
  private peak = HEAD;
  private frame = "";

  /** Write every function that an entry reaches. */
  finish(): void {
    for (let next = this.waiting.shift(); next; next = this.waiting.shift()) next();
  }

  private seg(): number {
    const id = this.segs.size;
    this.segs.set(id, []);
    return id;
  }

  private alloc(width: number): Words {
    const at = this.top;
    this.top += width;
    this.peak = Math.max(this.peak, this.top);
    return Array.from({ length: width }, (_, i) => `S[fp + ${at + i}u]`);
  }

  private store(words: Words): Words {
    const slots = this.alloc(words.length);
    this.out.push(...words.map((w, i) => `${slots[i]} = ${w};`));
    return slots;
  }

  /** The names of a frame are given back when their scope ends, for the next scope. */
  private scoped(run: () => void): void {
    const mark = this.top;
    run();
    this.top = mark;
  }

  private write(seg: number, frame: string, params: readonly (readonly [string, number])[], body: IrExpr): void {
    this.top = this.peak = HEAD;
    this.frame = frame;
    let env: Env = new Map();
    for (const [name, width] of params) env = bound(env, name, this.alloc(width));
    this.out = this.segs.get(seg)!;
    this.into(body, env, undefined);
    this.frames.set(frame, this.peak);
  }

  private start(callee: Planned): { seg: number; frame: string } {
    const frame = `FRAME_${callee.index}`;
    let seg = this.starts.get(callee.def.shortName);
    if (seg === undefined) {
      const first = seg = this.seg();
      this.starts.set(callee.def.shortName, seg);
      const params = callee.def.params.map((p) => [p.rustName, this.plan.layout.width(p.type)] as const);
      this.waiting.push(() => this.write(first, frame, params, callee.body));
    }
    return { seg, frame };
  }

  /** A task that computes `value`. Its arguments are the names that `value` takes from `env`. */
  entry(value: IrExpr, env: Env): { fid: number; args: Words } {
    const names = [...free(value)];
    const params = names.map((name) => [name, this.expr({ kind: "Var", name }, env).length] as const);
    const args = names.flatMap((name) => env.get(name)!);
    // The two sides of a fork are often the same call with other arguments.
    const key = JSON.stringify([value, params], (_, x: unknown) => (typeof x === "bigint" ? `${x}n` : x));
    let fid = this.made.get(key);
    if (fid === undefined) {
      const [own, seg] = [fid = this.entries.length, this.seg()];
      this.made.set(key, own);
      this.entries.push({ seg, frame: `ENTRY_${own}`, args: args.length, answer: this.width(value, env) });
      this.waiting.push(() => this.write(seg, `ENTRY_${own}`, params, value));
    }
    return { fid, args };
  }

  private into(e: IrExpr, env: Env, dest: Dest): void {
    if (!this.plan.suspends(e)) return this.deliver(this.expr(e, env), dest);
    switch (e.kind) {
      case "Let": return this.lets(e, env, dest);
      case "If":
        return this.branches([{ test: this.test(e.cond, env), binds: [], body: e.thenBranch }, { test: undefined, binds: [], body: e.elseBranch }], env, dest);
      case "Match": return this.branches(this.cases(e.arms, this.expr(e.scrutinee, env)), env, dest);
      case "Call": return this.jump(e, env, dest);
      default: throw new Error(`a ${e.kind} that suspends has no name`);
    }
  }

  private branches(cases: readonly Case[], env: Env, dest: Dest): void {
    this.chain(cases, (c) => this.scoped(() => this.into(c.body, this.enter(c, env, (words) => (this.plan.suspends(c.body) ? this.store(words) : words)), dest)));
  }

  private deliver(words: Words, dest: Dest): void {
    if (dest) this.out.push(...words.map((w, i) => `${dest.slots[i]} = ${w};`), `pc = ${dest.next}u;`);
    else this.out.push(...words.map((w, i) => `ret[${i}] = ${w};`), "leave();");
  }

  /** A call of a definition of segments: a new frame, or this one again if nothing comes after. */
  private jump(e: Call, env: Env, dest: Dest): void {
    const { seg, frame } = this.start(this.plan.defs.get(e.fn)!);
    // In temporaries first: an argument may be a name of the frame that the call writes over.
    const args = e.args.flatMap((a) => this.expr(a, env)).map((w) => this.temp(w));
    if (!dest) {
      this.out.push(`sp = fp + ${frame};`, "if (sp > STACK) { fail(2u); } else {",
        ...args.map((w, i) => `S[fp + ${HEAD + i}u] = ${w};`), `pc = ${seg}u;`, "}");
      return;
    }
    const back = this.seg();
    this.out.push(`if (sp + ${frame} > STACK) { fail(2u); } else {`, `S[sp] = ${back}u;`, "S[sp + 1u] = fp;",
      ...args.map((w, i) => `S[sp + ${HEAD + i}u] = ${w};`), "fp = sp;", `sp = fp + ${frame};`, `pc = ${seg}u;`, "}");
    this.segs.get(back)!.push(...dest.slots.map((slot, i) => `${slot} = ret[${i}];`), `pc = ${dest.next}u;`);
  }

  private lets(e: Let, env: Env, dest: Dest): void {
    const kids = e.parallel ? e.bindings.filter((b) => works(b.value)) : [];
    if (kids.length >= 2 && kids.some((k) => this.plan.suspends(k.value))) return this.fork(e, kids, env, dest);
    this.scoped(() => {
      let scope = env;
      e.bindings.forEach((b, i) => {
        const from = e.parallel ? env : scope;
        if (this.plan.suspends(b.value)) {
          const slots = this.alloc(this.width(b.value, from));
          const next = this.seg();
          this.into(b.value, from, { slots, next });
          this.out = this.segs.get(next)!;
          scope = bound(scope, b.name, slots);
        } else {
          // A value that a later segment reads has to be in the frame.
          const later = this.plan.suspends(e.body) || e.bindings.slice(i + 1).some((x) => this.plan.suspends(x.value));
          const words = this.expr(b.value, from);
          scope = bound(scope, b.name, later ? this.store(words) : words);
        }
      });
      this.into(e.body, scope, dest);
    });
  }

  /**
   * A parallel let with calls that suspend. With room for more tasks, each call becomes one,
   * the stack goes into a join node, and the lane ends; the last task to answer starts the
   * segment `join`. Without room, the calls run here in the order of the source.
   */
  private fork(e: Let, kids: Let["bindings"], env: Env, dest: Dest): void {
    this.scoped(() => {
      let scope = env;
      const slots = new Map<string, Words>();
      for (const b of e.bindings) {
        const own = kids.includes(b) ? this.alloc(this.width(b.value, env)) : this.store(this.expr(b.value, env));
        slots.set(b.name, own);
        scope = bound(scope, b.name, own);
      }
      let answers = 0;
      const at = kids.map((k) => (answers += slots.get(k.name)!.length) - slots.get(k.name)!.length);
      const [join, after, here, node] = [this.seg(), this.seg(), this.out, this.names.next("n")];
      here.push("if (forking) {", `let ${node} = fork(${answers}u, ${kids.length}u, ${join}u);`, "if (!dead) {");
      kids.forEach((k, i) => {
        const { fid, args } = this.entry(k.value, env);
        const task = this.names.next("k");
        here.push(`let ${task} = spawn(${fid}u, ${node}, HDR + sp + ${at[i]}u);`, ...args.map((w, j) => `tout[${task} + ${6 + j}u] = ${w};`));
      });
      here.push("}", "pc = HALT;", "} else {");
      let buffer = here;
      kids.forEach((k, i) => {
        const next = i === kids.length - 1 ? after : this.seg();
        this.out = buffer;
        this.into(k.value, env, { slots: slots.get(k.name)!, next });
        buffer = this.segs.get(next)!;
      });
      here.push("}");
      this.segs.get(join)!.push(
        ...kids.flatMap((k, i) => slots.get(k.name)!.map((slot, j) => `${slot} = atomicLoad(&nodes[cur + HDR + sp + ${at[i]! + j}u]);`)),
        `pc = ${after}u;`);
      this.forks.push({ answers, frame: this.frame });
      this.out = this.segs.get(after)!;
      this.into(e.body, scope, dest);
    });
  }
}
