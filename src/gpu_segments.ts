// A definition that needs a stack, as segments: pieces of straight code between the
// calls that suspend. A lane runs one segment after another, and the names live in a
// frame of its stack, so a task can stop at a fork and another lane can go on later.
import type { IrExpr } from "./ir.ts";
import { Body, bound, type Case, type Env, type Words } from "./gpu_expr.ts";
import { MAX_PARAMS } from "./gpu_layout.ts";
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
  private mark: string | undefined;
  /** Whether any segment compiles a self-tail-recursive loop with `loop_tick()`. */
  hasLoops = false;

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

  private release(): string[] {
    return this.mark === undefined ? [] : [`if (loc_in > 0u) { loc_in -= 1u; loc_live = ${this.mark}; }`];
  }

  private write(seg: number, frame: string, params: readonly (readonly [string, number])[], body: IrExpr, scratch = false): void {
    this.top = this.peak = HEAD;
    this.frame = frame;
    let env: Env = new Map();
    for (const [name, width] of params) env = bound(env, name, this.alloc(width));
    this.out = this.segs.get(seg)!;
    this.mark = scratch ? this.alloc(1)[0] : undefined;
    if (this.mark !== undefined) this.out.push(`${this.mark} = loc_live;`, "loc_in += 1u;");
    this.into(body, env, undefined);
    this.mark = undefined;
    this.frames.set(frame, this.peak);
  }

  /** A self-tail-recursive function whose callees never pause: run in registers, spill on pause. */
  private writeLoop(seg: number, frame: string, callee: Planned): void {
    this.hasLoops = true;
    const { layout } = this.plan;
    const params = callee.def.params.map((p) => [p.rustName, layout.width(p.type)] as const);
    const total = params.reduce((sum, [, w]) => sum + w, 0);
    const mark = callee.flat && layout.arrays && callee.allocs && !layout.hasArray(callee.def.returnType) ? `S[fp + ${HEAD + total}u]` : undefined;
    this.frames.set(frame, HEAD + total + (mark !== undefined ? 1 : 0));
    if (mark !== undefined) {
      const bodySeg = this.seg();
      this.segs.get(seg)!.push(`${mark} = loc_live;`, "loc_in += 1u;", `pc = ${bodySeg}u;`);
      this.out = this.segs.get(bodySeg)!;
    } else {
      this.out = this.segs.get(seg)!;
    }
    const pack = total > MAX_PARAMS;
    const vars: string[] = [];
    let env: Env = new Map();
    if (pack) {
      const arr = this.names.next("v");
      this.out.push(`var ${arr}: array<u32, ${total}>;`, `for (var i = 0u; i < ${total}u; i++) { ${arr}[i] = S[fp + ${HEAD}u + i]; }`);
      let at = 0;
      for (const [name, w] of params) {
        env = bound(env, name, Array.from({ length: w }, (_, i) => `${arr}[${at + i}]`));
        at += w;
      }
      vars.push(arr);
    } else {
      let at = HEAD;
      for (const [name, w] of params) {
        const ws = Array.from({ length: w }, (_, i) => {
          const v = this.names.next("v");
          this.out.push(`var ${v} = S[fp + ${at + i}u];`);
          return v;
        });
        at += w;
        vars.push(...ws);
        env = bound(env, name, ws);
      }
    }
    const spill = pack
      ? [`for (var i = 0u; i < ${total}u; i++) { S[fp + ${HEAD}u + i] = ${vars[0]}[i]; }`]
      : vars.map((v, i) => `S[fp + ${HEAD + i}u] = ${v};`);
    const release = mark === undefined ? [] : [`if (loc_in > 0u) { loc_in -= 1u; loc_live = ${mark}; }`];
    const give = (words: Words) => [...release, ...words.map((w, i) => `ret[${i}] = ${w};`), "leave();", "return;"];
    const last = (e: IrExpr, scope: Env): void => {
      switch (e.kind) {
        case "Let": {
          let next = scope;
          for (const b of e.bindings) next = bound(next, b.name, this.expr(b.value, e.parallel ? scope : next));
          return last(e.body, next);
        }
        case "If":
          if (!e.strict) return this.chain([{ test: this.test(e.cond, scope), binds: [], body: e.thenBranch }, { test: undefined, binds: [], body: e.elseBranch }],
            (c) => last(c.body, scope));
          break;
        case "Match":
          return this.chain(this.matchCases(e.arms, this.expr(e.scrutinee, scope)), (c) => last(c.body, this.enter(c, scope)),
            () => this.out.push(...give([])));
        case "Call":
          if (e.fn === callee.def.shortName) {
            const words = e.args.flatMap((a) => this.expr(a, scope));
            if (pack) {
              const next = this.temp(`array<u32, ${words.length}>(${words.join(", ")})`);
              this.out.push(`${vars[0]} = ${next};`);
            } else {
              const next = words.map((w) => this.temp(w));
              this.out.push(...vars.map((v, i) => `${v} = ${next[i]};`));
            }
            this.out.push("if (loop_tick()) {", ...spill, "return;", "}", "continue;");
            return;
          }
          if (this.plan.defs.get(e.fn)?.pauses) {
            const target = this.start(this.plan.defs.get(e.fn)!);
            const args = e.args.flatMap((a) => this.expr(a, scope)).map((w) => this.temp(w));
            if (mark !== undefined) {
              const back = this.seg();
              this.out.push(`if (sp + ${target.frame} > STACK) { fail(2u); } else {`, `S[sp] = ${back}u;`, "S[sp + 1u] = fp;",
                ...args.map((w, i) => `S[sp + ${HEAD + i}u] = ${w};`), "fp = sp;", `sp = fp + ${target.frame};`, `pc = ${target.seg}u;`, "}", "return;");
              this.segs.get(back)!.push(...release, "leave();");
            } else {
              this.out.push(`sp = fp + ${target.frame};`, "if (sp > STACK) { fail(2u); } else {",
                ...args.map((w, i) => `S[fp + ${HEAD + i}u] = ${w};`), `pc = ${target.seg}u;`, "}", "return;");
            }
            return;
          }
      }
      this.out.push(...give(this.expr(e, scope)));
    };
    // Allow a short loop (<= 1/8 of limit, capped at 1024 steps) to finish and reconverge
    // at a segment boundary before pausing, while any long loop still pauses at limit.
    this.out.push(
      "stop_at = min(cap_at, max(limit, steps + min(min(1024u, limit >> 3u), 0xffffffffu - steps)));",
      "ran_loop = true;",
      "loop {",
    );
    last(callee.body, env);
    this.out.push("}");
  }

  private start(callee: Planned): { seg: number; frame: string } {
    const frame = `FRAME_${callee.index}`;
    let seg = this.starts.get(callee.def.shortName);
    if (seg === undefined) {
      const first = seg = this.seg();
      this.starts.set(callee.def.shortName, seg);
      if (callee.loopSeg) {
        this.waiting.push(() => this.writeLoop(first, frame, callee));
      } else {
        const params = callee.def.params.map((p) => [p.rustName, this.plan.layout.width(p.type)] as const);
        const scratch = callee.flat && this.plan.layout.arrays && callee.allocs && !this.plan.layout.hasArray(callee.def.returnType);
        this.waiting.push(() => this.write(first, frame, params, callee.body, scratch));
      }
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
        if (e.strict) throw new Error("a strict If that suspends has no name");
        return this.branches([{ test: this.test(e.cond, env), binds: [], body: e.thenBranch }, { test: undefined, binds: [], body: e.elseBranch }], env, dest);
      case "Match":
        return this.branches(this.matchCases(e.arms, this.expr(e.scrutinee, env)), env, dest);
      case "Call": return this.jump(e, env, dest);
      default: throw new Error(`a ${e.kind} that suspends has no name`);
    }
  }

  private branches(cases: readonly Case[], env: Env, dest: Dest): void {
    this.chain(cases, (c) => this.scoped(() => this.into(c.body, this.enter(c, env, (words) => (this.plan.suspends(c.body) ? this.store(words) : words)), dest)));
  }

  private deliver(words: Words, dest: Dest): void {
    if (dest) this.out.push(...words.map((w, i) => `${dest.slots[i]} = ${w};`), `pc = ${dest.next}u;`);
    else this.out.push(...this.release(), ...words.map((w, i) => `ret[${i}] = ${w};`), "leave();");
  }

  /** A call of a definition of segments: a new frame, or this one again if nothing comes after. */
  private jump(e: Call, env: Env, dest: Dest): void {
    const { seg, frame } = this.start(this.plan.defs.get(e.fn)!);
    // In temporaries first: an argument may be a name of the frame that the call writes over.
    const args = e.args.flatMap((a) => this.expr(a, env)).map((w) => this.temp(w));
    if (!dest && this.mark === undefined) {
      this.out.push(`sp = fp + ${frame};`, "if (sp > STACK) { fail(2u); } else {",
        ...args.map((w, i) => `S[fp + ${HEAD + i}u] = ${w};`), `pc = ${seg}u;`, "}");
      return;
    }
    const back = this.seg();
    this.out.push(`if (sp + ${frame} > STACK) { fail(2u); } else {`, `S[sp] = ${back}u;`, "S[sp + 1u] = fp;",
      ...args.map((w, i) => `S[sp + ${HEAD + i}u] = ${w};`), "fp = sp;", `sp = fp + ${frame};`, `pc = ${seg}u;`, "}");
    if (dest) this.segs.get(back)!.push(...dest.slots.map((slot, i) => `${slot} = ret[${i}];`), `pc = ${dest.next}u;`);
    else this.segs.get(back)!.push(...this.release(), "leave();");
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
