// A definition that needs no stack, as one WGSL function. A last call of itself
// is a loop: WGSL has no recursion.
import type { IrExpr } from "./ir.ts";
import { Body, bound, type Env, type Words } from "./gpu_expr.ts";
import { MAX_ARRAY, MAX_PARAMS, refuse } from "./gpu_layout.ts";
import type { Planned } from "./gpu_plan.ts";

interface Shape {
  readonly self: Planned;
  /** The parameters, which a loop writes again. */
  readonly vars: readonly string[];
  /** When the parameters are packed into one array, the variable that a loop writes again. */
  readonly pack: string | undefined;
  readonly width: number;
  /** Saved loc_live when scratch arrays allocated in this function die on return. */
  readonly mark: string | undefined;
}

export class Flat extends Body {
  write(self: Planned): string[] {
    const { layout } = this.plan;
    const width = layout.width(self.def.returnType);
    const widths = self.def.params.map((p) => layout.width(p.type));
    const total = widths.reduce((sum, w) => sum + w, 0);
    if (total > MAX_ARRAY) refuse(`${self.def.shortName} takes ${total} words of arguments, more than the ${MAX_ARRAY} that a GPU function can carry`);
    const params: string[] = [];
    const vars: string[] = [];
    const lines: string[] = [];
    let env: Env = new Map();
    let pack: string | undefined;
    if (total > MAX_PARAMS) {
      const arg = this.names.next("a");
      params.push(`${arg}: array<u32, ${total}>`);
      const held = self.loops ? this.names.next("v") : arg;
      if (self.loops) lines.push(`var ${held} = ${arg};`);
      pack = held;
      let at = 0;
      self.def.params.forEach((p, idx) => {
        const w = widths[idx]!;
        env = bound(env, p.rustName, Array.from({ length: w }, (_, i) => `${held}[${at + i}]`));
        at += w;
      });
    } else {
      self.def.params.forEach((p, idx) => {
        const words = Array.from({ length: widths[idx]! }, () => this.names.next("a"));
        params.push(...words.map((w) => `${w}: u32`));
        const held = self.loops ? words.map(() => this.names.next("v")) : words;
        if (self.loops) held.forEach((v, i) => lines.push(`var ${v} = ${words[i]};`));
        vars.push(...held);
        // A body calls a parameter by its Rust name, which differs when a definition has the same name.
        env = bound(env, p.rustName, held);
      });
    }
    const mark = layout.arrays && self.allocs && !layout.hasArray(self.def.returnType) ? this.names.next("m") : undefined;
    if (mark !== undefined) lines.push(`let ${mark} = loc_live;`, "loc_in += 1u;");
    const { lines: body } = this.capture(() => this.last(self.body, env, { self, vars, pack, width, mark }));
    const type = width === 0 ? "" : ` -> ${width === 1 ? "u32" : `array<u32, ${width}>`}`;
    return [
      `// ${self.def.shortName}`,
      `fn def${self.index}(${params.join(", ")})${type} {`,
      ...lines,
      // A lane that has failed, or has run too long, leaves the loop with any answer.
      ...(self.loops ? ["loop {", "if (tick()) { break; }", ...body, "}", ...this.give([], width, mark)] : body),
      "}",
    ];
  }

  private give(words: Words, width: number, mark: string | undefined): string[] {
    const release = mark === undefined ? [] : ["loc_in -= 1u;", `loc_live = ${mark};`];
    if (width === 0) return [...release, "return;"];
    if (width === 1) return [...release, `return ${words[0] ?? "0u"};`];
    return [...release, `return array<u32, ${width}>(${words.join(", ")});`];
  }

  /** `e` as the last thing that the function does. */
  private last(e: IrExpr, env: Env, shape: Shape): void {
    switch (e.kind) {
      case "Let": {
        let scope = env;
        for (const b of e.bindings) scope = bound(scope, b.name, this.expr(b.value, e.parallel ? env : scope));
        return this.last(e.body, scope, shape);
      }
      case "If":
        if (!e.strict) return this.chain([{ test: this.test(e.cond, env), binds: [], body: e.thenBranch }, { test: undefined, binds: [], body: e.elseBranch }],
          (c) => this.last(c.body, env, shape));
        break;
      case "Match":
        return this.chain(this.matchCases(e.arms, this.expr(e.scrutinee, env)), (c) => this.last(c.body, this.enter(c, env), shape),
          () => this.out.push(...this.give([], shape.width, shape.mark)));
      case "Call":
        if (e.fn === shape.self.def.shortName) {
          // All the new values first: one of them may be an old parameter.
          const words = e.args.flatMap((a) => this.expr(a, env));
          if (shape.pack !== undefined) {
            const next = this.temp(`array<u32, ${words.length}>(${words.join(", ")})`);
            this.out.push(`${shape.pack} = ${next};`, "continue;");
          } else {
            const next = words.map((w) => this.temp(w));
            this.out.push(...shape.vars.map((v, i) => `${v} = ${next[i]};`), "continue;");
          }
          return;
        }
    }
    this.out.push(...this.give(this.expr(e, env), shape.width, shape.mark));
  }
}
