// A definition that needs no stack, as one WGSL function. A last call of itself
// is a loop: WGSL has no recursion.
import type { IrExpr } from "./ir.ts";
import { Body, bound, type Env, type Words } from "./gpu_expr.ts";
import type { Planned } from "./gpu_plan.ts";

interface Shape {
  readonly self: Planned;
  /** The parameters, which a loop writes again. */
  readonly vars: readonly string[];
  readonly width: number;
}

export class Flat extends Body {
  write(self: Planned): string[] {
    const { layout } = this.plan;
    const width = layout.width(self.def.returnType);
    const params: string[] = [];
    const vars: string[] = [];
    const lines: string[] = [];
    let env: Env = new Map();
    for (const p of self.def.params) {
      const words = Array.from({ length: layout.width(p.type) }, () => this.names.next("a"));
      params.push(...words);
      const held = self.loops ? words.map(() => this.names.next("v")) : words;
      if (self.loops) held.forEach((v, i) => lines.push(`var ${v} = ${words[i]};`));
      vars.push(...held);
      // A body calls a parameter by its Rust name, which differs when a definition has the same name.
      env = bound(env, p.rustName, held);
    }
    const { lines: body } = this.capture(() => this.last(self.body, env, { self, vars, width }));
    const type = width === 0 ? "" : ` -> ${width === 1 ? "u32" : `array<u32, ${width}>`}`;
    return [
      `// ${self.def.shortName}`,
      `fn def${self.index}(${params.map((p) => `${p}: u32`).join(", ")})${type} {`,
      ...lines,
      // A lane that has failed, or has run too long, leaves the loop with any answer.
      ...(self.loops ? ["loop {", "if (tick()) { break; }", ...body, "}", this.give([], width)] : body),
      "}",
    ];
  }

  private give(words: Words, width: number): string {
    if (width === 0) return "return;";
    if (width === 1) return `return ${words[0] ?? "0u"};`;
    return `return array<u32, ${width}>(${words.join(", ")});`;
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
        return this.chain([{ test: this.test(e.cond, env), binds: [], body: e.thenBranch }, { test: undefined, binds: [], body: e.elseBranch }],
          (c) => this.last(c.body, env, shape));
      case "Match":
        return this.chain(this.cases(e.arms, this.expr(e.scrutinee, env)), (c) => this.last(c.body, this.enter(c, env), shape),
          () => this.out.push(this.give([], shape.width)));
      case "Call":
        if (e.fn === shape.self.def.shortName) {
          // All the new values first: one of them may be an old parameter.
          const next = e.args.flatMap((a) => this.expr(a, env)).map((w) => this.temp(w));
          this.out.push(...shape.vars.map((v, i) => `${v} = ${next[i]};`), "continue;");
          return;
        }
    }
    this.out.push(this.give(this.expr(e, env), shape.width));
  }
}
