import type { Source, Term } from "../book.ts";
import type { Catalog } from "../catalog.ts";
import { FallbackReason } from "./spec_common.ts";

// Preserve each reference as a distinct operation in the abstract proof. Only
// real_ops unfolds it, with a separate definitional equality to the source.
interface Constant {
  readonly name: string;
  readonly callee: string;
  readonly expression: string;
  readonly type: string;
}

export class LawConstants {
  readonly targets = new Map<string, Constant>();
  readonly calls = new Map<string, string>();
  private readonly closedBodies = new Map<string, Term>();
  constructor(private readonly source: Source, private readonly catalog: Catalog) {}

  resolve(name: string): boolean {
    if (this.calls.has(name)) return true;
    const dot = name.indexOf(".");
    if (dot < 1) return false;
    const ns = this.source.lawImport(name.slice(0, dot));
    if (!ns || ns === "K" || ns === "L") return false;
    const key = `${ns}:${name.slice(dot + 1)}`;
    const matches = [...this.catalog.functions].filter(([, fn]) => fn.key === key);
    const match = matches[0];
    if (!match || matches.length !== 1) return false;
    const [target, fn] = match;
    if (fn.params.length || fn.fixed.size || fn.prefix.length || fn.def.types.length !== 1) return false;
    const body = this.body(key, new Set());
    if (!body) return false;
    if (this.targets.has(target)) throw new FallbackReason(`multiple aliases for ${key}`);
    this.targets.set(target, { name, callee: fn.callee, expression: this.source.show(body), type: fn.result });
    this.calls.set(name, fn.callee);
    return true;
  }

  // Only closed data expressions. Follow references between constants, never
  // evaluate a recursive definition to decide whether it is a constant.
  private body(key: string, active: Set<string>): Term | undefined {
    const cached = this.closedBodies.get(key);
    if (cached) return cached;
    const decl = this.source.book.tlds[key];
    if (decl?.$ !== "Def" || !decl.v || decl.i || decl.u || decl.l || decl.x || active.has(key)) return;
    if (this.source.signature(decl.T).params.length) return;
    active.add(key);
    const closed = (t: Term): boolean => {
      switch (t.$) {
        case "Lit": return true;
        case "Ctr": return t.x.every(closed);
        case "Ref": return Boolean(this.body(t.k, active));
        case "App": {
          let head: Term = t;
          while (head.$ === "App") {
            if (!closed(head.x)) return false;
            head = head.f;
          }
          return head.$ === "Ref" && Object.hasOwn(this.source.engine.base.tlds, head.k);
        }
        default: return false;
      }
    };
    const term = this.source.bend.term_lower(decl.v);
    const ok = closed(term);
    active.delete(key);
    if (!ok) return;
    this.closedBodies.set(key, term);
    return term;
  }

  proofs(): string[] {
    return [...this.targets].map(([target, c]) =>
      `def expanded_${target}() -> ${c.type}:\n  ${c.expression}\n` +
      `def expansion_${target}() -> {expanded_${target}() == ${c.callee}() : ${c.type}}:\n  {==}\n`);
  }
}
