import type { Expr } from "./antt.ts";
import type { Catalog } from "./catalog.ts";
import { arms, bind, type obligation, possible, reduce, type Scope } from "./clauses.ts";
import { literal, partition, sequence } from "./literals.ts";
import { Reader } from "./reader.ts";
import { reject } from "./source.ts";

export const NAN_PAYLOAD_REASON = "Bend distinguishes NaN payloads; the target gives every NaN the same bits";
export class NaNPayload extends Error {}

function row(c: Catalog, e: Expr, used: Set<string>) {
  if (e.head !== "cond" || e.args.length !== 3) return;
  const [test, body, fallback] = e.args;
  if (test!.args.length !== 2) return;
  const [subject, key] = test!.args;
  if (test!.head === "eqb" && !key!.args.length && /^\d+$/.test(key!.head)) {
    if (c.models.get(subject!.head) === "bits") return;
    const n = Number(key!.head);
    if (n > 0xffffffff) reject("literal key out of range");
    const successor = subject!.head === "suc" && subject!.args.length === 1;
    const x = successor ? subject!.args[0]! : subject!;
    if (!x.args.length && (!successor || n)) return { x: x.head, key: [n - Number(successor)], body: body!, fallback: fallback!, successor };
  }
  if (c.functions.get(test!.head)?.key === "String.eq" && !subject!.args.length) {
    const chars = sequence(c, key!, "String", used);
    if (chars) return { x: subject!.head, key: chars, body: body!, fallback: fallback!, successor: false };
  }
}

// Each path binds the fields left open by that pattern. For a second column
// the first argument stays fixed. A failed default invalidates the whole row.
export function table(c: Catalog, goal: ReturnType<typeof obligation>, body: Expr, name: string) {
  for (let e: Expr | undefined = body; e?.head === "cond"; e = e.args[2]) {
    const test: Expr | undefined = e.args[0];
    if (test?.head !== "eqb" || test.args.length !== 2) continue;
    const [subject, key] = test.args;
    if (!subject || c.models.get(subject.head) !== "bits" || subject.args.length !== 1 ||
        !key || key.args.length || !/^\d+$/.test(key.head)) continue;
    const bits = Number(key.head);
    if (bits <= 0xffffffff && (bits & 0x7fffffff) > 0x7f800000) {
      throw new NaNPayload(NAN_PAYLOAD_REASON);
    }
  }
  const used = new Set<string>();
  const laws: string[] = [];
  function visit(term: Expr, lhs: string, scope: Scope, env: Scope, level: number): void {
    const e = literal(c, reduce(c, term), used);
    const first = row(c, e, used);
    const param = first && env.get(first.x);
    if (first && param && !param.wrapped && ["Nat", "U32", "String"].includes(param.type)) {
      const keys: number[][] = [];
      const bodies: Expr[] = [];
      let rest = e;
      for (let r = first; ; ) {
        if (keys.length >= 1024) reject("table expansion limit");
        keys.push(r.key);
        bodies.push(r.body);
        rest = literal(c, reduce(c, r.fallback), used);
        const next = row(c, rest, used);
        if (!next || next.x !== first.x || next.successor !== first.successor) break;
        r = next;
      }
      if (new Set(keys.map((k) => k.join())).size !== keys.length) reject("duplicate table key");
      const variable = `tail_${level}`;
      const ref = new RegExp(`(?<![\\w.])${param.text}(?!\\w)`, "g");
      if (ref.test(goal.type)) reject("dependent table result");
      for (const s of partition(param.type, keys, variable)) {
        const inner = new Map(scope);
        const fields = new Map(env);
        fields.delete(first.x);
        for (const b of s.binders) {
          if ([...scope.values()].some((p) => p.text === b.text)) reject("table binder collision");
          fields.set(b.text, b);
          inner.set(b.text, b);
        }
        inner.set(first.x, { text: s.value, type: param.type });
        visit(bodies[s.index ?? -1] ?? rest, lhs.replace(ref, () => s.value), inner, fields, level + 1);
      }
      return;
    }
    if (!level) return;
    // A literal row may still split another argument. Put those patterns
    // on the left too: Bend cannot reduce a match on a free variable.
    const x = e.head === "elim" ? e.args[0] : undefined;
    const v = x && !x.args.length && env.get(x.head);
    if (x && v && !v.wrapped) {
      const ref = new RegExp(`(?<![\\w.])${v.text}(?!\\w)`, "g");
      if (ref.test(goal.type)) reject("dependent table result");
      for (const { pattern, body } of arms(c.specs, e).rows) {
        const fields = new Map(env);
        fields.delete(x.head);
        const value = possible(() => bind(c, pattern, v.type, fields));
        if (value === undefined) continue;
        const inner = new Map([...scope, ...fields]);
        inner.set(x.head, { text: value, type: v.type });
        visit(body, lhs.replace(ref, () => value), inner, fields, level + 1);
      }
      return;
    }
    if (laws.length >= 4096) reject("too many literal cases");
    for (let attempt = 0; ; attempt++) {
      const reader = new Reader(c, attempt);
      const rhs = reader.read(e, goal.type, scope);
      const law = goal.law(`${name}_row${laws.length + 1}`, rhs, lhs, env);
      const error = c.source.tryLaw(law);
      if (!error) {
        for (const h of reader.used) used.add(h);
        laws.push(law);
        return;
      }
      if (attempt + 1 >= Math.min(32, 2 ** reader.choices)) reject(`Bend rejected literal case ${laws.length + 1}: ${error}`);
    }
  }
  visit(body, goal.lhs, goal.scope, goal.scope, 0);
  if (laws.length) return { text: laws.join("\n"), used, count: laws.length };
}
