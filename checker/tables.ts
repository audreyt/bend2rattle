// not Bend: b2r's AnTT table traversal and Bend proof emission.
import type { Expr } from "./antt.ts";
import type { Catalog } from "./catalog.ts";
import { arms, bind, type obligation, possible, reduce, type Scope } from "./clauses.ts";
import { literal, partition, sequence } from "./literals.ts";
import { Reader } from "./reader.ts";
import { reject } from "./source.ts";

export const NAN_PAYLOAD_REASON = "Bend distinguishes NaN payloads; the target gives every NaN the same bits";
export class NaNPayload extends Error {}

function wordBits(n: number): string {
  let word = "WNil{}";
  for (let i = 31; i >= 0; i--) word = `WCon{${(n >>> i) & 1 ? "True" : "False"}{}, ${word}}`;
  return word;
}

function branchOf(e: Expr): readonly [Expr, Expr, Expr] | undefined {
  if (e.head === "cond" && e.args.length === 3) return [e.args[0]!, e.args[1]!, e.args[2]!];
  if (e.head === "elim" && e.args.length === 3) {
    const a1 = e.args[1]!, a2 = e.args[2]!;
    if (a1.head === "arm" && a1.args.length === 2 && a2.head === "arm" && a2.args.length === 2 &&
        !a1.args[0]!.args.length && !a2.args[0]!.args.length) {
      if (a1.args[0]!.head === "true" && a2.args[0]!.head === "false") return [e.args[0]!, a1.args[1]!, a2.args[1]!];
      if (a1.args[0]!.head === "false" && a2.args[0]!.head === "true") return [e.args[0]!, a2.args[1]!, a1.args[1]!];
    }
  }
}

function row(c: Catalog, e: Expr, used: Set<string>) {
  const br = branchOf(e);
  if (!br) return;
  const [test, body, fallback] = br;
  if (test.args.length !== 2) return;
  const [subject, key] = test.args;
  if (test.head === "eqb" && !key!.args.length && /^\d+$/.test(key!.head)) {
    const n = Number(key!.head);
    if (n > 0xffffffff) reject("literal key out of range");
    if (c.models.get(subject!.head) === "bits") {
      if ((n & 0x7fffffff) > 0x7f800000) throw new NaNPayload(NAN_PAYLOAD_REASON);
      if (subject!.args.length !== 1 || subject!.args[0]!.args.length) return;
      used.add(subject!.head);
      return { x: subject!.args[0]!.head, key: [n], body, fallback, successor: false, floatBits: true };
    }
    const successor = subject!.head === "suc" && subject!.args.length === 1;
    const x = successor ? subject!.args[0]! : subject!;
    if (!x.args.length && (!successor || n)) return { x: x.head, key: [n - Number(successor)], body, fallback, successor, floatBits: false };
  }
  if (c.functions.get(test.head)?.key === "String.eq" && !subject!.args.length) {
    const chars = sequence(c, key!, "String", used);
    if (chars) return { x: subject!.head, key: chars, body, fallback, successor: false, floatBits: false };
  }
}

// A high differing bit can expose billions of unary successors. Force just
// the two heads in the *type*, so Bend starts a fresh rigid comparison on
// their tails. The zero branches still demand the original equality.
function compareNatHeads(law: string, lhs: string, rhs: string): string {
  const tail = /^  for (\w+): Word\(0n\)$/m.exec(law)?.[1];
  const proof = String.raw`
  -view = {\{Zero: b => {Zero{} == b : Nat};
             Succ: p => \{Zero: {Succ{p} == Zero{} : Nat}; Succ: q => {p == q : Nat}}} : Nat -> Nat -> Type}
  lift = {\{Zero: b => h => h;
            Succ: p => \{Zero: h => h; Succ: q => h => Equal.cong(Nat, Nat, n => Succ{n}, p, q, h)}}
          : @a:Nat -> @b:Nat -> view(a, b) -> {a == b : Nat}}
  lift(${lhs}, ${rhs}, {==})
`;
  // At full width the source may still test WNil (a missing exact key).
  // Bend prints failures in strong normal form. First check a necessary
  // projection bounded by Base's small Nat literal limit, then the full law.
  const body = tail ? `
  match ${tail}:
    case WNil{}:
      prefix = {{==} : {Nat.min(256n, ${lhs}) == Nat.min(256n, ${rhs}) : Nat}}
${proof.slice(1).replace(/^  /gm, "      ")}` : proof;
  return law.replace(/^  for (\w+): Word\(/m, "  for +$1: Word(")
    .replace(/\n  \{==\}\n$/, () => body);
}

// Each path binds the fields left open by that pattern. For a second column
// the first argument stays fixed. A failed default invalidates the whole row.
export function table(c: Catalog, goal: ReturnType<typeof obligation>, body: Expr, name: string,
  solve?: (g: ReturnType<typeof obligation>, b: Expr, n: string) => { text: string; used: Set<string>; count: number }) {
  for (let e: Expr | undefined = body, br = e ? branchOf(e) : undefined; br; e = br[2], br = branchOf(e)) {
    const test = br[0];
    if (test.head !== "eqb" || test.args.length !== 2) continue;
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
  let count = 0;
  function skipDead(term: Expr) {
    let e = literal(c, reduce(c, term), used);
    for (let br = branchOf(e); br && br[0].head === "eqb" && br[0].args.length === 2 &&
        br[0].args[0]?.head === "suc" && br[0].args[0].args.length === 1 &&
        br[0].args[1]?.head === "0" && !br[0].args[1].args.length; br = branchOf(e)) {
      e = literal(c, reduce(c, br[2]), used);
    }
    return e;
  }
  function visit(term: Expr, lhs: string, scope: Scope, env: Scope, level: number): void {
    const e = skipDead(term);
    const first = row(c, e, used);
    const param = first && env.get(first.x);
    const domain = param?.wrapped ?? param?.type;
    const matchDomain = first?.floatBits ? domain === "F32"
      : param && (!param.wrapped ? ["Nat", "U32", "String"].includes(param.type) : param.wrapped === "U32");
    if (first && param && matchDomain) {
      const keys: number[][] = [];
      const bodies: Expr[] = [];
      let rest = e;
      for (let r = first; ; ) {
        if (keys.length >= 1024) reject("table expansion limit");
        keys.push(r.key);
        bodies.push(r.body);
        rest = skipDead(r.fallback);
        const next = row(c, rest, used);
        if (!next || next.x !== first.x || next.successor !== first.successor || next.floatBits !== first.floatBits) break;
        r = next;
      }
      if (new Set(keys.map((k) => k.join())).size !== keys.length) reject("duplicate table key");
      const variable = `tail_${level}`;
      const ref = new RegExp(`(?<![\\w.])${param.text}(?!\\w)`, "g");
      if (ref.test(goal.type)) reject("dependent table result");
      const partType = first.floatBits ? "U32" : domain!;
      for (const s of partition(partType, keys, variable)) {
        const inner = new Map(scope);
        const fields = new Map(env);
        fields.delete(first.x);
        for (const b of s.binders) {
          if ([...scope.values()].some((p) => p.text === b.text)) reject("table binder collision");
          fields.set(b.text, b);
          inner.set(b.text, b);
        }
        let replacement = s.value;
        if (param.wrapped || first.floatBits) {
          const word = s.index !== undefined ? wordBits(keys[s.index]![0]!) : s.value.slice(4, -1);
          replacement = param.wrapped ? word : `F32{${word}}`;
          inner.set(first.x, param.wrapped ? { text: word, type: "Word(32n)", wrapped: param.wrapped, inline: true } : { text: replacement, type: "F32", inline: true });
        } else {
          inner.set(first.x, { text: s.value, type: param.type, inline: true });
        }
        visit(bodies[s.index ?? -1] ?? rest, lhs.replace(ref, () => replacement), inner, fields, level + 1);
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
        inner.set(x.head, { text: value, type: v.type, inline: true });
        visit(body, lhs.replace(ref, () => value), inner, fields, level + 1);
      }
      return;
    }
    if (count >= 4096) reject("too many literal cases");
    for (let attempt = 0; ; attempt++) {
      const reader = new Reader(c, attempt);
      const rhs = reader.read(e, goal.type, scope);
      const direct = goal.law(`${name}_row${laws.length + 1}`, rhs, lhs, env);
      const field = scope.get(e.head);
      // Only a direct widening with a known set bit exposes a successor.
      // An all-zero prefix with a free tail can still be neutral.
      const law = goal.type === "Nat" && !e.args.length && field?.inline && field.type === "U32" &&
        field.text.startsWith("U32{WCon{") && field.text.includes("True{}") &&
        env.size === 1 && lhs.includes(field.text)
        ? compareNatHeads(direct, lhs, rhs) : direct;
      const error = c.source.tryLaw(law);
      if (!error) {
        for (const h of reader.used) used.add(h);
        laws.push(law);
        count++;
        return;
      }
      if (attempt + 1 >= Math.min(32, 2 ** reader.choices)) {
        if (solve) {
          const sub = solve({ ...goal, lhs, scope, law: (n, r, l = lhs, sc = scope) => goal.law(n, r, l, sc) }, e, `${name}_row${laws.length + 1}`);
          if (count + sub.count > 4096) reject("too many literal cases");
          for (const h of sub.used) used.add(h);
          laws.push(sub.text);
          count += sub.count;
          break;
        }
        reject(`Bend rejected literal case ${laws.length + 1}: ${error}`);
      }
    }
  }
  visit(body, goal.lhs, goal.scope, goal.scope, 0);
  if (laws.length) return { text: laws.join("\n"), used, count };
}
