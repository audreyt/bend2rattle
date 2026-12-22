import type { Expr } from "./antt.ts";
import { app, boundNames, arms, bind, ctor, type Scope } from "./clauses.ts";
import { subst } from "./book.ts";
import { infer } from "./primitives.ts";
import type { Reader } from "./reader.ts";
import { reject } from "./source.ts";
import { args } from "./types.ts";

export function construct(reader: Reader, e: Expr, type: string, scope: Scope) {
  const { head: h, args: xs } = e;
  const c = reader.c;
  const v = c.variant(c.normalize(type, boundNames(scope)), h);
  if (v.fields.filter((f) => !f.erased && !f.proof).length !== xs.length) reject(`wrong fields of ${h}`);
  const fields = new Map<string, string>();
  let i = 0;
  return ctor(v.key, v.fields.map((field) => {
    const t = subst(field.type, fields);
    const pack = field.erased && t === "Type" && xs[0]?.head.startsWith("hide_") ? reader.c.specs.defs.get(xs[0].head) : undefined;
    const arg = pack && pack.types.at(-1) === "ListHidden" ? args(c.byTarget.get(pack.types[0]!) ?? "").at(-1) ?? reject("unknown hidden element")
      : field.proof || field.erased ? [...scope.values()].find((v) => v.type === t)?.text ??
      (field.proof ? "{==}" : reject(`no hidden ${t} for ${h}`)) : reader.read(xs[i++]!, t, scope);
    fields.set(field.name, arg);
    return arg;
  }));
}

export function elim(reader: Reader, e: Expr, t: string, scope: Scope): string {
  const x = e.args[0]!;
  const { rows, type } = arms(reader.c.specs, e);
  const domain = infer(reader.c, x, scope) ?? reader.c.byTarget.get(type) ?? reject(`unknown scrutinee ${x.head}`);
  if (domain === "Empty" && type === "Empty" && rows.length === 1 && rows[0]?.pattern.head === "EmptyNever") {
    return app("Empty.absurd", [t, reader.read(x, domain, scope)]);
  }
  const choice = reader.c.choice(domain, rows[0]!.pattern.head, boundNames(scope));
  if (choice && !choice.direct) {
    const row = rows.find((r) => r.pattern.head === choice.choice);
    const field = row?.pattern.args[0];
    if (!row || !field || field.args.length || row.pattern.args.length !== 1) reject("bad choice projection");
    const inner = new Map(scope);
    inner.set(field.head, { text: reader.read(x, domain, scope), type: choice.normalized, inline: true });
    return reader.read(row.body, t, inner);
  }
  const width = /^Word\((\d+)n\)$/.exec(domain)?.[1];
  const possible = width ? rows.filter(({ pattern }) => pattern.head === (width === "0" ? "WNil" : "WCon")) : rows;
  const cases = possible.map(({ pattern, body }) => {
    const v = reader.c.variant(domain, pattern.head);
    const inner = new Map(scope);
    if (v.fields.some((f) => f.proof || f.erased)) reject(`hidden field in elim on ${domain}`);
    const fields = pattern.args.map((a, i) => bind(reader.c, a, v.fields[i]!.type, inner, false));
    return [v.key, ...fields, reader.read(body, t, inner)];
  });
  const result = cases.reduceRight((tail, [key, ...xs]) => `\\{${key}: ${xs.join(" => ")}; ${tail}}`, "\\{}");
  return `({${result} : (${domain}) -> (${t})})(${reader.read(x, domain, scope)})`;
}
