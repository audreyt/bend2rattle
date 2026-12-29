// not Bend: b2r's fallback reader reconstructs Bend terms from the parsed AnTT clauses.
import { expr, type Expr } from "./antt.ts";
import { app, boundNames, arms, bind, ctor, instance, replace, type Scope } from "./clauses.ts";
import { subst, type Source, type Term } from "./book.ts";
import { infer } from "./primitives.ts";
import { basicWitness, isClosed, type Reader } from "./reader.ts";
import { reject } from "./source.ts";
import { args, root } from "./types.ts";

const ctorCache = new WeakMap<Source, Map<string, string[][]>>();
function closedCtorArgs(source: Source, key: string, pos: number): string[] {
  let table = ctorCache.get(source);
  if (!table) {
    const found = new Map<string, string[][]>();
    const visit = (node: Term): void => {
      if (node.$ === "Ctr") {
        const name = source.name(node.k);
        const cols = found.get(name) ?? [];
        for (const [j, arg] of node.x.entries()) {
          // term_key excludes cyclic source-location metadata.
          if (isClosed(JSON.parse(source.bend.term_key(arg)))) {
            const s = source.show(arg);
            const col = cols[j] ?? (cols[j] = []);
            if (!col.includes(s)) col.push(s);
          }
        }
        found.set(name, cols);
      }
      switch (node.$) {
        case "Ctr": case "ADT": node.x.forEach(visit); break;
        case "Let": node.v.forEach(visit); visit(node.f); break;
        case "Lam": visit(node.f); break;
        case "All": visit(node.A); visit(node.B); break;
        case "App": visit(node.f); visit(node.x); break;
        case "Mat": visit(node.h); visit(node.m); break;
        case "Eql": visit(node.a); visit(node.b); visit(node.T); break;
        case "Ann": visit(node.x); visit(node.T); break;
        case "Rwt": visit(node.e); visit(node.p); visit(node.f); break;
        case "Min": visit(node.a); visit(node.b); break;
        case "Typ": visit(node.g); break;
        case "Ref": case "Var": case "Qnt": case "Qua": case "Lit": case "Rfl": case "Efq": break;
      }
    };
    for (const [k, d] of Object.entries(source.book.tlds)) {
      if (!/^[KL]:/.test(k) || d.$ !== "Def" || !d.v) continue;
      visit(source.bend.term_lower(d.v));
    }
    table = found;
    ctorCache.set(source, table);
  }
  return table.get(key)?.[pos] ?? [];
}

export function construct(reader: Reader, e: Expr, type: string, scope: Scope) {
  const { head: h, args: xs } = e;
  const c = reader.c;
  const v = c.variant(c.normalize(type, boundNames(scope)), h);
  if (v.fields.filter((f) => !f.erased && !f.proof).length !== xs.length) reject(`wrong fields of ${h}`);
  const fields = new Map<string, string>();
  const livePos = new Map<number, number>();
  let liveCount = 0;
  for (let idx = 0; idx < v.fields.length; idx++) {
    if (!v.fields[idx]!.erased && !v.fields[idx]!.proof) livePos.set(idx, liveCount++);
  }
  let i = 0;
  return ctor(v.key, v.fields.map((field, fieldIdx) => {
    const t = subst(field.type, fields);
    const pack = field.erased && t === "Type" && xs[0]?.head.startsWith("hide_") ? reader.c.specs.defs.get(xs[0].head) : undefined;
    const inferFromLive = () => {
      if (!field.erased || !/^(?:Type|Data|Kind\()/.test(t)) return;
      for (let k = fieldIdx + 1; k < v.fields.length; k++) {
        if (v.fields[k]!.type === field.name && livePos.has(k)) {
          let argExpr = xs[livePos.get(k)!]!;
          if (c.byCtor.get(argExpr.head) === "Hidden" && argExpr.args.length === 1) argExpr = argExpr.args[0]!;
          const got = infer(c, argExpr, scope);
          if (got) return got;
        }
      }
    };
    const pickClosed = () => {
      const closed = closedCtorArgs(c.source, v.key, fieldIdx);
      if (closed.length === 1) return closed[0]!;
      if (closed.length > 1 && closed.length <= 4) return closed.reduce((a, b) => reader.choose(a, b));
      return basicWitness(t, reader.choose);
    };
    const arg = pack && pack.types.at(-1) === "ListHidden" ? args(c.byTarget.get(pack.types[0]!) ?? "").at(-1) ?? reject("unknown hidden element")
      : field.proof || field.erased ? [...scope.values()].find((v) => v.type === t)?.text ??
        (field.proof || t.startsWith("{") ? "{==}" : inferFromLive() ?? pickClosed() ?? reject(`no hidden ${t} for ${h}`))
      : reader.read(xs[i++]!, t, scope);
    fields.set(field.name, arg);
    return arg;
  }));
}

// A pair can still mention the producer's erased index. Expose the actual
// tags only for a single AnTT equation that forwards its arguments directly.
// In particular, guard reachability must not guess an index from source calls.
function forwardedPair(c: Reader["c"], call: Expr, tag: string): Expr | undefined {
  const fn = c.functions.get(call.head);
  if (!fn || fn.frame || fn.caseWrap || fn.def.typeParams?.length || fn.def.clauses.length !== 1) return;
  const row = fn.def.clauses[0];
  if (!row || row.body.head !== tag || row.body.args.length !== 2 || row.patterns.length !== call.args.length) return;
  if (!["Pair", "Sigma"].includes(root(fn.result)) && !fn.result.startsWith("&")) return;
  const indices = new Set(fn.params.filter((p) => p.erased).map((p) => p.name));
  if (!indices.size) return;
  const type = c.byCtor.get(tag);
  if (!type || type !== fn.def.types.at(-1)) return;
  const fields = c.data.get(type)?.get(tag);
  if (fields?.length !== 2) return;
  for (const [i, p] of row.patterns.entries()) {
    const a = call.args[i], input = fn.def.types[i];
    if (p.args.length || p.head === "_" || c.byCtor.has(p.head) || !a || !input ||
        a.args.length !== 1 || c.byCtor.get(a.head) !== input || c.data.get(input)?.get(a.head)?.length !== 1) return;
    if (!row.body.args.some((field) => field.head === p.head)) return;
  }
  for (const [i, a] of row.body.args.entries()) {
    const pos = row.patterns.findIndex((p) => p.head === a.head);
    if (a.args.length || pos < 0 || fn.def.types[pos] !== fields[i]) return;
  }
  const pair = c.variant(fn.result, tag);
  if (pair.key !== "Tuple" || !pair.fields.every((f) => args(f.type).some((arg) => indices.has(arg)))) return;
  return instance(c, fn.def, call.args);
}

export function elim(reader: Reader, e: Expr, t: string, scope: Scope): string {
  const x = e.args[0]!;
  const { rows, type } = arms(reader.c.specs, e);
  const domain = infer(reader.c, x, scope) ?? reader.c.byTarget.get(type) ?? reject(`unknown scrutinee ${x.head}`);
  if (domain === "Empty" && type === "Empty" && rows.length === 1 && rows[0]?.pattern.head === "EmptyNever") {
    return app("Empty.absurd", [t, reader.read(x, domain, scope)]);
  }
  const pair = reader.unfoldForwardedPairs && rows.length === 1 && rows[0] && forwardedPair(reader.c, x, rows[0].pattern.head);
  if (pair) return reader.read(expr("elim", pair, ...e.args.slice(1)), t, scope);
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
    const rename = new Map<string, Expr>();
    const taken = new Set<string>([...inner.keys(), ...[...inner.values()].map((u) => u.text), ...pattern.args.map((a) => a.head)]);
    let freshIdx = 0;
    const pats = pattern.args.map((a) => {
      if (!a.args.length && a.head !== "_" && !reader.c.byCtor.has(a.head) && inner.has(a.head)) {
        let fresh = `el_${freshIdx++}`;
        while (taken.has(fresh)) fresh = `el_${freshIdx++}`;
        taken.add(fresh);
        rename.set(a.head, expr(fresh));
        return expr(fresh);
      }
      return a;
    });
    const armBody = rename.size ? replace(body, rename, reader.c.byCtor) : body;
    const fields = pats.map((a, i) => bind(reader.c, a, v.fields[i]!.type, inner, false));
    return [v.key, ...fields, reader.read(armBody, t, inner)];
  });
  const result = cases.reduceRight((tail, [key, ...xs]) => `\\{${key}: ${xs.join(" => ")}; ${tail}}`, "\\{}");
  return `({${result} : (${domain}) -> (${t})})(${reader.read(x, domain, scope)})`;
}
