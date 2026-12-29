// not Bend: b2r's own per-crate table and proof generator. Bend checks the
// proposed carriers, projections and equations against the untouched spec().
import type { Expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { cases } from "../clauses.ts";
import { args, root } from "../types.ts";
import { FallbackReason, peelPa, quote, type Tree } from "./spec_common.ts";

interface View {
  type: string;
  code: string;
  tag: string;
  recursive: boolean;
}

export interface FieldCycle {
  outer: string;
  inner: string;
  nil: string;
  cons: string;
  empty: string;
  link: string;
  views: View[];
}

// Both signatures must be present. byTarget remembers just the last index.
// Neither the order of registration nor the suffix of a tag chooses the view.
export function fieldCycle(c: Catalog, types: string[]): FieldCycle | undefined {
  if (types.length !== 2 || c.generated.size || c.omitted.size) return;
  const inputs = new Map<string, string>();
  for (const fn of c.functions.values()) {
    const p = fn.params[0];
    if (!p || fn.params.length !== 1 || p.erased || p.proof || fn.fixed.size || fn.prefix.length ||
        fn.caseWrap || fn.frame || fn.result !== "Nat" || fn.def.types.length !== 2) return;
    if (p.type !== "Nat") inputs.set(p.type, fn.def.types[0]!);
  }
  const [first] = inputs.keys();
  if (!first || inputs.size !== 2 || new Set(inputs.values()).size !== 1) return;
  const outer = inputs.get(first)!;
  const inner = types.find(t => t !== outer);
  if (!inner || !types.includes(outer) || c.data.get(inner)?.size !== 2) return;
  const base = root(first);
  const adt = c.source.book.tlds[c.byName.get(base) ?? ""];
  if (adt?.$ !== "ADT" || adt.c.length !== 2 || adt.n !== 1) return;
  const sig = c.source.signature(adt.T);
  if (sig.result !== "Data" || sig.params[0]?.type !== "Bool" || !sig.params[0]?.erased) return;
  const views: View[] = [];
  let pair: Omit<FieldCycle, "views"> | undefined;
  for (const bit of ["False{}", "True{}"]) {
    const type = `${base}<${bit}>`;
    if (!inputs.has(type)) return;
    const vs = c.variants(type, outer);
    const nil = vs.find(v => !v.fields.length);
    const cons = vs.find(v => v.fields.length === 1);
    const f = cons?.fields[0];
    if (!nil || !cons || !f || f.erased || f.proof || c.data.get(outer)?.get(cons.tag)?.join() !== inner) return;
    const family = c.source.book.tlds[c.byName.get(root(f.type)) ?? ""];
    if (family?.$ !== "Def" || family.u || !family.v || args(f.type).join() !== bit) return;
    const payload = c.normalize(f.type, []);
    const recursive = payload === type;
    if (!recursive && payload !== "Nat") return;
    const tag = [...c.data.get(inner)!].find(([, fields]) =>
      fields.length === 1 && fields[0] === (recursive ? outer : "ℕ"))?.[0];
    if (!tag || c.choice(f.type, tag, [])?.choice !== tag) return;
    views.push({ type, code: recursive ? "IxTail" : "IxNat", tag, recursive });
    pair = { outer, inner, nil: nil.tag, cons: cons.tag, empty: nil.key, link: cons.key };
  }
  if (!pair || views[0]!.recursive === views[1]!.recursive) return;
  const cycle = { ...pair, views };
  return simpleUses(c, cycle) ? cycle : undefined;
}

// Limit proof search to a unary fold on a direct subterm, a projection and
// Nat clients constructing the right tags. No open indices or inter-view calls.
function simpleUses(c: Catalog, cycle: FieldCycle): boolean {
  const viewOf = (name: string) => cycle.views.find(v => v.type === c.functions.get(name)?.params[0]?.type);
  for (const [name, fn] of c.functions) {
    const view = viewOf(name);
    // The projection outside the source image is useful only if the
    // source equations compute at these boundaries. Leave other folds alone.
    if (view) {
      const law = (lhs: string, rhs: string, type: string) =>
        `law cycle_hint:\n  for x: ${type}\n  {${fn.callee}(${lhs}) == ${rhs} : Nat}\ndef cycle_hint(x):\n  {==}\n`;
      if (view.recursive && c.source.tryLaw(law(`${cycle.empty}{}`, "0n", view.type))) return false;
      const step = view.recursive ? `1n+${fn.callee}(x)` : "x";
      if (c.source.tryLaw(law(`${cycle.link}{x}`, step, view.recursive ? view.type : "Nat"))) return false;
    }
    for (const row of fn.def.clauses.flatMap(clause => cases(c, clause))) {
      const pat = row.patterns[0]!;
      const field = pat.args[0];
      const leaf = field?.args[0];
      const e = row.body;
      if (view) {
        const safe = (a: Expr): boolean => {
          if (c.functions.has(a.head)) {
            const arg = a.args[0];
            return view.recursive && field?.head === view.tag && !!leaf && !leaf.args.length &&
              a.head === name && a.args.length === 1 && !!arg && arg.head === leaf.head && !arg.args.length;
          }
          return a.args.every(safe);
        };
        if (!safe(e)) return false;
      } else {
        const scalar = (a: Expr) => !a.args.length && (a.head === pat.head || /^\d{1,3}$/.test(a.head));
        const input = (a: Expr, v: View): boolean => {
          if (a.head === cycle.nil) return !a.args.length;
          const tag = a.args[0];
          return a.head === cycle.cons && a.args.length === 1 && tag?.head === v.tag && tag.args.length === 1 &&
            (v.recursive ? input(tag.args[0]!, v) : scalar(tag.args[0]!));
        };
        const client = (a: Expr): boolean => {
          const v = viewOf(a.head);
          return v ? a.args.length === 1 && input(a.args[0]!, v)
            : scalar(a) || (["min", "max"].includes(a.head) && a.args.length === 2 && a.args.every(client));
        };
        if (pat.args.length || c.byCtor.has(pat.head) || !client(e)) return false;
      }
    }
  }
  return true;
}

// Native carriers for the *target* only. The tag has no inverse in the
// source at the opposite index. Never claim enc(dec(m)) = m for this SCC.
export function cycleVariants(c: Catalog, name: string) {
  return [...c.data.get(name)!].map(([antt, fields]) => {
    const liveFieldBends = fields.map(t => t === "ℕ" ? "Nat" : `M_${t}`);
    return { antt, bend: `M_${antt}`, liveFieldAnTTs: fields, liveFieldBends,
      allFields: liveFieldBends.map((type, i) => ({ name: `f${i}`, type })) };
  });
}

export function cycleTable(c: FieldCycle): string {
  const t = `M_${c.outer}`;
  const decl = `type ${t} is Data:
  M_${c.nil}{}
  M_${c.cons}{field: M_${c.inner}}
type M_${c.inner} is Data:
${c.views.map(v => `  M_${v.tag}{value: ${v.recursive ? t : "Nat"}}`).join("\n")}
`;
  return [decl, ...c.views.map(v => {
    const enc = `enc_${v.code}`, dec = `dec_${v.code}`;
    const other = c.views.find(w => w !== v)!;
    // Total extensions are proof candidates, not assumptions: total_* must
    // also prove the spec equations on the out-of-image constructors.
    return `def ${enc}(x: ${v.type}) -> ${t}:
  match x:
    case ${c.empty}{}: M_${c.nil}{}
    case ${c.link}{y}: M_${c.cons}{M_${v.tag}{${v.recursive ? `${enc}(y)` : "y"}}}
def ${dec}(m: ${t}) -> ${v.type}:
  match m:
    case M_${c.nil}{}: ${c.empty}{}
    case M_${c.cons}{M_${v.tag}{y}}: ${c.link}{${v.recursive ? `${dec}(y)` : "y"}}
    case M_${c.cons}{M_${other.tag}{_}}: ${c.link}{${v.recursive ? `${c.empty}{}` : "0n"}}
law dec_${enc}:
  for +x: ${v.type}
  {${dec}(${enc}(x)) == x : ${v.type}}
def dec_${enc}(x):
  match x:
    case ${c.empty}{}: {==}
    case ${c.link}{+y}:
      ${v.recursive ? `Equal.cong(${v.type}, ${v.type}, z => ${c.link}{z}, ${dec}(${enc}(y)), y, dec_${enc}(y))` : "{==}"}
`;
  })].join("\n");
}

export function cycleField(c: FieldCycle): string {
  const v = c.views.find(v => !v.recursive)!;
  return `def cycle_source_field(x: rg_type(rg_at(rg_fields(${quote(v.tag)}), 0n), Nat)) -> ${v.type}:
  ${c.link}{x}
`;
}

export function cycleMeaning(c: FieldCycle, v: View, name: string, fn: string, header: string): string {
  const run = (x: string) => `run(d_${name}(), ${quote(name)}, [Ok{T_${c.outer}{}, ${x}}])`;
  const result = (x: string) => `Ok{Num{}, ${fn}(${x})}`;
  const enc = `enc_${v.code}(a0)`, dec = `dec_${v.code}`;
  const call = `${fn}(${dec}(y))`;
  const branches = c.views.map(w => {
    const proof = v.recursive && w.recursive
      ? `Equal.cong(Nat, Val, n => Ok{Num{}, n}, Nat.add(${call}, 1n), 1n+${call}, succ(${call}))`
      : "{==}";
    return `    case M_${c.cons}{M_${w.tag}{+y}}: ${proof}`;
  });
  return `law total_${name}:
  for +m: M_${c.outer}
  {${run("m")} == ${result(`${dec}(m)`)} : Val}
def total_${name}(m):
  match m:
    case M_${c.nil}{}: {==}
${branches.join("\n")}

${header}
def mean_${name}(a0):
  %dec_enc_${v.code}(a0) : {${run(enc)} == ${result("_")} : Val}
  total_${name}(${enc})
`;
}

// recursiveClauses can leave a second elim of the now known unary
// constructor under an overflow test. Reduce only a leaf substitution in
// a binder-free hint. The guard theorem still runs the original equation.
export function cycleGuard(t: Tree, c: FieldCycle): Tree {
  const go = (u: Tree, id?: string, x?: Tree): Tree => {
    const sub = (a: Tree) => go(a, id, x);
    switch (u.k) {
      case "Pa": return { ...u, t: sub(u.t) };
      case "Op": return { ...u, x: sub(u.x), y: sub(u.y) };
      case "Ap": case "ApNl": return { ...u, f: sub(u.f), x: sub(u.x) };
      case "Nm": return u.s === id ? x! : u;
      case "Nu": return u;
      case "El": {
        const a = peelPa(u.x);
        if (!id && a.k === "Ap") {
          const h = peelPa(a.f), arg = peelPa(a.x);
          if (h.k === "Nm" && arg.k === "Nm" && c.views.some(v => v.tag === h.s)) {
            const arm = u.arms.find(b => b.c === h.s);
            if (arm?.vs.length === 1) return go(arm.body, arm.vs[0]!, arg);
          }
        }
        break;
      }
    }
    throw new FallbackReason("unresolved recursive field in guard");
  };
  return go(t);
}
