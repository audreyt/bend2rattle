import { expr, type Definition, type Expr } from "./antt.ts";
import { app, select, type Scope } from "./clauses.ts";
import { infer } from "./primitives.ts";
import type { Reader } from "./reader.ts";
import { reject } from "./source.ts";
import { args, arrow, io, label, specialize } from "./types.ts";

// Read a host id as an arbitrary function. Follow the actual dispatch and
// resume equations, including what the continuation does with the answer.
export function applyHandle(reader: Reader, def: Definition, xs: Expr[], scope: Scope) {
  const [f, ...params] = xs;
  const type = def.types[0];
  const tag = `${type}Handle`;
  if (!type || !f || !reader.c.data.get(type)?.has(tag)) return;
  if (f.args.length || !scope.has(f.head) || reader.c.data.get(type)?.get(tag)?.join() !== "ℕ") reject(`bad ${tag}`);
  const id = expr("#handle");
  const branch = select(reader.c, def, [expr(tag, id), ...params], reader.used);
  const handle = branch.args[0];
  if (!branch.head.startsWith(`Call${type}`) || handle?.head !== tag || handle.args.length !== 1 ||
      handle.args[0]?.head !== id.head || handle.args[0].args.length) reject(`bad dispatch for ${tag}`);
  reader.used.add(def.name);
  return expr(branch.head, f, ...branch.args.slice(1));
}

export function action(reader: Reader, h: string, xs: Expr[], scope: Scope): [string, string, boolean?] {
  const hint = reader.c.effects.get(h);
  if (!hint && h.startsWith("Call") && xs[0]) {
    const fn = xs[0];
    const t = infer(reader.c, fn, scope) ?? reject(`unknown callback ${fn.head}`);
    const { inputs, result } = arrow(reader.c.normalize(t, []));
    if (inputs.length !== xs.length - 1) reject(`arity of ${h}`);
    const f = reader.read(fn, t, scope);
    return [inputs.length ? app(f, inputs.map((p, i) => reader.read(xs[i + 1]!, p, scope))) : f, io(result) ?? result, !io(result)];
  }
  const effects = Object.entries(reader.c.source.book.tlds).flatMap(([key, d]) => {
    if (d.$ !== "Def" || !d.i || (hint && key !== hint)) return [];
    const prefix = key.replace(/^K:/, "").split(/[.:/]/).map((p) => p.charAt(0).toUpperCase() + p.slice(1)).join("").replaceAll(/\W|_/g, "");
    return h.startsWith(prefix) ? [{ key, d, prefix }] : [];
  }).sort((a, b) => b.prefix.length - a.prefix.length);
  const effect = effects[0] ?? reject(`unknown action ${h}`);
  if (effects[1]?.prefix === effect.prefix) reject(`ambiguous effect ${h}`);
  const { key, d, prefix } = effect;
  const sig = reader.c.source.signature(d.T);
  const fixed = new Map<string, string>();
  let suffix = h.slice(prefix.length);
  for (const p of sig.params.filter((p) => p.erased)) {
    const known = [...reader.c.byTarget.values(), ...[...scope.values()].flatMap((v) => args(v.type))];
    const choices = [...known, ...reader.c.byName.keys()].filter((t) => suffix.startsWith(reader.c.label(t)));
    for (const a of ["Nat", "U32", "Bool", "String", "Unit", ...known]) {
      for (const t of [`Result<&1, &1, ${a}, Unit>`, `Maybe<&1, ${a}>`]) if (suffix.startsWith(reader.c.label(t))) choices.unshift(t);
    }
    const t = choices.sort((a, b) => reader.c.label(b).length - reader.c.label(a).length)[0] ?? reject(`unknown type argument of ${h}`);
    fixed.set(p.name, t);
    suffix = suffix.slice(reader.c.label(t).length);
  }
  // What is left is the answer of the program, as in StepNat, and a number if the name was taken.
  const [emit] = reader.c.data.get(reader.c.byCtor.get(h) ?? "")?.keys() ?? [];
  if (!emit?.startsWith("Emit") || !new RegExp(`^${emit.slice(4)}\\d*$`).test(suffix)) reject(`unknown action ${h}`);
  const specialized = specialize(sig, fixed);
  const answer = io(specialized.result) ?? reject(`not IO: ${key}`);
  let i = 0;
  const values = specialized.params.map((p) => fixed.get(p.name) ?? reader.read(xs[i++] ?? reject(`missing argument of ${key}`), p.type, scope));
  if (i !== xs.length) reject(`extra argument of ${key}`);
  return [app(reader.c.source.name(key), values), answer];
}
