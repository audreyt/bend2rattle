import type { IrAdt, IrAdtField, IrDef, IrExpr, IrModule, IrPattern } from "./ir.ts";
import { components } from "./graph.ts";
import type { Names } from "./names.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

export interface TreeLayout {
  /** One AnTT node-count function per recursive type. */
  readonly sizes: ReadonlyMap<string, string>;
  /** Includes records and enums transitively containing a tree. */
  readonly owned: ReadonlySet<string>;
  /** For each type that contains itself through others, the types of that cycle. */
  readonly cycles: ReadonlyMap<string, readonly string[]>;
}

/** Whether a field can hold its own type again, perhaps inside of another type. Such a field needs a box. */
export function childField(adt: IrAdt, field: IrAdtField, trees?: TreeLayout): boolean {
  if (field.type.kind !== "Adt") return false;
  return field.type.name === adt.shortName || trees?.cycles.get(adt.shortName)?.includes(field.type.name) === true;
}

// Boxes are a storage choice, not nodes of the inductive model.
export function sizeEquations(adt: IrAdt, trees: TreeLayout): string[] {
  const size = trees.sizes.get(adt.shortName)!;
  const lines = [`pub ${size} : ${adt.shortName} → ℕ`];
  for (const ctor of adt.ctors) {
    const terms = ["1"];
    const fields = ctor.fields.map((field, i) => {
      if (field.type.kind !== "Adt" || !childField(adt, field, trees)) return "_";
      const name = `child${i}`;
      terms.push(`(${trees.sizes.get(field.type.name)} ${name})`);
      return name;
    });
    const pattern = fields.length ? `(${ctor.shortName} ${fields.join(" ")})` : ctor.shortName;
    lines.push(`${size} ${pattern} = ${terms.join(" + ")}`);
  }
  return lines;
}

export function layoutAdts(types: ReadonlyMap<string, IrAdt>, recursion: "none" | "direct" | "mutual", specs?: Names): {
  readonly adts: IrAdt[];
  readonly trees?: TreeLayout;
} {
  const adts: IrAdt[] = [];
  const sizes = new Map<string, string>();
  const owned = new Set<string>();
  const cycles = new Map<string, readonly string[]>();
  const uses = (name: string): string[] => {
    const adt = types.get(name);
    if (!adt) throw new Bend2RattleUnsupportedError(name, "unknown ADT");
    return adt.ctors.flatMap((c) => c.fields.flatMap((f) => (f.type.kind === "Adt" ? [f.type.name] : [])));
  };
  for (const group of components(types.keys(), uses)) {
    const recursive = group.some((name) => uses(name).some((used) => group.includes(used)));
    if (recursive && recursion === "none") throw new Bend2RattleUnsupportedError(group[0]!, "recursive user ADT is unsupported");
    if (group.length > 1 && recursion !== "mutual") {
      throw new Bend2RattleUnsupportedError(group[0]!, "mutually recursive user ADTs are unsupported");
    }
    for (const name of group) {
      const adt = types.get(name)!;
      adts.push(adt);
      if (recursive) {
        const size = `b2r_size_${name}`;
        sizes.set(name, specs?.claim(size) ?? size);
      }
      if (recursive || uses(name).some((used) => owned.has(used))) owned.add(name);
      if (group.length > 1) cycles.set(name, group);
      // Only the fields of an enum are put in boxes.
      if (recursive) adt.kind = "enum";
      if (recursive && recursion === "direct" && adt.ctors.every((c) => c.fields.some((f) => childField(adt, f)))) {
        throw new Bend2RattleUnsupportedError(name, "recursive ADT needs a base constructor");
      }
    }
  }
  if (!sizes.size) return { adts: recursion === "none" ? [...types.values()] : adts };
  if (recursion === "direct" && types.has("Box")) throw new Bend2RattleUnsupportedError("Box", "reserved for tree storage");
  return { adts, trees: { sizes, owned, cycles } };
}

export function childBindings(adt: IrAdt, pat: Extract<IrPattern, { kind: "Ctor" }>, trees?: TreeLayout): string[] {
  const ctor = adt.ctors.find(c => c.shortName === pat.ctor);
  if (!ctor || ctor.fields.length !== pat.binds.length) {
    throw new Bend2RattleUnsupportedError(pat.ctor, "inconsistent constructor pattern");
  }
  return pat.binds.filter((_, i) => {
    const field = ctor.fields[i];
    return field && childField(adt, field, trees);
  });
}

const rebuilt = (ctor: string, fields: readonly string[]) => `${ctor}(${fields.join(",")})`;

/** Whether the first thing that a function does is to take this parameter apart. */
export function takesApart(def: IrDef, position: number): boolean {
  let { body } = def;
  while (body.kind === "Let") body = body.body;
  return body.kind === "Match" && body.scrutinee.kind === "Var" && body.scrutinee.name === def.params[position]!.rustName;
}

type Patterns = ReadonlyMap<string, IrPattern | { kind: "Alias"; value: IrExpr }>;

// A match can give the caller the fields instead of the whole argument.
function unchanged(arg: IrExpr, name: string, patterns: Patterns): boolean {
  if (arg.kind === "Var") {
    if (arg.name === name) return true;
    const binding = patterns.get(arg.name);
    if (binding?.kind === "Alias") return unchanged(binding.value, name, patterns);
  }
  const pat = patterns.get(name);
  switch (pat?.kind) {
    case "NatZero": return arg.kind === "NatLit" && arg.value === 0n;
    case "NatSucc": {
      if (arg.kind === "NatLit" && arg.value > 0n) return unchanged({ ...arg, value: arg.value - 1n }, pat.bind, patterns);
      if (arg.kind !== "Prim" || arg.op !== "Nat.add") return false;
      const [part, one] = arg.args;
      return one?.kind === "NatLit" && one.value === 1n && part !== undefined && unchanged(part, pat.bind, patterns);
    }
    case "Bool": return arg.kind === "BoolLit" && arg.value === pat.value;
    case "Ctor": return arg.kind === "Ctor" && arg.adt === pat.adt && arg.ctor === pat.ctor &&
      arg.args.length === pat.binds.length && pat.binds.every((bind, i) => arg.args[i] !== undefined && unchanged(arg.args[i], bind, patterns));
    case "Wildcard": return arg.kind === "Var" && arg.name === pat.bind;
    default: return false;
  }
}

// Record the pattern names up to and including the first strict part.
// AnTT wants the pattern itself, not e.g. p + 1 in place of suc p.
function descent(def: IrDef, args: readonly IrExpr[], smaller: ReadonlyMap<string, number>, patterns: Patterns): string[] | undefined {
  const prefix: string[] = [];
  for (const [i, param] of def.params.entries()) {
    const arg = args[i];
    if (!arg) return;
    if (!unchanged(arg, param.rustName, patterns)) {
      for (const [name, root] of smaller) {
        if (root === i && unchanged(arg, name, patterns)) return [...prefix, name];
      }
      return;
    }
    prefix.push(param.rustName);
  }
}

// Prefer a single parameter that gets smaller in every call.
export function decreasingParameter(def: IrDef): IrDef["decreasing"] {
  const roots = new Map(def.params.map((p, n) => [p.rustName, n]));
  let candidates = new Set(def.params.keys());
  const prefixes = new Map<Extract<IrExpr, { kind: "Call" }>, string[] | undefined>();
  // A part that was taken apart and is put together again is still that part.
  const partOf = (arg: IrExpr | undefined, smaller: ReadonlyMap<string, number>) =>
    arg?.kind === "Var" ? smaller.get(arg.name)
      : arg?.kind === "Ctor" && arg.args.every((x) => x.kind === "Var") ? smaller.get(rebuilt(arg.ctor, arg.args.map((x) => (x as { name: string }).name)))
      : undefined;
  const visit = (expr: IrExpr, smaller: ReadonlyMap<string, number>, patterns: Patterns): void => {
    const here = (child: IrExpr) => visit(child, smaller, patterns);
    switch (expr.kind) {
      case "Call":
        if (expr.fn === def.shortName) {
          candidates = new Set([...candidates].filter((n) => {
            return partOf(expr.args[n], smaller) === n;
          }));
          prefixes.set(expr, descent(def, expr.args, smaller, patterns));
        }
        return expr.args.forEach(here);
      case "Match": {
        here(expr.scrutinee);
        const target = expr.scrutinee.kind === "Var" ? expr.scrutinee.name : undefined;
        const root = target === undefined ? undefined : roots.get(target) ?? smaller.get(target);
        for (const { pattern, body } of expr.arms) {
          const inner = new Map(smaller);
          const binds = pattern.kind === "Ctor" ? pattern.binds : pattern.kind === "NatSucc" ? [pattern.bind] : [];
          for (const bind of binds) root === undefined ? inner.delete(bind) : inner.set(bind, root);
          const whole = target === undefined ? undefined : smaller.get(target);
          if (pattern.kind === "Ctor" && whole !== undefined) inner.set(rebuilt(pattern.ctor, binds), whole);
          visit(body, inner, target === undefined ? patterns : new Map(patterns).set(target, pattern));
        }
        return;
      }
      case "If": return [expr.cond, expr.thenBranch, expr.elseBranch].forEach(here);
      case "Let": {
        const inner = new Map(smaller);
        const bindings = new Map(patterns);
        for (const b of expr.bindings) {
          visit(b.value, smaller, bindings);
          const part = b.value.kind === "Var" ? smaller.get(b.value.name) : undefined;
          part === undefined ? inner.delete(b.name) : inner.set(b.name, part);
          bindings.set(b.name, { kind: "Alias", value: b.value });
        }
        return visit(expr.body, inner, bindings);
      }
      case "SomeLit": return here(expr.value);
      case "ListCons": return [expr.head, expr.tail].forEach(here);
      case "ListLit": return expr.items.forEach(here);
      case "Ctor":
      case "Prim": return expr.args.forEach(here);
      default: return;
    }
  };
  visit(def.body, new Map(), new Map());
  if (candidates.size) return Math.min(...candidates);
  if ([...prefixes.values()].includes(undefined)) return;
  for (const [call, names] of prefixes) call.patternArgs = names;
  return "lexicographic";
}

// The checked source can use a different termination argument. Only emit
// recursion equations for which the generated first-argument measure applies.
export function checkTreeRecursion(ir: IrModule, trees: TreeLayout): void {
  const names = new Set(ir.defs.map(d => d.anttName));
  for (const adt of ir.adts) {
    names.add(adt.shortName);
    for (const ctor of adt.ctors) names.add(ctor.shortName);
  }
  for (const size of trees.sizes.values()) {
    if (names.has(size)) throw new Bend2RattleUnsupportedError(size, "tree measure name collision");
  }
  for (const group of ir.recursiveGroups) {
    if (group.length > 1) {
      throw new Bend2RattleUnsupportedError(group.join(", "), "mutual recursion in tree modules");
    }
    const def = ir.defByName.get(group[0] ?? "");
    const first = def?.params[0];
    if (!def || !first || first.type.kind !== "Adt") continue;
    const adt = ir.adtByName.get(first.type.name);
    if (!adt || !trees.sizes.has(first.type.name) || def.body.kind !== "Match" ||
        def.body.scrutinee.kind !== "Var" || def.body.scrutinee.name !== first.rustName) {
      throw new Bend2RattleUnsupportedError(def.shortName, "expected a match on the first tree parameter");
    }
    checkCalls(def.body, { adt, root: first.rustName, fn: def.shortName }, new Set());
  }
}

interface Traversal {
  readonly adt: IrAdt;
  readonly root: string;
  readonly fn: string;
}

function checkCalls(expr: IrExpr, traversal: Traversal, smaller: ReadonlySet<string>): void {
  const visit = (child: IrExpr) => checkCalls(child, traversal, smaller);
  switch (expr.kind) {
    case "Call": {
      const arg = expr.args[0];
      if (expr.fn === traversal.fn && (arg?.kind !== "Var" || !smaller.has(arg.name))) {
        throw new Bend2RattleUnsupportedError(expr.fn, "recursive call must descend to a child field");
      }
      expr.args.forEach(visit);
      return;
    }
    case "Match": {
      const target = expr.scrutinee;
      visit(target);
      const related = target.kind === "Var" && (target.name === traversal.root || smaller.has(target.name));
      for (const { pattern, body } of expr.arms) {
        if (related && pattern.kind === "Ctor" && pattern.adt === traversal.adt.shortName) {
          const children = childBindings(traversal.adt, pattern);
          checkCalls(body, traversal, new Set([...smaller, ...children]));
        } else {
          visit(body);
        }
      }
      return;
    }
    case "If":
      visit(expr.cond);
      visit(expr.thenBranch);
      visit(expr.elseBranch);
      return;
    case "Let":
      expr.bindings.forEach(b => visit(b.value));
      visit(expr.body);
      return;
    case "ListLit": return expr.items.forEach(visit);
    case "ListCons":
      visit(expr.head);
      visit(expr.tail);
      return;
    case "SomeLit": return visit(expr.value);
    case "Prim":
    case "Ctor": return expr.args.forEach(visit);
    case "ListNil":
    case "NoneLit":
    case "Var":
    case "BoolLit":
    case "NatLit":
    case "U32Lit":
    case "F32Lit":
    case "Impossible":
    case "StrLit": return;
    default: return expr satisfies never;
  }
}
