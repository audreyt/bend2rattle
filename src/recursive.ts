import type { IrAdt, IrAdtField, IrDef, IrExpr, IrModule, IrPattern } from "./ir.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

export interface TreeLayout {
  /** One AnTT node-count function per directly recursive type. */
  readonly sizes: ReadonlyMap<string, string>;
  /** Includes records and enums transitively containing a tree. */
  readonly owned: ReadonlySet<string>;
}

export function selfField(adt: IrAdt, field: IrAdtField): boolean {
  return field.type.kind === "Adt" && field.type.name === adt.shortName;
}

// Boxes are a storage choice, not nodes of the inductive model.
export function sizeEquations(adt: IrAdt, size: string): string[] {
  const lines = [`abbrev pub ${size} : ${adt.shortName} → ℕ`];
  for (const ctor of adt.ctors) {
    const terms = ["1"];
    const fields = ctor.fields.map((field, i) => {
      if (!selfField(adt, field)) return "_";
      const name = `child${i}`;
      terms.push(`(${size} ${name})`);
      return name;
    });
    const pattern = fields.length ? `(${ctor.shortName} ${fields.join(" ")})` : ctor.shortName;
    lines.push(`${size} ${pattern} = ${terms.join(" + ")}`);
  }
  return [...lines, ""];
}

export function layoutAdts(types: ReadonlyMap<string, IrAdt>, recursive: boolean): {
  readonly adts: IrAdt[];
  readonly trees?: TreeLayout;
} {
  const active = new Set<string>();
  const ordered = new Map<string, IrAdt>();
  const sizes = new Map<string, string>();
  const owned = new Set<string>();
  function visit(name: string): void {
    if (ordered.has(name)) return;
    const adt = types.get(name);
    if (!adt) throw new Bend2RattleUnsupportedError(name, "unknown ADT");
    if (active.has(name)) {
      throw new Bend2RattleUnsupportedError(name, recursive
        ? "mutually recursive user ADTs are unsupported"
        : "recursive user ADT is unsupported");
    }
    active.add(name);
    for (const ctor of adt.ctors) {
      for (const field of ctor.fields) {
        if (field.type.kind !== "Adt") continue;
        if (recursive && selfField(adt, field)) {
          sizes.set(name, `b2r_size_${name}`);
          owned.add(name);
        } else {
          visit(field.type.name);
          if (owned.has(field.type.name)) owned.add(name);
        }
      }
    }
    if (sizes.has(name) && adt.ctors.every(c => c.fields.some(f => selfField(adt, f)))) {
      throw new Bend2RattleUnsupportedError(name, "recursive ADT needs a base constructor");
    }
    active.delete(name);
    ordered.set(name, adt);
  }
  for (const name of types.keys()) visit(name);
  if (!sizes.size) return { adts: [...(recursive ? ordered : types).values()] };
  if (types.has("Box")) throw new Bend2RattleUnsupportedError("Box", "reserved for tree storage");
  return { adts: [...ordered.values()], trees: { sizes, owned } };
}

export function childBindings(adt: IrAdt, pat: Extract<IrPattern, { kind: "Ctor" }>): string[] {
  const ctor = adt.ctors.find(c => c.shortName === pat.ctor);
  if (!ctor || ctor.fields.length !== pat.binds.length) {
    throw new Bend2RattleUnsupportedError(pat.ctor, "inconsistent constructor pattern");
  }
  return pat.binds.filter((_, i) => {
    const field = ctor.fields[i];
    return field && selfField(adt, field);
  });
}

// Find a parameter that every self-call replaces by a strict part of itself.
// Bend's checker allows more, such as a lexicographic order; refuse those.
export function decreasingParameter(def: IrDef): number | undefined {
  const roots = new Map(def.params.map((p, n) => [p.rustName, n]));
  let candidates = new Set(def.params.keys());
  const visit = (expr: IrExpr, smaller: ReadonlyMap<string, number>): void => {
    const here = (child: IrExpr) => visit(child, smaller);
    switch (expr.kind) {
      case "Call":
        if (expr.fn === def.shortName) {
          candidates = new Set([...candidates].filter((n) => {
            const arg = expr.args[n];
            return arg?.kind === "Var" && smaller.get(arg.name) === n;
          }));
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
          visit(body, inner);
        }
        return;
      }
      case "If": return [expr.cond, expr.thenBranch, expr.elseBranch].forEach(here);
      case "Let": {
        const inner = new Map(smaller);
        for (const b of expr.bindings) {
          here(b.value);
          const part = b.value.kind === "Var" ? smaller.get(b.value.name) : undefined;
          part === undefined ? inner.delete(b.name) : inner.set(b.name, part);
        }
        return visit(expr.body, inner);
      }
      case "SomeLit": return here(expr.value);
      case "ListCons": return [expr.head, expr.tail].forEach(here);
      case "ListLit": return expr.items.forEach(here);
      case "Ctor":
      case "Prim": return expr.args.forEach(here);
      default: return;
    }
  };
  visit(def.body, new Map());
  return [...candidates].sort((a, b) => a - b)[0];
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
