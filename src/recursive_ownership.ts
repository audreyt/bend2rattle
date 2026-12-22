import type { IrExpr, IrModule, IrType } from "./ir.ts";

type Parameter = { readonly rustName: string; readonly type: IrType };

// Walk backwards: move on the last use on each path, clone only when
// another use can follow. A match consumes its scrutinee before its arm.
export function treeClones(
  ir: IrModule,
  params: readonly Parameter[],
  body: IrExpr,
): ReadonlySet<IrExpr> | undefined {
  const trees = ir.trees;
  if (!trees) return;
  const owns = (t: IrType) => t.kind === "Adt" && trees.owned.has(t.name);
  const clones = new Set<IrExpr>();
  const roots = new Set(params.filter(p => owns(p.type)).map(p => p.rustName));

  function visit(expr: IrExpr, locals: ReadonlySet<string>, live: Set<string>): void {
    const before = (x: IrExpr) => visit(x, locals, live);
    switch (expr.kind) {
      case "Var":
        if (locals.has(expr.name)) {
          if (live.has(expr.name)) clones.add(expr);
          live.add(expr.name);
        }
        return;
      case "Let": {
        const inner = new Set(locals);
        // Let binders carry no type in this IR. Conservatively include
        // them: even an alias of a tree may be used more than once.
        for (const binding of expr.bindings) inner.add(binding.name);
        visit(expr.body, inner, live);
        for (const binding of expr.bindings.toReversed()) {
          live.delete(binding.name);
          inner.delete(binding.name);
          visit(binding.value, inner, live);
        }
        return;
      }
      case "If": {
        const other = new Set(live);
        before(expr.thenBranch);
        visit(expr.elseBranch, locals, other);
        for (const name of other) live.add(name);
        before(expr.cond);
        return;
      }
      case "Match": {
        const after = new Set(live);
        for (const { pattern, body } of expr.arms) {
          const arm = new Set(after);
          const inner = new Set(locals);
          if (pattern.kind === "Ctor") {
            const ctor = ir.adtByName.get(pattern.adt)?.ctors.find(c => c.shortName === pattern.ctor);
            pattern.binds.forEach((name, i) => {
              const field = ctor?.fields[i];
              if (field && owns(field.type)) inner.add(name);
            });
          } else if (pattern.kind === "Wildcard" && pattern.bind) {
            inner.add(pattern.bind);
          }
          visit(body, inner, arm);
          for (const name of arm) if (locals.has(name)) live.add(name);
        }
        before(expr.scrutinee);
        return;
      }
      case "SomeLit": return before(expr.value);
      case "ListCons":
        before(expr.tail);
        before(expr.head);
        return;
      case "ListLit": return expr.items.toReversed().forEach(before);
      case "Ctor":
      case "Prim":
      case "Call": return expr.args.toReversed().forEach(before);
      case "ListNil":
      case "NoneLit":
      case "NatLit":
      case "U32Lit":
      case "F32Lit":
      case "Impossible":
      case "BoolLit":
      case "StrLit": return;
      default: return expr satisfies never;
    }
  }
  visit(body, roots, new Set());
  return clones;
}
