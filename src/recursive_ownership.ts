import { instantiateType, typeMap, typeVarsInType, type IrExpr, type IrModule, type IrPattern, type IrType } from "./ir.ts";

type Parameter = { readonly rustName: string; readonly type: IrType };

// Walk backwards: move on the last use on each path, clone only when
// another use can follow. A match consumes its scrutinee before its arm.
// The result has the variables to clone, with their types where known.
export function treeClones(
  ir: IrModule,
  params: readonly Parameter[],
  body: IrExpr,
): ReadonlyMap<IrExpr, IrType | undefined> | undefined {
  const trees = ir.trees;
  const hasGeneric = ir.adts.some((a) => a.typeParams?.length) || params.some((p) => typeVarsInType(p.type).size > 0);
  if (!trees && !hasGeneric) return;
  const owns = (t: IrType): boolean =>
    t.kind === "TypeVar" || (t.kind === "Adt" && (Boolean(trees?.owned.has(t.name)) || Boolean(ir.adtByName.get(t.name)?.typeParams?.length)));
  const clones = new Map<IrExpr, IrType | undefined>();
  type Locals = ReadonlyMap<string, IrType | undefined>;
  const roots = new Map(params.filter(p => owns(p.type)).map(p => [p.rustName, p.type]));

  function within(pattern: IrPattern, scrutType: IrType | undefined, locals: Locals): Map<string, IrType | undefined> {
    const inner = new Map(locals);
    if (pattern.kind === "Ctor") {
      const adt = ir.adtByName.get(pattern.adt);
      const ctor = adt?.ctors.find(c => c.shortName === pattern.ctor);
      const tmap = scrutType?.kind === "Adt" && adt?.typeParams?.length && scrutType.typeArgs
        ? typeMap(adt.typeParams, scrutType.typeArgs)
        : new Map<string, IrType>();
      pattern.binds.forEach((name, i) => {
        const field = ctor?.fields[i];
        if (!field) return;
        const fType = instantiateType(field.type, tmap);
        if (owns(fType)) inner.set(name, fType);
      });
    } else if (pattern.kind === "Wildcard" && pattern.bind) {
      inner.set(pattern.bind, scrutType);
    }
    return inner;
  }

  function typeOf(expr: IrExpr, locals: Locals): IrType | undefined {
    switch (expr.kind) {
      case "Var": return locals.get(expr.name);
      case "Ctor": return { kind: "Adt", name: expr.adt, ...(expr.typeArgs?.length && { typeArgs: expr.typeArgs }) };
      case "Call": {
        const def = ir.defByName.get(expr.fn);
        if (!def) return;
        return expr.typeArgs?.length && def.typeParams?.length
          ? instantiateType(def.returnType, typeMap(def.typeParams, expr.typeArgs))
          : def.returnType;
      }
      case "If": return expr.resultType;
      case "Let": return typeOf(expr.body, bound(expr.bindings, locals));
      case "Match": {
        const scrutType = typeOf(expr.scrutinee, locals);
        return expr.arms.map(a => typeOf(a.body, within(a.pattern, scrutType, locals))).find(t => t);
      }
      default: return;
    }
  }

  function bound(bindings: Extract<IrExpr, { kind: "Let" }>["bindings"], locals: Locals): Map<string, IrType | undefined> {
    const inner = new Map(locals);
    for (const { name, value } of bindings) inner.set(name, typeOf(value, inner));
    return inner;
  }

  // A clone of a number would only hide its value from the tactic.
  function isCopy(expr: IrExpr, locals: Locals): boolean {
    if (["NatLit", "U32Lit"].includes(expr.kind)) return true;
    if (!ir.structural) return false;
    const type = typeOf(expr, locals);
    return ["Prim", "F32Lit", "BoolLit"].includes(expr.kind) || (type !== undefined && type.kind !== "Adt" && type.kind !== "TypeVar");
  }

  function visit(expr: IrExpr, locals: Locals, live: Set<string>): void {
    const before = (x: IrExpr) => visit(x, locals, live);
    switch (expr.kind) {
      case "Var":
        if (locals.has(expr.name)) {
          if (live.has(expr.name)) clones.set(expr, locals.get(expr.name));
          live.add(expr.name);
        }
        return;
      case "Let": {
        // Include every binder, also one of unknown type: even an alias of
        // a tree may be used more than once.
        const inner = bound(expr.bindings.filter(({ value }) => !isCopy(value, locals)), locals);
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
        const scrutType = typeOf(expr.scrutinee, locals);
        const after = new Set(live);
        for (const { pattern, body } of expr.arms) {
          const arm = new Set(after);
          visit(body, within(pattern, scrutType, locals), arm);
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

/** The name of an array that is copied. Bend has one array there, and each use of it sees what the others write. */
export function copiedArray(ir: IrModule, clones: ReturnType<typeof treeClones>): string | undefined {
  const holds = (type: IrType | undefined, seen: ReadonlySet<string> = new Set()): boolean => {
    if (type?.kind !== "Adt" || seen.has(type.name)) return false;
    const adt = ir.adtByName.get(type.name);
    const inside = new Set(seen).add(type.name);
    return adt?.fullName === "Array" || (adt?.ctors.some((c) => c.fields.some((f) => holds(f.type, inside))) ?? false);
  };
  for (const [expr, type] of clones ?? []) if (expr.kind === "Var" && holds(type)) return expr.name;
}
