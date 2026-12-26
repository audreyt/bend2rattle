import type { IrAdt, IrType } from "./ir.ts";
import type { LeanNameTable } from "./lean_emit_names.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

export interface LeanList {
  readonly element: IrType;
  readonly ctors: ReadonlyMap<string, string>;
}

// Structural IR specializes Base.List once per element type. Keep the IR's
// recursion edges for induction, but don't declare a second List in Lean.
export function nativeLists(
  groups: readonly (readonly IrAdt[])[],
  structural: boolean,
): ReadonlyMap<string, LeanList> {
  const lists = new Map<string, LeanList>();
  for (const group of groups) {
    for (const adt of group) {
      if (adt.fullName !== "List") continue;
      const nil = adt.ctors.find((ctor) => ctor.fullName === "Nil");
      const cons = adt.ctors.find((ctor) => ctor.fullName === "Con");
      const head = cons?.fields[0]?.type;
      const tail = cons?.fields[1]?.type;
      // The element must be independent of this specialization. In particular,
      // a mutual group would require a nested inductive, not this substitution.
      if (
        !structural || group.length !== 1 || adt.ctors.length !== 2 ||
        nil?.fields.length !== 0 || cons?.fields.length !== 2 ||
        !head || (head.kind === "Adt" && head.name === adt.shortName) ||
        tail?.kind !== "Adt" || tail.name !== adt.shortName
      ) {
        throw new Bend2RattleUnsupportedError(adt.shortName, "unsupported Base.List layout in Lean emission");
      }
      lists.set(adt.shortName, {
        element: head,
        ctors: new Map([[nil.shortName, "nil"], [cons.shortName, "cons"]]),
      });
    }
  }
  return lists;
}

export function emitType(type: IrType, names: LeanNameTable): string {
  switch (type.kind) {
    case "Bool":
    case "Nat":
      return type.kind;
    case "Char":
      // Only the head of structural Base.String and its checked equality helper.
      // Bend Chr wraps *any* U32, not just Lean Char's Unicode scalar values.
      return "UInt32";
    case "Adt": {
      const list = names.lists.get(type.name);
      if (list) return `(List ${emitType(list.element, names)})`;
      const leanName = names.adtNames.get(type.name);
      if (!leanName) {
        throw new Bend2RattleUnsupportedError(
          type.name,
          `unregistered ADT '${type.name}' in Lean emission`,
        );
      }
      return leanName;
    }
    default:
      throw new Bend2RattleUnsupportedError(
        type.kind,
        `type '${type.kind}' is unsupported in Lean emission`,
      );
  }
}

export function emitCtor(adt: string, ctor: string, names: LeanNameTable): string {
  const owner = names.adtNames.get(adt);
  const name = names.ctorNames.get(adt)?.get(ctor);
  if (!owner || !name) {
    throw new Bend2RattleUnsupportedError(`${adt}.${ctor}`, "unregistered constructor in Lean emission");
  }
  // Supply the element even for nil in a let or scrutinee with no expected type.
  const list = names.lists.get(adt);
  return list ? `(@List.${name} ${emitType(list.element, names)})` : `${owner}.${name}`;
}
