// not Bend: TypeScript bridge converting loader/checker facts to and from the Bend-proved base_unsafe.mjs policy.
import baseUnsafePolicy, { type BaseUnsafeKind, type CheckContext, type UnsafeDecision } from "./base_unsafe.mjs";

export type { BaseUnsafeKind, CheckContext, UnsafeDecision };

export const NAT_TABLE_MAX: number = baseUnsafePolicy.NAT_TABLE_MAX();

export function classifyBaseUnsafe(isUnsafe: boolean, name: string): BaseUnsafeKind {
  return baseUnsafePolicy.classify_base_unsafe(isUnsafe, name);
}

export function checkBaseUnsafe(name: string, isUnsafe: boolean, ctx: CheckContext): UnsafeDecision {
  return baseUnsafePolicy.decide_base_unsafe(baseUnsafePolicy.classify_base_unsafe(isUnsafe, name), ctx);
}

export function checkReadbackBaseUnsafe(name: string, isUnsafe: boolean, hasCells: boolean): UnsafeDecision {
  return baseUnsafePolicy.decide_readback_base_unsafe(baseUnsafePolicy.classify_base_unsafe(isUnsafe, name), hasCells);
}

export function decisionAllows(decision: UnsafeDecision): boolean {
  return baseUnsafePolicy.decision_allows(decision);
}

export function isNatTableAllowed(tableSize: number): boolean {
  if (!Number.isInteger(tableSize) || tableSize < 0) return false;
  return baseUnsafePolicy.nat_table_allowed(tableSize);
}

export function refuseBaseUnsafeReason(name: string, decision: UnsafeDecision, hasLaws = false): { subject: string; reason: string } | null {
  switch (decision.$) {
    case "Allow":
    case "OutsideCells":
      return null;
    case "RefuseUnchecked":
      return {
        subject: name,
        reason: "Base @unsafe 'Array.get_unchecked' skips the array bounds wrap mask in native Bend and cannot be proved or compiled as wrapping Array.get; use Array.get instead",
      };
    case "RefuseUnsafe":
      if (hasLaws && (name === "Array.fork" || name === "Array.join")) {
        return { subject: "shared arrays", reason: "laws do not carry the cells between calls" };
      }
      return {
        subject: name,
        reason: `Base @unsafe '${name}' has native runtime semantics that differ from its pure Base definition and is not allowed in this mode`,
      };
  }
}
