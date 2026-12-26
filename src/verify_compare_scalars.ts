import { NAN_BITS } from "./f32.ts";
import type { LTerm } from "./loader.ts";
import { isRecord } from "./prove_input.ts";

export type ComparisonScalarType = "Nat" | "U32" | "Bool" | "F32";
type F32Value = { readonly f32: `0x${string}` };
export type ComparisonValue = number | boolean | F32Value;

export type Scalar =
  | { readonly type: "Nat" | "U32" | "F32"; readonly value: number }
  | { readonly type: "Bool"; readonly value: boolean };

export function scalarType(t: LTerm): ComparisonScalarType | undefined {
  if (t.$ === "Ref" && (t.k === "Nat" || t.k === "U32" || t.k === "Bool" || t.k === "F32")) return t.k;
}

// Bend's native runtime stops at 48 bits, before either Rust or the Wasm host does.
function unsigned(value: unknown, limit: number): value is number {
  return typeof value === "number" && Number.isSafeInteger(value) && value >= 0 && value < limit;
}

function f32Hex(value: unknown): value is F32Value["f32"] {
  return typeof value === "string" && value.length === 10 && /^0x[0-9a-fA-F]{8}$/.test(value);
}

function f32(value: unknown): value is F32Value {
  return isRecord(value) && Object.keys(value).length === 1 && f32Hex(value.f32);
}

export function caseValue(value: unknown): value is ComparisonValue {
  return unsigned(value, 2 ** 48) || typeof value === "boolean" || f32(value);
}

function isNaNBits(bits: number): boolean {
  return (bits & 0x7fffffff) > 0x7f800000;
}

export function scalar(type: ComparisonScalarType, value: unknown): Scalar | undefined {
  switch (type) {
    case "Nat": if (unsigned(value, 2 ** 48)) return { type, value }; break;
    case "U32": if (unsigned(value, 2 ** 32)) return { type, value }; break;
    case "Bool": if (typeof value === "boolean") return { type, value }; break;
    case "F32": if (f32(value)) return { type, value: Number(value.f32) }; break;
    default: return type satisfies never;
  }
}

/** The Wasm host accepts one NaN; give the native and Rust drivers that same input. */
export function inputScalar(value: Scalar): Scalar {
  return value.type === "F32" && isNaNBits(value.value) ? { ...value, value: NAN_BITS } : value;
}

export function answerScalar(type: ComparisonScalarType, line: string | undefined): Scalar | undefined {
  if (type === "Bool") {
    if (line === "true" || line === "false") return { type, value: line === "true" };
  } else if (line && /^(0|[1-9]\d*)$/.test(line)) {
    const value = Number(line);
    if (unsigned(value, type === "Nat" ? 2 ** 48 : 2 ** 32)) return { type, value };
  }
}

export function valueJson(answer: Scalar): ComparisonValue {
  return answer.type === "F32" ? { f32: `0x${answer.value.toString(16).padStart(8, "0")}` } : answer.value;
}

export function sameScalar(a: Scalar, b: Scalar): boolean {
  return a.type === b.type && (a.value === b.value ||
    (a.type === "F32" && b.type === "F32" && isNaNBits(a.value) && isNaNBits(b.value)));
}
