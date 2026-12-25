// The native operations in WGSL, with the answers of the Rust that emit_rattle.ts
// writes for them. WGSL differs: it stops at a constant that overflows, and a shift
// by 32 or a division by zero is not what Rust gives.
import { refuse } from "./gpu_layout.ts";
import { NAN_BITS } from "./f32.ts";
import { runtimeName } from "./names.ts";

type Write = (...a: string[]) => string;

const call = (name: string): Write => (...a) => `${name}(${a.join(", ")})`;
const test = (sign: string): Write => (a, b) => `u32(${a} ${sign} ${b})`;
const same: Write = (a) => a!;

const COMPARE = { is_eq: "==", is_lt: "<", is_le: "<=", is_gt: ">", is_ge: ">=" };

const EXACT: Readonly<Record<string, Write>> = {
  "Bool.and": (a, b) => `(${a} & ${b})`, "Bool.or": (a, b) => `(${a} | ${b})`, "Bool.not": (a) => `(${a} ^ 1u)`,
  ...Object.fromEntries(Object.entries(COMPARE).flatMap(([op, sign]) => [[`Nat.${op}`, test(sign)], [`U32.${op}`, test(sign)]])),
  "Nat.max": call("max"), "Nat.min": call("min"),
  "Nat.add": call("n_add"), "Nat.sub": call("n_sub"), "Nat.mul": call("n_mul"), "Nat.div": call("n_div"), "Nat.mod": call("n_mod"),
  "U32.add": call("u_add"), "U32.sub": call("u_sub"), "U32.mul": call("u_mul"), "U32.div": call("u_div"), "U32.mod": call("u_mod"),
  "U32.and": (a, b) => `(${a} & ${b})`, "U32.or": (a, b) => `(${a} | ${b})`, "U32.xor": (a, b) => `(${a} ^ ${b})`,
  "U32.not": (a) => `(~${a})`, "U32.inc": (a) => `u_add(${a}, 1u)`,
  "U32.shl": (a) => `u_shl(${a}, 1u)`, "U32.shr": (a) => `(${a} >> 1u)`, "U32.shln": call("u_shl"), "U32.shrn": call("u_shr"),
  // A Nat of a kernel is one word, so these change nothing.
  "U32.to_nat": same, "U32.from_nat": same,
  "F32.bits": same, [runtimeName("F32.of_bits")]: call("f_fix"),
};

const ROUNDED: Readonly<Record<string, Write>> = {
  ...Object.fromEntries(["add", "sub", "mul", "div", "neg", "abs", "sqrt", "floor", "ceil", "trunc", "to_u32",
    "is_eq", "is_ne", "is_lt", "is_le", "is_gt", "is_ge"].map((op) => [`F32.${op}`, call(`f_${op}`)])),
  "U32.to_f32": call("f_of"), "F32.from_nat": call("f_of"),
};

/** Whether a GPU may give another last digit for it than Bend does. */
export const rounds = (op: string): boolean => Object.hasOwn(ROUNDED, op);

/** The WGSL of an operation on words, or the reason why a kernel cannot have it. */
export function primitive(op: string, args: readonly string[]): string {
  const write = EXACT[op] ?? ROUNDED[op];
  if (write) return write(...args);
  return refuse(op.startsWith("F32.") ? `it uses ${op}, which a GPU does not round as Bend does` : `it uses ${op}, which is not an operation on words`);
}

/** Every NaN is this one, as in the words that wasm sends. */
export const canonical = (bits: number): number => ((bits & 0x7fffffff) >>> 0 > 0x7f800000 ? NAN_BITS : bits >>> 0);

const float = (name: string, value: string, b = false) =>
  `fn f_${name}(a: u32${b ? ", b: u32" : ""}) -> u32 { return f_bits(${value}); }`;
const ordered = (name: string, sign: string) =>
  `fn f_${name}(a: u32, b: u32) -> u32 { if (f_nan(a) || f_nan(b)) { return 0u; } return u32(bitcast<f32>(a) ${sign} bitcast<f32>(b)); }`;

/** A function for each operation that a constant could break, or that has a case of its own. */
export const OPERATIONS = `
fn u_add(x: u32, y: u32) -> u32 { return x + y; }
fn u_sub(x: u32, y: u32) -> u32 { return x - y; }
fn u_mul(x: u32, y: u32) -> u32 { return x * y; }
fn u_div(x: u32, y: u32) -> u32 { if (y == 0u) { return 0u; } return x / y; }
fn u_mod(x: u32, y: u32) -> u32 { if (y == 0u) { return x; } return x % y; }
fn u_shl(x: u32, n: u32) -> u32 { if (n >= 32u) { return 0u; } return x << n; }
fn u_shr(x: u32, n: u32) -> u32 { if (n >= 32u) { return 0u; } return x >> n; }
fn n_add(x: u32, y: u32) -> u32 { let r = x + y; if (r < x) { fail(1u); } return r; }
fn n_mul(x: u32, y: u32) -> u32 { let r = x * y; if (x != 0u && r / x != y) { fail(1u); } return r; }
fn n_sub(x: u32, y: u32) -> u32 { if (y > x) { return 0u; } return x - y; }
fn n_div(x: u32, y: u32) -> u32 { if (y == 0u) { fail(7u); return 0u; } return x / y; }
fn n_mod(x: u32, y: u32) -> u32 { if (y == 0u) { fail(7u); return 0u; } return x % y; }
`;

export const FLOATS = `
fn f_nan(a: u32) -> bool { return (a & 0x7fffffffu) > 0x7f800000u; }
fn f_fix(a: u32) -> u32 { if (f_nan(a)) { return ${NAN_BITS}u; } return a; }
fn f_bits(x: f32) -> u32 { return f_fix(bitcast<u32>(x)); }
${["add +", "sub -", "mul *", "div /"].map((op) => float(op.slice(0, 3), `bitcast<f32>(a) ${op.slice(4)} bitcast<f32>(b)`, true)).join("\n")}
fn f_neg(a: u32) -> u32 { return f_fix(a ^ 0x80000000u); }
fn f_abs(a: u32) -> u32 { return f_fix(a & 0x7fffffffu); }
${["sqrt", "floor", "ceil", "trunc"].map((op) => float(op, `${op}(bitcast<f32>(a))`)).join("\n")}
${ordered("is_eq", "==")}
fn f_is_ne(a: u32, b: u32) -> u32 { return 1u - f_is_eq(a, b); }
${ordered("is_lt", "<")}
${ordered("is_le", "<=")}
${ordered("is_gt", ">")}
${ordered("is_ge", ">=")}
fn f_of(a: u32) -> u32 { return bitcast<u32>(f32(a)); }
fn f_to_u32(a: u32) -> u32 {
  let x = bitcast<f32>(a);
  if (f_nan(a) || x >= 4294967296.0 || x <= 0.0) { return 0u; }
  return u32(x);
}
`;
