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
var<private> f_exact: u32;
// WGSL gives fma(a, b, c) only the accuracy of a * b + c, so it may round twice (as SwiftShader on
// x86-64 does). Probe at run time from uniform words that no compiler can fold: single-rounded fma
// keeps the 2^-46 low bits of the products, while double-rounded a * b + c cancels both to 0.
// Bitwise | avoids short-circuit CFG blocks that blow up SwiftShader when inlining f_div / f_sqrt.
fn f_fma_exact() -> u32 {
  let a = bitcast<f32>(0x3f800001u ^ P.zero0);
  let b = bitcast<f32>(0x3f800001u ^ P.zero1);
  let c = bitcast<f32>(0xbf800002u ^ P.zero2);
  let u = bitcast<f32>(0x3f800003u ^ P.zero0);
  let w = bitcast<f32>(0x3f800004u ^ P.zero2);
  return u32(bitcast<u32>(fma(a, b, c)) != 0x28800000u) | u32(bitcast<u32>(fma(-u, b, w)) != 0xa9400000u);
}
fn f_nan(a: u32) -> bool { return (a & 0x7fffffffu) > 0x7f800000u; }
fn f_fix(a: u32) -> u32 { if (f_nan(a)) { return ${NAN_BITS}u; } return a; }
fn f_bits(x: f32) -> u32 { return f_fix(bitcast<u32>(x)); }
${["add +", "sub -", "mul *"].map((op) => float(op.slice(0, 3), `bitcast<f32>(a) ${op.slice(4)} bitcast<f32>(b)`, true)).join("\n")}
// WGSL allows up to 2.5 ULP on division and FTZ on subnormals (which turns 0 / subnormal into NaN).
// In the safe middle exponent range, Markstein's FMA refinement gives exact IEEE round-to-nearest-even;
// extreme exponents and special values fall back to exact mod-2^32 integer remainder correction.
fn f_div_exact(a: u32, b: u32) -> u32 {
  let sign = (a ^ b) & 0x80000000u;
  let aa = a & 0x7fffffffu;
  let bb = b & 0x7fffffffu;
  if (aa - 0x00800000u >= 0x7f000000u || bb - 0x00800000u >= 0x7f000000u) {
    if (aa > 0x7f800000u || bb > 0x7f800000u) { return ${NAN_BITS}u; }
    if (aa == 0x7f800000u) { return select(sign | 0x7f800000u, ${NAN_BITS}u, bb == 0x7f800000u); }
    if (bb == 0x7f800000u) { return sign; }
    if (aa == 0u) { return select(sign, ${NAN_BITS}u, bb == 0u); }
    if (bb == 0u) { return sign | 0x7f800000u; }
    if (aa < 0x00800000u) { return select(sign, ${NAN_BITS}u, bb < 0x00800000u); }
    return sign | 0x7f800000u;
  }
  let ma = (aa & 0x7fffffu) | 0x800000u;
  let mb = (bb & 0x7fffffu) | 0x800000u;
  let lt = ma < mb;
  let e_out = i32(aa >> 23u) - i32(bb >> 23u) + select(127, 126, lt);
  if (e_out >= 255) { return sign | 0x7f800000u; }
  if (e_out <= 0) { return select(sign, sign | 0x00800000u, e_out == 0 && ma == 0xffffffu && mb == 0x800000u); }
  let raw = bitcast<u32>(bitcast<f32>(0x3f800000u | (ma & 0x7fffffu)) / bitcast<f32>(0x3f800000u | (mb & 0x7fffffu)));
  let ye = i32(raw >> 23u);
  let want = select(127, 126, lt);
  var q = select(select((raw & 0x7fffffu) | 0x800000u, 0xffffffu, ye > want), 0x800000u, ye < want);
  var rem = i32((ma << select(23u, 24u, lt)) - q * mb);
  let mbi = i32(mb);
  // 2 * N = (2q +/- 1) * mb is impossible for 2^23 <= mb < 2^24, so normal f32 division has no halfway ties.
  for (var i = 0u; i < 3u; i++) {
    let r2 = rem * 2;
    let step = i32(r2 > mbi) - i32(r2 < -mbi);
    q = u32(i32(q) + step);
    rem -= step * mbi;
  }
  return sign | (u32(e_out) << 23u) | (q & 0x7fffffu);
}
fn f_div(a: u32, b: u32) -> u32 {
  let aa = a & 0x7fffffffu;
  let bb = b & 0x7fffffffu;
  // Middle range [2^-57, 2^57): 1/fb, q*fb, and residual never overflow or become subnormal.
  if ((f_exact | u32(aa - 0x23000000u >= 0x39000000u) | u32(bb - 0x23000000u >= 0x39000000u)) != 0u) { return f_div_exact(a, b); }
  let fa = bitcast<f32>(a);
  let fb = bitcast<f32>(b);
  let r0 = 1.0 / fb;
  let r = fma(fma(-fb, r0, 1.0), r0, r0);
  let q0 = fa * r;
  let q1 = fma(fma(-q0, fb, fa), r, q0);
  return bitcast<u32>(fma(fma(-q1, fb, fa), r, q1));
}
fn f_neg(a: u32) -> u32 { return f_fix(a ^ 0x80000000u); }
fn f_abs(a: u32) -> u32 { return f_fix(a & 0x7fffffffu); }
// WGSL allows up to 2.5 ULP on sqrt. Refine with Markstein FMA in the safe range, or integer mod-2^32 outside.
fn f_sqrt_exact(a: u32) -> u32 {
  if ((a & 0x7fffffffu) == 0u || a == 0x7f800000u) { return a; }
  if (a >= 0x7f800000u) { return ${NAN_BITS}u; }
  if (a < 0x00800000u) { return 0u; }
  let exp = a >> 23u;
  let m = (a & 0x7fffffu) | 0x800000u;
  let e_out = (exp + 127u) >> 1u;
  let odd = (exp & 1u) == 0u;
  let raw = bitcast<u32>(sqrt(bitcast<f32>(a)));
  let ye = raw >> 23u;
  var q = select(select((raw & 0x7fffffu) | 0x800000u, 0xffffffu, ye > e_out), 0x800000u, ye < e_out);
  var rem = i32((m << select(23u, 24u, odd)) - q * q);
  // (q +/- 1/2)^2 is never an integer, so f32 square root has no halfway ties.
  for (var i = 0u; i < 3u; i++) {
    let qi = i32(q);
    let step = i32(rem > qi) - i32(rem <= -qi);
    q = u32(qi + step);
    rem -= step * (2 * qi + step);
  }
  return (e_out << 23u) | (q & 0x7fffffu);
}
fn f_sqrt(a: u32) -> u32 {
  // Middle range [2^-87, 2^87): s*s and residual never overflow or become subnormal.
  if ((f_exact | u32(a - 0x14000000u >= 0x57000000u)) != 0u) { return f_sqrt_exact(a); }
  let fa = bitcast<f32>(a);
  let y = inverseSqrt(fa);
  let s0 = fa * y;
  let h0 = 0.5 * y;
  let d0 = fma(-s0, h0, 0.5);
  let s1 = fma(fma(-s0, s0, fa), h0, s0);
  let h1 = fma(d0, h0, h0);
  return bitcast<u32>(fma(fma(-s1, s1, fa), h1, s1));
}
${["floor", "ceil", "trunc"].map((op) => float(op, `${op}(bitcast<f32>(a))`)).join("\n")}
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
