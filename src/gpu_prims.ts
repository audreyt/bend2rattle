// The native operations in WGSL, with the answers of the Rust that emit_rattle.ts
// writes for them. WGSL differs: it stops at a constant that overflows, and a shift
// by 32 or a division by zero is not what Rust gives.
import { refuse } from "./gpu_layout.ts";
import { NAN_BITS } from "./f32.ts";
import { runtimeName } from "./names.ts";

type Write = (...a: string[]) => string;

const call = (name: string): Write => (...a) => `${name}(${a.join(", ")})`;
const test = (sign: string): Write => (a, b) => `u32(${a} ${sign} ${b})`;

const COMPARE = { is_eq: "==", is_lt: "<", is_le: "<=", is_gt: ">", is_ge: ">=" };
const NAT_WIDE = new Set(["Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.min", "Nat.max", "U32.to_nat"]);

const EXACT: Readonly<Record<string, Write>> = {
  "Bool.and": (a, b) => `(${a} & ${b})`, "Bool.or": (a, b) => `(${a} | ${b})`, "Bool.not": (a) => `(${a} ^ 1u)`,
  ...Object.fromEntries(Object.entries(COMPARE).map(([op, sign]) => [`U32.${op}`, test(sign)])),
  "Nat.is_eq": (a0, a1, b0, b1) => `u32(${a0} == ${b0} && ${a1} == ${b1})`,
  "Nat.is_lt": (a0, a1, b0, b1) => `u32(${a1} < ${b1} || (${a1} == ${b1} && ${a0} < ${b0}))`,
  "Nat.is_le": (a0, a1, b0, b1) => `u32(${a1} < ${b1} || (${a1} == ${b1} && ${a0} <= ${b0}))`,
  "Nat.is_gt": (a0, a1, b0, b1) => `u32(${a1} > ${b1} || (${a1} == ${b1} && ${a0} > ${b0}))`,
  "Nat.is_ge": (a0, a1, b0, b1) => `u32(${a1} > ${b1} || (${a1} == ${b1} && ${a0} >= ${b0}))`,
  "Nat.max": call("n_max"), "Nat.min": call("n_min"),
  "Nat.add": call("n_add"), "Nat.sub": call("n_sub"), "Nat.mul": call("n_mul"), "Nat.div": call("n_div"), "Nat.mod": call("n_mod"),
  "U32.add": call("u_add"), "U32.sub": call("u_sub"), "U32.mul": call("u_mul"), "U32.div": call("u_div"), "U32.mod": call("u_mod"),
  "U32.and": (a, b) => `(${a} & ${b})`, "U32.or": (a, b) => `(${a} | ${b})`, "U32.xor": (a, b) => `(${a} ^ ${b})`,
  "U32.not": (a) => `(~${a})`, "U32.inc": (a) => `u_add(${a}, 1u)`,
  "U32.shl": (a) => `u_shl(${a}, 1u)`, "U32.shr": (a) => `(${a} >> 1u)`, "U32.shln": call("u_shl64"), "U32.shrn": call("u_shr64"),
  "U32.to_nat": (a) => `vec2<u32>(${a}, 0u)`, "U32.from_nat": (lo) => lo!,
  "F32.bits": call("f_fix"), [runtimeName("F32.of_bits")]: call("f_fix"),
};

const ELEMENTARY_OPS = new Set([
  "F32.exp", "F32.log", "F32.log2", "F32.log10", "F32.sin", "F32.cos", "F32.tan",
  "F32.asin", "F32.acos", "F32.atan", "F32.sinh", "F32.cosh", "F32.tanh",
  "F32.atan2", "F32.pow", "F32.mod",
]);

const ROUNDED: Readonly<Record<string, Write>> = {
  ...Object.fromEntries(["add", "sub", "mul", "div", "mod", "neg", "abs", "sqrt", "floor", "ceil", "trunc",
    "exp", "log", "log2", "log10", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "atan2", "pow",
    "to_u32", "is_eq", "is_ne", "is_lt", "is_le", "is_gt", "is_ge"].map((op) => [`F32.${op}`, call(`f_${op}`)])),
  "U32.to_f32": call("f_of"), "F32.from_nat": call("f_of_nat"),
};

/** Whether a GPU may give another last digit for it than Bend does. */
export const rounds = (op: string): boolean => Object.hasOwn(ROUNDED, op);
/** Whether an operation needs the elementary F32 WGSL helpers. */
export const usesElementary = (op: string): boolean => ELEMENTARY_OPS.has(op);
/** How many 32-bit words a primitive returns (2 for Nat, 1 otherwise). */
export const primWidth = (op: string): number => (NAT_WIDE.has(op) ? 2 : 1);

const writers = new Map(Object.entries({ ...EXACT, ...ROUNDED }));

/** Planning and emission accept exactly the same set of operations. */
export function checkPrimitive(op: string): Write {
  const write = writers.get(op);
  if (write) return write;
  return refuse(op.startsWith("F32.") ? `it uses ${op}, which a GPU does not round as Bend does` : `it uses ${op}, which is not an operation on words`);
}

/** The WGSL of an operation on words, or the reason why a kernel cannot have it. */
export function primitive(op: string, args: readonly string[]): string {
  return checkPrimitive(op)(...args);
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
fn u_shl64(x: u32, lo: u32, hi: u32) -> u32 { if (hi != 0u || lo >= 32u) { return 0u; } return x << lo; }
fn u_shr64(x: u32, lo: u32, hi: u32) -> u32 { if (hi != 0u || lo >= 32u) { return 0u; } return x >> lo; }
fn n_add(alo: u32, ahi: u32, blo: u32, bhi: u32) -> vec2<u32> {
  let lo = alo + blo;
  let c = u32(lo < alo);
  let hi = ahi + bhi + c;
  if (hi < ahi || (c != 0u && hi == ahi)) { fail(1u); }
  return vec2<u32>(lo, hi);
}
fn n_sub(alo: u32, ahi: u32, blo: u32, bhi: u32) -> vec2<u32> {
  if (ahi < bhi || (ahi == bhi && alo < blo)) { return vec2<u32>(0u, 0u); }
  return vec2<u32>(alo - blo, ahi - bhi - u32(alo < blo));
}
fn n_min(alo: u32, ahi: u32, blo: u32, bhi: u32) -> vec2<u32> {
  if (ahi < bhi || (ahi == bhi && alo <= blo)) { return vec2<u32>(alo, ahi); }
  return vec2<u32>(blo, bhi);
}
fn n_max(alo: u32, ahi: u32, blo: u32, bhi: u32) -> vec2<u32> {
  if (ahi > bhi || (ahi == bhi && alo >= blo)) { return vec2<u32>(alo, ahi); }
  return vec2<u32>(blo, bhi);
}
fn n_mul(alo: u32, ahi: u32, blo: u32, bhi: u32) -> vec2<u32> {
  if (ahi != 0u && bhi != 0u) { fail(1u); return vec2<u32>(0u, 0u); }
  let a0 = alo & 0xffffu; let a1 = alo >> 16u;
  let b0 = blo & 0xffffu; let b1 = blo >> 16u;
  let p00 = a0 * b0; let p01 = a0 * b1; let p10 = a1 * b0; let p11 = a1 * b1;
  let mid = (p00 >> 16u) + (p01 & 0xffffu) + (p10 & 0xffffu);
  let lo = (p00 & 0xffffu) | (mid << 16u);
  let hi0 = p11 + (p01 >> 16u) + (p10 >> 16u) + (mid >> 16u);
  let c1 = ahi * blo; let c2 = bhi * alo;
  if ((ahi != 0u && u_div(c1, ahi) != blo) || (bhi != 0u && u_div(c2, bhi) != alo)) { fail(1u); return vec2<u32>(0u, 0u); }
  let hi = hi0 + c1 + c2;
  if (hi < hi0) { fail(1u); }
  return vec2<u32>(lo, hi);
}
`;

export const NAT_DIVMOD = `fn n_divmod(alo: u32, ahi: u32, blo: u32, bhi: u32) -> vec4<u32> {
  if ((blo | bhi) == 0u) { fail(7u); return vec4<u32>(0u); }
  if (ahi == 0u && bhi == 0u) { return vec4<u32>(alo / blo, 0u, alo % blo, 0u); }
  if (ahi < bhi || (ahi == bhi && alo < blo)) { return vec4<u32>(0u, 0u, alo, ahi); }
  var qlo = 0u; var qhi = 0u; var rlo = 0u; var rhi = 0u;
  let top = select(63u - countLeadingZeros(ahi), 31u - countLeadingZeros(alo), ahi == 0u);
  for (var k = top + 1u; k > 0u; k--) {
    let bit = k - 1u;
    var b = 0u;
    if (bit >= 32u) { b = (ahi >> (bit - 32u)) & 1u; } else { b = (alo >> bit) & 1u; }
    let carry = rhi >> 31u;
    rhi = (rhi << 1u) | (rlo >> 31u);
    rlo = (rlo << 1u) | b;
    if (carry != 0u || rhi > bhi || (rhi == bhi && rlo >= blo)) {
      let borrow = u32(rlo < blo);
      rlo = rlo - blo;
      rhi = rhi - bhi - borrow;
      if (bit >= 32u) { qhi |= 1u << (bit - 32u); } else { qlo |= 1u << bit; }
    }
  }
  return vec4<u32>(qlo, qhi, rlo, rhi);
}
fn n_div(alo: u32, ahi: u32, blo: u32, bhi: u32) -> vec2<u32> { return n_divmod(alo, ahi, blo, bhi).xy; }
fn n_mod(alo: u32, ahi: u32, blo: u32, bhi: u32) -> vec2<u32> { return n_divmod(alo, ahi, blo, bhi).zw; }
`;

export const FLOAT_FIX = `fn f_nan(a: u32) -> bool { return (a & 0x7fffffffu) > 0x7f800000u; }
fn f_fix(a: u32) -> u32 { if (f_nan(a)) { return ${NAN_BITS}u; } return a; }
fn f_bits(x: f32) -> u32 { return f_fix(bitcast<u32>(x)); }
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
fn f_of_nat(lo: u32, hi: u32) -> u32 {
  if ((lo | hi) == 0u) { return 0u; }
  if (hi == 0u) {
    let shift = countLeadingZeros(lo);
    let exp = 158u - shift;
    let norm = lo << shift;
    let m = norm >> 8u;
    let rem = norm & 0xffu;
    let inc = u32(rem > 0x80u || (rem == 0x80u && (m & 1u) == 1u));
    return (exp << 23u) + (m & 0x7fffffu) + inc;
  }
  let shift = countLeadingZeros(hi);
  let exp = 190u - shift;
  var top = hi;
  var bot = lo;
  if (shift != 0u) {
    top = (hi << shift) | (lo >> (32u - shift));
    bot = lo << shift;
  }
  let m = top >> 8u;
  let g = top & 0xffu;
  let inc = u32(g > 0x80u || (g == 0x80u && (bot != 0u || (m & 1u) == 1u)));
  return (exp << 23u) + (m & 0x7fffffu) + inc;
}
fn f_to_u32(a: u32) -> u32 {
  let x = bitcast<f32>(a);
  if (f_nan(a) || x >= 4294967296.0 || x <= 0.0) { return 0u; }
  return u32(x);
}
`;

// Elementary F32 functions and remainder, emitted only when a kernel calls them (approximate: true).
// Edge cases that WGSL leaves indeterminate (NaN, infinity, domain limits, negative pow base) are guarded.
export const ELEMENTARY = `
fn f_is_inf(a: u32) -> bool { return (a & 0x7fffffffu) == 0x7f800000u; }
fn f_is_zero(a: u32) -> bool { return (a & 0x7fffffffu) == 0u; }
${["sin", "cos", "tan"].map((op) =>
  `fn f_${op}(a: u32) -> u32 { if ((a & 0x7fffffffu) >= 0x7f800000u) { return ${NAN_BITS}u; } return f_bits(${op}(bitcast<f32>(a))); }`).join("\n")}
${["asin", "acos"].map((op) =>
  `fn f_${op}(a: u32) -> u32 { if ((a & 0x7fffffffu) > 0x3f800000u) { return ${NAN_BITS}u; } return f_bits(${op}(bitcast<f32>(a))); }`).join("\n")}
fn f_atan(a: u32) -> u32 {
  if (f_nan(a)) { return ${NAN_BITS}u; }
  if (f_is_inf(a)) { return (a & 0x80000000u) | 0x3fc90fdbu; }
  return f_bits(atan(bitcast<f32>(a)));
}
fn f_exp(a: u32) -> u32 {
  if (f_nan(a)) { return ${NAN_BITS}u; }
  let x = bitcast<f32>(a);
  if (x > 88.72284) { return 0x7f800000u; }
  if (x < -103.97208) { return 0u; }
  return f_bits(exp(x));
}
fn f_log(a: u32) -> u32 {
  if (f_nan(a)) { return ${NAN_BITS}u; }
  if (f_is_zero(a)) { return 0xff800000u; }
  if ((a & 0x80000000u) != 0u) { return ${NAN_BITS}u; }
  if (a == 0x7f800000u) { return 0x7f800000u; }
  return f_bits(log(bitcast<f32>(a)));
}
fn f_log2(a: u32) -> u32 {
  if (f_nan(a)) { return ${NAN_BITS}u; }
  if (f_is_zero(a)) { return 0xff800000u; }
  if ((a & 0x80000000u) != 0u) { return ${NAN_BITS}u; }
  if (a == 0x7f800000u) { return 0x7f800000u; }
  return f_bits(log2(bitcast<f32>(a)));
}
fn f_log10(a: u32) -> u32 {
  if (f_nan(a)) { return ${NAN_BITS}u; }
  if (f_is_zero(a)) { return 0xff800000u; }
  if ((a & 0x80000000u) != 0u) { return ${NAN_BITS}u; }
  if (a == 0x7f800000u) { return 0x7f800000u; }
  let l = log2(bitcast<f32>(a));
  return f_bits(fma(l, 0.30102998, l * 1.5481334e-8));
}
fn f_sinh(a: u32) -> u32 {
  if (f_nan(a)) { return ${NAN_BITS}u; }
  let x = bitcast<f32>(a);
  if (abs(x) > 89.415986) { return (a & 0x80000000u) | 0x7f800000u; }
  return f_bits(sinh(x));
}
fn f_cosh(a: u32) -> u32 {
  if (f_nan(a)) { return ${NAN_BITS}u; }
  let x = bitcast<f32>(a);
  if (abs(x) > 89.415986) { return 0x7f800000u; }
  return f_bits(cosh(x));
}
fn f_tanh(a: u32) -> u32 {
  if (f_nan(a)) { return ${NAN_BITS}u; }
  let x = bitcast<f32>(a);
  if (abs(x) >= 10.0) { return (a & 0x80000000u) | 0x3f800000u; }
  return f_bits(tanh(x));
}
fn f_atan2(a: u32, b: u32) -> u32 {
  if (f_nan(a) || f_nan(b)) { return ${NAN_BITS}u; }
  let sy = a & 0x80000000u;
  let sx = (b & 0x80000000u) != 0u;
  if (f_is_zero(a)) { return sy | select(0u, 0x40490fdbu, sx); }
  if (f_is_zero(b)) { return sy | 0x3fc90fdbu; }
  if (f_is_inf(a) && f_is_inf(b)) { return sy | select(0x3f490fdbu, 0x4016cbe4u, sx); }
  if (f_is_inf(a)) { return sy | 0x3fc90fdbu; }
  if (f_is_inf(b)) { return sy | select(0u, 0x40490fdbu, sx); }
  return f_bits(atan2(bitcast<f32>(a), bitcast<f32>(b)));
}
fn f_odd_int(b: u32) -> bool {
  let y = bitcast<f32>(b);
  let ay = abs(y);
  if (ay >= 16777216.0 || trunc(ay) != ay) { return false; }
  return (u32(ay) & 1u) == 1u;
}
fn f_pow(a: u32, b: u32) -> u32 {
  if (a == 0x3f800000u || f_is_zero(b)) { return 0x3f800000u; }
  if (f_nan(a) || f_nan(b)) { return ${NAN_BITS}u; }
  let x = bitcast<f32>(a);
  let y = bitcast<f32>(b);
  if (f_is_inf(b)) {
    let ax = a & 0x7fffffffu;
    if (ax == 0x3f800000u) { return 0x3f800000u; }
    return select(0u, 0x7f800000u, (ax > 0x3f800000u) == (y > 0.0));
  }
  if (f_is_zero(a)) {
    let sign = select(0u, a & 0x80000000u, f_odd_int(b));
    return sign | select(0u, 0x7f800000u, y < 0.0);
  }
  if (f_is_inf(a)) {
    let sign = select(0u, a & 0x80000000u, f_odd_int(b));
    return sign | select(0u, 0x7f800000u, y > 0.0);
  }
  if (x < 0.0) {
    if (trunc(y) != y) { return ${NAN_BITS}u; }
    let sign = select(0u, 0x80000000u, f_odd_int(b));
    return sign | f_bits(pow(-x, y));
  }
  return f_bits(pow(x, y));
}
fn f_mod(a: u32, b: u32) -> u32 {
  if (f_nan(a) || f_nan(b) || f_is_inf(a) || f_is_zero(b)) { return ${NAN_BITS}u; }
  if (f_is_inf(b)) { return a; }
  let r = f_bits(bitcast<f32>(a) % bitcast<f32>(b));
  return select(r, a & 0x80000000u, f_is_zero(r));
}
`;
