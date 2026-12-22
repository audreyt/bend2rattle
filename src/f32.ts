import type { IrModule, IrType } from "./ir.ts";
import { runtimeName } from "./names.ts";

// A Bend F32 is a `MaybeNan<f32>`, which contracts see as an IEEE float with
// one NaN. Bend's runtime rounds each result to 32 bits, as these do.
const f32: IrType = { kind: "F32" };
const u32: IrType = { kind: "U32" };
const nat: IrType = { kind: "Nat" };
const bool: IrType = { kind: "Bool" };

export interface F32Operation {
  readonly args: readonly IrType[];
  readonly result: IrType;
  readonly rust: (...args: string[]) => string;
  readonly spec: (...args: string[]) => string;
}

export const f32Literal = {
  rust: (bits: number) => `MaybeNan::<f32>::new(f32::from_bits(${bits}u32))`,
  spec: (bits: number) => `(b2r_float.canonicalize (b2r_bits.of_bits b2r_float.binary32 ${bits}))`,
};
export const NAN_BITS = 0x7fc00000;
const TWO_TO_32 = 0x4f800000;

const infix = (sign: string, name: string): F32Operation => ({
  args: [f32, f32], result: f32,
  rust: (a, b) => `(${a} ${sign} ${b})`,
  spec: (a, b) => `(b2r_arith.${name} b2r_float.binary32 (${a}) (${b}))`,
});
const compare = (sign: string, spec: F32Operation["spec"]): F32Operation => ({
  args: [f32, f32], result: bool, rust: (a, b) => `(${a} ${sign} ${b})`, spec,
});
const whole = (method: string, direction: string): F32Operation => ({
  args: [f32], result: f32,
  rust: (a) => `(${a}).${method}()`,
  spec: (a) => `(b2r_arith.to_whole b2r_arith.${direction} b2r_float.binary32 (${a}))`,
});

// Base only declares these. Bend's runtime computes them with 64 bits and
// rounds, and so does this. Rattle fixes the result of its 64-bit functions by
// a model, but not the bits of a NaN, so a NaN has to go another way.
const wide = (x: string) => `f64::from_bits(MaybeNan::<f64>::from(${x}).to_bits())`;
const wideSpec = (x: string) => `(b2r_convert.rounded b2r_float.binary64 (${x}))`;
const narrow = (x: string) => `FloatCast::<MaybeNan<f32>>::cast(MaybeNan::<f64>::new(${x}))`;
const narrowSpec = (x: string) => `(b2r_convert.rounded b2r_float.binary32 (${x}))`;
const elementary = (method: string, model: string): F32Operation => ({
  args: [f32], result: f32,
  rust: (a) => `{ let x = ${a}; if x.is_nan() { x } else { ${narrow(`${wide("x")}.${method}()`)} } }`,
  spec: (a) => `(cond (b2r_float.is_nan (${a})) (${a}) ${narrowSpec(`b2r_core.${model} ${wideSpec(a)}`)})`,
});
const ONE = 0x3f800000;
const INFINITY = 0x7f800000;

const bitsOperation = (name: string): F32Operation => ({
  args: [f32], result: u32, rust: (a) => `${name}(${a})`, spec: (a) => `(${name} (${a}))`,
});

export function floatOperation(op: string, ir: IrModule): F32Operation | undefined {
  return op === "F32.bits" && ir.support ? bitsOperation(ir.support.bits) : F32_OPERATIONS[op];
}

export const F32_OPERATIONS: Readonly<Record<string, F32Operation>> = {
  // Not in Base: the inverse of F32.bits, for a program that builds an F32 from a word.
  [runtimeName("F32.of_bits")]: {
    args: [u32], result: f32,
    rust: (a) => `MaybeNan::<f32>::new(f32::from_bits(${a}))`,
    spec: (a) => `(b2r_float.canonicalize (b2r_bits.of_bits b2r_float.binary32 (${a})))`,
  },
  "F32.exp": elementary("exp", "exp_model.exp64"), "F32.log": elementary("ln", "log_model.ln64"),
  "F32.log2": elementary("log2", "log_model.log2"), "F32.log10": elementary("log10", "log_model.log10"),
  "F32.sin": elementary("sin", "trig_model.sin"), "F32.cos": elementary("cos", "trig_model.cos"), "F32.tan": elementary("tan", "trig_model.tan"),
  "F32.asin": elementary("asin", "arc_model.asin"), "F32.acos": elementary("acos", "arc_model.acos"), "F32.atan": elementary("atan", "arc_model.atan"),
  "F32.sinh": elementary("sinh", "exp_model.sinh"), "F32.cosh": elementary("cosh", "exp_model.cosh"), "F32.tanh": elementary("tanh", "exp_model.tanh"),
  "F32.atan2": {
    args: [f32, f32], result: f32,
    rust: (a, b) => `{ let (y, x) = (${a}, ${b}); if y.is_nan() { y } else if x.is_nan() { x } else { ${narrow(`${wide("y")}.atan2(${wide("x")})`)} } }`,
    spec: (a, b) => `(cond (b2r_float.is_nan (${a})) (${a}) (cond (b2r_float.is_nan (${b})) (${b}) ` +
      `${narrowSpec(`b2r_core.arc_model.atan2 ${wideSpec(a)} ${wideSpec(b)}`)}))`,
  },
  // One to any power is 1, and so is any number to the power of 0. That holds for a NaN too.
  "F32.pow": {
    args: [f32, f32], result: f32,
    rust: (a, b) => `{ let (x, y) = (${a}, ${b}); if x == ${f32Literal.rust(ONE)} || y == ${f32Literal.rust(0)} { ${f32Literal.rust(ONE)} } ` +
      `else if x.is_nan() { x } else if y.is_nan() { y } else { ${narrow(`${wide("x")}.powf(${wide("y")})`)} } }`,
    spec: (a, b) => `(cond (b2r_compare.eq (${a}) ${f32Literal.spec(ONE)} || b2r_compare.eq (${b}) ${f32Literal.spec(0)}) ${f32Literal.spec(ONE)} ` +
      `(cond (b2r_float.is_nan (${a})) (${a}) (cond (b2r_float.is_nan (${b})) (${b}) ` +
      `${narrowSpec(`b2r_core.power_model.powf ${wideSpec(a)} ${wideSpec(b)}`)})))`,
  },
  "F32.add": infix("+", "add"), "F32.sub": infix("-", "sub"), "F32.mul": infix("*", "mul"),
  "F32.div": infix("/", "div"), "F32.mod": infix("%", "rem"),
  "F32.neg": { args: [f32], result: f32, rust: (a) => `(-${a})`, spec: (a) => `(b2r_float.canonicalize (b2r_float.neg (${a})))` },
  "F32.abs": { args: [f32], result: f32, rust: (a) => `(${a}).abs()`, spec: (a) => `(b2r_float.with_sign false (${a}))` },
  "F32.sqrt": { args: [f32], result: f32, rust: (a) => `(${a}).sqrt()`, spec: (a) => `(b2r_arith.sqrt b2r_float.binary32 (${a}))` },
  "F32.floor": whole("floor", "toward_negative"), "F32.ceil": whole("ceil", "toward_positive"), "F32.trunc": whole("trunc", "toward_zero"),
  "F32.is_eq": compare("==", (a, b) => `(b2r_compare.eq (${a}) (${b}))`),
  "F32.is_ne": compare("!=", (a, b) => `(not (b2r_compare.eq (${a}) (${b})))`),
  "F32.is_lt": compare("<", (a, b) => `(b2r_compare.lt (${a}) (${b}))`),
  "F32.is_le": compare("<=", (a, b) => `(b2r_compare.le (${a}) (${b}))`),
  "F32.is_gt": compare(">", (a, b) => `(b2r_compare.lt (${b}) (${a}))`),
  "F32.is_ge": compare(">=", (a, b) => `(b2r_compare.le (${b}) (${a}))`),
  "U32.to_f32": {
    args: [u32], result: f32,
    rust: (a) => `FloatCast::<MaybeNan<f32>>::cast(${a})`,
    spec: (a) => `(b2r_convert.of_int b2r_float.binary32 (b2r_integer.pos (${a})))`,
  },
  "F32.from_nat": {
    args: [nat], result: f32,
    rust: (a) => `FloatCast::<MaybeNan<f32>>::cast(${a})`,
    spec: (a) => `(b2r_convert.of_int b2r_float.binary32 (b2r_integer.pos (${a})))`,
  },
  // Bend gives 0 for a number that no U32 holds. A cast alone would saturate.
  "F32.to_u32": {
    args: [f32], result: u32,
    rust: (a) => `{ let x = ${a}; if x < ${f32Literal.rust(TWO_TO_32)} { FloatCast::<u32>::cast(x) } else { 0u32 } }`,
    spec: (a) => `(cond (b2r_compare.lt (${a}) ${f32Literal.spec(TWO_TO_32)}) (b2r_numbers.float_as_unsigned 32 (${a})) 0)`,
  },
  "F32.bits": bitsOperation("b2r_f32_bits"),
};

// The target does not fix the bits of a NaN, so choose the usual ones. That the
// others keep their bits needs a lemma, which the tactic does not find.
export const floatBits = (name: string) => ({
  spec: `abbrev pub ${name} : b2r_float.Float → ℕ
${name} x = (cond (b2r_float.is_nan (x)) ${NAN_BITS} (b2r_bits.to_bits b2r_float.binary32 (x)))
`,
  rust: `#[total]
fn ${name}(x: MaybeNan<f32>) -> u32
    ensures def_eq { result ≡ specs.${name} (x) }
{
    let bits = x.to_bits();
    if x.is_nan() { ${NAN_BITS}u32 } else { bits }
}
`,
  proofImports: [
    "from RattleIeee.Bits use to_bits", "from RattleIeee.Float use Float, binary32, canonicalize, fin, inf, is_nan, nan",
    "from RattleSep.Proofs.Ieee.Bits use to_bits-of_bits", "from std.Bool use false", "from std.Path use ap, sym, ◌∙◌, ◌≡◌",
  ],
  proof: `-- Only a NaN has bits that a contract forgets.
same_float : (v x : Float) → canonicalize v ≡ x → is_nan x ≡ false → v ≡ x
same_float (nan _ _ _) _ same number = grind_qf only (same, number)
same_float (inf _) _ same _ = same
same_float (fin _ _ _) _ same _ = same

pub kernel-${name}-returns-clause-def_eq {𝓁} : needs.kernel-${name}-returns-clause-def_eq-goal {𝓁}
kernel-${name}-returns-clause-def_eq known =
    let kept : is_nan known.args.x ≡ false → known.to_bits-bits.result ≡ to_bits binary32 known.args.x =
        λ number. sym (to_bits-of_bits binary32 known.to_bits-bits.result known.to_bits-bits.range)
          ∙ ap (to_bits binary32) (same_float _ _ known.to_bits-bits.ensures.value number) in
    grind_qf (kept)
`,
});

export const F32_SPEC_IMPORTS = [
  "use RattleIeee.Arithmetic as b2r_arith", "use RattleIeee.Bits as b2r_bits", "use RattleIeee.Compare as b2r_compare",
  "use RattleIeee.Convert as b2r_convert", "use RattleIeee.Float as b2r_float", "use RattleIntegers.Integer as b2r_integer",
  "use Rattle.core.specs.Numbers.Int.Conversions as b2r_numbers", "use Rattle.core.specs as b2r_core",
];
export const F32_KERNEL_IMPORTS = ["use core::num::MaybeNan;", "use core::num::casts::FloatCast;"];

export function usesF32(ir: IrModule): boolean {
  const visit = (node: unknown): boolean => {
    if (typeof node !== "object" || node === null) return false;
    if ("kind" in node && (node.kind === "F32" || node.kind === "F32Lit")) return true;
    if ("op" in node && typeof node.op === "string" && Object.hasOwn(F32_OPERATIONS, node.op)) return true;
    return Object.values(node).some(visit);
  };
  return visit(ir.adts) || visit(ir.defs);
}
