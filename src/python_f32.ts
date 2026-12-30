// not Bend: b2r's TypeScript backend prints the binary32 operations of the IR as Python 3.9.
import { F32_OPERATIONS } from "./f32.ts";
import { runtimeName } from "./names.ts";

// A Python float has 64 bits. As in f32.ts, each operation is computed with 64
// bits, then rounded to 32. For + - * / and sqrt that gives the same as one
// rounding, because 53 bits are more than 2 * 24 + 2. Python raises an error
// where IEEE 754 has an infinity or a NaN, so those cases are decided here.
//
// The caller has `import builtins as _b`. It names its functions `_f0`, `_f1`
// and so on, which includes `_f32`, so each name here starts with `_f32_`.
export const pythonF32Runtime = `import math as _f32_math
import struct as _f32_struct

_f32_float = _f32_struct.Struct('<f')
_f32_word = _f32_struct.Struct('<I')
_f32_nan = _f32_float.unpack(_f32_word.pack(0x7fc00000))[0]
_f32_inf = _b.float('inf')


def _f32_round(x):
    # The nearest binary32 value, ties to even, and the one NaN.
    if x != x:
        return _f32_nan
    try:
        return _f32_float.unpack(_f32_float.pack(x))[0]
    except _b.OverflowError:
        return _f32_math.copysign(_f32_inf, x)


def _f32_input(x):
    if _b.type(x) is not _b.float:
        raise _b.TypeError('expected F32')
    return _f32_round(x)


def _f32_from_bits(bits):
    if _b.type(bits) is not _b.int:
        raise _b.TypeError('expected U32')
    if not 0 <= bits < (1 << 32):
        raise _b.OverflowError('U32 outside the word range')
    if bits & 0x7fffffff > 0x7f800000:
        return _f32_nan
    return _f32_float.unpack(_f32_word.pack(bits))[0]


def _f32_bits(x):
    x = _f32_input(x)
    return 0x7fc00000 if x != x else _f32_word.unpack(_f32_float.pack(x))[0]


def _f32_from_int(n):
    # A Nat or a U32 is below 2^53, so only the second step rounds.
    return _f32_round(_b.float(n))


def _f32_to_u32(x):
    return _b.int(x) if 0.0 < x < 4294967296.0 else 0


def _f32_div(x, y):
    if y != 0.0:
        return _f32_round(x / y)
    if x == 0.0 or x != x:
        return _f32_nan
    return _f32_math.copysign(_f32_inf, x) * _f32_math.copysign(1.0, y)


def _f32_mod(x, y):
    try:
        return _f32_round(_f32_math.fmod(x, y))
    except _b.ValueError:
        return _f32_nan


def _f32_whole(function, x):
    # Python gives an int here, which has no negative zero, infinity or NaN.
    if x != x or x in (0.0, _f32_inf, -_f32_inf):
        return _f32_round(x)
    return _f32_math.copysign(_b.float(function(x)), x)


def _f32_elementary(function, x):
    try:
        return _f32_round(function(x))
    except _b.ValueError:
        return _f32_nan
    except _b.OverflowError:
        return _f32_math.copysign(_f32_inf, x)


def _f32_log(function, x):
    return -_f32_inf if x == 0.0 else _f32_elementary(function, x)


def _f32_pow(x, y):
    # Python already gives 1 for one to any power and any number to the power of 0.
    try:
        return _f32_round(_f32_math.pow(x, y))
    except _b.ValueError:
        if x != 0.0:
            return _f32_nan
    except _b.OverflowError:
        pass
    # A pole at zero, or a large result: only an odd power keeps the sign.
    return _f32_math.copysign(_f32_inf, x) if y % 2.0 == 1.0 else _f32_inf`;

/** A Python expression for one F32 operation, or undefined for any other operation or a wrong arity. */
export function pythonF32Primitive(op: string, args: readonly string[]): string | undefined {
  if (!Object.hasOwn(F32_OPERATIONS, op) || F32_OPERATIONS[op]?.args.length !== args.length) return;
  // Each operand is printed once. Brackets keep it whole next to an operator.
  const [x, y] = args.map(arg => /^\w+$/.test(arg) ? arg : `(${arg})`);
  const elementary = (name: string, operand = x) => `_f32_elementary(_f32_math.${name}, ${operand})`;
  switch (op) {
    case runtimeName("F32.of_bits"): return `_f32_from_bits(${x})`;
    case "F32.bits": return `_f32_bits(${x})`;
    case "F32.from_nat": case "U32.to_f32": return `_f32_from_int(${x})`;
    case "F32.to_u32": return `_f32_to_u32(${x})`;
    case "F32.add": return `_f32_round(${x} + ${y})`;
    case "F32.sub": return `_f32_round(${x} - ${y})`;
    case "F32.mul": return `_f32_round(${x} * ${y})`;
    case "F32.div": return `_f32_div(${x}, ${y})`;
    case "F32.mod": return `_f32_mod(${x}, ${y})`;
    case "F32.pow": return `_f32_pow(${x}, ${y})`;
    case "F32.atan2": return `_f32_round(_f32_math.atan2(${x}, ${y}))`;
    case "F32.neg": return `_f32_round(-${x})`;
    case "F32.abs": return `_f32_round(_b.abs(${x}))`;
    case "F32.floor": return `_f32_whole(_f32_math.floor, ${x})`;
    case "F32.ceil": return `_f32_whole(_f32_math.ceil, ${x})`;
    case "F32.trunc": return `_f32_whole(_f32_math.trunc, ${x})`;
    case "F32.log": return `_f32_log(_f32_math.log, ${x})`;
    case "F32.log2": return `_f32_log(_f32_math.log2, ${x})`;
    case "F32.log10": return `_f32_log(_f32_math.log10, ${x})`;
    // cosh is even. Then exp, sinh and cosh all overflow with the sign of their operand.
    case "F32.cosh": return elementary("cosh", `_b.abs(${x})`);
    case "F32.sqrt": case "F32.exp": case "F32.sin": case "F32.cos": case "F32.tan":
    case "F32.asin": case "F32.acos": case "F32.atan": case "F32.sinh": case "F32.tanh":
      return elementary(op.slice("F32.".length));
    case "F32.is_eq": return `(${x} == ${y})`;
    case "F32.is_ne": return `(${x} != ${y})`;
    case "F32.is_lt": return `(${x} < ${y})`;
    case "F32.is_le": return `(${x} <= ${y})`;
    case "F32.is_gt": return `(${x} > ${y})`;
    case "F32.is_ge": return `(${x} >= ${y})`;
  }
}
