# Typed backend comparison

`compareTargets({ kernel, crate, casesFile })` in `src/verify_compare.ts`
runs a finite set of cases against three executables. `crate` is the fresh
structural read-back output for `kernel`, emitted with `--wasm`; do not pass an
untrusted prebuilt crate. The comparator uses the pinned Bend compiler's C
backend, compiles the crate's `src/kernel.rt` projection with `rustc`, and
calls the emitted `wasm/index.wasm` through its JavaScript host.

Pass `python: true` with a crate also emitted using `--python` to add the
[Python 3.9 target](python.md). It adds `python` and `pythonBackend` to each
row. All four executors use the same case format, including `F32`. The Python
driver requires an exact `bool`, `int` or `float` for the result type. It rejects
a finite float that still needs rounding to binary32 and any noncanonical NaN.

## Cases

The cases file is a nonempty JSON array. Each row has exactly `fn`, `args`,
and `expected`. The comparator looks up `fn` in the checked Bend book and
the crate manifest, then uses that function's signature to interpret the
values. Argument and result types may differ, and arguments may mix any of:

| Bend type | JSON value |
| --- | --- |
| `Nat` | Unsigned integer literal, 0 through 2⁴⁸ − 1. The native runtime has the narrowest range. |
| `U32` | Unsigned integer literal, 0 through 4,294,967,295. Out-of-range inputs and expectations are rejected, not wrapped. |
| `Bool` | `true` or `false`, not `1`, `0`, or a string. |
| `F32` | An object with one key, `f32`, whose value is `0x` and exactly eight hexadecimal digits (either case). The digits are the IEEE 754 binary32 bits. |

Duplicate keys, fractional or exponent-form number literals, missing fields,
and wrong arity or types are rejected. Existing Nat-only case files still work.
Only exported, fully applied functions with scalar runtime arguments and a
scalar result are supported; generic, erased, higher-order, and other
non-scalar signatures are not. Direct mode accepts only `import Base`.
For an ADT or list, use a [separate comparison harness](verify.md#probe-a-list-or-an-algebraic-data-type).
The probe builds the data inside Bend and exports a scalar result. Native
execution uses the restricted loader on the staged local graph. This does
not add constructor JSON to the scalar wire format.

For example, for `keep(Nat) -> Nat` and `select(Bool, F32, F32) -> F32`:

```json
[
  {"fn":"keep","args":[7],"expected":7},
  {"fn":"select","args":[false,{"f32":"0x00000000"},{"f32":"0x80000000"}],"expected":{"f32":"0x80000000"}}
]
```

## Float policy and results

All non-NaN results compare bit for bit, including positive and negative
zero, subnormals, and signed infinities. NaN (exponent all ones with a nonzero
fraction) is one comparison class: a NaN expectation accepts any NaN
result, but neither infinity nor any finite value. A NaN argument, regardless
of its sign, payload, or signaling bit, is passed as the canonical
`0x7fc00000` to all requested backends, matching the Wasm host's input policy.
This interface does not test NaN sign, payload, or signaling behavior.
In particular, it does not make a kernel that inspects NaN payloads eligible
for read-back.

Each result keeps `fn`, `args`, `expected`, `native`, `rust`, and `wasm`,
and adds `argTypes` and `resultType` from the checked signature. The existing
`nativeBackend`, `rustBackend`, and `wasmBackend` fields identify the
executors. Backend results use the same JSON value forms; backend F32 results
use lowercase hex. They record the bits observed at each driver boundary,
including any NaN representation the boundary itself canonicalizes. Expected
answers are not provided to the drivers.

A mismatch reports its one-based case number and input, expectation, and
observed results. A compiler or execution failure is an error, not a value.
Agreement on these cases is not a proof of binary equivalence.
