# WebAssembly scalar and batch ABI benchmark

Run from a source checkout. Use Bun 1.4.4 and Rust 1.94.0 with the
`wasm32-unknown-unknown` target, and have the lock-pinned Bend compiler in
the local cache (`bun run setup` prepares it). The benchmark itself does
not install tools or fetch inputs. It compiles the fixture once into a
temporary directory and uses that build for all paths.

```sh
RUSTUP_TOOLCHAIN=1.94.0 bun scripts/bench-abi.ts
RUSTUP_TOOLCHAIN=1.94.0 bun scripts/bench-abi.ts --rows 1024 --warmups 5 --samples 11
```

On a checkout without all three paths, use the explicitly labeled wire-only
diagnostic, not the full benchmark:

```sh
RUSTUP_TOOLCHAIN=1.94.0 bun scripts/bench-abi.ts --stock-only
```

The harness calls the generated `stock` functions once per row (forced wire),
the `default` functions once per row (automatic direct scalar ABI), and
`batch.fn(...columns)` once for the full vector. Stock-only mode may use the
old `default` surface but must still prove it went through wire. The full
benchmark refuses missing exports or a fallback rather than timing a
substitute. An untimed audit counts Wasm calls for every row: stock uses
`b2r_callN`, direct uses `b2r_scalarN`, and batch uses one `b2r_batch` or
per-function batch entry point. Timing uses fresh instances with live Wasm
functions, no call counters, and throws if a different route is attempted.

| Workload | One output row |
| --- | --- |
| `identity_u32` | Return one unsigned word unchanged. It measures the smallest end-to-end call in this harness, not a pure ABI cost. |
| `coordinate_u32` | `x*x + 3*y`, modulo 2³². |
| `coordinate_f32` | `x*x + y*y`, rounded to F32 after each operation. |
| `fold_samples` | Sum the squares of 8–39 generated terms within one Bend call, with wrapping U32 arithmetic; the step count is Nat. |

Inputs are deterministic synthetic columns: `Uint32Array` for U32,
`Float32Array` for F32, `Float64Array` for Nat. The harness checks every
result, in order, against a JavaScript reference, including raw scalar
values before any typed-array conversion in the audit.

By default each path takes 3 warmups and 9 timed samples of 65,536 rows per
workload. Each sample includes the host calls, marshalling, kernel work and
creating the result vector. Scalar runs also include the JS row loop, column
reads and writes to the output array. Compilation, loading, input creation
and verification are outside the timed interval. The output shows runtime
and machine information, individual sample times, median ms per vector and
ns per row. Record the checkout revision along with that output.

Compare paths within the same workload. Batch allocates and returns the
whole vector in one call; ns per row is amortized throughput, not
single-call latency. Do not subtract the identity measurement to estimate
kernel cost or extrapolate these results to other workloads or engines.
