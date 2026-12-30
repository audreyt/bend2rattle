# WebAssembly

With `--wasm`, the translator also writes a WebAssembly module that a web page, Node or Bun can
import. You need [Rust](https://rustup.rs) with one more target:

```sh
rustup target add wasm32-unknown-unknown
b2r --structural --wasm --kernel examples/lists/kernel.bend --crate-name lists --out out/lists
```

```js
import lists from "./out/lists/wasm/index.js";

const list = (xs) => xs.reduceRight((tail, head) => ({ $: "Con", head, tail }), { $: "Nil" });
lists.sort(list([3, 1, 2])); // {$: "Con", head: 1, tail: {$: "Con", head: 2, ...}}
```

| File in `wasm/` | What it is |
| --- | --- |
| `index.js`, `index.d.ts` | The functions of your file, and their types for TypeScript |
| `index.wasm` | The compiled module. It imports nothing, unless your program has a `!` |
| `host.js` | Checks JavaScript arguments and calls scalar exports or the word codec |
| `batch.js` | Packs typed columns for a single dispatch when batch exports are available |
| `pool.js`, `pool.d.ts`, `worker.js`, `cpu-policy.js`, `fork.js` | Optional module workers for batches and eligible parallel bindings |
| `kernel.rs`, `lib.rs` | The Rust that `index.wasm` is made of |
| `gpu.js`, `gpu-host.js`, `kernels.js` | Only if your program has a `!`: [what runs on a GPU](#on-a-gpu) |

Serve the `.js` files and `index.wasm` together. Set `RUSTC` to use a compiler that is not on your path.

## If you change `index.wasm`

The manifest has the SHA-256 of the `index.wasm` that the build wrote. So the next build into the
same directory knows whether it is still that file:

| `index.wasm` | Build with `--wasm` | Build without `--wasm` |
| --- | --- | --- |
| is what the build wrote | replaces it | removes it |
| was changed | refuses, and changes no file | leaves it there, and says `KEPT` |
| comes from 0.2.0 to 0.7.0, and the manifest says `"binary"` | refuses, unless the bytes are the same | leaves it there, and says `KEPT` |

`"binary"` does not say whether somebody changed the file. If you did not, delete `index.wasm` and
build again. Then the manifest has the digest. After `KEPT` the manifest no longer lists the file, and
a build with `--wasm` refuses until you move it.

`--check` does not need Rust. Another version of `rustc` gives other bytes, so `--check` does not look
at `index.wasm`, and accepts the digest that the manifest has for it. It compares all other files, and
the rest of the manifest, byte for byte.

## Avoid moving the state on every call

For example, suppose `start()` returns a tree-containing state, `feed(state, text)`
returns its successor, and `board_json(state)` returns a string. The ordinary
functions still take and return JavaScript values. The alternative below keeps
one state inside a private instance of the same compiled module:

```js
import { retain } from "./out/board/wasm/index.js";
const current = retain.start();
try {
  for (const text of chunks) current.step.feed(text);
  console.log(current.read.board_json());
  const copy = current.snapshot(); // only if you need a JS value
} finally {
  current.close();
}
```

Look in `index.d.ts` for the actual factories. They take the original arguments.
`read` supplies the first argument from the retained state and leaves that state
alone. `step` replaces it and returns nothing. A malformed JS argument fails
before the call. A trap closes the handle: start again from a known state.
Two handles cannot accidentally address one another's state. No numeric address
is a handle. Only uncurried calls without proof slots participate; modules with
GPU callbacks use the existing ABI. Neither a handle nor a plain call needs a
worker, shared memory or cross-origin isolation.

The Wasm Rust projection shares immutable recursive children using `Rc` for
eligible concrete trees, moving a unique child or cloning its outer node on
descent. It also iterates structurally recognized character-chain appends.
The Rattle target still uses owned boxes. These optimizations, the ABI and
`rustc` are not verified by a proof of that target. Differential agreement
is a test, not a proof of binary equivalence.

On a Linux desktop (Core Ultra 9 285K, Bun 1.4.4 with JIT), replaying 6,000
synthetic events in 30 chunks and reading the complete board JSON took
11.19 s with ordinary 0.5.0 calls, 0.482 s with ordinary 0.6.0 calls and
0.154 s with retained 0.6.0 state. This is one observation per interface,
not a prediction for a phone. With Bun's JIT disabled the retained version
took 5.07 s and Bend's JavaScript took 4.52 s on the same input. A single
traversal that exchanges a whole object graph can also favor JavaScript.

## Independent work

`b2r batch PLAN.json --workers 4` runs independent translations (including Rust
compilation with `--wasm`). The plan is a nonempty JSON array of translation
argument arrays. Paths are relative to the caller. Give every row its own
output tree; do not feed the output of one row into another. Each row commits
its own output. A failure stops dispatch and drains rows already running.

For first-order scalar batches, the optional worker entry uses the same column types:

```js
import { createPool } from "./out/coordinates/wasm/pool.js";
const pool = createPool(4);
try {
  const answers = await pool.batch.coordinate_u32(xColumn, yColumn);
} finally {
  pool.close();
}
```

Workers are lazy and persistent. Chunks are copied before transfer, so callers
keep their arrays. Inputs must be independent. Prefer `batch` directly when
copying and dispatch cost more than computation. The pool does not split a
single recursive dependency chain.

Use `createAutoPool()` to choose the number of workers per batch. Both
pools also expose `await pool.call.name(...args)` for individual scalar
calls. Only functions listed in `forks` can split one call. See the
[CPU pool guide](cpu.md) for examples, thresholds and fallback behavior.

## Scalar calls and batches

Use the default export as before. In a module without GPU callbacks,
eligible scalar signatures (`Bool`, `Nat`, `U32`, `F32`, no proof slots)
go straight into Wasm registers. `stock` always uses the original word
codec. Use it to compare results or diagnose a performance change.

For a sequence of independent calls, import `batch`. Each argument is
one column, and the result is a new typed array. This example uses
the [library rule](../examples/reserve/finance.bend) built by
[these commands](verify.md#use-the-same-rule-in-a-browser):

```js
import library, { batch, stock } from "./out/reserve/wasm/index.js";

library.after_two_months(120, 80, 40, 1); // 80
stock.after_two_months(120, 80, 40, 1);   // 80
const balances = batch.after_two_months(
  Float64Array.of(120, 120), Float64Array.of(80, 80),
  Float64Array.of(40, 25), Float64Array.of(1, 16),
); // Float64Array [80, 95]
```

| Scalar | Column type | Values |
| --- | --- | --- |
| `Bool` | `Uint8Array` | 0 or 1 |
| `U32` | `Uint32Array` | Unsigned 32-bit integers |
| `Nat` | `Float64Array` | Integers from 0 to `2^53 - 1` |
| `F32` | `Float32Array` | IEEE binary32, with the same NaN input policy as the scalar host |

Only nonempty first-order parameter lists of eligible scalars with a
scalar answer have a batch method. Check the generated `index.d.ts`;
omitted functions don't silently loop over JS calls. Columns must have
equal lengths. An empty batch returns an empty column. For nonempty input
the host copies the columns into a reusable workspace, calls the Wasm
batch kernel **once**, and copies the result out. The workspace does not
alias your returned array. A failed call returns no partial answers.
Typed array constructors convert values before the API sees them; check
raw input before constructing a column if wrapping would be a mistake.

For timings, see the [ABI benchmark](abi-benchmark.md). These paths
share generated code and are not independent correctness proofs.

## Values

They look as in the module that `bend file.bend -o file.mjs` writes, so you can change one import to
go from one to the other.

| Bend | JavaScript |
| --- | --- |
| a constructor, `Con{head, tail}` | `{$: "Con", head, tail}` |
| `Bool` | `true` or `false` |
| `Nat`, `U32`, `F32` | a number |
| `Char`, `String` | a string. Half a surrogate pair becomes U+FFFD |
| `Array` | an array of 1, 2, 4, 8, ... items. An answer with unequal halves throws a `RangeError` |
| a proof | `null` |

Three things differ from Bend's own module. A value of the wrong type throws a `TypeError`. An
`Array` is copied, so the caller's own stays as it was. And Bend stops at a `Nat` above 2^48-1, where
this goes on to 2^64-1 inside the module, and accepts and returns whole numbers up to 2^53-1 (throwing
a `TypeError` on a larger input and a `RangeError` on a larger answer).

## On a GPU

Bend's `f!(x)` asks for a GPU. The functions that you import run everything in WebAssembly. `gpu` has
the same functions, each with a promise, and there a call after `!` runs with WebGPU:

```python
def tree(+d: Nat, +i: U32) -> U32:
  match d:
    case 0n:
      U32.mul(i, i)
    case 1n+p:
      a b = tree(p, U32.mul(i, 2)) tree(p, U32.add(U32.mul(i, 2), 1))
      U32.add(a, b)

def squares(+d: Nat) -> U32:
  tree!(d, 0)
```

```js
import sum, { gpu, onGpu } from "./out/sum/wasm/index.js";

sum.squares(10);           // 357389824, in WebAssembly
await gpu.squares(10);     // 357389824, on the GPU

const seen = onGpu({ report: console.log });
await seen.squares(10);    // reports {call: "tree", where: "gpu", dispatches: 21}
```

The `!` has to be in a function that you call. One in `main` counts only there.

**`!` requests the GPU; it does not guarantee that the call runs there.** Check `report` to see
where the call ran. The module discards a failed GPU result and runs the call in WebAssembly if

* there is no WebGPU, the device is lost, or the GPU does not answer in time. In the last two cases the
  module gives up the device, computes the answer in WebAssembly, and opens a fresh device on the next
  call; see [Long runs and timeouts](#long-runs-and-timeouts). Right after a browser starts, Chrome on
  Linux can say once that there is no adapter; `gpu-host.js` asks a second time by itself. Modules
  imported into the same page share one device, and drop buffers that a later run does not need;
* it needs a host function, an order-dependent atomic (`Array.atomic.fadd`, `exch`, `cas`, or reading
  an atomic's old value), or a task frame larger than the 1,024-word lane stack. Array items must fit in
  one word and cannot contain arrays. For example, `Array<Nat>` and `Array<Array<U32>>` do not fit.
  The translator prints `NOT ON THE GPU` with the reason for calls it can rule out in advance;
* a `Nat` overflows `2^64 - 1`. The GPU uses two 32-bit words, low word first. WebAssembly also
  checks for overflow and throws if it cannot compute the result;
* the recursion, the tasks, the arrays, or recursive heap nodes need more room than a kernel has.
  Buffers grow automatically up to `maxBuffer` bytes (default 512 MiB, clamped to what the adapter
  allows), and a kernel remembers a size it needed for the next call;
* it computes with `F32` and you did not set `approximate: true`. If you opt in, the result may
  differ from WebAssembly; see [Floating point](#floating-point-approximate-true);
* two tasks use one item of an array, and one of them writes it. See below.

The GPU can handle lists, trees, strings, mutually recursive types, arrays of recursive values,
dependent unions and known closures. Each recursive value travels as a one-word index into the
GPU heap. Constructors without payloads, such as `Nil{}`, need no heap space. A host function
passed in place of a known closure still causes a fallback.

Each `a b = f(x) g(y)` makes two tasks, until there are 16,384. From there on each task runs its calls one
after the other. So a call that splits its work evenly gains the most.

A function can have more than one `!`. When it comes to one, it stops, and starts again from the beginning
once the answer is there. Bend's functions are pure, so this changes nothing but the time.

### A list sum that crosses 32 bits

Save this as `sum_list.bend`:

```python
import Base

def total(xs: List<&2, Nat>, acc: Nat) -> Nat:
  match xs:
    case Nil{}: acc
    case x <> rest: total(rest, Nat.add(acc, x))

def sum_list(xs: List<&2, Nat>) -> Nat:
  total!(xs, 0n)

def keep(a: Array<Nat>) -> Array<Nat>:
  a

def copy_array(a: Array<Nat>) -> Array<Nat>:
  keep!(a)
```

```sh
bun src/cli.ts --structural --wasm --kernel sum_list.bend --out out/sum_list
```

The translator should report `NOT ON THE GPU` for `keep`, not `total`. A list node has room
for both words of a `Nat`. An array slot has room for just one. In a JavaScript module served
alongside `out/`, compare the two calls:

```js
import wasm, { onGpu } from "./out/sum_list/wasm/index.js";

const values = [4294967295, 2];
const xs = values.reduceRight((tail, head) => ({ $: "Con", head, tail }), { $: "Nil" });
const run = onGpu({ report: console.log });
console.log(wasm.sum_list(xs), await run.sum_list(xs)); // 4294967297 4294967297
console.log(await run.copy_array(values));              // [4294967295, 2]
```

Look for `where: "gpu"` on `total` or a reason for falling back. `keep` should report
`where: "wasm"` because its items are wider than one word. Equal answers alone do not show
that the GPU ran. To check just the two translation decisions without a browser or GPU:

```sh
bun test ./src/gpu.test.ts --timeout 5000 -t "both words in a list"
```

### Arrays that tasks share

`Array.fork` gives two tasks the same array. In WebAssembly the first runs before the second. On a GPU nobody
knows which is first, so a kernel accepts only what does not depend on it: tasks that write different
items, tasks that only read, and `Array.atomic.add`, `min`, `max`, `and`, `or` and `xor` if nobody uses the
old value that they return. It keeps a note for each item of who used it, and stops when two tasks
collide. It can stop for a program that is right. It does not take one that is wrong.

### Long runs and timeouts

A single GPU dispatch that holds the card for seconds can make the driver kill the context and leave the
page waiting forever. Kernels avoid long dispatches and bound every wait:

* **Pause and resume.** Each lane has a step budget for the current dispatch. When the budget runs out, the
  lane puts its stack aside into the node buffer, marks itself as paused, and goes on in the next dispatch
  with the same answer — across forks, joins, tail loops and shared arrays. A task that pauses several times
  reuses its yield node instead of growing the node buffer without bound.
* **Adaptive step budget.** Fast and slow GPUs differ by a factor of a hundred, so a fixed step count is not
  enough. The host starts with a small budget (`262,144` in 16-lane-step units: `262,144` steps per lane up
  to 16 lanes, down to `256` at 16,384 lanes) and adjusts it after each yielding submit toward a ceiling of
  250 ms per dispatch (`dispatchMs`, default `250`). It remembers the budget calibrated at the peak lane
  count for the next call to the same kernel. Short calls that finish inside the budget add no dispatches.
* **Every call ends.** Each submit, shader compile (60 s ceiling) and device open (10 s ceiling) runs under
  a watchdog. For dispatches, the limit starts at `max(200 ms, 20 * dispatchMs)` (5 s by default) and grows
  to `8 *` the recent or expected submit time, so a slow machine keeps its answer. The watchdog counts awake
  time in ticks of at most 250 ms, discounts large clock jumps from computer sleep, and counts slowly while
  `document.hidden` is true so sleeping or backgrounding a tab does not cause a false timeout. If the GPU
  still does not answer in time, the host drops and destroys the device, falls back to WebAssembly with the
  reason `"the GPU did not answer in time"`, and opens a fresh device on the next call.
* **Cancelling a call.** Pass an `AbortSignal` to stop a GPU call you no longer want:

  ```js
  const ac = new AbortController();
  const pending = onGpu({ signal: ac.signal }).squares(16);
  ac.abort(); // rejects with AbortError; does not fall back to WebAssembly
  ```

  Cancellation rejects with `signal.reason` (or `AbortError`), stops submitting further dispatches, and keeps
  the shared GPU device open for later calls. Once a call has fallen back to synchronous WebAssembly, the
  signal cannot interrupt it.

Earlier measurements in headless Chrome on SwiftShader (`google` / `swiftshader`, `isFallbackAdapter: true`),
before the change to two-word `Nat`:

* **`queens(15, 15, 4000)`:** longest submit dropped from 4,500 ms to 205 ms, and total time from
  4,527.6 ms (29 dispatches) to 2,013.1 ms (42 dispatches).
* **`gameoflife(10, 32)`:** longest submit dropped from 2,654 ms to 191 ms, with total time at 3,259.5 ms
  (38 dispatches) vs 3,305.2 ms (21 dispatches) before.
* **`raytrace(6, 80)`:** longest submit dropped from 803 ms to 329 ms, with total time at 865.1 ms
  (33 dispatches) vs 849.7 ms (29 dispatches) before.
* **Short runs:** `bfs(10)` (21 dispatches), `editdist(6)` (13), `histogram(14, 6, 4)` (145),
  `histogram(16, 8, 8)` (385), `mandelbrot(8, 51)` (45), `nbody(10, 300)` (21), `queens(13, 13, 2000)`
  (27), `terrain(8, 5)` (17) and `stencil3d` (33) kept the same dispatch counts.

### Floating point (`approximate: true`)

Without `approximate: true`, any kernel that computes with `F32` runs in WebAssembly and gives Bend's exact
answer. `F32.bits` and the translator's private operation for constructing an `F32` from bits do
not need this option. They preserve non-NaN bits and map every NaN to `0x7fc00000`.

With `approximate: true`, kernels that use `+`, `-`, `*`, `/`, `sqrt`, `neg`, `abs`, `floor`, `ceil`,
`trunc`, comparisons, `F32.to_u32`, `U32.to_f32`, `F32.from_nat`, and elementary functions (`exp`,
`log`, `log2`, `log10`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `sinh`, `cosh`, `tanh`, `atan2`,
`pow`, `mod`) run on the GPU.

What a caller can rely on with `approximate: true`:

* **Normal numbers.** `+`, `-`, `*`, `/`, `sqrt`, `neg`, `abs`, `floor`, `ceil`, `trunc`, comparisons and
  integer conversions round normal values (magnitudes from `2^-126` up) to nearest even, as Bend does.
  WGSL permits up to 2.5 ULP on `/` and `sqrt`, and gives `fma(a, b, c)` only the accuracy of `a * b + c`,
  so a driver may round `fma` twice (as SwiftShader on x86-64 does). Each kernel checks at run time from
  uniform inputs whether `fma` rounds once: where it does, it refines `/` and `sqrt` with Markstein FMA
  steps in the middle range and integer remainder correction outside it; where it does not, it uses the
  integer path for every input.
* **No unintended contraction and one NaN.** Separate helpers for `*` and `+` keep `(a * b) + c` from
  contracting to one FMA, every `NaN` becomes `0x7fc00000`, and `0.0 / subnormal` returns signed `0.0`
  rather than `NaN`.

What a caller cannot rely on with `approximate: true`:

* **Subnormal numbers** (`0 < |x| < 2^-126`). WGSL permits a GPU to flush subnormal inputs and results to
  zero (FTZ). On Apple M5 Max Metal (`apple` / `metal-3`), NVIDIA GB10 (`nvidia`), NVIDIA RTX 5090
  (`nvidia` / `blackwell`) and SwiftShader on x86-64 (`google` / `swiftshader`), `+`, `-`, `*`, `/`,
  `sqrt` and comparisons flush subnormals to `0.0` (so `0.0 == 2^-149` is `true`). On Apple Metal and
  SwiftShader on x86-64, `ceil` flushes subnormals to `0.0` as well (so `ceil(2^-149)` becomes `0.0`
  instead of `1.0`).
* **Elementary functions.** The kernel handles special cases such as `log(0)` and negative bases
  in `pow`, but the last digits can differ from WebAssembly. This can change a later comparison.
* **Untested GPU drivers.** AMD, Intel and phones were not tried. WGSL permits looser float rounding than
  IEEE 754. For bit-exact results, including subnormals and elementary functions, omit `approximate: true`.

Earlier tests of division and square root on NVIDIA RTX 5090 (both the FMA fast path and the forced integer path) and on SwiftShader on
x86-64 (automatic integer path): **0 differences** across all 16,777,216 normal `sqrt` mantissas, all
8,388,608 normal `1 / x` reciprocals, 8,280,398 random normal `/` pairs (4,139,950 on SwiftShader),
2,000,000 closest-to-midpoint `/` pairs (1,000,000 on SwiftShader), and 1,048,576 extreme-exponent `sqrt`
values, plus 0 normal-number differences in `stress-f32.ts` on both. `nbody` (`2215450620` small,
`3516450380` big) and `raytrace` (`402971` small, `1924309504` big) match Bend's C bit-for-bit.

### Checking the adapter

Headless Chromium on Linux falls back to SwiftShader without a warning unless the Vulkan flags are set. To
see which adapter a page actually opened (asking twice, as `gpu-host.js` does, because a freshly started
browser on Linux can answer `null` once before finding the card):

```js
const adapter = (await navigator.gpu.requestAdapter()) ?? (await navigator.gpu.requestAdapter());
console.log(adapter?.info.vendor, adapter?.info.architecture, adapter?.info.isFallbackAdapter);
```

A real GPU has `isFallbackAdapter: false` and a hardware vendor such as `"apple"` or `"nvidia"`.
SwiftShader reports `vendor: "google"`, `architecture: "swiftshader"`, `isFallbackAdapter: true`. See
[On a real GPU](verification.md#on-a-real-gpu) for the Chrome flags on Linux and macOS.

### What was measured where

These results predate the recursive heap and two-word `Nat`. All runs below matched Bend's C and WebAssembly answers (`different=0` on all 68 programs in Bend's
repository with `!`: 21 on GPU, 3 on GPU with `approximate: true`, 37 in WebAssembly, 7 not compared; 0
normal-number differences in `stress-f32.ts`). AMD, Intel and phones were not tried.

| Adapter (`vendor` / `architecture`) | OS | Big benchmarks (median ms, GPU) | Notes |
| --- | --- | --- | --- |
| Apple M5 Max (`apple` / `metal-3`) | macOS ARM64 | `mandelbrot` 19.0 (Wasm 4,504), `nbody` 49.5 (Wasm 4,295), `raytrace` 2,086 (Wasm 6,575), `gameoflife` 2,484 (Wasm 6,281) | `verify:gpu`, 68 programs, `stress-gpu`, `stress-f32` |
| NVIDIA GB10 (`nvidia`) | Linux ARM64 | `bfs` 926, `editdist` 739, `gameoflife` 1,079, `histogram` 5,532, `mandelbrot` 38.5 | `verify:gpu`, 68 programs, `stress-gpu`, `stress-f32` (`queens` big skipped after driver reset) |
| NVIDIA RTX 5090 (`nvidia` / `blackwell`) | Linux x86-64 | `bfs` 329, `editdist` 276, `gameoflife` 710, `histogram` 4,719, `mandelbrot` 25.0, `terrain` 344, `nbody` 51.9, `raytrace` 1,630 | `verify:gpu`, 68 programs, `stress-gpu`, `stress-f32`, exhaustive F32 sweeps, 49/49 benchmark sizes on one page |
| SwiftShader (`google` / `swiftshader`, fallback) | Linux x86-64 | — (CPU emulation) | `verify:gpu`, 68 programs, `stress-gpu`, `stress-f32`, exhaustive F32 sweeps (`fma` rounds twice -> integer path) |

### When a GPU helps

A GPU helps most when a kernel splits evenly into thousands of tasks that spend their time in flat
arithmetic (`U32` or `F32`) across a small number of dispatches.

Lists, trees and strings can cost more to move than to process. Nodes with fields take space in
the shared heap. Following pointers scatters reads, and lanes can take different branches at each
node. A small list sum like the example above checks the data format, not speed.

The original recursive GPU prototype reported these results for five Bend benchmarks on an Apple M5 Max
(`apple` / `metal-3` in headless
Chrome WebGPU, WebAssembly in Chrome V8, and Bend 2.0.41 compiled with `clang` on one CPU thread, warm
median of 5 runs after 1 warm-up; every answer matches bit-for-bit):

| Program | Shape of work | Metal GPU | WebAssembly (V8) | Bend (1 thread) | GPU vs Wasm | GPU vs 1T Bend |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `mandelbrot` (`18, 51`) | 262,144 pixels, flat math, 0 heap nodes (57 dispatches) | 20.0 ms | 4,456.0 ms | 4,337.5 ms | 223× faster | 217× faster |
| `nbody` (`17, 300`, `approx`) | 131,072 bodies × 300 F32 steps, 0 heap nodes (29 dispatches) | 50.4 ms | 4,506.2 ms | 4,433.0 ms | 89× faster | 88× faster |
| `symreg` (`size=14, pts=64`) | 16,384 `Expr` ASTs evaluated over 64 points (29 dispatches) | 267.0 ms | 586.1 ms | 101.1 ms | 2.2× faster | 2.6× slower |
| `tree-bitonic` (`d=14`) | 16,384-leaf `Tree` bitonic sort, small nodes (1,150 dispatches) | 67.2 ms | 36.8 ms | 9.7 ms | 1.8× slower | 6.9× slower |
| `tree-radix` (`d=14`) | 16,384-key 24-bit `Trie` + `Arr` merge (547 dispatches) | 48.0 ms | 21.3 ms | 11.3 ms | 2.3× slower | 4.2× slower |

In those runs `symreg` beat WebAssembly but not native Bend. Both tree sorts took longer on the
GPU than on either CPU implementation. Measure your workload and check `report` before comparing
times. The table is not a measurement of the current build.

## What is left out

The output names each function that JavaScript cannot call, with the reason: it takes or returns a
function, runs in `IO`, needs a handle such as a `File`, or has a type that depends on a value.
Imported and generic definitions are not exported either. Call them from a function in your file.

## When a call stops

The function throws an `Error`, and its `cause` is what WebAssembly said. The next call starts with a
fresh module.

* **A number is too large.** Rattle asks each caller to prove that a sum fits. Here nobody does, so
  the module checks each sum and product, and stops instead of giving a wrong answer.
* **The recursion is too deep.** The engine sets the limit. The `join` of [lists](../examples/lists/kernel.bend)
  took about 12,000 items in Chrome 159 and Node 26, and 32,000 in Bun 1.4. A list may be longer than that,
  if your function does not recurse on it that deeply.

## What this does not prove

Laws with a proof in Bend hold for your Bend program, and with `--read-back` for the definitions in
`specs/`. **No proof reaches the WebAssembly.** Rattle proves things about x86-64 code, and `rustc`
makes this module from the same functions without their contracts. For it we have tests:

```sh
bun run verify:wasm
```

This builds the [778 small modules](verification.md#reference-results) as WebAssembly and compares
24,571 answers with Bend. Of these modules, 586 go through `index.js`. The other 192 print their answers
from inside, mostly because JavaScript cannot call them.

**No theorem covers the generated WGSL or the result returned by a GPU.** `bun run
verify:gpu` runs them in Chrome, with a GPU that Chrome computes on the CPU, and compares each answer with
WebAssembly. So it says nothing about speed, or about the driver of a real GPU.

## Speed

An `Array` is one block of memory here, not the tree that Rattle proves things about. Writing and reading
back 65,536 items took 0.4 ms in Bun 1.4 and Node 26 on an Apple M4, and 75 ms when it was a tree. An array
still crosses from JavaScript item by item. There is one thread. A function that calls itself in tail
position becomes a loop in WebAssembly, so deep tail recursion does not grow the stack.
