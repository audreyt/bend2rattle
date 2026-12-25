# WebAssembly

With `--wasm`, the translator also writes a WebAssembly module that a web page, Node or Bun can
import. You need [Rust](https://rustup.rs) with one more target:

```sh
rustup target add wasm32-unknown-unknown
bend2rattle --structural --wasm --kernel examples/lists/kernel.bend --crate-name lists --out out/lists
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
| `host.js` | Turns JavaScript values into words for the module, and back |
| `kernel.rs`, `lib.rs` | The Rust that `index.wasm` is made of |
| `gpu.js`, `gpu-host.js`, `kernels.js` | Only if your program has a `!`: [what runs on a GPU](#on-a-gpu) |

Serve the `.js` files and `index.wasm` together. `--check` compares all but `index.wasm`, because
another version of `rustc` gives other bytes. Set `RUSTC` to use a compiler that is not on your path.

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
this goes on to 2^64 inside the module, and to 2^53 in what it returns.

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

**The answer is the same, or the call runs in WebAssembly.** A GPU does less than Bend, so each kernel
looks for what it cannot do, throws its answer away, and `report` says why. That happens if

* there is no WebGPU, or the device is lost;
* a type has no fixed size, such as a list or a tree, or a value is a function. The translator knows this
  beforehand, and prints `NOT ON THE GPU` with the reason;
* a `Nat` goes above 2^32-1. WGSL has no larger numbers;
* the recursion, the tasks or the arrays need more room than a kernel has. Buffers grow automatically up
  to `maxBuffer` bytes (default 512 MiB, clamped to what the adapter allows), and a kernel remembers a size
  it needed for the next call;
* it computes with `F32`. Without `approximate: true` those calls stay in WebAssembly and give Bend's
  exact answer. With `approximate: true` they run on the GPU; see [Floating point](#floating-point-approximate-true)
  for what matches Bend there and what may still differ;
* two tasks use one item of an array, and one of them writes it. See below.

Each `a b = f(x) g(y)` makes two tasks, until there are 16,384. From there on each task runs its calls one
after the other. So a call that splits its work evenly gains the most.

A function can have more than one `!`. When it comes to one, it stops, and starts again from the beginning
once the answer is there. Bend's functions are pure, so this changes nothing but the time.

### Arrays that tasks share

`Array.fork` gives two tasks the same array. In WebAssembly the first runs before the second. On a GPU nobody
knows which is first, so a kernel accepts only what does not depend on it: tasks that write different
items, tasks that only read, and `Array.atomic.add`, `min`, `max`, `and`, `or` and `xor` if nobody uses the
old value that they return. It keeps a note for each item of who used it, and stops when two tasks
collide. It can stop for a program that is right. It does not take one that is wrong.

### Floating point (`approximate: true`)

Without `approximate: true`, any kernel that computes with `F32` runs in WebAssembly and gives Bend's exact
answer. Only `F32.bits` and `F32.of_bits` run on the GPU without it, because they move bits without rounding.

With `approximate: true`, kernels that use `+`, `-`, `*`, `/`, `sqrt`, `neg`, `abs`, `floor`, `ceil`,
`trunc`, comparisons, `F32.to_u32`, `U32.to_f32` and `F32.from_nat` run on the GPU. Elementary functions
such as `F32.sin` still run in WebAssembly.

What a caller can rely on with `approximate: true`:

* **Normal numbers.** `+`, `-`, `*`, `/`, `sqrt`, `neg`, `abs`, `floor`, `ceil`, `trunc`, comparisons and
  integer conversions round normal values (magnitudes from `2^-126` up) to nearest even, as Bend does.
  WGSL permits up to 2.5 ULP on `/` and `sqrt`, so the kernel refines them with Markstein FMA steps in the
  middle range and integer remainder correction at extreme exponents.
* **No unintended contraction and one NaN.** Separate helpers for `*` and `+` keep `(a * b) + c` from
  contracting to one FMA, every `NaN` becomes `0x7fc00000`, and `0.0 / subnormal` returns signed `0.0`
  rather than `NaN`.

What a caller cannot rely on with `approximate: true`:

* **Subnormal numbers** (`0 < |x| < 2^-126`). WGSL permits a GPU to flush subnormal inputs and results to
  zero (FTZ). On Apple M5 Max Metal (`apple` / `metal-3`), `+`, `-`, `*`, `ceil`, `sqrt` and comparisons
  flush subnormals to `0.0` (so `ceil(2^-149)` becomes `0.0` instead of `1.0`, and `0.0 == 2^-149` is
  `true`). Subnormal quotients from `/` flush to signed `0.0` as well.
* **Other GPU drivers.** WGSL leaves float rounding looser than IEEE 754; if bit-exact answers on every
  input including subnormals are required, omit `approximate: true`.

Measured on Apple M5 Max Metal (`apple` / `metal-3`, `isFallbackAdapter: false`):

* **Before refinement:** hardware `/` differed on 47/200 normal pairs (up to 1 ULP), `sqrt` differed on
  57/200 normal inputs (up to 2 ULP), `0.0 / 2^-149` gave `NaN`, and `nbody` (`3607980630` vs Bend's
  `2215450620`) and `raytrace` (`402979` vs `402971`) diverged.
* **After refinement:** 0 differences across all 16,777,216 normal `f32` `sqrt` mantissas, all 8,388,608
  normal `1 / x` reciprocals, 702,364 closest-to-midpoint normal `/` pairs, and `stress-f32.ts` normal
  sweeps. `nbody` (`2215450620` small, `3516450380` big) and `raytrace` (`402971` small, `1924309504` big)
  match Bend bit-for-bit, with `nbody` big at 49.4 ms vs 44.2 ms before (+11.8%).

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

The kernels for a GPU are WGSL that this translator writes, and no proof covers them either. `bun run
verify:gpu` runs them in Chrome, with a GPU that Chrome computes on the CPU, and compares each answer with
WebAssembly. So it says nothing about speed, or about the driver of a real GPU.

## Speed

An `Array` is one block of memory here, not the tree that Rattle proves things about. Writing and reading
back 65,536 items took 0.4 ms in Bun 1.4 and Node 26 on an Apple M4, and 75 ms when it was a tree. An array
still crosses from JavaScript item by item. There is one thread. A function that calls itself last is not
always a loop, so 65,536 such calls in a row can be too deep. Split them in two levels of 256.
