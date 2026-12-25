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
| `index.wasm` | The compiled module. It imports nothing |
| `host.js` | Turns JavaScript values into words for the module, and back |
| `kernel.rs`, `lib.rs` | The Rust that `index.wasm` is made of |

Serve `index.js`, `index.wasm` and `host.js` together. `--check` compares all but `index.wasm`, because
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

An array is a tree here and there is one thread, so this is not the way to run a large grid every
frame.
