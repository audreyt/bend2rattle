# Other modes

Use [`--structural`](structural.md) for ordinary Bend code. The modes on this
page are smaller and older. Each covers a part of the language, and gives code that
borrows strings and lists, keeps closures at run time, or checks an answer from
outside.

## Translate a module

```sh
bun src/cli.ts --compiler-lock bend-compiler.lock.json \
  --kernel examples/probe.bend --crate-name probe --out out/probe
```

Writing to `--out` records every generated file and its SHA-256 digest under
`generated_files` in `bend2rattle.manifest.json`, stages new files before
swapping them in (rolling back on error), and removes only unmodified stale
files that an earlier run wrote (or the exact known files of a 0.1.0 run when
its manifest is present). It never removes directories, symlinks, or your own
files in `--out` (even inside `src/` or `proofs/`), keeps modified stale files
with a `KEPT` message, and refuses to overwrite a file that you changed or did
not generate with bend2rattle. If `--crate-name` is omitted, it is derived from
the `--kernel` filename. Repeat with `--check` to compare each expected file
with the bytes on disk; `--check` writes nothing and does not detect unrelated
files. Read `out/probe/src/kernel.rt`, `out/probe/specs/Lib.antt` and
`out/probe/bend2rattle.manifest.json` together.

The same holds for a [WebAssembly module](wasm.md#if-you-change-indexwasm),
except that `--check` does not compare its bytes. The files that you pass with
`--kernel`, `--laws`, `--proof` and `--wire` always stay, even if `--out`
reaches them through a link. [A Bend program](BOOTSTRAP.md#files-that-are-already-under---out)
with nine proved laws decides which files a build may replace or remove.

For `String.starts_with(s, p)`, either `String` operand can be a parameter
or a literal. Run `bash scripts/prefix.sh --rust` to check the
[prefix example](../examples/prefix/kernel.bend) against pinned Bend, including
Unicode, newlines and embedded NULs. See [proof scope](verification.md#string-prefixes).

For a binary with 98 source laws, run:

```sh
bun src/cli.ts --compiler-lock bend-compiler.lock.json \
  --kernel examples/press/press_kernel.bend \
  --laws examples/press/LAWS.bend --proof examples/press/PROOF.bend \
  --wire examples/press/wire.rt --crate-name press_gen --out out/press_gen
```

The [press example](../examples/press) decides when to accept, repair or
reject work. It uses synthetic inputs and performs no delivery. The local
suite compares 60,438 answers with the Bend-generated JavaScript runtime.
For the separate Linux proof path, see [Rattle verification](BOOTSTRAP.md#rattle-verification).

## Higher-order programs

For example, the [higher-order fixture](../examples/higher/kernel.bend)
passes a function that itself accepts a function:

```python
def via(h: (Bool -> Bool) -> Bool -> Bool, f: Bool -> Bool, x: Bool) -> Bool:
  h(f, x)

def nested(x: Bool, y: Bool) -> Bool:
  op = compose(Bool.not, conditioned(x))
  via(apply_once, op, y)
```

Run `bash scripts/higher.sh`. In the printed directory, compare
`higher/src/kernel.rt` with `higher/validation/equivalence.bend`.
For `nested`, the compiler resolves the callback chain to `!(x && y)`.
For a choice that depends on input, it keeps the choice at runtime.
The fixture also exercises user templates and `List.map`, `filter`,
`foldl`, `foldr`, `any` and `all`. See [verification](verification.md)
for the tests and the boundaries of the proof.

## Choose the translation boundary

The default compiler specializes closed higher-order calls. The following
opt-in modes change the target ABI. Pick one per compilation. The commands
below build and exercise complete examples after setup.

| Mode | Example | What to inspect |
| --- | --- | --- |
| [Recursive trees](recursive.md) `--recursive` | `bash scripts/recursive.sh` | Recursive enums, owned subtrees, node counts and structural descent |
| [Runtime closures](closures.md) `--closures` | `bash scripts/closures.sh` | Move-only environment tags, `apply` dispatch and external `fn` arguments with per-call checks |
| [Dependent boundaries](dependent.md) `--dependent` | `bash scripts/dependent.sh` | Length-indexed vectors, bounded indices, dependent pairs and checked alternatives to a reference function |
| [Independent checker](certificates.md) | `bash scripts/certificates.sh` | Reconstruct scalar obligations from the target and recheck them against the original source |

For example, generate an interface for a foreign implementation of
`lookup(n, Vector<n>, Fin<n>)`:

```sh
bun src/cli.ts --dependent --implementation lookup \
  --compiler-lock bend-compiler.lock.json \
  --kernel examples/dependent/kernel.bend --crate-name dependent \
  --out out/dependent
```

The wrapper rejects invalid inputs before calling the pointer. It checks
the answer against the translated reference on every call. This costs a
reference evaluation and does not establish purity or termination.

## Limits of the default mode

* It supports selected operations on `Bool`, `Nat`, strings, lists, options and
  nonrecursive data types, and selected structural recursion. See
  [the probe](../examples/probe.bend). Its target ABI is first order.
* The modes in the table above do not cover mutually recursive types, unrestricted
  dynamic environments, arbitrary indexed inductive families, or general universe
  polymorphism.
* `--allow-unproved-laws` permits open law headers for exploration. A manifest with
  `bend_proof_verified: true` records a Bend check, not a Rattle verdict.
* `--closures` and `--dependent` do not translate `--laws`; use
  `--structural --laws LAWS.bend` to translate laws.
* `--wire` adds handwritten target code. The example wire accepts natural numbers up
  to `2^53 - 1`. That input bound alone does not establish that intermediate
  addition or multiplication fits in `u64` (`Nat.sub` saturates at `0`).
