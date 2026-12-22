# bend2rattle

Translate the full [Bend 2](https://github.com/bendlang/bend) language into
[Rattle](https://github.com/anthropics/rattle) code and AnTT specifications.
Give the translator a Bend module and, if you have them, laws with their proofs.
You get a Rattle library: ordinary functions, a contract for each that says what
it computes, the proofs, and a manifest that maps each law to its target.

[`--structural`](docs/structural.md) mode takes every form in the syntax
reference of `bend guide` and every definition in Base. The
[coverage list](docs/coverage.md) has a measured result for each. The mode also
translates 1,372 of the 1,388 programs in Bend's own repository that have
something to run. The [other 16](docs/official.md#not-translated) cannot be shown
to end, or need endlessly many types.

The [Bend emission core](boot/backend.bend) can regenerate its own Rattle
functions, eight named contracts and AnTT definitions from flat instructions.
The TypeScript frontend uses the Bend checker, specializes callbacks and
prepares those instructions. During bootstrap, Bend checks that each of the
seven runtime functions agrees with its first-order IR projection. The
[bootstrap notes](docs/BOOTSTRAP.md) distinguish a byte-for-byte fixed point
from a proof of semantic preservation. A second [compiler written in Bend](boot/source/compiler.bend)
reads its own `.bend` source, compiles the emission core and reproduces
the same outputs through a separate path.

## Run locally

Use Bun 1.4.4, Bash, `tar`, `rustc` with edition 2021 support, `timeout`,
`realpath`, and the usual Unix text tools. Run from the repository root.
Setup downloads the pinned Bend sources on a cold cache. Check the
[compiler lock](bend-compiler.lock.json) before trusting them.

```sh
bun install --frozen-lockfile
bun run setup
bun run check
bun run verify:local
```

To run just the bootstrap after setup, use `bun run bootstrap`.
Look for `FIXED_POINT stage0=stage1`, `FIXED_POINT stage0=stage2` and
`SOURCE_CROSS_MATCH kernel.rt+Lib.antt` and `SOURCE_BOOTSTRAP PASS`. Inspect the files under the
printed `Artifacts:` directories. Local verification uses Rust projections;
it does **not** check Rattle contracts.

## Any Bend program

Use [`--structural`](docs/structural.md) for ordinary Bend code. It gives every
type a target datatype and translates Base from its own source, so lists,
strings, maps, generic functions and `U32` work together. [Coverage](docs/coverage.md)
lists every syntax form and Base definition with the measured result.
[Bend's own programs](docs/official.md) does the same for every program in
Bend's repository.

## Read a translation back

| Question | Who checks it? |
| --- | --- |
| Does the generated function end and meet its AnTT definition under its precondition? | Rattle, through `def_eq` |
| Do those equations hold for the original functions? | Bend checks the laws in `roundtrip/Back.bend` |
| Do the proofs also pass the kernel proved in Lean? | BendTT, with `--verdict` |

Run `bun scripts/readback.ts --sample --mutate` for a small set of programs
and negative controls. [The round trip](docs/roundtrip.md) shows one law
and explains what you still have to trust.

## Laws you can read

Start with [`examples/checkin/LAWS.bend`](examples/checkin/LAWS.bend): 31
annotated promises about a reminder that asks two people, three times a day,
to say they are safe. A language model reads their messages; the laws limit
what its answer can do. A clear report counts, for one slot on one day. Doubt
never cancels a reminder. Nobody answers for somebody else, with one named exception.

```sh
bash scripts/checkin.sh
```

The script proves the laws, translates them, compares 51,508 decisions and
checks that eight plausible mistakes are each rejected by the law that names
them. The laws do not say that the model reads a message correctly.

By default each law becomes a contract, on the function it is about or on a
small one made for it. Add `--laws-module` to get them all in one Rattle file,
`src/laws.rt`, with the comments and order of `LAWS.bend`:

```rust
// The exception: the helper may vouch for the first person only.
#[total]
pub fn helper_cannot_answer_for_second()
    ensures {
        (reading : Reading) → (sent minute : ℕ) → (slot : Slot) → (today now : ℕ) →
        counts reading ByHelper Second sent minute slot today now ≡ false
    }
{}
```

These laws speak about `specs/`. The `def_eq` contract on each kernel function
ties the running code to them. Callers no longer see the laws on the functions
themselves.

## Higher-order programs

For example, the [higher-order fixture](examples/higher/kernel.bend)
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
`foldl`, `foldr`, `any` and `all`. See [verification](docs/verification.md)
for the tests and the boundaries of the proof.

## Choose the translation boundary

The default compiler specializes closed higher-order calls. The following
opt-in modes change the target ABI. Pick one per compilation. The commands
below build and exercise complete examples after setup.

| Mode | Example | What to inspect |
| --- | --- | --- |
| [Recursive trees](docs/recursive.md) `--recursive` | `bash scripts/recursive.sh` | Recursive enums, owned subtrees, node counts and structural descent |
| [Runtime closures](docs/closures.md) `--closures` | `bash scripts/closures.sh` | Move-only environment tags, `apply` dispatch and external `fn` arguments with per-call checks |
| [Dependent boundaries](docs/dependent.md) `--dependent` | `bash scripts/dependent.sh` | Length-indexed vectors, bounded indices, dependent pairs and checked alternatives to a reference function |
| [Independent checker](docs/certificates.md) | `bash scripts/certificates.sh` | Reconstruct scalar obligations from the target and recheck them against the original source |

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

## Translate a module

```sh
bun src/cli.ts --compiler-lock bend-compiler.lock.json \
  --kernel examples/probe.bend --crate-name probe --out out/probe
```

Start with a fresh output directory. Repeat with `--check` to compare each
expected file with the bytes on disk. That check does not remove or detect
unrelated files. Read `out/probe/src/kernel.rt`, `out/probe/specs/Lib.antt`
and `out/probe/bend2rattle.manifest.json` together.

For `String.starts_with(s, p)`, either `String` operand can be a parameter
or a literal. Run `bash scripts/prefix.sh --rust` to check the
[prefix example](examples/prefix/kernel.bend) against pinned Bend, including
Unicode, newlines and embedded NULs. See [proof scope](docs/verification.md#string-prefixes).

For a binary with 98 source laws, run:

```sh
bun src/cli.ts --compiler-lock bend-compiler.lock.json \
  --kernel examples/press/press_kernel.bend \
  --laws examples/press/LAWS.bend --proof examples/press/PROOF.bend \
  --wire examples/press/wire.rt --crate-name press_gen --out out/press_gen
```

The [press example](examples/press) decides when to accept, repair or
reject work. It uses synthetic inputs and performs no delivery. The local
suite compares 60,438 answers with the Bend-generated JavaScript runtime.
For the separate Linux proof path, see [Rattle verification](docs/BOOTSTRAP.md#rattle-verification).

## Limits

* Rattle proves that every function ends. So `--structural` refuses one that it
  cannot show to end, even with `@unsafe`, and a generic function that calls
  itself at ever larger types.
* The result runs on one CPU thread. A parallel call, or one for the GPU with
  `!`, becomes an ordinary call. Programs that share an array run in a
  [fixed order](docs/structural.md#shared-arrays).
* [Some answers can differ](docs/structural.md#where-the-two-can-differ), such as
  the last digit of `F32.sin`.
* Without `--structural`, the default frontend supports selected operations on `Bool`, `Nat`, strings,
  lists, options and nonrecursive data types, plus selected structural
  recursion. See [the probe](examples/probe.bend) for examples. The target
  ABI in that mode is first order. The extensions above do not cover
  mutually recursive types, unrestricted dynamic environments, arbitrary
  indexed inductive families, or general universe polymorphism.
* Treat inputs as trusted source code. The compiler lock selects executable
  code. `--wire` adds handwritten target code. Use an isolated build directory.
* `--allow-unproved-laws` permits open law headers for exploration in
  the default mode. A manifest
  with `bend_proof_verified: true` records a Bend check, not a Rattle verdict.
* The target uses `u64` and UTF-8 bytes. The example wire accepts natural
  numbers up to `2^53 - 1`. That input bound alone does not establish that
  intermediate arithmetic fits or that subtraction is safe.

## License

[CC0 1.0 Universal](LICENSE) for the original project code. See [NOTICE](NOTICE)
for external tools and the generated Bend runtime.
