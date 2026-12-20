# bend2rattle

Translate a subset of [Bend 2](https://github.com/bendlang/bend), including
closed higher-order programs,
into [Rattle](https://github.com/anthropics/rattle) source and AnTT
specifications. Give the translator a Bend module and, optionally, a set of
laws and their proofs. Inspect the generated functions, their contracts and
the manifest that maps each law to its target.

The [Bend emission core](boot/backend.bend) can regenerate its own Rattle
functions, eight named contracts and AnTT definitions from flat instructions.
The TypeScript frontend uses the Bend checker, specializes callbacks and
prepares those instructions. During bootstrap, Bend checks that each of the
seven runtime functions agrees with its first-order IR projection. The
[bootstrap notes](docs/BOOTSTRAP.md) distinguish a byte-for-byte fixed point
from a proof of semantic preservation.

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
`CHALLENGE stages=2 contracts=2 answers=8`. Inspect the files under the
printed `Artifacts:` directories. Local verification uses Rust projections;
it does **not** check Rattle contracts.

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

## Translate a module

```sh
bun src/cli.ts --compiler-lock bend-compiler.lock.json \
  --kernel examples/probe.bend --crate-name probe --out out/probe
```

Start with a fresh output directory. Repeat with `--check` to compare each
expected file with the bytes on disk. That check does not remove or detect
unrelated files. Read `out/probe/src/kernel.rt`, `out/probe/specs/Lib.antt`
and `out/probe/bend2rattle.manifest.json` together.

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

* The frontend supports selected operations on `Bool`, `Nat`, strings,
  lists, options and nonrecursive data types, plus selected structural
  recursion. See [the probe](examples/probe.bend) for examples. The target
  ABI is first order. Close callback arguments inside the module; a caller
  cannot pass an arbitrary external closure. Recursive user data types,
  general dependent types and arbitrary template specializations remain
  outside the supported subset.
* Treat inputs as trusted source code. The compiler lock selects executable
  code. `--wire` adds handwritten target code. Use an isolated build directory.
* `--allow-unproved-laws` permits open law headers for exploration. A manifest
  with `bend_proof_verified: true` records a Bend check, not a Rattle verdict.
* The target uses `u64` and UTF-8 bytes. The example wire accepts natural
  numbers up to `2^53 - 1`. That input bound alone does not establish that
  intermediate arithmetic fits or that subtraction is safe.

## License

[CC0 1.0 Universal](LICENSE) for the original project code. See [NOTICE](NOTICE)
for external tools and the generated Bend runtime.
