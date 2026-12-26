# Read the evidence for one crate

Use the original Bend inputs, not copies from the crate. From a trusted
checkout with the pinned Bend compiler already cached, try this in Bash:

```bash
out=$(mktemp -d)
inputs=(--kernel examples/transfer/kernel.bend --out "$out"
        --laws examples/transfer/LAWS.bend --laws-module
        --proof examples/transfer/PROOF.bend)
bun src/cli.ts --structural --read-back --crate-name transfer "${inputs[@]}"
bun scripts/receipt.ts --crate-name transfer "${inputs[@]}"
```

For an existing crate, set `out` to its directory instead of using `mktemp`
and **skip the first Bun command**. The receipt runs the checkout's CLI
with `--structural --read-back --check`. It does not update the
crate or save a second manifest. Repeat the original `--kernel`, `--out` and
any `--crate-name`, `--wire`, `--laws`, `--laws-module`, `--proof` or
`--allow-unproved-laws` options. Choose at most one of the last two.

For generation, add `--require-core` to `--structural --read-back` to refuse
any function **or law** attributed to the TypeScript reader. A refusal leaves
the output directory untouched. This tightens the read-back policy only;
it does not prove a law or run a target prover.

## What the transfer example shows

* **Translation.** `Bend2Rattle CHECKED` means the expected text files,
  including the manifest, matched a fresh translation byte for byte.
  Decoding as the same UTF-8 text is not sufficient. In `src/kernel.rt`,
  `transfer` requires `transfer_fits` and promises the result specified by
  `transfer` in `specs/Lib.antt`. The receipt does not check that a particular
  call meets the precondition.
* **Bend read-back.** On 0.2.0 the CLI reported `functions=2 equations=2
  confirmed=2 core=2 reader=0 laws=1 core_laws=1 reader_laws=0 outside=0
  unread=0`. Bend checked the equations for `transfer` and `sum` and the
  statement of `transfer_keeps_total` in `src/laws.rt`. `core` uses the Bend
  core. `reader` also involves Bend, but you must trust the TypeScript
  fallback to interpret the target. The receipt keeps the CLI's attribution
  and any fallback reasons. See [read-back limits](roundtrip.md#limits).
* **Source proof.** Here `bend_proof_verified` in `bend2rattle.manifest.json`
  refers to `--proof examples/transfer/PROOF.bend`. With
  `--allow-unproved-laws`, even a false statement can be translated faithfully.
  Reading it back does not prove it true.
* **Machine-code proof.** `Rattle machine-code proof: not run.` Neither a
  `proofs/` directory nor a successful read-back gives a Rattle verdict.
  That takes a [separate check](BOOTSTRAP.md#rattle-verification).

`LEFT OUT` names unused generics with no concrete translation. Counts are
not a list of all source functions: helpers can be inlined or specialized.
For a crate produced with `--wasm`, pass `--wasm` too. `NOT IN WASM` says
why JavaScript cannot call a function, not that Rattle lacks it. The CLI
compares the generated text, **not** `wasm/index.wasm`. The receipt requires
a nonempty binary but cannot detect a stale or replaced one. GPU lines
describe the translation plan, not observed execution.

## See a refusal

Ask about the same directory with a different crate name:

```bash
bun scripts/receipt.ts --crate-name other "${inputs[@]}"
```

On 0.2.0 this exits 1 and reports `Generated file differs from emitted bytes:
bend2rattle.manifest.json`. The CLI can print successful read-back lines
before finding a mismatch. The receipt withholds them on failure. Missing
files, a translation made without read-back, a failed proof or a timeout
(20 seconds for the CLI) also give no receipt. Inspect the reason on stderr.

Keep the inputs and output stable and private. The comparison covers only
expected text files, not extra files or authorship. A saved transcript and
the manifest's own hashes cannot authenticate a crate. Rerun the check
against the originals when the files or toolchain change.

Run the focused examples with `bun test --timeout 15000 ./scripts/receipt.test.ts`.
