# Read the evidence for one crate

`b2r receipt` checks an **existing** structural read-back crate against the
original Bend inputs. It reports two different results: which files match a
fresh translation byte for byte, and who checked each function and law
statement on the Bend side. It does not write to the crate, repair files or
run a target prover.

With `b2r` installed and its pinned compiler cached (`b2r setup`), try the
transfer example from a checkout in Bash:

```bash
out=$(mktemp -d)
inputs=(--kernel examples/transfer/kernel.bend --out "$out"
        --laws examples/transfer/LAWS.bend --laws-module
        --proof examples/transfer/PROOF.bend)

# Generate once. Skip this line when checking an existing crate.
b2r --structural --read-back "${inputs[@]}"

b2r receipt "${inputs[@]}"
b2r receipt --json --require-core "${inputs[@]}"
```

Use the original source and imports, not copies from the crate. Repeat
`--crate-name`, `--wire`, `--laws`, `--laws-module`, `--proof` or
`--allow-unproved-laws`, `--wasm` and `--python` as used for generation. Choose at most
one of `--proof` and `--allow-unproved-laws`. The receipt implies
`--structural --read-back --check`; there is no receipt option to turn off
comparison or to substitute a compiler lock. In a checkout, `bun src/cli.ts
receipt` is the same command. `bun scripts/receipt.ts` remains a compatibility
entry point with its original 20-second subprocess limit.

## What passed?

* **File comparison.** The translator reads the sources again and the checker
  runs on that fresh emission in a temporary directory. Every expected text
  file, including `bend2rattle.manifest.json` and the `roundtrip/` evidence,
  must match its counterpart under `--out`. The existing manifest does not
  choose the files or supply trusted hashes. With `--wasm`, its digest of
  `wasm/index.wasm` is accepted as it is, because another `rustc` makes other
  bytes. Extra files are not inspected.
* **Bend read-back.** For transfer, `transfer` and `sum` are core functions
  (two confirmed equations); `transfer_keeps_total` is a core law statement.
  `core` means the Bend core checked the translation. `reader` means the
  TypeScript fallback interpreted it and Bend checked the resulting obligations.
  Statement agreement does not prove a law true. Nor does it establish that a
  caller meets `transfer_fits`. See the [read-back limits](roundtrip.md#limits).
* **Source proof.** In the example, Bend checked `PROOF.bend`. A proof can
  instead be in `LAWS.bend`. With `--allow-unproved-laws`, even a false law can
  read back as `core`: the same false claim can appear on both sides.
* **Target proofs.** Neither the standalone AnTT prover nor the Rattle
  machine-code prover ran. Files under `proofs/` are not prover verdicts.
  Use `b2r prove` for a separate AnTT check or run the separate
  [Rattle verification](BOOTSTRAP.md#rattle-verification).
* **Wasm.** With `--wasm`, generated sources and bindings are compared.
  `wasm/index.wasm` must be a nonempty regular file, but its bytes are **not**
  compared, validated or executed. A replaced binary can pass. `NOT IN WASM`
  concerns the JavaScript interface, not the Rattle crate; GPU entries describe
  the translation plan, not observed execution.

`--require-core` refuses **any** reader-attributed function **or** law, even
when all equations were confirmed. It also refuses missing attribution. To
enforce this policy at generation time, run `b2r --structural --read-back
--require-core "${inputs[@]}"`. A refusal leaves an existing output untouched
and does not create a missing one. This flag changes neither the generated
files nor the proof status of the source or targets.

## Machine-readable output

`--json` writes one `bend2rattle-receipt-v1` object to stdout on success
(exit 0). `Receipt` in `src/receipt.ts` is its TypeScript type.

| Field | What it records |
| --- | --- |
| `translation` | `status: "matches-fresh-translation"`, `kernel`, `out`, `crateName`, `bendInputs` (fresh Bend input path → SHA-256), and `files` (relative paths actually compared). A wire file is a translation option, not a Bend input. |
| `readBack` | `functions`, `equations`, `confirmed`, `laws`; separate `checkedBy` and `lawsCheckedBy` maps of name → `core` or `reader`. |
| `readBack.fallback` | The checker's `{name, reason}` entries as recorded. Law reasons use `law NAME`; some function reasons describe a whole specification. An empty list means no reason was recorded, **not** that no reader was used. |
| `omittedGenerics`, `readBack.expanded` | Translator-reported uncalled templates (`LEFT OUT`), and the checker's separate accounting for unused generics or uses covered by callers. These are not independently checked functions. |
| `readBack.outside`, `readBack.unread` | Outside the model and unread obligations, respectively. Both must be empty for a receipt. |
| `sourceProof` | `status`: `checked-proof-file`, `proved-in-source`, `unproved-allowed`, or `no-laws`; the `laws`/`proof` paths (or `null`) and the separate `allowUnprovedLaws` option. |
| `requireCore`, `antt`, `rattle` | Whether core-only read-back was required; both target prover statuses are `not-run`. |
| `wasm` | `binary: "not-requested"` or `"present-unchecked"`. The latter includes `exported`, `leftOut`, `kernels`, and `gpuExecution: "not-tested"`. |

## See a refusal

```bash
b2r receipt --json --crate-name other "${inputs[@]}"
```

This exits 1 with **empty stdout**. The diagnostic on stderr names
`bend2rattle.manifest.json` as differing from the fresh emission. In JSON mode
the diagnostic has `status: "refused"` and `reason`. For a read-back refusal
it also has `outside`, `unread`, `fallback`, `readerFunctions` and `readerLaws`.
There is no partial success receipt. A stale source, a changed target, a
missing expected file, a failed source proof or a crate generated without
read-back also gives no receipt.

Keep source, toolchain and output stable during comparison. Neither a saved
receipt nor hashes in a manifest authenticate authorship. Rerun against the
original inputs when anything changes.

```bash
bun test --timeout 15000 ./scripts/receipt.test.ts ./src/receipt.test.ts ./src/receipt_package.test.ts
# Also test the unchecked-binary boundary with rustc and its wasm32-unknown-unknown target:
bun test --timeout 15000 ./scripts/receipt_wasm.test.ts
```
