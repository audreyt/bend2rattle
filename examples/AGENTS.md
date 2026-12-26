# examples/

## OVERVIEW

Bend/Rattle fixtures in a shared layout, driven by `scripts/<name>.sh` or the CLI. Selected at score 9 (files 3, subdirectories 2, code 2, symbols 2, all counted recursively) as a distinct domain: 11 example dirs + `probe.bend`, 67 files, not published in npm.

## WHERE TO LOOK

| Example | Role | Flags / driver |
| --- | --- | --- |
| `press/` | Reference shipping-decision kernel: 98 laws, JS adapter, 60,438-row vectors | default CLI with `--laws --proof --wire` (verify.sh); `bun run build:example`/`prove:example`/`test:example` |
| `checkin/` | 31-law reminder kernel with 8 mutant rejections | `bash scripts/checkin.sh` (default CLI: `--laws --proof --wire --laws-module`) |
| `transfer/` | README top example | `bash scripts/transfer.sh` (`--structural --read-back --laws-module`) |
| `higher/` | Higher-order callbacks, templates, List operations | `bash scripts/higher.sh` (default CLI: `--laws --proof --wire --validate-scalars`) |
| `recursive/` | Recursive trees, negatives, oracle | `bash scripts/recursive.sh` (`--recursive --laws --proof --wire`) |
| `closures/` | Runtime closures; no LAWS/PROOF | `bash scripts/closures.sh` (`--closures --wire`) |
| `dependent/` | Dependent boundaries (`Vector`/`Fin`), implementation callback | `bash scripts/dependent.sh` (`--dependent --implementation lookup --wire`) |
| `prefix/` | `String.starts_with` plus `bad-scalar`/`bad-type` negatives | `bash scripts/prefix.sh` (default CLI: `--laws --proof --validate-scalars --wire`) |
| `laws/`, `lists/` | Minimal LAWS layout; `lists` also the wasm example | `bash scripts/laws.sh` (`--structural --read-back --laws-module --allow-unproved-laws`; it also translates `checkin` and `press`); `lists` also `--structural --wasm` (docs/wasm.md) |
| `brackets/` | String-formatting challenge used by bootstrap (8 answers) | `bash scripts/bootstrap.sh` (default CLI with `--laws --proof --wire --validate-scalars`) |
| `probe.bend` | Single-file probe translated by verify | `bash scripts/verify.sh` (default CLI, no `--structural`) |

## CONVENTIONS

- Most examples use `kernel.bend` + `LAWS.bend` + `PROOF.bend` + `wire.rt` + `oracle.mjs`. Exceptions: `closures`/`dependent` have no LAWS/PROOF; `transfer` has no wire/oracle; `laws`/`lists` have only kernel+LAWS; `brackets` has no oracle.
- Run examples through their `scripts/<name>.sh` driver or `bun src/cli.ts`; drivers create temp output directories, so nothing is committed.
- `wire.rt` is handwritten target code; its input bounds alone do not prove intermediate arithmetic fits in u64.
- Each example driver defaults to `--rust`; `--rattle` needs an absolute `RATTLE_ROOT` with executable `build/rattle`.
- `--closures` and `--dependent` reject `--laws`/`--proof`; `--laws` works in the default, `--recursive`, and `--structural` modes.
- Press regeneration: `bun run build:example` (`bun examples/press/build.ts --write`) proves the kernel and emits `press_kernel.generated.mjs` from the pinned compiler cache; `bun run prove:example` (`--check`) fails when that file is missing or stale. `bun run test` and `test:example` regenerate first; a bare `bun test ./examples/press` needs the file to exist.
- Press artifacts: `press_kernel.generated.mjs` is gitignored (`*.generated.mjs`); `press_kernel.generated.d.mts` is tracked and not written by `build.ts`, so update it by hand when exported signatures change.
- Press comparison: `examples/press/compare.sh NATIVE` requires exactly 60,438 vector rows, runs the native binary under `timeout 90`, and exits 1 on any divergence, 2 on usage or row-count errors. Agreement prints `send_eligible=false`; it is not permission to ship.
- Press negatives: `examples/press/negative.sh NATIVE` corrupts the reply (`flip`, `truncate`, `duplicate`, `reorder`, `error`) and expects `compare.sh` to refuse each, then sends six malformed frames that the native binary must reject with exit 3. `scripts/verify.sh` builds the native binary and runs both scripts.

## ANTI-PATTERNS

- Never "fix" intentional negative fixtures: `closures/{bad-contract,cycle,escapes,no-contract,unbounded}.bend`, `closures/reuse.bend` + `reuse.rs`, `closures/wrong-domain.rs`, `dependent/{ambiguous,bad-bound,bad-length,bad-quantity}.bend`, `recursive/{no-base,container,wrong-root,descent}.bend`, `prefix/bad-{scalar,type}.bend`. Drivers assert their rejection messages.
- Do not commit generated outputs; outputs belong in the temp directories the drivers print.
- Do not hand-edit or commit `examples/press/press_kernel.generated.mjs`; regenerate it with `bun run build:example`.
- Do not lower the 60,438-row count or the 90s timeout in `compare.sh`, and do not relax the exit-3 expectation in `negative.sh`.
- Do not rename example files or reword kernels casually: `scripts/*.sh`, `checker/core/spec.test.ts`, and the guarded README blocks use exact paths, and drivers build mutants by matching exact source text.

## COMMANDS

```bash
bash scripts/checkin.sh --rust
bash scripts/transfer.sh --rust
bash scripts/recursive.sh --rust
bun src/cli.ts --structural --read-back --laws-module --compiler-lock bend-compiler.lock.json --crate-name transfer --kernel examples/transfer/kernel.bend --laws examples/transfer/LAWS.bend --proof examples/transfer/PROOF.bend --out out/transfer
bun run build:example                 # regenerate press_kernel.generated.mjs
bun examples/press/build.ts --check   # prove:example; fails if the .mjs is missing or stale
```
