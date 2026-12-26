# scripts/

## OVERVIEW

Verification harnesses, generators, and developer tools. Selected at score 9 (files 3, code 2, symbols 2, exports 2) as a distinct domain: 39 files, ~13k LOC, not published in npm.

## WHERE TO LOOK

| Task | Location | Notes |
| --- | --- | --- |
| Umbrella verification | `verify.sh` | Defaults to `--rattle` (needs an absolute `RATTLE_ROOT` with executable `build/rattle`); `--rust` uses `rustc` via `rust-view.ts` and needs no `RATTLE_ROOT`. Runs tests, press compare/negative, example drivers, guards, and bootstrap. |
| Example drivers | `prefix.sh`, `laws.sh`, `closures.sh`, `higher.sh`, `recursive.sh`, `dependent.sh`, `checkin.sh`, `transfer.sh` | Default to `--rust`; accept `--rattle` with `RATTLE_ROOT`. Several assert exact answers and expected rejections (checkin: 31 laws + 8 mutants; recursive: 656 trees + 5 rejections). |
| Rattle proof and bootstrap | `prove.sh` (package + target; refuses inputs containing `unsafe`, `extern`, `axiom`, `unproved`, and similar words), `bootstrap.sh`, `source-bootstrap.sh`, `seed.ts`, `challenge.ts`, `rust-view.ts`, `dump-ir.ts` | `bootstrap.sh` defaults to `--rust`, runs the tape fixed point plus `source-bootstrap.sh`. |
| Generated docs and guards | `coverage.ts` + `coverage-probes.ts`, `official.ts`, `trusted-lines.ts`, `release-notes.ts`, `package.sh`, `readme.ts` | `coverage.ts`/`official.ts` own the generated docs; `package.sh` takes OUT, packs `git archive HEAD`, tests the install in a temp dir, and writes SHA256SUMS. |
| Differential, fuzz, browser | `differential.ts` (`--wasm`, `--gpu`), `fuzz.ts`, `wasm.test.ts`, `gpu.test.ts`, `gpu-host.test.ts`, `gpu-browser.ts`, `gpu-programs.ts` | `gpu-browser.ts` drives headless Chrome over DevTools; it looks for `chromium` or `google-chrome` on `PATH`, else needs `$CHROME`. `$CHROME_FLAGS` overrides the default SwiftShader flags. |
| Roundtrip, readback, AnTT | `roundtrip.ts`, `readback.ts`, `readback-mutation.ts`, `plain-bend.ts`, `spec-changes.ts`, `antt-lock.ts`, `antt-eval.ts` | `readback.ts` and `readback-mutation.ts` import `../checker/`; `antt-eval.ts --setup` installs pinned AnTT from `antt.lock.json`. |
| Fixtures | `packages/` | Content-addressed Bend package fixture: a hash directory holds `other.bend`, `names/<name@version>` stores the hash. |

## CONVENTIONS

- Every shell script sets `set -euo pipefail`. All except `prove.sh` then `cd "$(dirname "$0")/.."`, so they run from any directory; `prove.sh` instead runs from `$RATTLE_ROOT` and takes a package path relative to it, and `package.sh` later moves into its temp install and the output directory.
- The example drivers and `bootstrap.sh` / `source-bootstrap.sh` take one mode (`--rust` default, or `--rattle`); `verify.sh` defaults to `--rattle`; `prove.sh`, `certificates.sh`, and `package.sh` take package/target, no arguments, or an output directory.
- Driver CLI flags: `higher.sh` and `prefix.sh` use the default mode with `--laws --proof --wire --validate-scalars`; `recursive.sh` uses `--recursive --laws --proof --wire`; `dependent.sh` uses `--dependent --implementation lookup --wire` with no laws. All four run the CLI twice, the second time with `--check`.
- Scratch directories live under `${TMPDIR:-/tmp}` for `--rust` and inside `RATTLE_ROOT` for `--rattle`; `verify.sh` sets `LC_ALL=C`.
- 14 scripts import `../src/`; only `readback.ts` and `readback-mutation.ts` import `../checker/`. `wasm.test.ts` and `gpu.test.ts` spawn `../src/cli.ts` instead.
- `--rust` erases contracts and checks answers only; `--rattle` checks the target proofs. The false-law checks in `laws.sh` run only with `--rattle`.
- Drivers need `rustc` and a `timeout` command on `PATH`; `prefix.sh` and `dependent.sh` call `rustc` even with `--rattle`.
- `package.sh` packs `git archive HEAD`, so uncommitted changes are not tested.
- `transfer.sh`, `checkin.sh`, and `laws.sh` run `readme.ts`, which compares marked README blocks with example sources and generated files.
- Some Bun scripts are entry points with top-level work (`fuzz.ts`, `survey.ts`); invoke them with `bun` rather than importing them.
- Tests under `scripts/` (`wasm.test.ts`, `gpu.test.ts`, `gpu-host.test.ts`) are not part of `bun run test`; run them via `verify:wasm`/`verify:gpu` or directly.

## ANTI-PATTERNS

- Never edit `docs/coverage.md` or `docs/official.md` by hand; regenerate with `coverage.ts --write` / `official.ts --write` and keep `coverage.ts --check` green.
- Never derive certificate anchors from the candidate; `certificates.sh` pins them and stubs `bend.ts` to catch compiler-import leaks.
- Never add proof inputs containing `unsafe`, `extern`, `axiom`, `unproved`, `proved`, `proves_on_build`, `rust_deps`, or `cc_deps`; `prove.sh` greps the package's `BUILD.bazel`, `src`, `specs`, and `proofs` and refuses them.
- Do not weaken `trusted-lines.ts` or skip its `--check`; it asserts docs counts against checker files.
- Do not commit generated tarballs or `out/` artifacts; `package.sh` writes only to the requested output directory.

## COMMANDS

```bash
bash scripts/verify.sh                # default --rattle; requires RATTLE_ROOT
bash scripts/verify.sh --rust         # verify:local; no RATTLE_ROOT needed
bun run verify:wasm                   # needs the wasm32-unknown-unknown target
bun run verify:gpu
bash scripts/checkin.sh --rust
bun scripts/trusted-lines.ts --check
bun scripts/coverage.ts --check
bun scripts/official.ts --write       # downloads the Bend repository; takes minutes
bash scripts/package.sh out/package
```
