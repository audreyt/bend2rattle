# scripts/

Drivers, generators and surveys. Nothing here is in the npm package.

## Which gate runs what

- `bun run verify:local` is `scripts/verify.sh --rust`. It runs the tests of `src/`, `examples/press` and `checker/`, five test files of `scripts/`, and every driver that `verify.sh` names.
- `--rust` erases contracts and compares answers only. `--rattle` also proves the target. It needs an absolute `RATTLE_ROOT`, and CI never runs it. `verify.sh` defaults to `--rattle`, the drivers it calls default to `--rust`.
- `bun run verify:lean` runs `lean-acceptance.sh` and needs Lean and Lake 4.37.1. `verify:wasm`, `verify:python` and `verify:gpu` run the test files that `package.json` lists by name. A new test file in `scripts/` runs nowhere until you add it there or to `verify.sh`.
- Only CI runs `bendhub-package.test.ts`. It records the commit that it measures, so it fails with uncommitted changes.
- No gate runs the surveys and fuzzers either: `fuzz.ts`, `gpu-recursive-fuzz.ts`, `gpu-programs.ts`, `official.ts`, `roundtrip.ts`, `survey.ts`, `antt-prove-survey.ts`, `bendhub.ts`.
- Green can mean skipped. Without AnTT, Lean, Python or the `wasm32-unknown-unknown` target many tests skip. Some return early and count as passed, for example in `src/prove_diagnostics.test.ts`. `antt-eval.ts --if-available` and `guards-verify.ts --if-available` also exit zero without AnTT. Before you claim an AnTT result, look for the `ANTT_EVAL source=` line of `antt-eval.ts`.

## Files that change together

- After a change to the policy or guard `.bend` files, run `bun scripts/build-policy.ts --write` or `bun scripts/build-guards.ts --write` and commit the `.mjs`. `verify.sh` checks both, the second through `guards-verify.ts`.
- `boundary/` holds the rule for which directory may import which. A new top-level directory with code needs a zone in `boundary.bend` and a law; until then the test refuses it.
- `docs/coverage.md` comes from `bun scripts/coverage.ts --write`, and `verify.sh` runs `--check`. `docs/official.md` comes from `bun scripts/official.ts --write`, which downloads Bend's repository. It has no `--check`, so nothing notices when it is stale.
- The line counts in `README.md` and `docs/roundtrip.md` come from `bun scripts/trusted-lines.ts --write`. A new import in a trusted checker file raises them. Review that growth before you write the new number.
- `readme.ts` compares each README block marked `<!-- from PATH -->` with the example or its generated output. `transfer.sh`, `laws.sh` and `checkin.sh` call it.
- The backend hash is in `certificates.sh` and `source-bootstrap.sh`, the `higher` hash in `certificates.sh` and `docs/certificates.md`. Compute a new one from a reviewed reference, as `docs/certificates.md` describes. Never copy it from the output under test: the check would then approve anything.
- Two tests in `checker/core/` (`callback_frames`, `callback_map`) cut their fixture out of the text of `coverage-probes.ts` with a regular expression. Keep the names and backquotes of those probes.

## Traps

- Importing `coverage-probes.ts` sets `BEND_LIB` to `scripts/packages` for the whole process and needs the compiler cache. Save and restore `BEND_LIB` in a test, as `closureloop.test.ts` does.
- `scripts/packages` is addressed by content. A changed byte in `other.bend` needs a new directory name, a new entry in `names/` and the new hash in `coverage-probes.ts`. The loader refuses a mismatch.
- `prove.sh` refuses a package whose build file, `src`, `specs` or `proofs` contains a word such as `unsafe`, `axiom` or `proved`, also in a comment. Change the input, not the list.
- `package.sh OUT` packs `git archive HEAD`, so it ignores uncommitted changes. It needs the exact Bun version of `package.json`.
- Most example drivers need `rustc` and `timeout`. `prefix.sh` and `dependent.sh` need `rustc` with `--rattle` too, for their mutants.
- `survey.ts`, `readback.ts`, `gpu-recursive-fuzz.ts`, `seed.ts` and `challenge.ts` do their work at import. Run them, do not import them.
- `gpu-browser.ts` uses `$CHROME`, else `chromium`, `google-chrome-stable` or `google-chrome` from `PATH`. `$CHROME_FLAGS` replaces the SwiftShader flags, so a run without it says nothing about a real GPU.
