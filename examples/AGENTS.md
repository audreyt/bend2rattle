# examples/

Programs, laws and deliberate failures that the drivers, tests and docs read by exact path. Nothing here is in the npm package.
To try one the way a user does (needs `b2r setup --antt`):

```bash
bun src/cli.ts verify examples/locked/kernel.bend --proof antt --require-core --crate-name locked --clients examples/locked/proofs
```

## Which gate runs what

- `bun run verify:local` runs `press`, `probe.bend`, `schedule`, `brackets` (through `bootstrap.sh`) and the examples with a driver `scripts/<name>.sh`. `laws.sh` also translates `laws`, `lists`, `checkin` and `press`, but with `--allow-unproved-laws`: with `--rust` a false law passes it. After a change to a law or proof of `checkin` run `bash scripts/checkin.sh --rust`; for `press` run `bun run build:example`.
- Tests of `src/` and `checker/` read `locked`, `one_story`, `python`, `permissions`, `harness_lists`, `proof-names` and `dotted-constructors`. Those that prove with AnTT skip without it, and the `python` example also needs Python and the Wasm target.
- `bun run verify:wasm` runs `reserve` (skipped without AnTT) and `abi-bench`. `bun run verify:lean` runs `lean-lifetime`.
- Only `.github/workflows/check.yml` checks `generated-transfer` and builds `lean-mathlib`. No package script does.
- No gate runs `scaled`, `permissions/check.sh`, `transfer/gpu.bend`, `one_story/Cases.bend`, or the mutation files of `one_story`, `harness_lists` and `python`. Run them by hand after a change: the commands are in `docs/verify.md`, `docs/permissions.md`, `docs/lean.md` and `docs/python.md`. For `harness_lists` no document gives one, and its test reads only `probe.bend` and `kernel.bend`.

## Do not repair these

They must fail, and a driver asserts the message:

- `closures/`: `bad-contract`, `cycle`, `escapes`, `no-contract`, `reuse` and `unbounded` (`.bend`). `reuse.rs` and `wrong-domain.rs` must fail in `rustc`, which `closures.sh` tries only with `--rust`.
- `dependent/`: `ambiguous`, `bad-bound`, `bad-length`, `bad-quantity`.
- `recursive/`: `no-base`, `container`, `wrong-root`, `descent`. Its `kernel.bend` must also be refused without `--recursive`.
- `prefix/`: `bad-scalar`, `bad-type`.
- `lean-lifetime/NegativeControl.lean`.

## Files that change together

- Drivers and tests make mutants by replacing exact source text. If you reword a kernel or law, search `scripts/`, `src/` and `checker/` for the old text. `transfer.sh` and `laws.sh` then stop with exit 1 and no message. The replacements in `laws.sh` run only with `--rattle`, so CI does not notice.
- `mutations.json` has the same rule: each `find` must occur exactly once in the kernel.
- `clients.json` must list every declaration that `b2r prove` reports, helpers included. Its proofs import the crate by name, so keep `--crate-name` for `locked` and `one_story`.
- `README.md` opens with `checkin` (its `mutants/`, `probe.bend` and `cases.json` are the table there) and quotes `transfer` and `lists`. `scripts/readme.ts` compares them.
- `generated-transfer/B2R.lean` is output of `b2r lean` from `transfer/batch.bend` and `transfer/BatchLaws.bend`. Regenerate it, never edit it. The command is in `docs/lean.md`.
- Law counts are asserted: `press` in `scripts/verify.sh` and `src/bend2rattle.test.ts`, and `transfer`, `laws`, `lists`, `checkin` and `press` in `checker/core/laws.test.ts`. `README.md` also states the count of `checkin` in prose, which nothing checks. The number of `press` vectors is in `press/compare.sh`. Never lower one to make a run pass.
- `press_kernel.generated.mjs` is ignored by git. `bun run build:example` writes it, and a bare `bun test ./examples/press` fails without it. `press_kernel.generated.d.mts` is tracked and handwritten: update it when an export changes. Nothing compares the two.

## What the results mean

- `wire.rt` is handwritten host code. A bound on its input does not prove that arithmetic inside the kernel fits in u64.
- `AGREE ... send_eligible=false` from `press/compare.sh` means equal answers on the vectors. It is not permission to ship.
