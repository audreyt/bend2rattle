# src/

The translator, the command line and the evidence reports. The path of a program: `loader.ts` (pinned compiler, input hashes) → `specialize.ts` → `ir.ts` → an emitter (`emit_rattle.ts`, `wasm.ts`, `gpu.ts`, `python.ts`, `lean.ts`) → `out.ts`. `--closures` and `--dependent` are older modes that go around `ir.ts`.

`b2r verify` starts in `verify.ts`; the `verify_*` files each hold one kind of evidence, and `verify_report*.ts` the receipt.

## Rules

- Everything in the translator that reads Bend goes through `loadVerifiedBendBundle`. It checks the compiler's bytes against the lock before it runs them.
- `bend-compiler.lock.json` does not change alone. `checker/AGENTS.md` lists what changes with it.
- Input that is not supported throws `Bend2RattleUnsupportedError`. Scripts and tests match its prefix `[Bend2Rattle unsupported]`.
- A change of the IR reaches every emitter and the guard codec (`guards/codec.ts`, `mentions.ts`, `preconditions.ts`, perhaps `guards/preconditions.bend`). `bun run check` finds only exhaustive switches: it reports nothing in the Wasm, GPU, Python and Lean emitters. Search those for the name of a neighbouring constructor, and check that each supports or refuses the new one.
- The hints in `proofs/Lib.antt` (`laws_*.ts`) cannot make a false law true: AnTT checks each proof. But they can lose a proof, and in Rattle one lemma without a proof fails the whole crate. After a change there compare the set of proved laws before and after, with `bun scripts/antt-prove-survey.ts` and on programs that are not in this repository.
- An emitter must not change an answer to make a target easier. `Nat` bounds, `U32` wrapping, NaN and evaluation order have to match Bend; `docs/structural.md` lists where targets may differ.
- `verify.ts` takes nothing from a crate that the user supplies: no proofs, expected files or checksums. It emits afresh, and checks the inputs again at the end.
- `reuse.ts` decides when old evidence may stand in for a run. A new input that can change a result (a tool, a flag, a file) belongs in its fingerprint, or a stale receipt passes. `--release` bypasses the cache.
- `out.ts` owns the output directory: staged writes and the manifest. Do not write there directly. `retention/kernel.bend` decides what a build may replace or remove; after a change there run `bun scripts/build-guards.ts --write`.
- `wasm-*.js` and `gpu-host.js` are copied into the user's crate and run in a browser. They cannot import from `src/`.
- `runtime.bend` and `guards/preconditions.bend` are Bend sources of truth. After a change to the second run `bun scripts/build-guards.ts --write`, then `bun scripts/guards-verify.ts`.
- `src/` may import `checker/`, but not `checker/core/`, `scripts/` or `examples/`, and not a test. The last three are not in the package. Tests are free. `checker/import_boundary.test.ts` checks this.

Big files keep their entry point near the bottom; search for the exported name instead of reading from the top.

## Check

```bash
bun run check                                 # types; bun test does not check them
bun test ./src
bun src/cli.ts --structural --read-back --require-core --laws-module --kernel examples/transfer/kernel.bend \
  --laws examples/transfer/LAWS.bend --proof examples/transfer/PROOF.bend --out out/transfer
bun scripts/readback.ts --sample --mutate     # the checker can still read the output
bun scripts/coverage.ts --check               # which forms of Bend still translate
```

A change to an emitter also needs its own run: `bun run verify:wasm`, `bun run verify:gpu`, `bun run verify:lean` or `bun run verify:python`. Read-back does not look at function bodies, so it cannot replace that run.
