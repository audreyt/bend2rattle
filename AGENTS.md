# bend2rattle

`b2r` translates Bend 2 programs and laws to Rattle, Rust, WebAssembly and Python, and says for each result what is proved, what is only tested and what is open. It is written in Bend and TypeScript and runs on Bun. `README.md` has the user's view, `docs/verify.md` the main command.

## Two halves

- `src/` translates. `checker/` reads the generated definitions, contracts and laws back and has Bend prove that they say the same as the source. Its worth is that it does not share the translator's mistakes: **do not make `checker/` depend on `src/`**, and do not repair a refusal by copying the translator's reasoning into the checker.
- The way back is allowed: `src/` calls `checker/` for read-back.
- `checker/core/` holds the small Bend core. `--require-core` accepts only what that core confirms; without it the larger TypeScript reader may answer.

`src/`, `checker/`, `checker/core/`, `scripts/` and `examples/` have their own `AGENTS.md`. Read the one you work in. `boot/` holds a backend and a small source compiler in Bend that rebuild themselves; `bun run bootstrap` checks the fixed point, see `docs/BOOTSTRAP.md`.

## What a green result means

Never report one of these as another:

| Check | Says | Does not say |
| --- | --- | --- |
| Read-back | The AnTT definitions, contracts and law statements in the crate mean the same as the source | That a law is true, or that the function bodies in `src/kernel.rt`, Wasm or Python follow those definitions |
| AnTT (`--proof antt`) | The law holds for the translated definitions | Anything about a compiled program |
| `--mutations` | The listed changes are noticed | That other changes would be |
| `--compare` | The programs agree on the listed cases | That they are equivalent |
| Rattle (`RATTLE_ROOT`, x86-64 Linux) | The machine code follows the definitions | Anything about Wasm, WebGPU or Python |

`verify:local`, `--rust` and CI do not run Rattle. An accepted law header without a proof (`--allow-unproved-laws`) is not evidence. A skipped, timed out, `outside` or `unread` item is never a pass.

## Rules

- Load the Bend compiler only through `src/loader.ts` or the checker's own pinned loaders, never through the `bend` launcher, which updates itself.
- Refuse what is not supported, with a reason. Do not guess, and do not weaken a law, a guard, a bound or a check to get a pass.
- Many fixtures are wrong on purpose. Before you "fix" one, find the driver that expects its rejection.
- Never take a trusted hash or an expected answer from the output under test.
- Generated files are regenerated, not edited: `docs/coverage.md`, `docs/official.md`, `src/guards/preconditions.mjs`, every `.mjs` that `scripts/build-policy.ts` writes, and `examples/press/press_kernel.generated.mjs`.
- `docs/assurance-v1.md` is a contract with other programs. Adding a field is fine; changing the meaning of one needs a new format name.
- Numbers in `README.md` and `docs/` name the version that measured them. Measure again or leave the old version beside the number.
- New decisions go into Bend with laws. A TypeScript file around them starts with `// not Bend: <reason>`.

## Commands

```bash
bun install --frozen-lockfile && bun run setup   # pinned Bend compiler
bun run setup:antt                               # AnTT, for laws; about eight minutes once

# the main path, end to end
bun src/cli.ts verify examples/reserve/finance.bend --proof antt --require-core \
  --clients examples/reserve/proofs --mutations examples/reserve/mutants \
  --compare native,wasm,rust

bun run check            # types
bun run test             # src/ and the press example; NOT checker/ or scripts/
bun test ./checker       # the checker
bun run verify:local     # both test suites, the drivers, bootstrap and generated files; long; NOT bun run check
bun run verify:wasm      # needs the wasm32-unknown-unknown target
bun run verify:python    # needs the same target and Python 3.9 or later
bun run verify:cpu       # needs the same; proves the policy that splits work over cores
bun run verify:gpu       # needs Chrome
bun run verify:lean      # needs Lean 4.37.1
```

`bun run test` skips cases whose tools are missing (AnTT, the Wasm target), so read what was skipped.

## Before a release

Follow `docs/RELEASING.md`. `bash scripts/package.sh OUT` packs `HEAD`, not your working tree. `package.json` `files` decides what users get: tests, `AGENTS.md`, `docs/`, `examples/` and `scripts/` are left out, so nothing in `src/` or `checker/` may need them at run time.
