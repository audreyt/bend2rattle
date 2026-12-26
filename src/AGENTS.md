# src/

## OVERVIEW

Bend -> Rattle translator pipeline. Selected at score 12 (files 3, code 2, symbols 2, exports 2, centrality 3) as a distinct domain: 70 files, ~20k LOC, and the repo's most imported module (`ir.ts`).

## WHERE TO LOOK

| Task | Location | Notes |
| --- | --- | --- |
| CLI and mode dispatch | `cli.ts` (`runBend2Rattle`) | Parses flags, enforces mode combinations, writes output; `--read-back` dynamically imports `checker/`. |
| Compiler lock and Bend loader | `loader.ts` (`loadVerifiedBendBundle`, `verifyCompilerTree`, `defaultLock`) | Only path to the pinned Bend compiler; also loads `runtime.bend` as the Base runtime. |
| Bend AST -> IR | `ir.ts` (`extractIrModule`) | Widest import hub; `{ recursive, structural }` options pick lowering; IR types live here. |
| Lowering helpers | `specialize.ts` (`prepareDefinitions`), `structural.ts` (`StructuralTypes`), `names.ts`, `preconditions.ts`, `validate.ts` | Higher-order specialization, structural types, Rattle reserved names, scalar validation. |
| Rattle crate emission | `emit_rattle.ts` (`emitRattleCrate`, `emitWasmKernel`) | Entry near the bottom; emits `src/kernel.rt`, `specs/Lib.antt`, and the manifest. |
| Alternative modes | `closures.ts` (`emitClosures`), `dependent.ts` (`emitDependent`), `recursive.ts`, `recursive_ownership.ts` | `--closures`/`--dependent` bypass `ir.ts` extraction and reject law flags; recursive lowering flows through `ir.ts`. |
| Wasm and GPU output | `wasm.ts` (`wasmModule`, `compileWasm`), `gpu*.ts`, `wasm_*.ts`, `plain-rust.ts` | `wasm-host.js` is always copied into generated `wasm/`; `wasm-gpu.js` and `gpu-host.js` only when the kernel has a `!` call. |
| Output and setup | `out.ts` (`commitOutputFiles`, `withGeneratedFiles`), `setup.ts` (`setup`) | Staged writes, manifest tracking, keeps user-modified stale files; setup installs the locked compiler. |
| Rejections | `unsupported.ts` (`Bend2RattleUnsupportedError`) | Canonical error; scripts match its `[Bend2Rattle unsupported]` message prefix. |

## CONVENTIONS

- At most one of `--recursive`, `--closures`, `--dependent`, `--structural`; with none, the default mode covers only a small subset. `--read-back` and `--wasm` require `--structural`.
- `antt-lock.test.ts` imports `../scripts/antt-lock.ts`, the only `src/` -> `scripts/` edge.
- `src/` has no static `checker/` imports; `cli.ts` dynamically imports `checker/` for `--read-back`. No checker module imports `src/`, except dynamic fixture imports in `checker/roundtrip.test.ts`.
- Entry functions sit at the bottom of multi-thousand-line files (`emitRattleCrate`, `prepareDefinitions`); read large files in slices.
- `wasm-host.js`, `wasm-gpu.js`, and `gpu-host.js` are plain JS copied into generated crates, not imported TS; `runtime.bend` is the Bend definition of Base runtime functions.
- IR shape changes ripple through `ir.ts` importers (`emit_rattle.ts`, `wasm*.ts`, `gpu*.ts`, `cell*.ts`, `dependent*.ts`, `laws.ts`); check them first. `specialize.ts` runs before IR extraction and does not import it.

## ANTI-PATTERNS

- Never bypass `loader.ts` with the self-updating `bend` launcher; all compiler access goes through the lock-verified cache.
- Never replace `Bend2RattleUnsupportedError` with a generic error; unsupported input must reject with the canonical message.
- Do not hand-edit emitted crates or the manifest; `out.ts` owns staging, rollback, and `KEPT` handling for modified stale files.
- Do not pass `--laws`/`--proof` to `--closures` or `--dependent`; translate laws in the default, `--recursive`, or `--structural` mode.
- Do not change `bend-compiler.lock.json` alone: the cache directory is named by its SHA-256, which `checker/pins.ts` repeats as `cacheKey`.

## COMMANDS

```bash
bun run test                     # build press example, then bun test ./src ./examples/press
bun test ./src                   # 10 colocated test files
bun src/cli.ts setup             # install and verify the locked Bend compiler
bun src/cli.ts --structural --read-back --kernel examples/transfer/kernel.bend --laws examples/transfer/LAWS.bend --proof examples/transfer/PROOF.bend --out out/transfer
# needs rustc with the wasm32-unknown-unknown target
bun src/cli.ts --structural --wasm --kernel examples/lists/kernel.bend --crate-name lists --out out/lists
```
