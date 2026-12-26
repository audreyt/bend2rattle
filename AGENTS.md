# PROJECT KNOWLEDGE BASE

**Generated:** 2026-12-26T01:02:13.078Z
**Commit:** 199e24e
**Branch:** main

## OVERVIEW
bend2rattle 0.3.0 (CC0-1.0, Audrey Tang): translator from Bend programs to Rattle plus an independent Bend-side certificate and roundtrip verifier. ESM, Bun >=1.4.4 (`packageManager: bun@1.4.4`), devDependency `@types/bun` only; `b2r` and its compatibility alias `bend2rattle` both invoke `src/cli.ts`.

## STRUCTURE
```
bend2rattle/
├── src/            # Bend -> Rattle translator pipeline; CLI in src/cli.ts
├── checker/        # Independent Bend-side certificate + roundtrip verifier
│   └── core/       # Spec/effects/laws core checkers + Bend lemma sources
├── scripts/        # Verification harnesses, generators, Chrome/fuzz tools (not published)
├── examples/       # Shared-shape + negative fixtures; press/ = reference press kernel (not published)
├── boot/           # Self-hosting backend; boot/source/ = self-hosting source compiler
├── docs/           # Prose + generated coverage/official pages
├── scripts/packages/   # Fixture package
└── .github/workflows/  # check.yml (CI) + release.yml (manual dispatch)
```

## WHERE TO LOOK
| Task | Location | Notes |
|------|----------|-------|
| CLI flags, modes, `setup` | `src/cli.ts` | `runBend2Rattle`; `bun src/cli.ts setup` |
| Native Lean | `src/lean_cli.ts`, `src/lean.ts`, `src/lean_check.ts`, `checker/lean_audit.ts` | See `docs/lean.md`. The audit is a finite cross-check, not proof of equivalence. |
| Bend -> IR extraction | `src/ir.ts` | `extractIrModule` |
| Verified compiler loading | `src/loader.ts` | `loadVerifiedBendBundle`, `verifyCompilerTree`, `defaultLock` |
| Rattle / wasm emission | `src/emit_rattle.ts`, `src/wasm.ts` | `emitRattleCrate`, `emitWasmKernel`, `wasmModule`, `compileWasm` |
| Mode backends | `src/structural.ts`, `src/closures.ts`, `src/dependent.ts`, `src/recursive.ts` | `StructuralTypes`, `emitClosures`, `emitDependent` |
| Specialization / naming / unsupported | `src/specialize.ts`, `src/names.ts`, `src/unsupported.ts` | `prepareDefinitions`, `Bend2RattleUnsupportedError` |
| Certificates, roundtrip, source certs | `checker/check.ts`, `checker/roundtrip.ts`, `checker/source.ts` | `checkCertificate`, `roundtrip`/`summary`, `reject`/`inventory` |
| Core spec/effects/laws checking | `checker/core/` | `checkSpecCore`, `checkEffectsCore`, `checkLawsCore` |
| End-to-end verification harness | `scripts/verify.sh` | `--rust` (no RATTLE_ROOT) vs default `--rattle` |
| Example proofs | `examples/press/build.ts` | `--write` / `--check` |
| Bootstrap fixed point | `scripts/bootstrap.sh`, `scripts/source-bootstrap.sh` | defaults to `--rust` |

## CODE MAP
Refs are unmeasured: no LSP/ast-grep in this run.

| Symbol | Type | Location | Refs | Role |
|--------|------|----------|------|------|
| `extractIrModule` | export | `src/ir.ts` | unmeasured | Bend -> IR extraction |
| `loadVerifiedBendBundle`, `verifyCompilerTree`, `defaultLock` | exports | `src/loader.ts` | unmeasured | Lock-verified compiler loading |
| `emitRattleCrate`, `emitWasmKernel` | exports | `src/emit_rattle.ts` | unmeasured | Rattle and wasm kernel emission |
| `Names`, `StructuralNames` | exports | `src/names.ts` | unmeasured | Naming |
| `Bend2RattleUnsupportedError` | export | `src/unsupported.ts` | unmeasured | Unsupported-input error |
| `StructuralTypes` | export | `src/structural.ts` | unmeasured | `--structural` types |
| `reject`, `inventory` | exports | `checker/source.ts` | unmeasured | Shared across the checker |
| `compiler`, `Source` | exports | `checker/book.ts` | unmeasured | Pin-verified compiler for the checker |
| `parseExpr`, `parseLaw` | exports | `checker/antt.ts` | unmeasured | Expression and law parsing |
| `checkCertificate` | export | `checker/check.ts` | unmeasured | Certificate check |
| `roundtrip` | export | `checker/roundtrip.ts` | unmeasured | Roundtrip verification |
| `checkSpecCore`, `checkEffectsCore`, `checkLawsCore` | exports | `checker/core/` | unmeasured | Core spec/effects/laws checkers |

## CONVENTIONS
- `src/` never statically imports `checker/`; only `src/cli.ts` dynamic-imports `checker/` for `--read-back`. `checker/` never imports `src/` except dynamic fixture imports in `checker/roundtrip.test.ts`. Only `checker/roundtrip.ts` imports `checker/core/*`.
- Scripts import `../src/`; only `scripts/readback.ts` and `scripts/readback-mutation.ts` import `../checker/`.
- Published surface (`package.json` `files`): `src`, `checker`, `bend-compiler.lock.json`, `antt.lock.json`, `CHANGELOG.md`, `NOTICE` (tests and `AGENTS.md` excluded). `examples`, `scripts`, `docs` are not published.
- `bun run test` = `build:example` + `bun test ./src ./examples/press`; `./checker` tests are a separate `bun test ./checker`. `scripts/` tests (wasm, gpu, gpu-host) run only via `verify:wasm` / `verify:gpu`.
- CI `.github/workflows/check.yml` (Ubuntu 24.04, 60 min timeout): install, setup, setup:antt, pinned Lean 4.37.1, check, `package.sh out/package`, verify:local, verify:lean, wasm target, verify:wasm, verify:gpu (`CHROME: google-chrome`). `release.yml` is `workflow_dispatch`, main-only: packs on three runners (ubuntu-24.04, ubuntu-24.04-arm, macos-15), then drafts the GitHub release and stages the npm package; both wait for manual approval.

## ANTI-PATTERNS (THIS PROJECT)
- Never "fix" intentional negative fixtures (closures, dependent, recursive, prefix).
- Never hand-edit generated docs or `press_kernel.generated.mjs`; regenerate (`coverage.ts --write`, `official.ts --write`, `press/build.ts --write`).
- Never bypass the lock-verified loader (`src/loader.ts`) when loading the Bend compiler.
- Never derive trusted certificate hashes from candidate outputs.

## UNIQUE STYLES
- CLI modes are mutually exclusive: pass at most one of `--recursive` / `--closures` / `--dependent` / `--structural`; none selects the default mode. `--structural` is the main path; `--closures` and `--dependent` reject law flags; `--read-back` and `--wasm` require `--structural`; `--laws` works in default, `--recursive`, and `--structural` modes. Other flags: `--validate-scalars`, `--proof`, `--allow-unproved-laws`, `--laws-module`, `--wire`, `--check`.
- Proof boundary: Rattle proves x86-64 code only; wasm/WGSL kernels carry no proof; IO host, toolchains, and the trusted base stay trusted; `--allow-unproved-laws` only admits law headers that have no proof; it is not evidence and not a Bend proof.

## COMMANDS
```bash
bun install --frozen-lockfile
bun run setup
bun run setup:antt                 # separate, optional; not part of setup
bun run test                       # build:example && bun test ./src ./examples/press
bun test ./checker                 # separate from bun run test
bun run check                      # bun check --no-script
bun run verify:local               # bash scripts/verify.sh --rust (no RATTLE_ROOT)
bun run verify:lean                # Lean + Lake 4.37.1; includes negative controls
RATTLE_ROOT=/abs/rattle bash scripts/verify.sh   # verify: needs build/rattle
bun examples/press/build.ts --check            # or bun run prove:example; --write regenerates
bash scripts/transfer.sh --rust    # transfer example; prepares its own output
bash scripts/certificates.sh       # certificate checks; no args
bun run verify:wasm                # rustc + wasm32-unknown-unknown; scripts/wasm.test.ts + differential
bun run verify:gpu                 # headless Chrome (SwiftShader default; $CHROME, $CHROME_FLAGS)
bun run bootstrap                  # scripts/bootstrap.sh --rust + source-bootstrap.sh
bun scripts/coverage.ts --check    # --write -> docs/coverage.md
bun scripts/official.ts --write    # docs/official.md
bun scripts/trusted-lines.ts --check
```

## NOTES
- Example drivers, `bootstrap.sh`, and `source-bootstrap.sh` default to `--rust`. `prove.sh` takes package/target; `package.sh OUT` packs `git archive HEAD` + SHA256SUMS; `trusted-lines.ts --check` asserts docs counts against checker core `.bend` files and `checkLawAgainstBook`.
- `boot/` is a self-hosting fixed point: `bootstrap.sh` runs the tape fixed point (`seed.ts`, `challenge.ts`, `rust-view.ts`, `prove.sh`) and `source-bootstrap.sh` cross-checks `boot/source/compiler.bend` against `boot/backend.bend`.
- Harness scope: `checkin.sh` 31 laws + 8 mutants; `recursive.sh` 656 trees + 5 rejections; press compare 60,438 rows.
- Subdirectory AGENTS.md files cover `src/`, `checker/`, `checker/core/`, `scripts/`, `examples/` (which also covers `examples/press/`); `docs/`, `boot/`, `.github/workflows/`, `scripts/packages/` are covered only here.
