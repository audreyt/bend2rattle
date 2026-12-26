# checker/

## OVERVIEW

Independent Bend-side verifier for certificates and roundtrip. Selected at score 12 (files 3, code 2, symbols 2, exports 2, centrality 3) as a distinct trust domain: 24 files, ~5.5k LOC, with `source.ts` and `book.ts` heavily imported.

## WHERE TO LOOK

| Task | Location | Notes |
| --- | --- | --- |
| Certificate CLI | `check.ts` (`checkCertificate`, own `pinned` loader), `certificate.ts` (`reconstruct`), `pins.ts` (`pins`, `sha256`, `cacheKey`) | Rebuilds scalar obligations from target runtime/specs, checks the trusted commitment, rechecks them in Bend. `check.ts` does not use `book.ts`: `pinned` hashes each pinned file in the compiler cache, writes the verified bytes into a fresh temp directory, and imports `bend.ts` from that copy. |
| Roundtrip CLI | `roundtrip.ts` (`roundtrip`, `summary`, `formatAttribution`), `roundtrip.test.ts` | Only checker module outside `core/` importing `core/`; `B2R_TRACE_CHECK=1` prints progress. |
| Compiler access and AnTT | `book.ts` (`compiler`, `Source`, `TOO_LARGE`), `antt.ts` (`Expr`, `parseLaw`), `types.ts`, `catalog.ts` | `book.ts` is the roundtrip-side loader: verifies `pins.ts` digests, imports cached `bend.ts`, loads Base. |
| Clause reasoning | `clauses.ts`, `primitives.ts`, `literals.ts`, `tables.ts`, `constructors.ts`, `expressions.ts`, `effects.ts`, `words.ts` | Evaluators for target obligations; `tables.ts` holds `NaNPayload` decisions. |
| Readers and guards | `reader.ts`, `guards.ts`, `dead_guards.ts`, `laws.ts`, `contracts.ts`, `stack.ts` (`deepen`) | `reader.ts` imports the widest module set; `stack.ts` raises recursion limits. |
| Rejection and inventory | `source.ts` (`reject`, `inventory`, `Bend`, `Book`) | Shared leaf module with no imports; used by `check.ts`, `certificate.ts`, and the rest of the checker. |

Dependency flow: `source.ts` -> `antt.ts` -> `book`/`types`/`catalog`/`contracts` ->
`clauses`/`primitives`/`literals`/`tables` -> `reader.ts` -> `guards`/`laws`/`dead_guards` -> `roundtrip.ts`.

## CONVENTIONS

- Flat module set with no index.
- Both loaders verify `pins.ts` digests before importing the compiler, but from different places. `book.ts` (roundtrip path) imports `bend.ts` in place from the cache. `check.ts` (certificate path) imports the verified copy in its `b2r-certificate-*` temp directory, where it also writes `base.bend`, the kernel, and the certificate, and removes the directory afterwards.
- `reject()` from `source.ts` is the shared rejection path; CLIs exit 1 on rejection.
- `scripts/fuzz.ts` spawns the `roundtrip.ts` CLI instead of importing it.
- `pins.ts` is tied to the compiler lock: `cacheKey` is the SHA-256 of `bend-compiler.lock.json`, and `pins` holds the digests of `bend.ts` and `base.bend`. A compiler upgrade changes both files together.
- `scripts/trusted-lines.ts` counts `contracts.ts`, `book.ts`, `catalog.ts`, and their imports. After changing their length, run it with `--write` to update README and `docs/roundtrip.md`.

## ANTI-PATTERNS

- Never derive `--trusted-sha256` from the candidate crate; it must be the commitment computed from the original kernel and target files.
- Never relax `pins.ts` digest checks, import `bend.ts` before verifying pins, or make `check.ts` import it from the cache instead of the verified copy; `scripts/certificates.sh` plants a stub compiler to catch that.
- Never count `outside` or `unread` cases as confirmed. The `roundtrip.ts` CLI exits nonzero for `unread` or unconfirmed equations, but only prints `OUTSIDE` entries, so read its output; `--read-back` in `src/cli.ts` refuses both.
- Do not widen certificate inputs: only `import Base` is accepted in the original kernel.
- Do not fork the trusted hash computation; `check.ts` requires the exact `bend2rattle-scalar-v1` commitment over the source copy, runtime, and specs.

## COMMANDS

```bash
bun src/cli.ts --compiler-lock bend-compiler.lock.json --kernel boot/backend.bend --laws boot/LAWS.bend --proof boot/PROOF.bend --wire boot/wire.rt --crate-name backend --out out/backend --validate-scalars
bun checker/check.ts --kernel boot/backend.bend --out out/backend --trusted-sha256 a81ec66386f4900476e074d994650643a6a931fc556dbc95ad83422ea183385d
bun src/cli.ts --structural --kernel examples/transfer/kernel.bend --laws examples/transfer/LAWS.bend --proof examples/transfer/PROOF.bend --out out/transfer
bun checker/roundtrip.ts --kernel examples/transfer/kernel.bend --laws examples/transfer/LAWS.bend --out out/transfer
bun test ./checker
bun scripts/readback.ts --sample --mutate
```
