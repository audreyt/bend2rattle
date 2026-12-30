# checker/

This directory reads what the translator wrote and asks the pinned Bend compiler to prove that its definitions, contracts and laws match the source. It does not check the function bodies in `src/kernel.rt`; only Rattle does. Its three commands make different claims:

- `roundtrip.ts` is read-back, the check inside `b2r verify` and `--read-back`. See `docs/roundtrip.md`.
- `check.ts` rebuilds the scalar certificates of `--validate-scalars`. See `docs/certificates.md`.
- `lean_audit.ts` compares Bend with generated Lean on finitely many inputs. It is not a proof. See `docs/lean.md`.

## Independence

- Nothing here imports from `src/` or `scripts/`: a shared bug would then confirm itself. `import_boundary.test.ts` lists every import it can find and asks a proved rule, `../scripts/boundary/boundary.bend`. If it refuses yours, move the code; change the rule only on purpose, with its laws. It does not see shell scripts.
- Only `roundtrip.ts` and `law_limits.ts` import `core/` from outside it.
- `policy/` decides which `@unsafe` Base definitions are refused. `src/` imports it too, so a mistake there reaches both sides.
- Tests may run the translator to get a crate. Most start `src/cli.ts` as a process; `roundtrip.test.ts` also imports `src/` dynamically.
- `src/loader.ts` imports `bend-paths.ts`, so a change there also changes how the translator loads Bend.

## What counts as confirmed

- `outside` and `unread` are never confirmed. The `roundtrip.ts` command exits 0 when the only problem is `OUTSIDE`, so read its output. `--read-back` and `b2r verify` refuse both.
- `reader` means that the TypeScript reader chose the statement and has to be trusted. `--require-core` refuses it.
- Reject what you cannot read in a crate, or add it to `report.unread`. Do not skip it.
- `scripts/readback.ts`, `scripts/fuzz.ts`, `scripts/guards-verify.ts` and `scripts/bendhub-verdict.ts` parse the `ROUNDTRIP` line. Change `summary()` together with them.

## Pinned compiler and trusted code

- Check the digests in `pins.ts` before you import `bend.ts`. `book.ts` then imports it from the cache; `check.ts` imports a verified copy in a fresh directory. Keep both orders. `scripts/certificates.sh` tests `check.ts` with a stub compiler.
- `cacheKey` in `pins.ts` is the SHA-256 of `bend-compiler.lock.json`. Change the lock, `cacheKey` and `pins` together, then run `bun scripts/build-guards.ts --write` and `bun scripts/build-policy.ts --write`, because the generated `.mjs` files name the lock's hash. Also check `bend-paths.ts`: for Windows it replaces exact strings of `bend.ts`, and a string that is gone is skipped silently. No test covers this.
- Read-back ignores `--compiler-cache`. It looks only under `${XDG_CACHE_HOME:-$HOME/.cache}/bend2rattle`.
- For a `core` result the user trusts `crate.ts`, `book.ts` and all that they import. Keep generators and heuristics out of them. `import type` does not count, but a value import adds the whole file.
- `docs/roundtrip.md` states line counts, also for generators such as `core/spec.ts`. After a length change run `bun scripts/trusted-lines.ts --write`, which edits that file and `README.md`, and read the diff.
- Never compute `--trusted-sha256` from the crate that you are checking. It must come from a reviewed reference.

## Traps

- Bend needs a deep stack. A new command that runs it calls `deepen(import.meta.path)` from `stack.ts` before any other work, because that restarts the process.
- `segments.ts` splits only large proof files, and only if `B2R_WORKERS` is at least 2. Of the tests, `segments.test.ts` is the one for that path. The file also hides function bodies by theorem names such as `mean_` and `back_`; a rename turns that off without an error. A lane must stop when another one fails: a serial check never reaches what comes after the first error, and it may not end.
- The `roundtrip.ts` command has a memory limit. Change it with `--memory-limit MB`. `B2R_TRACE_CHECK=1` shows the current phase.

`bun run test` does not include these tests. They need `bun run setup`, and `lean_audit.test.ts` needs Lean 4.37.1.

```bash
bun test --timeout 30000 ./checker
bash scripts/certificates.sh
bun scripts/readback.ts --sample --mutate
bun scripts/trusted-lines.ts --check
```
