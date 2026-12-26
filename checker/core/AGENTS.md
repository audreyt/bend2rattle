# checker/core/

## OVERVIEW

Bend-side core checkers and the Bend lemma sources they assemble. Selected at score 9 (files 3, code 2, symbols 2, exports 2) as a distinct proof domain: 26 files, ~28.5k LOC, including the repo's largest files.

## WHERE TO LOOK

| Task | Location | Notes |
| --- | --- | --- |
| Spec verification | `spec.ts` (`checkSpecCore`), `spec_common.ts` (`parseSpecFile`, `renderSpecFile`, `emitWholeFileProofs`) | `spec_common.ts` is the shared AST/parse/render module imported by the cores and tests. |
| Effect verification | `effects_core.ts` (`checkEffectsCore`) | Largest file; assembles syntax/meaning/guards/ranges proof text from sibling `.bend` files. |
| Law verification | `laws.ts` (`checkLawsCore`, `checkLawAgainstBook`), `laws_core.bend` | Compares law types against the original module; `checkLawAgainstBook` is line-counted by `scripts/trusted-lines.ts`. |
| Float and range guards | `f32.ts` (`F32Spec`, `F32_LEMMAS`), `f32.bend`; `ranges.ts` (`rangeProofs`), `ranges.bend`; `guard_proofs.ts` (`Guards`), `guards.bend` | Small proof generators backed by Bend lemmas. |
| Shared lemma sources | `syntax.bend`, `meaning.bend`, `bin.bend`, `bin_lemmas.bend`, `word_lemmas.bend`, `u32_lemmas.bend` | Read in slices; `bin_lemmas.bend` and `word_lemmas.bend` are large proof libraries. |
| Decoded arguments | `decoded.ts` (`decodedArguments`) | Leaf helper with no imports. |
| Tests | `bin.test.ts`, `effects_core.test.ts`, `f32.test.ts`, `guards.test.ts`, `laws.test.ts`, `ranges.test.ts`, `shapes.test.ts`, `spec.test.ts` | Run with `bun test ./checker`; `bun run test` does not cover them. |

## CONVENTIONS

- From outside, only `checker/roundtrip.ts` imports this directory; core modules import shared checker modules (`../book.ts`, `../antt.ts`, `../catalog.ts`, `../clauses.ts`, `../contracts.ts`, `../pins.ts`, `../reader.ts`, `../source.ts`, `../tables.ts`, `../types.ts`) and never `src/`.
- Core tests all import `../book.ts`; several also import `../roundtrip.ts` to drive the roundtrip harness.
- Large-file layout: read slices, and keep `checkSpecCore`, `checkEffectsCore`, `checkLawsCore` at the bottom of their files.
- Proof scaffolding is assembled from `.bend` files by path via `join(CORE_DIR, ...)` and copied lemmas; moving or renaming lemma files breaks the checkers and tests.
- Shared spec parsing/rendering belongs in `spec_common.ts`; other cores and `f32`/`ranges`/`guard_proofs` import it.
- Keep `bun scripts/trusted-lines.ts --check` passing. In this directory it counts `syntax`, `meaning`, `bin`, `ranges`, `guards`, `f32`, and `laws_core` `.bend`, plus `checkLawAgainstBook` in `laws.ts`; the `*_lemmas.bend` libraries are not counted. Use `--write` after an intended length change.

## ANTI-PATTERNS

- Do not edit lemma `.bend` files without running `bun test ./checker` and `bun scripts/trusted-lines.ts --check`.
- Do not bypass `spec_common.ts` with hand-built spec text or a second renderer.
- Do not add `@unsafe` or unfinished proofs to `laws_core.bend`; `laws.test.ts` checks it standalone with zero holes and zero `@unsafe`.
- Do not reorder the `syntax.bend` / `meaning.bend` proof assembly; meaning proofs depend on syntax definitions.
- Do not duplicate lemmas between `.bend` files; `u32_lemmas.bend` and `word_lemmas.bend` import `bin_lemmas.bend`.

## COMMANDS

```bash
bun test ./checker
bun test ./checker/core/effects_core.test.ts
bun scripts/trusted-lines.ts --check
bun scripts/trusted-lines.ts --write
```
