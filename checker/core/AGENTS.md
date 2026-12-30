# checker/core/

TypeScript here writes proof files, and Bend checks them against the original module. The trusted `.bend` files say what a proof file has to show. `docs/roundtrip.md` lists what is trusted. `laws.ts` here is the law core; `../laws.ts` belongs to the reader.

## What Bend does not catch

A wrong proof does no harm, because Bend refuses it. A wrong statement or table entry can.

- `tableRanges` exists twice, in `spec.ts` and in `effects_core.ts`. Bend does not check two of its answers: the kind of number that a continuation or closure keeps, and the width of a `Word`. Review such changes by hand.
- A row in `f32.bend` is an assumption, since Base only declares the `F32` operations.
- An operation of `bin.bend` that a trusted file or a crate table uses needs a law in `bin_spec.bend`. `bin_spec.test.ts` looks for missing laws in the trusted files and in the table of one sample crate.

## Fallback or error

- Decide that a shape is unsupported before Bend sees the proof: throw `FallbackReason`, or call `fallback()` in `laws.ts`. The reader then takes over, and the reason is printed.
- If Bend refuses a proof, report it in `errors`. Never turn that into a fallback: Bend cannot tell a weak proof from a wrong specification.
- The exception is `TOO_LARGE`, when Bend ran out of stack: `spec.ts` and `effects_core.ts` may fall back then. Delete the candidate proof file there, because `--read-back` exports every file in that directory.

## Files that change together

- `laws.ts` writes the theorems, and `checkLawsProof` in `../crate.ts` requires their exact names and statements. `laws.ts` also finds the failing law by theorem name in Bend's error text.
- Some headings in `.bend` files are code. `laws.ts` splits at `# --- What src/laws.rt says ---` and `# --- An item and the specification ---`, and `ranges.ts` at `# --- Widths` and `# --- F32 ---`. Tests cut at some of them too.
- `spec.ts` and `effects_core.ts` assemble a proof file in this order: `syntax.bend`, the crate table, `meaning.bend`, then the lemmas and theorems. `meaning.bend` uses types from the table such as `Val`, so it does not load alone.
- Lemma files are copied by name next to each proof file, and Bend refuses symlinks. If you rename one or add an import to one, update `spec.ts`, `effects_core.ts`, `laws.ts` and `../law_limits.ts`.
- `spec_common.ts` has the only parser and renderer for the `SpecFile` tree that Bend checks. `../roundtrip.ts` and `../law_limits.ts` import it as well. `parseSpecs` in `../antt.ts` is a second parser of `specs/Lib.antt`, so a change in the format needs both.

## Rules

- No `@unsafe`, holes or axioms in the `.bend` files. `Source.checkFile` in `../book.ts` refuses them in proof files.
- `roundtrip.ts` tries `spec.ts` first, then `effects_core.ts` for what it declines. A shape can therefore be proved by either one; look at both before you add a generator.
- For each new shape, test an honest program and a changed specification, as `shapes.test.ts` does. Assert `checkedBy` or `core=`. A test that looks only at `confirmed` also passes when the reader did the work.
- `bun scripts/trusted-lines.ts --check` fails after a length change in a trusted `.bend` file, and in each lemma or generator file that `docs/roundtrip.md` names with a line count.

`spec.ts`, `effects_core.ts`, `laws.ts` and `spec_common.ts` are shared generators: one test file is not enough after a change there.

## Commands

```bash
bun test --timeout 30000 ./checker/core/laws.test.ts   # one file, while you work
bun test --timeout 30000 ./checker                     # all, after a change to a .bend file or a shared generator
bun scripts/readback.ts --sample --mutate              # honest programs pass, changed ones do not
bun scripts/trusted-lines.ts --check
```
