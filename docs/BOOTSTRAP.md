# What the bootstrap checks

## Self-hosted pass in the CLI: guards and call counts

The command that users run executes one real translator pass written and proved
in Bend: overflow/impossibility guard derivation (`_fits` preconditions) and
recursive call-count derivation (`-calls`).

- **Implementation:** [src/guards/preconditions.bend](../src/guards/preconditions.bend)
  (642 lines, 54 total definitions) replaces the former TypeScript derivation
  logic. It uses Okasaki red-black trees for `needed` (`NatTree`) and
  hash-bucketed `taken` names (`StrSet`), with tail-recursive traversals over
  definitions and flat expression sequences, bindings, and match arms. Pinned
  Bend 2.0.41 compiles it to
  [src/guards/preconditions.mjs](../src/guards/preconditions.mjs), which is
  committed and shipped in the npm package so users need no build step.
  [src/preconditions.ts](../src/preconditions.ts) also uses the Bend pass to
  identify operands that Rust evaluates before a conditional primitive. It
  binds them before that primitive so the spec and the guard agree.
- **Universal proofs for every input:** [src/guards/LAWS.bend](../src/guards/LAWS.bend)
  and [src/guards/PROOF.bend](../src/guards/PROOF.bend) prove eight laws over
  all well-formed input modules, environments, fuel bounds, and semantic
  interpretations. The build checks for holes, `@unsafe`, and foreign definitions.
  The proofs use a list-based reference model and show that the balanced-tree,
  tail-recursive implementation returns the same answer:
  1. `needed_closed`: `compute_needed` reaches a closed fixed point over direct
     `Nat.add` / `Nat.mul` / `Impossible` sites and transitive calls.
  2. `unneeded_always_safe`: any definition omitted from `compute_needed` never
     overflows `2^64` or reaches `Impossible`.
  3. `fits_exact`: evaluating the derived `_fits` guard equals an independent
     safety oracle (`exec_safe`) on every input — proving both soundness (no
     missed overflow or impossible branch) and non-vacuity (never falsely
     rejects a safe input and never checks untaken `If` or `Match` branches).
  4. `call_count_exact` and `call_count_positive`: `count_expr` counts recursive
     calls along the taken path. `call_count_body` adds the current call, so
     its result is always at least `1`.
  5. `fresh_fits_name_disjoint`, `derive_names_disjoint`, and
     `derive_names_unique`: every generated `_fits` name avoids all existing
     module names and all other generated guard names.
- **Self-translation and AnTT check:** `bun run verify:local` runs
  [scripts/guards-verify.ts](../scripts/guards-verify.ts), which:
  1. runs `bun scripts/build-guards.ts --check` to re-verify `PROOF.bend` and
     confirm `src/guards/preconditions.mjs` is byte-identical to fresh Bend
     2.0.41 output. It does the same for the
     [rule for files under `--out`](#files-that-are-already-under---out);
  2. translates `src/guards/preconditions.bend` itself with
     `b2r --structural --read-back` (and `--check`), requiring the Bend
     `core` checker to confirm every function and equation (`reader=0`,
     `outside=0`, `unread=0`);
  3. when pinned AnTT is installed, checks the unchanged generated
     `specs/Lib.antt` in AnTT. It requires 17 closed equalities against
     `preconditions.mjs` to hold by `refl` and three mutated copies to fail.

### What you still have to trust

The theorems cover the Bend model, not the whole translator. You still trust:

- **The IR bridge:** [src/guards/codec.ts](../src/guards/codec.ts) converts IR
  expressions to Bend data, nests dependent sequential bindings, rejects
  unknown expression kinds and decodes the result. The bridge also relies on
  [operand hoisting](../src/preconditions.ts) and the shared
  [expression traversal](../src/mentions.ts).
- **The remaining TypeScript translator passes:** Bend loading
  (`src/loader.ts`), specialization (`src/specialize.ts`), IR lowering and
  structural/recursive/array/template passes (`src/ir.ts`, `src/structural.ts`,
  `src/recursive.ts`, `src/templates.ts`, `src/cells.ts`,
  `src/applications.ts`), name allocation (`src/names.ts`), Rattle/AnTT
  emission (`src/emit_rattle.ts`), and WebAssembly/WebGPU backends
  (`src/wasm.ts`, `src/gpu.ts`). With `--read-back`, per-crate errors in IR
  lowering and `specs/Lib.antt` emission are checked by `checker/core/` (see
  [roundtrip.md](roundtrip.md)).
- **Bend 2.0.41 and its JavaScript runtime:** checks `PROOF.bend` and compiles
  `preconditions.bend` to `preconditions.mjs`.
- **External verifiers and host toolchains:** Rattle, AnTT, Bun, and `rustc`.

### Files that are already under `--out`

A second Bend program in the CLI decides whether a build may replace or remove
a file that is already there: [src/retention/kernel.bend](../src/retention/kernel.bend).
[src/out.ts](../src/out.ts) reads the manifest and the disk, asks this rule and
does what it says.

- **Laws:** [LAWS.bend](../src/retention/LAWS.bend) has nine. Each of the 88
  inputs falls under exactly one of them. So each of the
  [nine wrong rules](../src/retention/mutants/mutations.json) breaks a law of
  its own. Five of them give away a file that should stay. The other four never
  let go of a file that may change.
- **Check it:** in about two minutes, this proves the laws in AnTT, refutes the
  wrong rules and compares all 88 answers in native Bend, Rust and WebAssembly:

  ```sh
  bun src/cli.ts verify src/retention/kernel.bend --proof antt --require-core \
    --mutations src/retention/mutants --compare native,wasm,rust
  ```

- **What you still have to trust:** the facts that `src/out.ts` hands over
  (does the file have the digest in the manifest, does the build read it, does
  it write the same bytes) and that it obeys the answer.
  [Tests](../src/retention.test.ts) run all 30 cases that can occur on a real
  disk, and show what each wrong rule does there.

The `boot/` sections below remain separate fixed-point demonstrations for a
small emitter and a line-oriented source compiler that the CLI does not call.

## Subset `boot/` Bend proofs

Read [the laws](../boot/LAWS.bend) alongside [the implementation](../boot/backend.bend)
and [the proofs](../boot/PROOF.bend). For `Both`, `EitherBit` and `Invert`,
`preserves` states that `target(lower(g), x, y)` equals `source(g, x, y)`.
The source uses Boolean primitives. The target uses conditional selection.
The proof splits on the gate and the first input, leaving the second input
arbitrary. The three text laws specify the operator spelling and grouping
for arbitrary operand strings. Four more laws cover the routing of the
three Boolean instructions and the formatting of a named `ensures` clause.
`compiled` and `gate` use the same polymorphic `translate` combinator with
different callbacks.

`tree_preservation` extends the value result to every finite tree in the
proof model by structural induction:

```text
execute(compile(e)) = eval(e)
```

The proof uses `preserves` at each internal node. The recursive `Expr` and
`Code` types live in the proof file. The translator does not compile those
types into Rattle. The theorem concerns this Boolean model, not the parsing
of emitted strings, evaluation of arbitrary programs, or the full translator.

`cps_preserves` also proves `cps(e, R, k) == k(eval(e))` for any result
type `R` and continuation `k : Bool -> R`. The recursive case captures
the first result in a closure before evaluating the other operand. The
proof uses the induction hypotheses under different continuations. A
separate [translation check](verification.md) covers the seven runtime
definitions, including the actual text emitter.

## Reproducing the source fixed point

After [setup](../README.md#try-it), run `bun run bootstrap`.

1. `scripts/seed.ts` checks the Bend proof graph, validates all seven
   runtime definitions against the IR and produces two [FIR tapes](FIR.md).
   The ordinary TypeScript emitter produces the reference crate,
   **stage 0**, with all eight named contracts. It runs `--check` to
   compare fresh output against that crate.
2. `scripts/bootstrap.sh` builds stage 0. The stage 0 executable reads
   the tapes, producing **stage 1**. The driver copies
   the build file, manifest, proof scaffolding, entry point and wire. It
   does not copy `src/kernel.rt` or `specs/Lib.antt`.
3. The driver compares the complete stage 1 tree against stage 0, compiles
   stage 1 and runs that executable on the same tapes to make **stage 2**.
   The second comparison also uses stage 0 as the reference. Both files
   under test must match byte for byte. No binary identity claim follows.
   Both executables also compile a second [string formatting program](../examples/brackets),
   including its two contracts. The driver copies the validation sidecar,
   compares the trees, builds the second output and checks eight answers.
4. The stage 1 executable must reject a missing terminator, stack underflow,
   an unknown opcode, a surplus stack value and a second terminator. Replacing
   the first `LogicAnd` with `LogicOr` or `EqualTo` with `SArrow` must
   change the kernel bytes. These tapes have valid framing: the comparator
   detects the wrong operator and the altered contract.

In local mode `scripts/rust-view.ts` removes model declarations, contracts
and Rattle attributes before calling `rustc`. The files compared still
include the Rattle contracts and AnTT definitions. Rust can warn about
redundant parentheses and unused bindings in this projection.

Reference run on macOS arm64, Bun 1.4.4, Rust 1.100.1 and Bend 2.0.41:

| Stage 0, 1 and 2 artifact | SHA-256 |
| --- | --- |
| `src/kernel.rt` | `3783c46200813a831c8747a68fd792b75c80f5b6a0753d00b809dc564639f019` |
| `specs/Lib.antt` | `155905947757a390ffa838a40d674f174498ffbedfdac42f60212ce7d0172fff` |

These hashes identify this run. The check compares freshly generated files
with each other, so a deliberate change need not preserve old hashes.

## Source bootstrap and cross-check

`bun run bootstrap` also runs `bash scripts/source-bootstrap.sh`. The latter
can run alone. It starts from the [source compiler](../boot/source/compiler.bend)
and a handwritten [I/O module](../boot/source/wire.rt).

1. The TypeScript translator produces a seed from the compiler source.
   In parallel conceptually, the pinned Bend JavaScript loader evaluates the same
   source as a separate reference. Neither reference is an input to the
   next generation's source reader.
2. Each native executable reads the original `.bend` files for the source
   compiler, the sample and `boot/backend.bend`. The wire handles lines,
   dispatches signature rendering and supplies a final empty line. The
   Bend code scans characters, tracks quotes and escapes, recognizes
   definitions and matches, builds generic signatures and produces Rust
   dialect source. It receives no FIR, prebuilt syntax tree or ready-made
   function bodies. The driver supplies the same wire and build scaffolding
   and invokes the host toolchain on the output. The three sets of source
   bytes must agree with the pinned evaluator. Local Rust mode also compares
   the second and third executables, built with the same relative paths.
3. The last compiler compiles the real emission core from `boot/backend.bend`.
   Only **after** that compiler exits does the driver give the newly built
   emitter the two FIR tapes. Both outputs must equal the original checked
   pair. The [separate checker](certificates.md) then reconstructs the
   seven scalar proof obligations from that pair, using a pinned commitment.
4. An unterminated quotation must fail without output. The sample and a
   source variant with operands swapped must compile to different code and
   return the two distinct expected strings when run.

This is a self-hosting **source subset**, not the whole CLI. The source
compiler accepts the line-oriented spelling used by the fixtures: Base
imports, nullary enum variants, single-line signatures, explicit function
calls, selected primitives, concatenation, and one-level matches with
blank-line termination. It does not parse all Bend grammar, independently
type-check source, or regenerate the TypeScript passes. It emits the Rust
dialect, not proof obligations. Only feed it trusted checked programs.
The larger translator, Bend checker, wire, FIR construction and host
compiler remain separate. The identical binaries are a reproducibility
observation in one environment, not a proof of semantic correctness.

## Rattle verification

The separate `bun run verify` path requires a writable x86-64-v3 Linux
checkout of [Rattle at the reference revision](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle).
Follow the upstream bootstrap instructions first. Set `RATTLE_ROOT` to the
absolute path of its `rattle/` directory containing `build/rattle` and
`MODULE.bazel`. Provide `bazel` on `PATH`. Set `BAZEL_USER_ROOT` if needed.
The scripts rely on your checkout; they do not authenticate it.

The Linux driver creates new `b2r_*` packages under that root. It requests
normal Bazel proofs with `--define checked=off` to avoid importing a released
proof cache. For binaries it requires the theorem and checks the published
executable against the verdict. It rejects an axiom list and disallowed
build options. The probe is a library and has no executable verdict.
To run just the self-emitter on that host, use
`bash scripts/bootstrap.sh --rattle`. Keep the printed artifact directories
for inspection, outside your source distribution.

The reference run above used the Rust projection. It supplies no Linux
verdict for the emitter. Even a successful Linux run would check contracts
against the generated specifications. A common error in code and specification
can survive that check, just as a deterministic compiler bug can survive
a fixed point. Review the Bend checker, TypeScript lowering, wire, generated
specifications, proof tooling and host compiler as separate trust boundaries.
