# What the bootstrap checks

## Bend proofs

Read [the laws](../boot/LAWS.bend) alongside [the implementation](../boot/backend.bend)
and [the proofs](../boot/PROOF.bend). For `Both`, `EitherBit` and `Invert`,
`preserves` states that `target(lower(g), x, y)` equals `source(g, x, y)`.
The source uses Boolean primitives. The target uses conditional selection.
The proof splits on the gate and the first input, leaving the second input
arbitrary. The three text laws specify the operator spelling and grouping
for arbitrary operand strings.

`tree_preservation` extends the value result to every finite tree in the
proof model by structural induction:

```text
execute(compile(e)) = eval(e)
```

The proof uses `preserves` at each internal node. The recursive `Expr` and
`Code` types live in the proof file. The translator does not compile those
types into Rattle. The theorem concerns this Boolean model, not the parsing
of emitted strings, evaluation of arbitrary programs, or the full translator.

## Reproducing the source fixed point

After [setup](../README.md#run-locally), run `bun run bootstrap`.

1. `scripts/seed.ts` checks the complete Bend proof graph and emits a
   `contracts` crate with the four named laws. Separately, it lowers the
   implementation without law attachments into two [FIR tapes](FIR.md).
   The ordinary TypeScript emitter produces the law-free reference crate,
   **stage 0**, directly from checked Bend. Both crates undergo `--check`.
2. `scripts/bootstrap.sh` builds the contracts crate and stage 0. The stage 0
   executable reads the tapes, producing **stage 1**. The driver copies
   the build file, manifest, proof scaffolding, entry point and wire. It
   does not copy `src/kernel.rt` or `specs/Lib.antt`.
3. The driver compares the complete stage 1 tree against stage 0, compiles
   stage 1 and runs that executable on the same tapes to make **stage 2**.
   The second comparison also uses stage 0 as the reference. Both files
   under test must match byte for byte. No binary identity claim follows.
4. The stage 1 executable must reject a missing terminator, stack underflow,
   an unknown opcode, a surplus stack value and a second terminator. Replacing
   the first `LogicAnd` with `LogicOr` must produce different kernel bytes.
   This last tape is valid: the comparator, not the decoder, detects the bug.

In local mode `scripts/rust-view.ts` removes model declarations, contracts
and Rattle attributes before calling `rustc`. The files compared still
include the Rattle contracts and AnTT definitions. Rust can warn about
redundant parentheses and unused bindings in this projection.

Reference run on macOS arm64, Bun 1.4.4, Rust 1.100.1 and Bend 2.0.16:

| Stage 0, 1 and 2 artifact | SHA-256 |
| --- | --- |
| `src/kernel.rt` | `6989eaa501af722e26ed874b4f6bc8a3b370c41c8d32409514115216573ed972` |
| `specs/Lib.antt` | `6042252c89ee2ee8dec04c17b1817f2d11641a6cabe6186ddd41746371d3a606` |

These hashes identify this run. The check compares freshly generated files
with each other, so a deliberate change need not preserve old hashes.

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
