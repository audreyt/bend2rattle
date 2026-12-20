# What the bootstrap checks

## Bend proofs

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

After [setup](../README.md#run-locally), run `bun run bootstrap`.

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

Reference run on macOS arm64, Bun 1.4.4, Rust 1.100.1 and Bend 2.0.16:

| Stage 0, 1 and 2 artifact | SHA-256 |
| --- | --- |
| `src/kernel.rt` | `3783c46200813a831c8747a68fd792b75c80f5b6a0753d00b809dc564639f019` |
| `specs/Lib.antt` | `155905947757a390ffa838a40d674f174498ffbedfdac42f60212ce7d0172fff` |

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
