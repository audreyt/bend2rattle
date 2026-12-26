# Prove a law in Lean and use it in Mathlib

Can a batch of transfers create money? Start with the Bend rule for a
single transfer. Generate a Lean library and use its theorem, without
defining a second `transfer` in the client.

Use a checkout of this release. Install Bun 1.4.4 and put **Lean and Lake
4.37.1** on `PATH`. `setup` installs the pinned Bend compiler, not Lean.
Run the following from the repository root in Bash. With the installed
package you can replace `bun src/cli.ts` with `b2r`; the example inputs
are in the checkout, not the npm tarball.

```sh
bun src/cli.ts setup
work=$(mktemp -d)
src=examples/transfer
args=(--kernel "$src/kernel.bend" --laws "$src/LAWS.bend"
      --proof "$src/PROOF.bend" --out "$work/single")
bun src/cli.ts lean "${args[@]}"
bun src/cli.ts lean "${args[@]}" --check --json
```

The first call requires a path that does not exist. After checking the
generated source it writes `B2R.lean`, `lean-toolchain` and `lakefile.toml`.
The second call regenerates all three, checks their bytes and runs Lean
on the fresh source, not the copy already on disk. Put your own work in
a separate project. The JSON receipt reports the version, the number of
laws checked and the axioms Lean found.

`--proof` is a **Bend** proof, checked by Bend. Omit it to ask Lean to
prove the translated laws without a supplied Bend proof. Without `--laws`
there is no law to prove. The generated module imports only `Std`.
It must elaborate with every requested theorem checked. The permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`; neither `sorry`
nor `native_decide` is accepted.

## Go from one transfer to a batch

To check the version in this repository with Lean alone, start in
[`examples/lean-mathlib`](../examples/lean-mathlib) and run `lake build`.
It imports the [generated library](../examples/generated-transfer/B2R.lean)
checked into this release. CI requires the library to match fresh output
byte for byte. No Bun installation or Bend cache is needed for that build.

The [client](../examples/lean-mathlib/TransferClient.lean) imports `B2R`
and one Mathlib module. For an arbitrary finite set of indices, it applies
`Finset.sum_congr` and uses the generated `B2R.law_transfer_keeps_total`
at each index. The result compares sums of independent pairs of balances,
not a sequence of withdrawals from a shared account.

The second theorem, `batch_total`, is about the generated `batch` itself.
The Bend program requests a GPU with `tree!(depth, 0n, amount)`. The leaves
are independent: leaf `i` starts with balances `(i, 1)` and transfers
`amount` if it can. By induction, the two children of a node account
for adjacent ranges of indices. `Finset.sum_range_add` joins their sums.
For every depth and amount, the total is the sum of `i + 1` over the
first `2 ^ depth` indices.

Generate the library used by both theorems. The [batch](../examples/transfer/batch.bend)
imports the original transfer function. This time Lean proves the
single-transfer law without the Bend proof. The imported functions are
named `kernel_transfer` and `kernel_sum` in the generated module.

```sh
bun src/cli.ts lean --kernel "$src/batch.bend" --laws "$src/BatchLaws.bend" \
  --out "$work/generated-transfer"
mkdir "$work/client"
cp examples/lean-mathlib/{TransferClient.lean,lean-toolchain,lakefile.toml,lake-manifest.json} "$work/client/"
(
  cd "$work/client"
  export MATHLIB_NO_CACHE_ON_UPDATE=1
  lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic
  lake build
)
```

This part downloads Mathlib and its dependencies. The [Lake file](../examples/lean-mathlib/lakefile.toml)
pins Mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
and resolves `b2r` to the sibling `generated-transfer` directory.
`#print axioms transfers_preserve_batch_total` reports `propext`,
`Classical.choice` and `Quot.sound` for this example.

This is **native Lean**. The separate [`b2r mathlib`](mathlib.md) command
checks an **AnTT** project. Neither command translates an existing Lean
proof into AnTT or vice versa.

## Prove the list and tree laws

For a fold that returns a list **and** a final state, the induction
hypothesis must work from the state reached after the first element.
The [stateful example](../scripts/lean-fixtures/stateful) maps requests
to replies. Its split law starts the suffix from the last state of the
prefix, not the original state. The length law needs no arithmetic about
how a reply is computed. Run both after seven scalar laws:

```sh
fixture=scripts/lean-fixtures/stateful
fold_work=$(mktemp -d)
bun src/cli.ts lean --kernel "$fixture/kernel.bend" --laws "$fixture/LAWS.bend" \
  --out "$fold_work/client" --json
```

Look for `checkedLaws: 9` in the JSON. A failed proof reports the earliest
elaboration errors with their locations. An unsolved goal can make Lean
report a dependency on `sorryAx` later; that is not the original error.
The verifier still rejects a dependency on that axiom.

### Sorting and reversal

Run the [13 laws](../examples/lists/LAWS.bend) against the
[original kernel](../examples/lists/kernel.bend) without a Bend proof:

```sh
list_work=$(mktemp -d)
args=(--kernel examples/lists/kernel.bend --laws examples/lists/LAWS.bend
      --out "$list_work/client")
bun src/cli.ts lean "${args[@]}" --json
bun src/cli.ts lean "${args[@]}" --check --json
```

Look for `"expectedLaws": 13` and `"checkedLaws": 13` in each receipt.
You can pass a Lean `List Nat` to `B2R.sort`. `B2R.law_sort_sorted`
proves the result is ordered. `B2R.law_times_sort` proves that each
number occurs as often as it did in the input, including duplicates.
The insertion step needs a sorted input: inserting `0` into `[2, 1]`
gives `[0, 2, 1]`.

For structural induction, put helper laws before the laws that use them.
In `law_reverse_onto_twice`, the induction hypothesis quantifies over the
other lists so it still applies after the accumulator changes.
`law_reverse_twice` uses that theorem with empty lists. In the tree proof,
`law_mirror_twice` uses an induction hypothesis for each child.

## Run the same batch on Metal or CUDA

This optional step uses **Bend 2.0.41's native compiler**, not Lean or
`b2r`'s [WebGPU backend](wasm.md#on-a-gpu). Use a Mac with Metal, or
Linux with CUDA 12 or 13, a compatible device and Clang 19 or newer.
On macOS use Apple Clang 17 or newer. From the checkout root:

```sh
gpu_dir=$(mktemp -d)
bend examples/transfer/gpu.bend -o "$gpu_dir/batch" || exit 1
test -s "$gpu_dir/batch.gpu" || exit 1
for mode in off 1GB; do
  result=$("$gpu_dir/batch" +RTS --threads 2 --gpu "$mode") || exit 1
  printf '%s: %s\n' "$mode" "$result"
  test "$result" = '67100672 67125248' || exit 1
done
```

The first run uses the CPU. The second requires the GPU with a 1 GiB
heap. For the 16,384 leaves and an amount of 8,192, half the payers
can pay. Each side matters: a no-op would give `134209536 16384`,
with **the same total** of 134,225,920. Both CPU runs, Metal on an
Apple M5 Max and CUDA on an NVIDIA RTX 5090 gave the expected pair.
This checks one input, not speed. The Lean theorem uses mathematical
naturals and says nothing about scheduling, memory bounds, overflow
or the correctness of a compiled GPU program.

## Why check the translation separately?

A transfer that does nothing also conserves money. Lean can prove the
total is unchanged even if the translator forgot to move the money.
For an independent, finite check of the module you just generated, run:

```sh
bun checker/lean_audit.ts --kernel "$src/kernel.bend" --laws "$src/LAWS.bend" \
  --lean "$work/single" --contract scripts/lean-fixtures/transfer.json
```

The audit reads the Bend source without the emitter. It compares function
results, law statements on sample inputs and the effect of substituting
other functions in the laws. `bun run verify:lean` includes a control
where Lean proves the total for a no-op transfer and this audit rejects
the translation. **A passing sample is not an equivalence proof.** Use
this tool only on your own generated code: running Lean is not a sandbox.
The [Bend read-back check](roundtrip.md) applies to the AnTT target,
not this Lean module. Neither check proves that a binary implements it.

## Limits

Start with pure functions over `Nat`, `Bool`, pairs, lists and monomorphic
algebraic data types. The [permissions example](../examples/permissions)
uses pattern matching and three laws. The translator maps concrete Base
lists to Lean `List` when it can translate the element type independently.
For [pure string readers](../scripts/lean-fixtures/colors), the emitter
translates the checked Base `String.eq` and `Char.is_eq` bodies. Each
`SCon` holds a `UInt32`, not a Lean Unicode `Char`: every Bend character
value is representable. Literals use their numeric constructor fields.
The `UInt32` field enforces the IR's per-character bound. Only the exact
recursive bound on a top-level string binder is discharged; the two
`String.eq … = false` hypotheses in `unknown` remain separate.

General string operations, strings inside other ADTs (including lists),
standalone `Char` and `U32`, `Word`, `F32`, arrays, maps and IO remain
outside this fragment. The finite audit rejects lists and
other recursive data types. A valid law can also be beyond the generated
tactics. Failure to find a proof is not a refutation.

Exit `1` means rejection, a mismatch or failed verification; `2` means
usage or a missing input/tool; `3` means a resource limit. The separate
[finite probability example](../examples/lean-lifetime) is written directly
in Lean. It proves bounds given hypotheses, not that a polling application
satisfies those hypotheses.
