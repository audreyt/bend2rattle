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
      --proof "$src/PROOF.bend" --out "$work/generated-transfer")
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

```sh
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

## Why check the translation separately?

A transfer that does nothing also conserves money. Lean can prove the
total is unchanged even if the translator forgot to move the money.
For an independent, finite check of the module you just generated, run:

```sh
bun checker/lean_audit.ts --kernel "$src/kernel.bend" --laws "$src/LAWS.bend" \
  --lean "$work/generated-transfer" --contract scripts/lean-fixtures/transfer.json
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

Start with pure functions over `Nat`, `Bool`, pairs and monomorphic
algebraic data types. The [permissions example](../examples/permissions)
uses pattern matching and three laws. Some structural recursion works;
the finite audit has a narrower domain and rejects recursive data types.
Do not assume the coverage of the Rattle backend: lists, strings, `U32`,
`Word`, `F32` and IO are outside this Lean fragment. A valid law can also
be beyond the generated tactics. Failure to find a proof is not a refutation.

Exit `1` means rejection, a mismatch or failed verification; `2` means
usage or a missing input/tool; `3` means a resource limit. The separate
[finite probability example](../examples/lean-lifetime) is written directly
in Lean. It proves bounds given hypotheses, not that a polling application
satisfies those hypotheses.
