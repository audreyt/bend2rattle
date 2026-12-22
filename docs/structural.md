# Structural mode

`--structural` is the route to the entire language. It gives every closed Bend
type one target datatype and translates Base definitions from their own Bend
source. The other modes keep their interfaces; use them when you want borrowed
strings and slices, or a small existing ABI.

```sh
bun src/cli.ts --compiler-lock bend-compiler.lock.json --structural \
  --kernel kernel.bend --crate-name example --out out/example
```

See [coverage](coverage.md) for what it accepts today.

## Types

`Bool`, `Nat`, `U32` and `Char` have a native form: `bool`, `u64`, `u32` and
a `u32` that holds the code point. Every other type becomes a datatype, with
one copy per choice of type arguments. `List<Nat>` is `ListNat` with
constructors `NilNat` and `ConNat`. `Nat & Bool` is `PairNatBool`. `String` is
`Text`, a list of characters, as in Base. Quantities, erased fields and proof
fields leave no trace. A field of the same type is boxed.

## Functions

A generic function becomes one ordinary function per choice of types. A
function that takes or returns another function is expanded where it is called.
When a helper only exists to be called back by a recursive function, it is
folded into that function. The translator then looks for one parameter that
every recursive call replaces by a strict part of itself, and refuses the
definition if there is none.

The operations that Bend's compiler runs on machine words use the matching
Rust operation: wrapping `U32` arithmetic, shifts, comparisons, and `Nat`
addition, multiplication and division. Everything else in Base is translated.

A function that adds or multiplies `Nat`s, itself or through a call, gets a
precondition: `requires fits { specs.f_fits x ≡ true }`. The translator derives
`f_fits` from the body of `f`. It says that every sum and product on the way
stays below 2^64. A caller has to prove it.

## Where the two can differ

* Bend stops at a `Nat` above 2^48-1. The target needs a proof that every sum
  and product stays below 2^64, and the Rust projection stops there.
* Bend stops when a `U32` that is not a Unicode scalar value becomes a `Char`.
  The target keeps the number, which is what the definition in Base says.
* An array is a tree here, as in its definition. Bend's runtime keeps it flat,
  so reading and writing are slower in the target.

## Evidence

`bun scripts/differential.ts` runs every accepted probe in both runtimes, on up
to 48 generated inputs each. `bun scripts/survey.ts OUT` writes the same probes
as Rattle libraries, to see how many a real Rattle proves without help.

On 2026-12-22 a bootstrapped Linux Rattle proved 327 of 328 such libraries as
generated, with no axioms and no written proofs. The one left is the probe for
`Nat.read.if`, where the default tactic does not follow the digits of a number.
As a negative control, four of the libraries got one false equation in
`specs/`: for `List.length`, `Map.size`, `Nat.double` and `U32.add`. Rattle
rejected all four, each at the contract that ties the code to that equation.

A proof here says that the function ends, and that its result equals its
definition in `specs/`, for every input that meets its precondition. The
translator writes that definition too. That it means the same as the Bend
source rests on the translator and on the differential tests, not on a proof.
