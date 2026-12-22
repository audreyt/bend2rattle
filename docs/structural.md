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

`Bool`, `Nat`, `U32`, `Char` and `F32` have a native form: `bool`, `u64`, `u32`,
a `u32` that holds the code point, and `MaybeNan<f32>`, a float whose NaN has no
bits. Every other type becomes a datatype, with one copy per choice of type
arguments. `List<Nat>` is `ListNat` with constructors `NilNat` and `ConNat`.
`Nat & Bool` is `PairNatBool`. `String` is `Text`, a list of characters, as in
Base. Quantities, erased fields and proof fields leave no trace. A field of the
same type is boxed.

An index leaves no trace either. `Word(n)` is one datatype `Word` for every
length `n`. Bend uses the length to rule out branches, such as an empty word
of length 3. The target has `unreachable!()` there, and the function gets a
precondition that says the branch is not taken; see [functions](#functions). A program that
takes a `U32` or an `F32` apart into its word of bits, or builds one from a
word, goes through two generated functions, `U32.to_word` and `U32.of_word`.

Base only declares the `F32` operations. Bend's runtime rounds each result to
32 bits, and so does the target. Its specs use Rattle's IEEE 754 definitions
for arithmetic, comparison and rounding. For `exp`, `sin`, `pow` and the like
they use Rattle's own models of the 64-bit functions, then round. `F32.show`
and `F32.read` are not supported yet.

## Functions

A generic function becomes one ordinary function per choice of types. A
function that takes or returns another function is expanded where it is called;
one that only the host calls is described [below](#functions-from-outside).
When a helper only exists to be called back by a recursive function, it is
folded into that function. The translator then looks for one parameter that
every recursive call replaces by a strict part of itself, and refuses the
definition if there is none.

The operations that Bend's compiler runs on machine words use the matching
Rust operation: wrapping `U32` arithmetic, shifts, comparisons, and `Nat`
addition, multiplication and division. Everything else in Base is translated.

A function that adds or multiplies `Nat`s or has a branch that an index rules
out, itself or through a call, gets a precondition:
`requires fits { specs.f_fits x ≡ true }`. The translator derives `f_fits` from
the body of `f`. It says that every sum and product on the way stays below 2^64
and that no such branch is taken. A caller has to prove it. In the specs, a
ruled-out branch has an arbitrary value, which the precondition keeps out of
reach.

## IO programs

Rattle does not let a function that is proved to end do IO by itself. So an
`IO(A)` becomes a datatype `StepA` that says what comes next:

* `EmitA(value)`: the program is done.
* `HaltA(code, message)`: it stopped, as with `IO.die`.
* One constructor for each action that Bend's runtime performs, such as
  `IOPrintA(text, next)`. The host performs it and calls
  `resume_after_...(next, answer)` for the following step.

`next` holds the variables that the rest of the program still needs, and
nothing else. A `File`, `Socket`, `Window`, `Audio` or `Chan` is a number that
the host chose; the target only passes it on. Each step is an ordinary function
with the same contract as any other.

The host is yours to write, and trusted. It has to answer each request once,
in order, and to meet the precondition of `resume_after_...` if there is one.
Bend's own actions are not part of this translation: the tests compare what is
asked for, with which arguments, and what the program does with an answer. They
do not open a file or a window.

A program that ends by calling itself or another, as `List.for_each` does, goes
back to the start of that one. A recursive call with more to do after it is
refused: that would need a stack of what is left.

## Functions from outside

An exported function can take a function or an IO program as an argument, or a
datatype that holds one, such as `App`. The target cannot run it. It is a number
that the host chose, and a call of it is a request, `CallFn...(f, x, next)`, like
any action of an IO program. So a function that makes such a call returns a
`StepA` too, even if it does no IO in Bend. The host is trusted to answer the
same call in the same way, as a Bend function would.

A program that the kernel makes for the host to run, as in `IO.fork`, is a value
of a type such as `IOBool`. If it is `IOBoolHandle(id)` it is one of the host's
own. If not, `start_iobool(program)` gives its first step.

Inside the kernel, a function that takes or returns another is still expanded
where it is called, so nothing of this shows. A lambda that is stored in a
datatype and returned to the host is refused.

## Where the two can differ

* Functions such as `F32.sin` have no exact definition in Bend: its answer comes
  from the platform's mathematical library. A last digit may differ.
* `F32.pow(1.0, x)` for a NaN or infinite `x` is a NaN in Bend's JavaScript and
  1 in its C. The target gives a NaN.
* `F32.bits` of a NaN is always `0x7fc00000` in the target.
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

On 2026-12-22 a bootstrapped Linux Rattle proved 486 of 488 such libraries as
generated, with no axioms and no written proofs. The default tactic does not
finish two: `Nat.read.if`, which follows the digits of a number, and
`F32.bits`, which needs a fact about turning bits into a float and back.
As a negative control, twelve of the libraries got one false equation in
`specs/`: for `List.length`, `Map.size`, `Nat.double`, `U32.add`, `F32.add`,
`F32.sin`, `Word.not`, `IO.die`, `TCP.send`, `Maybe.map`, `IO.fork` and one step
of a longer IO program. Rattle rejected all twelve, each at the contract that
ties the code to that equation.

The differential tests run the Rust projection, where `F32.sin` and its kind
come from Rust's library. Rattle's own versions are proved against its models,
but were not run against Bend.

A proof here says that the function ends, and that its result equals its
definition in `specs/`, for every input that meets its precondition. The
translator writes that definition too. That it means the same as the Bend
source rests on the translator and on the differential tests, not on a proof.
