# Structural mode

`--structural` is the route to the entire language. It gives every closed Bend
type one target datatype and translates Base definitions from their own Bend
source. The other modes keep their interfaces; use them when you want borrowed
strings and slices, or a small existing ABI.

```sh
bun src/cli.ts --compiler-lock bend-compiler.lock.json --structural \
  --kernel kernel.bend --crate-name example --out out/example
```

See [coverage](coverage.md) for what it accepts today. Add `--read-back` to get files
only if Bend proves that the definitions in `specs/` say the same as your program; see
[the round trip](roundtrip.md).

## Names

Bend names come first. If two names look the same in Rust or AnTT, the first
in the source keeps that spelling. The other gets a number, as in `probe_2`.
Generated names, including frames and their resume functions, come last.
Names reserved by Rust's prelude, primitive types, or translator support code
(such as `Vec`, `Box`, `Option`, `usize`, `std`, or `Model`) are kept free, so
a Bend type with one of those names gets a number (`Vec2`, `Box2`) or, for a
user `String`, `OwnString`. User names starting with internal prefixes (`b2r_`
or `rt_list_`) get a `b_` prefix so they never shadow generated bindings in
Rust, WGSL, or WebAssembly glue.
If you call a type `Text`, Bend's `String` becomes `Text2`. A constructor with
the name of a type, or with one that Rattle keeps for itself, gets `Mk` in
front, as in `MkUnit`. When two imports
have the same short name, `bend2rattle.manifest.json` keeps the full Bend
paths alongside the target names.

## Types

`Bool`, `Nat`, `U32`, `Char` and `F32` have a native form: `bool`, `u64`, `u32`,
a `u32` that holds the code point, and `MaybeNan<f32>`, a float whose NaN has no
bits. Every other type becomes a datatype, with one copy per choice of type
arguments. `List<Nat>` is `ListNat` with constructors `NilNat` and `ConNat`.
`Nat & Bool` is `PairNatBool`. `String` is `Text`, a list of characters, as in
Base. Types and quantities have no runtime payload, even without a `-`.
They can still decide which copy to use. A type template such as `Pick(~Nat)`
is evaluated with its actual arguments. An erased field or a proof takes no
space in the record.

A field that leads back to its own type is boxed. Types that contain each other,
such as a tree with a `List` of trees, are declared in one block and get a
written `Clone`, whose contract says that the copy equals the original.

An index leaves no trace either. `Word(n)` is one datatype `Word` for every
length `n`. Bend uses the length to rule out branches, such as an empty word
of length 3. The target has `unreachable!()` there, and the function gets a
precondition that says the branch is not taken; see [functions](#functions). A program that
takes a `U32` or an `F32` apart into its word of bits, or builds one from a
word, goes through two generated functions, `U32.to_word` and `U32.of_word`.

## Literals

Bend checks a number pattern one bit or one successor at a time. The
translator reads that tree back as a row of `if` and `else if` tests.
This works inside a tuple or another constructor too. The tests compare
`F32` bits, so the two zeros are distinct. A program that uses the bits
themselves still gets a `Word`.

The tree already says which case wins when patterns overlap. The translator
combines defaults only if they agree. A default can return the original
number. Only the branch taken has to meet its `fits` condition.

A text of two or more characters gets one name per crate. For example,
`IO.print("yes")` uses `lit_yes()` in Rust and `lit_yes` in the specs.
A comment above the function shows the text. A whole-string pattern uses
the same name and the `String.eq` from Base. A pattern that binds the tail
still takes the string apart.

Long texts and literal lists of numbers or characters come in parts of at
most 24 elements. Each part calls the next and has its own `def_eq` proof.
For a table of more than 100 cases, one proof can exceed the tactic's step
limit. If the table needs only its input number and makes no calls, it is
split into functions of at most 64 cases. A miss continues in the next one.

## Other types

A type can also be chosen by a value, as in a `T(b)` that is `Nat` for one `b`
and `List<Bool>` for the other. The target has a datatype with one constructor
for each choice, `TNat` and `TListBool`. The translator adds and removes these
tags where Bend knows the choice. Two kinds of list can both have a `Nil`.
The type Bend checked in that branch tells the translator which list to build
or take apart. If the choice is still unknown, it refuses to guess.

The same rule applies inside a field. A record at `True` and one at `False`
share a layout that covers both choices. If a function builds a recursive
type at a variable depth, a caller that knows the depth uses that same type.
The target does not unroll it into a different nest of pairs.

One choice can be a function. A `Box` that holds either `Nat` or
`Nat -> Nat` stores the number under one tag and a closure under the other.
A call takes off the function tag before applying the closure. The tag check
is part of the precondition. For a pair of choices, the translator opens the
pair once and checks each field. If the index is a record that only wraps
types, those types count as type arguments instead.

In `Pack{-A: Type, x: A}` the program can move `x` but does not know its type.
The host gives such a value a number. When the program packs a value itself,
the target keeps the value with a tag for its type. For `x: List<A>` only the
elements are hidden. The program can still take the list apart. A field that
proves `A` equals a known type lets the target use that type directly. It cannot
turn a host function on `Nat` into one on hidden values. That would change
what the host must accept and return, so the translator refuses it.

A type without a value, such as `Empty`, holds Rust's `Infallible`, so no code
can make one. A Rattle contract gives such a type one value all the same, and
so do the specs: `EmptyNever`. What a function gives for it means nothing.
Where a proof turns another value into one of such a type, no call can get
there, and the precondition says so: it is false.

Base only declares the basic `F32` operations. Bend's runtime rounds each
result to 32 bits, and so does the target. Its specs use Rattle's IEEE 754 definitions
for arithmetic, comparison and rounding. For `exp`, `sin`, `pow` and the like
they use Rattle's own models of the 64-bit functions, then round.

Base does not say what `F32.show`, `F32.read` and the atomic operations on an
array do either. [runtime.bend](../src/runtime.bend) does, in Bend. For the
texts of floats it uses only whole numbers and lists of digits. Bend checks that
file each time it is loaded, and it is translated like the rest of Base. Nobody
proved that it does the same as Bend's runtime. The tests compare the two.

## Functions

Structural mode can keep a type parameter on a function or a record and
quantify over it in a law. For functions that require specialization, it
emits one instance per concrete choice of types and reports functions
with no such uses. The translator first tries to expand a function that takes or returns another function at
each call. This often leaves no function values at all.

A function can stay in a field. Expansion can also reach the same function
again, or run out of room. Then the translator keeps functions as data.
For example, `Nat -> Nat` becomes `FnNatToNat`. Each lambda or partial
application gets a constructor. Its fields hold the values it needs later.
A named function may need no fields. `apply_fn_nat_to_nat(f, x)` matches
on `f` and runs the chosen body.

A function can also return a pair by taking a result type `R` and a
consumer `A -> B -> R`. When a recursive producer does this, the translator
can build the pair once and pass the two fields to each consumer. This also
works for more fields. It does not give an arbitrary polymorphic function
a single runtime type.

The number of specializations must be finite. A recursive call from
`grow(A, n)` to `grow(Dup<A>, p)` changes the type at every step, even if
`p` is smaller than `n`. The translator refuses that call before building
the next instance. A growing value index alone need not change the layout.

A lambda can make another of the same type. The inner one keeps the outer
argument in a field, apart from the argument it will get when called.
Applying `x => f(f(x))` can descend twice on the same field `f`, even if
the function that builds the closure descends on a list or a number.

Of functions that call each other, the one that takes an argument apart stands
for the recursion, and the others are folded into it. Used on its own, such a
helper is a function without recursion that calls the first one.

The translator first looks for one parameter that gets smaller in every
recursive call. If there is none, it reads each call from left to right.
The arguments must stay the same until one becomes a strict part of its
original value. Later arguments can change freely. This is lexicographic
order. For example, a merge can take the tail of either list. If neither
test works, the translator refuses the function, even with `@unsafe`.

AnTT checks this order on the patterns in the equations. Rattle needs a
single number. For lexicographic recursion the specs count one for the
current call plus the counts of all its recursive calls, including calls
inside arguments. Rust never computes this count.

The operations that Bend's compiler runs on machine words use the matching
Rust operation: wrapping `U32` arithmetic, shifts, comparisons, and `Nat`
addition, multiplication and division.

A function that adds or multiplies `Nat`s or has a branch that an index rules
out, itself or through a call, gets a precondition:
`requires fits { specs.f_fits x ≡ true }`. The translator derives `f_fits` from
the body of `f`. It says that every sum and product on the way stays below 2^64
and that no such branch is taken. A caller has to prove it. In the specs, a
ruled-out branch has an arbitrary value, which the precondition keeps out of
reach.

## Laws

Add `--laws LAWS.bend`. A law here speaks about the definitions in `specs/`, and the
`def_eq` contract of each function ties the running code to those. So a law needs no
precondition, even where the code has one. If only a law mentions a function, that
function is translated too.

With `--laws-module`, all laws go to one file, `src/laws.rt`, with the comments and
the order of `LAWS.bend`. Without it, they are functions with an empty body in
`src/kernel.rt`.

`LAWS.bend` can define functions and types of its own, and import other modules. They
are translated if a law uses them.

A law says that two things are equal, `{a == b : T}`, that they differ, `{a != b : T}`,
or that one of two such statements holds, with `|`. It can have any number of
conditions of the same kinds, and `&` makes one of two. A condition can have a name, as
in `def Small(n: Nat) -> Type`. It can also be a proof in a record, or come from
`for n: Nat where Small(n)`. The translated law spells it out.
[`examples/laws`](../examples/laws/LAWS.bend) has most of these.

The translator refuses a law with `exs`, a law about every type, as with `for -A: Data`,
and one with a condition that has a "for all" inside or is defined by recursion. State a
law about every type for the types that you use. A proof deeper inside a value, such as in the items
of a list, is gone. A law about such a value has to hold without it.

You do not need to write an upper bound for `U32` or `Char`, or a length
condition for `Word(n)`. The translator adds these conditions to the law.
It also checks fields inside nested records, lists, trees, arrays, options,
pairs, strings and supported indexed families. It writes `b2r_word_len`,
`b2r_len_*` or `b2r_in_*` helpers in `specs/Lib.antt` only when a law needs
them. If you wrote a bound yourself, it stays in the law.

With `--read-back`, Bend proves that each translated law and yours
[follow from each other](roundtrip.md#read-the-laws-back).

You can prove the laws in Bend. With `--proof PROOF.bend`, Bend has to accept every
proof before anything is translated. A proof that relies on `@unsafe` does not count,
as in Bend's own verdict. Rattle never sees that proof. With `--allow-unproved-laws` you
leave it out, and the manifest says so. Then the translator refuses a law that would
[say less in Rattle](roundtrip.md#read-the-laws-back), such as one about every function.

Either way, Rattle has to prove each law again. The translator writes that proof in
`proofs/Lib.antt`:

* If functions in the law recurse on one of its variables, the proof takes that
  variable apart. The law is then known for the smaller parts.
* The laws higher up in `LAWS.bend` can be used, if they lead from the functions of
  this law to others.
* Rattle's tactic opens the definitions and looks for the rest, by cases and
  arithmetic.

This is the proof that joining a list with the empty one changes nothing:

```text
law-join_nothing : (xs : specs.ListNat) → ((specs.join (xs) (specs.NilNat)) ≡ xs)
unfolding specs.join
law-join_nothing specs.NilNat = grind (default_tactic)
law-join_nothing (specs.ConNat xs_part xs_part_2) = grind (default_tactic, law-join_nothing xs_part_2)
```

If the tactic finds no proof, the build stops and shows where. Then state a step on
the way as a law of its own, above the other one. For example, a function with an
accumulator needs a law for every value of that accumulator. The tactic knows little
about bit operations and about the arithmetic of `F32`. For such a law, write the
proof in `proofs/Lib.antt` by hand.

## Shared arrays

`Array.fork(a)` gives two names for the same array. A write through either
name changes what the other reads. The same holds when an `@unsafe` function
uses one array twice. `Array.join(a, b)` returns `a`, but the call that gives
`b` runs too.

The translation picks one order, that of Bend's single-threaded JavaScript
runtime. Arguments and fields run from left to right. In `l r = f(a) g(a)`,
`f` runs first. A match — including a match on number, character, or string
literals — runs only the chosen arm. `Bool.pick` is a function call, so it
evaluates its condition and both branch arguments from left to right before
choosing; when it returns a function applied to arguments, those arguments run
once and only the chosen function runs. A `let` used in just one arm runs
before the choice, even when the other arm wins, and a bound zero-argument
array producer or literal runs once rather than being duplicated at each use.
An unused `let` does not run. If it was the only use of another `let`, neither runs.

This is one answer Bend can give. When two lanes race on a cell, running
them together can give another. The proof is for the fixed order. It does
not say that the lanes can run in any order.

The host still passes and receives arrays by value. Each input array gets a
fresh block. Inside a program that shares arrays, a number names a block in
`cells`. A function takes `cells` and returns it with its answer. To update
an array it takes out the block, runs the operation from Base on its tree
and puts the tree back at the same index. A missing block or a block of the
wrong type makes the function's `_fits` false.

`Array.clone` makes one new block and keeps the original. Building an array
makes a new block too. Matching a node copies the two halves; an array held
inside a cell still has its old index. A function that recurses down the
tree sees the tree itself, so the proof can use its size.

An IO request shows the host the contents of an array. Its `next` keeps
`cells` for the resume function. Pass it back unchanged.

The translator refuses separate laws for shared arrays: a law has no place
to pass `cells` between calls. It also refuses a suspended function that
captures shared arrays, direct calls to inner tree helpers that need a tree
instead of an index, and conversions or mixed uses of recursive subtrees
for which it cannot show descent.

## IO programs

Rattle does not let a function that is proved to end do IO by itself. So an
`IO(A)` becomes a datatype `StepA` that says what comes next:

* `EmitA(value)`: the program is done.
* `HaltA(code, message)`: it stopped, as with `IO.die`.
* `ExitA(code)`: it ended the process, as with `IO.exit`.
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
back to the start of that one. It adds no step and no stack frame.

What follows a branch is the same for each way to go. If it has branches of its
own, it becomes a function that each of them calls. So `probe_then` is what
`probe` does after its first such branch, and `probe_then_2` what it does after
the second. Without that, every check in a program would double the output.

If work remains after a recursive call, a frame holds what the caller needs.
On return the program takes the top frame off the stack and uses the answer.
That can start another call, as when a tree walk moves from left to right.
If this would make two functions call each other, the program returns a
`ContinueAInB(value, next)` step instead. `A` is the type of the answer and
`B` is the final result type. The host calls the matching resume function
at once, with `next` first and `value` second. For example,
`ContinueNatInNat(n, next)` means `resume_frames_nat_in_nat(next, n)`.
If applying a closure calls a function that applies closures, the same
trick can break the cycle. `ContinueFnNatToNatInNat(f, next)` means
`resume_after_fn_nat_to_nat_in_nat(next, f)`.
Meet its precondition as usual. Do not perform or count a request.

## Functions from outside

An exported function can take a function or an IO program as an argument, or a
datatype that holds one, such as `App`. The target cannot run it. It is a number
that the host chose, and a call of it is a request, `CallFn...(f, x, next)`, like
any action of an IO program. So a function that makes such a call returns a
`StepA` too, even if it does no IO in Bend. The host is trusted to answer the
same call in the same way, as a Bend function would.

A program stored in a field or given to the host, as in `IO.fork`, is a
value of a type such as `IOBool`. If it is `IOBoolHandle(id)` it is one
of the host's own. If not, `start_iobool(program)` gives its first step.
The kernel can also run it. If work follows, a frame holds that work.
Requests pass through with the frame attached. Only `Emit` runs the frame.
`Halt` and `Exit` stop the whole computation.

For a returned function, call its `apply` with the function value first,
then the arguments. If the type can hold a host function too, it has a
handle constructor. Storing a handle does not call it. Applying it does.
An application that can reach a host call returns a step, as do its callers.
If only local functions can occur and no step is needed, `apply` returns
the answer itself. As with other generated names, a source declaration can
take the plain spelling first.

## Modules without Base

A module that does not import Base can define any of its names, such as a `Nat`
or a `Nat.add` of its own. Those are translated from their own definitions, like
any other type or function.

## Other files

`--kernel` names the main file. An `import ./lib/shapes.bend as Shapes` in it
brings in another. What the program uses of that file is translated, as with a
definition of Base, and the rest is left out. A name keeps the way to its module:
`side` in `lib/shapes.bend` becomes `lib_shapes_side`. The manifest has the
digest of every file that was read.

An import of a published package works if Bend has downloaded the package
before. The translator does not go online. The name of a package stands for a
digest of its files, and the translator checks that they still have it.

A definition with `import "./clock.c"` in place of a body is an effect of your
own. It becomes a request, like `IO.now`, and your host performs it. The
translator does not read the C or JavaScript.

## Where the two can differ

* Functions such as `F32.sin` have no exact definition in Bend: its answer comes
  from the platform's mathematical library. A last digit may differ.
* The target has one NaN, with the bits `0x7fc00000`. So does Bend's JavaScript
  runtime. Its C runtime and its checker keep the bits, so a program that builds
  another NaN from a word can tell the two apart there. The translator refuses a
  case for another NaN, which would never be taken, and `--read-back` reports
  `outside` for `F32.bits` and for any packing or unpacking between `F32` and a
  word that can construct or observe a NaN payload.
* Bend stops at a `Nat` above 2^48-1. The target needs a proof that every sum
  and product stays below 2^64, and the Rust projection stops there.
* An array is a tree here, as in its definition. Bend's runtime keeps it flat,
  so reading and writing are slower in the target.

## Evidence

`bun scripts/differential.ts` runs every accepted probe in both runtimes, on up
to 48 generated inputs each, and on every pair of samples if a function takes at
most two plain numbers. Bend's compiler takes a few inner helpers of the array
operations only as a part of them. For these, Bend's checker confirms each
answer. `bun scripts/survey.ts OUT` writes the same probes as Rattle libraries,
to see how many a real Rattle proves.

`bun scripts/official.ts` tries the programs in Bend's own repository, which
nobody wrote with this translator in mind. [Bend's own programs](official.md)
has the result, with a reason for each program that is left out.

On 2026-12-24 a bootstrapped Linux Rattle proved 778 of 778 such libraries as
generated, with no axioms. Of the 1,372 libraries made from the programs in Bend's
repository it proved 1,354, one of them only when it ran alone. For 16, among them a
3D game and two ray tracers, its tactic finds no proof, and a checked build then fails.
Two very large benchmarks ran out of memory, with a limit of 16 GB for all jobs.

The translator writes the proofs too, in `proofs/Lib.antt`. The proof for a
function usually opens just its own definition in `specs/` and calls Rattle's
tactic, which then has one step to compare, however long the program is. The
proof for a law opens all that the law mentions. A program that uses `F32.bits`
also gets a lemma, that a float which is no NaN keeps its bits.

What a precondition mentions stays open, because the tactic has to look into it.
That fails on closed arguments: opening `build_fits 22 0` can build a tree with
millions of nodes. If a precondition has no arguments, or calls something on
closed ones, its definitions stay closed too. The translator then proves
`f_fits-step` for each recursive condition, by `refl` on the defining patterns.
It gives the tactic one layer of the condition, enough to find what a call needs
among the premises of its caller.

Some programs are too large for one step. For a wide match, the proof takes the
branches one at a time, each with only the facts on its path. A long chain of
constructors, or a loop that updates many numbers at once, is cut into ordinary
functions, each with its own definition, contract and proof. A record that owns
a tree and is copied gets a written `Clone`, whose contract says that the whole
copy equals the original.

As a negative control, 45 of the libraries got one false equation in `specs/`.
They cover lists, maps, `Nat`, `U32`, `F32` with its text, words, literals, IO
programs and the parts that their branches share, functions from outside,
functions kept as data, functions that call each other, recursion over several
arguments, shared arrays, types that contain each other, types chosen by a
value, empty types, names that would clash, one step of a condition and one
branch of a wide match. Two programs with laws got one false law, each in both
forms. Rattle rejected all 49, and proved each original.

The differential tests run the Rust projection, where `F32.sin` and its kind
come from Rust's library. Rattle's own versions are proved against its models,
but were not run against Bend.

A proof here says that the function ends, and that its result equals its
definition in `specs/`, for every input that meets its precondition. The
translator writes that definition too. A separate reader [turns it back into
laws](roundtrip.md) about the functions in the Bend source. Bend proved all of
them for 730 of these 778 libraries. For the others, that the definition means
the same as the source rests on the translator and on the differential tests.
