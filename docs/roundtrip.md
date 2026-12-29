# Read a structural spec back into Bend

Rattle checks a function against its AnTT definition. Both come from the
translator. Here is a separate check: read the definition on disk and ask Bend
to prove that it matches the original module. No code from `src/` is imported by
the checker.

Most crates are checked by a one-tree core in Bend (`checker/core/`). One syntax
tree in Bend produces both the exact text of `specs/Lib.antt` and the meaning of
its functions, and Bend proves both. A matching one-tree core checks `src/laws.rt`
and `LAWS.bend`. For shapes that the core does not cover yet, the TypeScript
reader (`checker/`) stays as a fallback.

With `--read-back`, the translator runs this check itself and prints `core` or
`reader` for each function and law. If Bend does not prove every equation, it
says why and writes no file.

## Try it

After `bun run setup`, save this as `kernel.bend`:

```bend
import Base

def bump(n: Nat) -> Nat:
  Nat.add(n, 1n)

def say(s: String) -> IO(Unit):
  IO.print(s)
```

Use a fresh directory. Keep the source and its imports in place.

```sh
bun src/cli.ts --compiler-lock bend-compiler.lock.json --structural --read-back \
  --kernel kernel.bend --crate-name example --out out
```

In `out/specs/Lib.antt`, look for these three equations:

```text
bump n = ((n) + (1))
say s = (IOPrintUnit (s) (AfterUnitInUnit0))
resume_AfterUnitInUnit b2r_next b2r_answer = (elim (b2r_next) [ AfterUnitInUnit0 ↦ (EmitUnit (b2r_answer)) ])
```

The command prints `CHECKED` lines attributing each function (`core` or `reader`)
and `ROUNDTRIP functions=2 equations=2 confirmed=2 core=2 reader=0 outside=0 unread=0`.
The checker copies the source beside `out/roundtrip/Back.bend`, giving each
import a plain local name. You can move the whole `roundtrip/` directory.
In this example, `Back.bend` contains the proof that running the tree for
`bump` gives the same result as the original function for every input:

```bend
law mean_bump:
  for +a0: Nat
  {run(d_bump(), "bump", [Ok{Num{}, a0}]) == Ok{Num{}, K.bump(a0)} : Val}
def mean_bump(a0):
  {==}
```

For `say`, look for `mean_say`. The core compares the decoded IO request
with the original program, including what to do with the reply. It never
prints `s`.

Change the `1` to `2` in the right side of `bump` in `out/specs/Lib.antt`.
Then run just the reader, with
`bun checker/roundtrip.ts --kernel kernel.bend --out out`. Bend rejects the new
equation, and the command exits nonzero. A file with `# Unread`, `# Outside` or
`# Unconfirmed` is a diagnostic. Even if Bend accepts its remaining laws, it is not a
successful round trip.

## The one-tree core in Bend

When `specs/Lib.antt` has a standard prelude header and no generic definitions,
generic data types or predicates that return `Type 0`, `checker/roundtrip.ts`
runs the Bend core first (`checker/core/spec.ts`, then `checker/core/effects_core.ts`
for IO, closures and indexed types) and checks laws with `checker/core/laws.ts`.
Bend checks every proof file that these TypeScript generators write, against the
trusted Bend core and the original module. So a bad proof does no harm. But each
file also has a table, which says what the names of the specification stand for in
Bend. You have to trust a part of that table; see [below](#what-is-trusted-now).

For specifications, one `SpecFile` tree in Bend proves:

* `file_text` and, above 10 KB, `file_text_chunks`: printing the tree produces
  the exact bytes of `specs/Lib.antt`. If one equation is longer than a chunk,
  Bend compares the strings character by character with `str_list_eq`.
* `file_reads_ok`: AnTT parses that text back as the same tree, with exact
  operator precedence, canonical numerals, and parenthesised `let` bindings.
* `file_imports_ok`, `file_datas_ok`, `file_heads_ok`, `file_constructors_ok`,
  `file_str_helpers_ok`: only pinned imports appear, no import is renamed or
  shadowed, constructors match their declarations, and unknown patterns fail
  closed (`decided`) instead of falling through.
* `mean_*`, `_fits` guards, `lit_*`, `b2r_size_*`, and every `resume_*`,
  `apply_*`, and `start_*` arm: running the core semantics on `spec()` matches
  the original Bend functions, using binary numbers ([`bin_spec.bend`](#binary-numbers)) for
  `U32`, `Char`, `Word(n)`, and `2^64` bounds.
* `file_ranges_ok`: every number that the table turns into a `U32` or a `Char` is
  below `2^32`, and every `Word` has the right width. See [numbers](#numbers-that-fit).
* `file_guards_ok` and `file_rules_out`: no `_fits` guard rules out more inputs than its
  function needs. See [guards](#guards).
* `file_f32_names_ok`, if the file has floats: all eight IEEE modules are there under
  their own names, and nothing in the file hides a name that the [F32 table](#f32) uses.

For laws, `checker/core/laws_core.bend` keeps one syntax tree on each side. The terms
in `src/laws.rt` have the tree, the printer and the reading rules of `syntax.bend`; Bend
counts a run of blanks there as one. The core proves exact printing and readability of both `src/laws.rt` (or labeled
`ensures` in `src/kernel.rt`) and `LAWS.bend`, and proves that the two claims
follow from each other parametrically over opaque operations before grounding
them at the real module.

For a call such as `C.one()` in a law, the core resolves `C` from the
imports of `LAWS.bend`. The declaration must have no parameters and a
unique counterpart in the specification. The core accepts closed data
expressions built from literals, constructors, other acyclic constants
and calls to Base. It keeps each declaration distinct in the abstract
proof, even when two constants have the same value. At `real_ops`, Bend
checks the expansion against the imported definition by definitional
equality. Both directions of transport still use the original law header.

Calls with arguments stay opaque, including recursive functions. Two
modules can export the same function name without sharing an operation.
The checker resolves each alias in the law's imports and checks the
arguments in order. For imported data it reads the constructors and
fields from Bend and checks the same fold as for kernel data.

An imported first-order function can start with closed type and quantity
arguments. For example, `M.size(&1, Nat, xs)` and `M.size(&2, Bool, ys)`
use separate operations. The source signature determines which arguments
are static, including `~` template parameters. The law tree prints them
back and uses them in dispatch. At `real_ops` Bend checks the application
with those arguments restored. Supported static arguments here are named
types and `&1` or `&2`, not arbitrary expressions or callbacks.
If two quantities for the same element type collapse to one target, a
proof for one does not certify the other. `--require-core` refuses any
unmatched instance. The kernel and laws module still cannot define helpers
with the same name.

AnTT has one `ListNat` for `List<&1, Nat>` and `List<&2, Nat>`. The law core
takes the quantity from Bend: from the signatures of the functions a law calls,
from the fields of the records it uses and from the types the law writes down.
`List<T>` is `List<&1, T>` there, `+List<T>` is `List<&2, T>`, and `A & B` is
`Pair(A, B)`. The text proof keeps the spelling of `LAWS.bend`. In one law,
`[]` can mean a list of numbers in one field and a list of Booleans in
another. The core uses the expected type of each argument or field to
read `Nil`, `Con`, `Some` and `None`, then checks the result tags.
For a call such as `List.length(&1, Nat, xs)`, the core checks both `&1`
and `Nat` against the specialization. The name `ListNat` alone does not
say how many times Bend permits the caller to use the elements.
For `Bool.pick(T, condition, yes, no)`, the core checks `T` against
both branches of AnTT's `cond`, even when the condition is a constant.
The core proves that `Nat.is_gt(x, y)` and `Nat.is_lt(y, x)` agree,
including when the comparison occurs in a hypothesis. The order matters:
equality satisfies neither strict comparison.
Laws that need different readings of one AnTT type cannot share a table, so each group gets a
file of its own (`LawsCore.bend`, `LawsCore2.bend` and so on), and Bend checks
every file.

The core decides which laws it cannot state before Bend sees any of them, each
law by itself, and only those go to the reader. If Bend refuses a proof that the
core wrote, the read-back stops. The law is not tried again with the reader.

### What is trusted now

For every crate and law reported as `core`, you do not trust the TypeScript
reader, nor the proofs that the generators write. You trust:

| Component | Lines | Role |
| --- | ---: | --- |
| `checker/core/syntax.bend` | 537 | Whole-file `SpecFile` AST, exact printer, pinned imports, constructor/head checks, AnTT readability |
| `checker/core/meaning.bend` | 132 | Strict operational semantics, fail-closed `decided` patterns, lazy dispatch |
| `checker/core/bin_spec.bend` | 184 | What each operation on binary numbers means, as a law about `Nat`. Bend proves these laws, so the count leaves the proofs out |
| `checker/core/ranges.bend` | 345 | Numbers below `2^32` and words of the right width wherever the table decodes one |
| `checker/core/guards.bend` | 442 | What a `_fits` guard may ask for, and where it may be false |
| `checker/core/contracts.bend` | 381 | `src/kernel.rt` in full: each type with its model, each function with its contract, and Rust types against the range table |
| `checker/core/f32.bend` | 211 | The table of the F32 operations (excluding `F32.bits`), used only if a file has floats |
| **Spec core subtotal** | **2,232** | **Zero `@unsafe`, zero `sorry`, zero axioms, zero holes** |
| `checker/core/laws_core.bend` | 1,080 | Laws around the terms of `syntax.bend`, the terms of `LAWS.bend`, `pub data` of `specs/Lib.antt`, ADT isomorphisms, domain conditions and what both sides say |
| **Total trusted Bend core** | **3,312** | **All eight trusted `.bend` modules** |
| Per-crate table | generated | Maps spec names to Bend definitions. Bend typechecks every entry against the original module, and the kind of each number in it. The rest you have to trust; see the next paragraph |
| `checker/crate.ts` | 309 | Checks `src/lib.rt`, `BUILD.bazel`, the set of laws, their actual headers, the limits on what they say, and required theorems in `LawsCore.bend` |
| `checker/book.ts` | 419 | Runs the pinned Bend compiler, checks the copies of the original modules, and refuses `@unsafe`, foreign, or incomplete definitions in proof files |
| `checker/segments.ts` | 130 | Partitions large books and joins the results of the pinned checker |

On Windows, `checker/bend-paths.ts` checks the pinned `bend.ts` digest and adapts
the compiler's path handling in memory. The installed compiler stays unchanged.

These TypeScript files import others. Together that is 6 files with 1,019 lines, for both
functions and laws. This count excludes the generated table in each proof file.

`--checker legacy` keeps a single `book_valid` pass. With more than one
worker the default can split large proof books at complete declaration
boundaries. Later bodies remain hidden until their event. Each lane checks
the common prefix and likely template users. A skipped range is discharged
by its owner, not assumed true: the parent requires every lane to finish on
the same ordered modules and ranges with the same template table. A new
template inside an exclusive range or a failed join sends the book back to
the ordinary checker. This adds the partition, process transport and join
to the implementation one trusts. It does not replace Bend with a Boolean
test of the generated program.

Bend itself reads `src/kernel.rt`, `src/laws.rt`, and the imports and `pub data` blocks of
`specs/Lib.antt`: `contracts.bend` and `laws_core.bend` print each file in full from its items,
and nothing in an item can open another one. For ordinary data types in laws, `laws_core.bend`
uses a fold to prove that the constructors match the `pub data` declaration in `specs/Lib.antt`.
Text, proof records and types with erased fields have separate checks.
`checker/crate.ts` checks directly on Bend's loaded book that a law does not quantify over
functions or `IO` or compare `F32` or erased non-proof fields. `kernel_functions`, `laws_rt_names`,
and `checkLawsProof` verify that every function, law, and ADT has its theorem.
For long laws, Bend proves that a successful string comparison implies equality.
It compares the printed Rattle law with the item from the checked file, even when
`LAWS.bend` imports the kernel under a name other than `K`.
For a string domain condition, Bend also compares each helper equation with its
line in the printed `specs/Lib.antt`, checks how the equation reads, and proves
its meaning and the bound for every input. The generated table still selects
the helper, its constructor fields and the line numbers.

`spec.ts`, `effects_core.ts` and `laws.ts` write the table into each proof file.
Bend compares it with the signatures in the specification, and for each number it
checks whether the original function or constructor has a `Nat`, a `U32` or a `Char`
there. It does not check two things: what kind of number a continuation or a closure
keeps, because these have no counterpart in the source, and the width of a `Word`. For
those, trust `tableRanges` in `effects_core.ts` and in `spec.ts`, or read `rg_of` in
the proof file.

The count above is not a count of every decision made before Bend checks a
proof. The TypeScript generators also select the equations and the types in
each claim. For example, `erased_pair.ts` chooses the two field projections.
Bend checks their order on independent values, rejects mixed tags and, for
a call under a guard, checks that the value and guard inspect the actual
producer's pair. It checks the whole guard against the consumer's bound.
This does not give the enclosing scalar call core credit. In `total(dup(True{}, n))`,
`dup` and `total` can report `core` while the caller still reports `reader`.
`--require-core` rejects that crate.

The following files include proof generators and lemmas: `bin.bend` (259 lines),
`bin_lemmas.bend` (3,433 lines), `word_lemmas.bend` (1,838 lines), `u32_lemmas.bend`
(974 lines), `laws_lemmas.bend` (116 lines), `law_limit_lemmas.bend` (93 lines),
`spec.ts` (6,337 lines), `effects_core.ts` (7,817 lines), `laws.ts` (3,202 lines),
`spec_common.ts` (799 lines), `decoded.ts` (191 lines), `f32.ts` (202 lines),
`kernel_items.ts` (202 lines), `ranges.ts` (63 lines) and `guard_proofs.ts` (160 lines).

### Binary numbers

For a large literal such as `1000000n`, the specification checker need
not count down a million times. `spec_literals.ts` generates a chain of
steps of at most 2,048. At each step Bend checks the addition on both
the natural and the binary sides, then proves that the two results agree.
The chain covers values up to 1,048,576 within a budget of 576 steps.
Exceeding the budget can move a function to the reader. This does not
change how the law checker handles literals.

A product such as `Nat.mul(Nat.add(65n, p), 256n)` counts up 65 × 256 = 16,640
times before Bend reaches `p`. `spec_guards.ts` states the overflow guard of such
a product on binary numbers, and Bend checks each step of that proof. The equation
of the function itself still counts: about 8,000 passed in each form that we tried,
but from about 12,000 Bend can run out of stack, depending on the form and even
between two runs. You then see `UNREAD` with `a value here is too large for Bend to
compare`, which does not say that the translation is wrong. Programs with `IO`
use `effects_core.ts`, which still states such a guard on `Nat`. There, and in a
sum with `U32.to_nat(x)`, the example above does not finish.

Bend counts a `Nat` up from zero, and `2^64` is too much for that. So the core computes with
binary numbers. `bin.bend` has the operations, and `bin_spec.bend` says what each of them
means. For example, the `Nat` of `bin_add(a, b)` is the sum of those of `a` and `b`. Bend
proves each law there. You have to trust what the laws say, and not how `bin.bend` computes.
The tests let Bend prove them, and check that the trusted part uses no other operation. This
does not happen again for each crate.

### Numbers that fit

AnTT has one type for all numbers. A Bend `U32` keeps 32 bits. So the core may read
`half n` as a call of the Bend function `half` only if `n` is below `2^32`. `ranges.bend`
walks through every equation and wants to see that from the form of the argument: a
small numeral, an input or a result of type `U32` or `Char`, a remainder modulo `2^32`,
a quotient of something small, and so on. It refuses what it does not know. In the
same way, a `Word` has to have the width that its place asks for.

Until commit fa63918 this check was missing. The table kept the low 32 bits, and Bend
accepted a proof file that somebody had forged for `half 4294979641` where the program
says `half(12345)`. No crate got through `--read-back` that way, as far as we know,
because the generator refused such a number. But this document said that nobody has to
trust the generator, and that was wrong.

### Guards

Rattle proves nothing about an input that a `_fits` guard rules out. So a guard that asks
for too much makes a contract say less than it seems to. `guards.bend` compares the tree of
each guard with the tree of its function. In each branch, the guard may ask only for

* a sum or a product that the function computes in any case in that branch, to be below
  `2^64`, and
* the guard of a function that it calls there, with the same arguments.

A guard also says `false` where the types leave no input, such as `WNil` for a `Word` of
`n+1` bits. `file_rules_out` names each such guard, and no name of a function or a
constructor makes an exception. For each guard on that list, the proof file has to have:

* `never_X_fits`: for every input of the original function, the guard still has a value if
  `false` has none. The theorem says `== Ok{Boo{}, ..}`, so a guard that has no value at all
  does not pass.
* For `start_X_fits`, which starts an action of the program: one `never_start_X_fits_C` for
  each constructor `C` of that type, for all its fields, and `host_H` for the one constructor
  `H` that is left. `host_H` says that `H` stands for no action of the original program, of
  type `IO(..)`. Only the host has such a handle, so the guard may be false for it.

### F32

Base only declares the operations of `F32`, so Bend cannot compute them.
`checker/core/f32.bend` is a closed table with one row for each operation: the exact tree
that [`src/f32.ts`](../src/f32.ts) writes, and the Bend operation. A row is an
assumption. For example, one says that `(b2r_arith.add b2r_float.binary32 (a) (b))` is
`F32.add(a, b)`. In a proof file, `#add` stands for such a tree. Bend puts the tree back
and compares it with the file, so a tree that is not in the table does not pass.

AnTT writes `a > b` as `b < a`, and Bend cannot prove that `F32.is_gt(a, b)` equals
`F32.is_lt(b, a)`. So that tree has two rows, and so have `<=` and the conversion of a
whole number, which comes from `U32.to_f32` or `F32.from_nat`. The generator may take
either row. That both are right is assumed, too.

The target has one NaN, with the bits `0x7fc00000`. A literal with the bits of another
NaN has no value in the table, so Bend refuses it.

For a law such as `for +x: F32` with conclusion
`{K.gt_zero(x) == K.gt_zero(x) : Bool}`, the law core checks the
`RattleIeee.Float` import in the spec and in the file containing the law.
It checks that `b2r_float.Float` and `F32` select the same input slot and
that this slot interprets as Bend `F32`. The two sides use the same opaque
Bool-valued operation on that input. Only Bool claims are supported here,
with scalar `F32`, `Bool` or `Nat` binders. Neither equality nor inequality
is available on the float slot. The proof does not identify NaN payloads
or prove the IEEE operation table. As with other laws, checking the
translation of an unproved header does not prove the law itself.

When the output reports `reader`, you also trust the fallback TypeScript reader.
Apart from the Lean audit and the Windows path helper, the 26 non-test files
in `checker/*.ts` have 8,090 lines in all. That count
includes shared checks and certificate replay, not just the fallback reader.
For a guard on an unused `let`, the reader asks Bend to prove each operand and
each enclosing branch condition against the original program. A proof of the
function's result alone would miss a change to the unused expression.

For a U32 witness, the upper bound belongs inside the existential, alongside
the equation the witness must satisfy. For a universal quantifier, it is a
premise inside that quantifier. The reader checks the bound and asks Bend to
prove it for every source value. For a record witness it also checks that the
test covers each bounded field. A test that always returns true would pass the
Bend proof alone but allow a witness outside the source type.

### What the core does not do

Crates with generic types, generic functions or predicates that return `Type 0`
go straight to the reader, without a whole-file proof from the Bend core.
The reader checks the imported prelude's string helpers, compares type arguments
in Rust contracts and AnTT signatures, and asks Bend to check each predicate
equation. It also handles laws with
quantified types and compound propositions outside the law core, and laws that
write a pair as `(x, y)`. To keep such a law in the core, call a function that
returns the pair.

When the spec core cannot handle a crate, `roundtrip` tries the effects core.
It can defer the whole-file syntax proof until that second pass. A failed
proof stops read-back. The reader checks the equations against the original
Bend source and Bend checks the resulting proof file. The output names the
reader and gives the reason for the fallback.

For a large structural specification the core can prove a closed subset of
functions. It still prints and checks the **whole file**, including imports.
The generator in `checker/core/spec_segments.ts` picks a candidate within
the 100,000-byte budget. Bend checks on the same tree that the selected
functions do not call excluded definitions, that each guard stays with its
owner, and that the selected public names match the kernel. The reader
checks the remainder, including callers that rely on excluded definitions.
This is not a proof about a shortened input file. As with the other
generated obligations, you must trust the choice of statement to prove.

For a multi-line step, Bend checks the parenthesized right side with the same
line-break rules as a definition. It also checks the single-line grammar after
joining those applications. The printer still has to reproduce the original
line breaks. As before, the reader handles import-free inputs and names that
start with `_` without a whole-file syntax proof.

The following counts describe the earlier library sample:

* **An `F32` that is taken apart into its bits** (8 libraries): `F32.min`, `F32.max`,
  `F32.clamp`, `F32.lerp`, `F32.square`, `F32.hypot`, `F32.round`, `F32.to_nat` and patterns
  on bits. To confirm them, the table would have to say that `F32.bits(F32{w})` is
  `U32{w}`. Bend cannot prove that, and it is wrong for a NaN with other bits.
  `F32.show` and `F32.read` stay outside.
* **Some multi-step IO, handle, and UI shapes** (30 libraries): branching `Bool`
  eliminations inside `.then` or `resume_After*`, multi-step `App`/`Window` UI
  callbacks, IO combined with `U32` wrap arithmetic (`Array.write`, `Nat.show`),
  heterogeneous or pure `Frames*`, `IO.join`, mixed-linearity `Poll`/`Chan`,
  direct `IO.OP` values, multi-variant handle records, and rewrites inside an
  `IO.OP` continuation lambda (Bend 2 has no function extensionality).
* **Some dependent, mutually recursive, or `Hidden` shapes** (15 libraries):
  mutually recursive indexed families (`Row`, `Chain`, `Tree`), dependent return
  types outside `Wrap<Family>`, `Cell`, `Endless`, `Hidden`, and dependent
  closure boxes.
* **Some closure shapes** (4 libraries): deeply nested closure expansions
  (above 22 levels), deferred containers of closures (`ListFnNatToNat`), and
  closures combined with `U32` wrap arithmetic (`FnU32ToU32`).
* **Very large literal tables, numerals, or helpers** (8 libraries):
  Word bit-split tables above 300 cases (`1,089` and `2,628` cases), unary `Nat`
  literals above 40,000, numerals from 10,000 on in a program with IO or closures, `lit_table`, `probe-calls`, and generated `turn_U32_add`.
* **A value that depends on the answer of a request** (one of the 30 above, and 11 of the
  46 programs under [Results](#results)): the core would have to rewrite it inside the continuation, and Bend has no
  function extensionality.
* **Rarer shapes, mostly in Bend's own programs**: a call with an erased argument, a match
  on an answer after another request, an answer that holds a handle and is never opened, a
  value that the translator keeps in parts, arithmetic on what a match gives,
  a function value that takes `Empty` or is applied to the
  answer of another, a branch that waits for a computed value, and a name that starts
  with `_`. For such a name the core does not check the file either.
* **Repeated erased-proof records in one law**: when a record with an erased
  proof field appears more than once in the same claim, Bend 2 cannot equate two
  distinct erased proof witnesses, so that law falls back to `checker/laws.ts`.
* **Mixed container quantities**: if function signatures need two Bend types
  for the same AnTT container, the reader checks the functions. The law core
  can still check laws that each need only one of those types.
* **Laws about `Char`, `U32`, or `Word`**: the law core checks `String` and
  `List<String>` domain limits (`b2r_in_Text`, `b2r_in_ListText`), while laws
  calling functions with direct `Char`, `U32`, or `Word(n)` arguments, or records
  holding them, go to the fallback reader (`checker/laws.ts` and
  `checker/law_limits.ts`), which still proves every added limit in Bend.
* **Natural literals outside the law budget**: through 4,000 the core
  evaluates the digits directly. For larger values it checks the original
  digits against a chain of binary additions, including in hypotheses.
  A single law with a value above 1,048,576 or more than 32 distinct
  large values still uses the reader.
* **Successors with restricted inputs**: the core transports the equality
  between `1n+x` and `x + 1` through the whole proposition, including
  hypotheses, constructors and function arguments. A linear list whose
  elements are `Data` is consumed once by induction, not made shareable.
  Erased inputs and unsupported linear types still need the reader.
* **Other laws**: comparisons on floats.
* **A program that uses a name of Base for something of its own**, without `import Base`.

## What the fallback reader checks

* `checker/book.ts` checks the pinned Bend files and loads the original book.
  The left side of a law calls that book. Its signatures supply argument
  types, erased parameters and proof fields. The right side comes from the
  parsed AnTT expression, not the Bend function body.
* `checker/catalog.ts` checks the manifest against the public `def_eq`
  contracts in `src/kernel.rt`, including argument order. It looks for missing
  source definitions as well as missing target equations. `foreign_effects`
  is an optional map from a request tag to a foreign declaration. Different
  module names can give the same tag stem. The reader checks the declaration
  and uses the resulting call in the law.
* `checker/antt.ts` and `checker/contracts.ts` read all of `specs/Lib.antt`,
  `src/kernel.rt` and `src/laws.rt`. They refuse a line, an import or a comment that
  the translator would not write, and a second meaning for a name. They check
  constructor coverage, and reject missing or overlapping clauses. The reader splits matches on
  inputs, substitutes lets, opens known closures and continuations and checks
  for unread helpers. A recursive call becomes a call to the original Bend
  function, not a recursive expansion of its body.
* A contract says nothing about an input that its `requires` rules out. So
  `checker/guards.ts` checks each of them, if the crate is for the reader. It may ask only that a sum or a
  product that the function computes fits in a `u64`, and that a call meets the
  condition of the function it calls. An unused `let` may justify a part of a guard only when
  Bend proves by `{==}` (in `checker/dead_guards.ts`) that the Bend program computes that exact
  operation on those exact operands in that branch. It may rule out a case only if the types in
  Bend make it impossible.
* Some target expressions have several readings. For example `x * 2` may
  come from `Nat.mul` or `Nat.double`. Bend must accept the chosen reading.
  A literal table needs a proof for the default too. For a word, the first
  bit that differs from all keys leaves the rest of the word arbitrary.
* The reader checks a generic definition even if no caller supplies a concrete
  type. For an inlined helper, follow `EXPANDED` to the caller laws that cover
  its uses. They say nothing about other inputs. If the translator leaves out
  an unused generic helper, it has no target equation to confirm.
* A request can need two proofs: one for the operation and arguments, then
  one for what follows, for an arbitrary reply. A host function stands for
  a variable of its Bend function type. The reader follows the dispatch
  and resume equations. A host IO handle cannot enter `start` if its
  contract requires a condition that computes to false on that constructor.
* With `--laws LAWS.bend`, the reader also covers the functions that this file
  defines, if the crate has them. `roundtrip/Laws.bend` is a copy without the laws.
* Bend counts down two `Nat`s to compare them. Above about 40,000 that can be too
  deep, and the reader says so.
* The reader checks each law and reloads the whole file. `functions` counts
  mapped definitions, not every generated helper. `equations` counts proof
  obligations after splitting. One input can have thousands. `unread` counts
  problems in a single crate, but counts incomplete crates in a survey.

## Read the laws back

With `--laws LAWS.bend`, the reader checks the laws too. It takes what Rattle proves,
the `ensures` of each function in `src/laws.rt`, and turns it back into Bend. Then
Bend has to prove that your law follows from Rattle's, and Rattle's from yours. So no
condition can be missing, and none can be new. This is the first of the two proofs for
a law in [`examples/laws`](../examples/laws/LAWS.bend):

```bend
law law_clash_same_1:
  for proved: @slot: K.Slot -> @real: {Nat.is_lt(L.begins(slot), L.ends(slot)) == True{} : Bool} -> {K.clash(slot, slot) == True{} : Bool}
  for slot: K.Slot
  for real: L.Real(slot)
  {K.clash(slot, slot) == True{} : Bool}
def law_clash_same_1(proved, slot, real):
  proved(slot, real)
```

The two laws need not look the same. Rattle can have two conditions for a
hypothesis `P & Q`. In a conclusion, `P × Q` states both parts, and
`(x : T) × P` says there is a witness `x` of type `T` for `P`. The reader
checks the witness type and the statement under the binder. If a record
has a proof in it, Rattle has its fields instead, and the proof is a condition.

But any two true laws follow from each other, if Bend can compute that they are true. So
the reader also compares each condition and the conclusion with yours, and computes
nothing for that. They have to call the same functions with the same arguments.

AnTT uses `ℕ` for `Nat`, `U32` and `Char`, and one `Word` type for all widths.
The translator adds a condition for each bounded variable, even if it occurs
only in an assumption. For example, a `U32` or `Char` is at most 4294967295,
and a `Word(n)` has exactly `n` bits. Helpers in `specs/Lib.antt` check these
conditions inside records and containers.

During `--read-back`, Bend must prove each added condition for every value
of the original type. The law core checks the string helpers. For other
bounded types, `checker/law_limits.ts` reads the helper equations and writes
the proofs for Bend to check. A tighter bound, a wrong width or an unread
helper prevents confirmation. A proof inside a list item is still erased,
so a law about that item has to hold without the proof.

It can also say less, in three ways. Rattle has only the functions and IO programs that
your kernel makes, so there a law about every function is about those. It has one NaN.
And it does not have a field that Bend erases, so values that differ only there are equal.
If Bend has proved your law, nothing false comes of it. Without a proof, Rattle could prove
a law that is false in Bend. So the translator refuses such a law then, and the reader on
its own reports it as `outside`.

## Run a survey

```sh
bun test ./checker
bun scripts/readback.ts --sample --mutate
bun scripts/readback.ts --mutate
bun scripts/readback.ts --official LIST.json --verdict BEND_DIR
```

CI runs the checker tests and the 18-library sample. The full surveys measure
coverage; expect a nonzero exit if a generated crate is unread, a mutation
survives, or a requested kernel verdict is missing. `LIST.json` is an array of
paths to local `.bend` files. The driver writes under the printed `Artifacts:`
directory. See `report.json` for each input, its `Back.bend` path, attribution,
problems and verdict. Every library in a full survey runs in its own isolated
process across 8 workers (`--timeout SEC`, default 60 seconds for the 778-probe
survey and 20 seconds for `--official`). The standalone reader also enforces a
default 4,096 MB RSS limit (`--memory-limit MB` or `B2R_MEMORY_LIMIT_MB`, `0` to
disable), stopping runaway evaluations and reporting `memory limit exceeded`
plainly as `unread`. Each passing library prints `CORE` or
`FALLBACK` with the attribution of every function and the reason for any
fallback. When a process times out, look for the last phase in `failed`.

| Survey field | What to count |
| --- | --- |
| `inputs`, `generated`, `generation_failed` | Files tried, crates produced, and inputs the translator refused. The full probe list includes an intentional hole. |
| `confirmed` | Crates with at least one equation, all proved and no outstanding problem. |
| `core_confirmed`, `reader_confirmed` | Confirmed crates checked in full by the Bend core versus the fallback TypeScript reader. |
| `core_functions`, `reader_functions` | Functions checked by the Bend core versus the fallback reader. |
| `outside` | Crates outside the comparison, with no other reading failure. Never count these as confirmed. |
| `unread` | Other incomplete crates, including timeouts. Any unread crate causes a nonzero exit. |
| `equations`, `confirmed_equations` | Obligations reached and proofs checked, including those in partial results. A killed process contributes no equations. |
| `verdict` | Fully confirmed crates also accepted by BendTT, or `off`. |
| `checker_seconds`, `seconds` | Wall time through generation, reading and optional mutations, then total time including the optional kernel run. |

For one crate, `confirmed` counts equations and `outside` counts reasons.
Base only declares `F32.show`, `F32.read` and the atomic array operations.
The translator supplies `src/runtime.bend`; Bend cannot compare that code
with an absent definition. In a crate with shared `cells`, writes through
one handle reach the other. Bend computes `Array.fork` as two copies.
The reader sets these crates aside as a whole.

`--verdict` also works on probes. Point it at a trusted full Bend distribution
that matches the pinned checker. The driver runs the following for each
fully read file, with a 60 second limit. You need Lean to build the kernel.
CI does not run it.

```sh
bun BEND_DIR/bend2/main.ts out/roundtrip/Back.bend --verdict
```

Only `ALL PROOFS CHECK` with exit status zero counts. The TypeScript checker
and the BendTT kernel can disagree. An unsupported feature or an exhausted
budget is not a counterexample.

`--mutate` swaps like-typed arguments, branches or constructors, drops a
call, changes an IO reply, changes a result or a shared literal, or removes a clause
when no replacement is available. It keeps the original. Inspect `mutant/`
beside the crate. Count rejection only if the original passed. An unchanged
meaning can survive a textual edit. In that case the driver also removes the
equation in `omission/` and reports that result separately. `changed` counts
attempts. `rejected` and `accepted` count only complete originals. The rest
are `inconclusive`. A second rejection never erases a first acceptance.

So look at an accepted change before you call it a hole. `Map.new` and
`Set.new` both reduce to `MTip`: one in place of the other is no error, and
the driver puts in a map with an entry. `Image.sink` returns `Unit` for every
image, so only the missing equation can fail there.

## Results

On 2026-12-25, at commit d2dcbb4, with Bend 2.0.41 on Linux ARM (4 workers for
the chunked official survey, 4 GB per-program memory limit):

* **Examples (`transfer`, `laws`, `lists`, `checkin`, `press`)**: the Bend core
  checks every function (**103 of 103**, 262 equations) and every law
  (**148 of 148**) with zero fallback (`reader=0`, `reader_laws=0`).
* **Sample (`bun scripts/readback.ts --sample --mutate`)**: 18 of 18 confirmed,
  **17 of 18** in the Bend core (`27` core functions, `2` fallback functions for
  `a list of hidden values`), and 18 of 18 mutations rejected (`17` in core).
* **Red-team checks and forgeries**: the core refuses all red-team syntax,
  import, scoping, guard, contract, and law attacks, direct AST forgeries
  (`lost_parentheses`, `number_as_pattern`, `constructor_as_input`, nested
  unchecked law ADTs, dummy-typed theorems, `@unsafe` proof files, and law
  application without spaces), and every mutation of `scripts/readback-mutation.ts`
  next to an honest passing version.

The 0.2.0 survey at commit 74d40e7 used an Apple M5 Max (18 cores, 8 workers).
On the same machine 0.1.0 confirmed 732 and 1,035.

| | [Probes](coverage.md) | [Programs in Bend's repository](official.md) |
| --- | --- | --- |
| Translated | 778 | 1,372 |
| Read in full, and Bend proved every equation | 730 | 1,033 |
| Checked in full by the Bend core | 665 (2,029 of 2,253 functions) | 374 |
| Checked by the fallback TypeScript reader | 65 (224 functions, each named with reason) | 659 |
| Outside the comparison | 31 | 41 |
| Not read in full | 17 | 298 |
| Equations proved | 9,792 of 9,806 | 22,531 of 24,554 |
| Mutations rejected (`--mutate`) | 730 of 730 (665 of 665 in core) | — |
| Time limit for each | 120 seconds | 20 seconds |
| Whole survey | 254.5 seconds, with mutations | 338.3 seconds |

The separate survey at d2dcbb4 used Linux ARM and the memory limit described above.

| | Probes | Programs in Bend's repository |
| --- | --- | --- |
| Translated | 778 | 1,372 |
| Read in full, and Bend proved every equation | 732 | 1,032 |
| Checked in full by the Bend core | 667 (2,031 of 2,256 functions) | 374 (1,110 functions) |
| Checked by the fallback TypeScript reader | 65 (225 functions, each named with reason) | 658 (7,542 functions) |
| Outside the comparison | 29 | 37 |
| Not read in full | 17 | 303 (15 exceeded 4 GB, 44 timed out) |
| Equations proved | 9,794 of 9,808 | 22,559 of 24,514 |
| Mutations rejected (`--mutate`) | 732 of 732 (667 of 667 in core) | — |
| Time limit for each | 60 seconds | 20 seconds |
| Whole survey | 251.1 seconds, with mutations | 842.8 seconds (chunked, 4 workers) |

Before the Bend core, the reader alone confirmed more of Bend's own programs. The
first six runs below shared one machine (20 cores, 8 workers); the last ran on
4 workers with a 4 GB per-program memory limit:

| Commit | Confirmed | Not read in full |
| --- | ---: | ---: |
| cfb891b, the reader alone | 1,040 | 295 |
| e2e5bf2, with the core | 820 | 515 |
| 1b77cd0, with F32 and programs without `import Base` | 986 | 349 |
| 12f8401, with the shapes below | 1,032 | 303 |
| 697cd2d, with the guards in Bend | 1,032 | 303 |
| 4d16588, where no name excuses a guard | 1,032 | 303 |
| d2dcbb4, contracts, laws, and law ADTs in Bend | 1,032 | 303 |

So 8 programs are still lost. The core needs more than 20 seconds for each of them. At
1b77cd0 it also refused 46 correct programs, because the generator wrote proofs that Bend
rejects. In such a case `--read-back` refuses the program and does not ask the reader,
because Bend cannot tell a weak proof from a wrong specification. The core now proves 19
of the 46. It recognises the shape of the other 27 before it writes a proof, and names it.
`checker/core/shapes.test.ts` has an honest program and a changed one for each shape.

The survey of 2026-12-22 confirmed 1,032 programs with the reader alone, on another
machine and with a limit of 12 seconds. The kernel proved in Lean accepted 923
of those, and 719 of the 732 probes. We have not repeated that part with the core.

### CI timing before and after

Measured locally on Linux ARM (12 cores) with `bun run verify:local`:

| Stage | Time | Notes |
| --- | ---: | --- |
| Before (baseline without AnTT or Bend core) | 3m12s (192 s) | 32 checker tests, legacy TypeScript reader |
| After Step 2 (without AnTT) | 5m36s (336 s) | +144 s for 88 checker tests, 5 examples in Bend core, and 17/18 sample probes in core |
| Pinned AnTT comparison (`scripts/antt-eval.ts`) | +1m14s (74 s) | 12.1 s inside AnTT; cached `antt` binary rebuilt only when `antt.lock.json` changes |
| Total with cached AnTT | ~6m50s (410 s) | Well inside `.github/workflows/check.yml`'s `timeout-minutes: 25` limit |

In the survey of 2026-12-22, 303 programs were not read in full. That is no sign of an
error. Most often, the first problem was the 12 second limit (57 programs), an equation
that Bend cannot settle by computing (52) or a value that is too large for it to
compare (24).

The kernel takes no `@unsafe` or foreign code, which leaves out 103 of the 1,032
programs. It accepts 6 more programs, but not what the reader wrote about them: 3 are
outside what it covers, and 1 is too long for it. In the other 2, Bend's checker
computes a call that the kernel leaves as it is. So for these 6 you have only the word
of Bend's checker.

For each of the 732 probes, Bend also rejected a changed copy. We then made 5,849
random changes in the equations of the same probes, and Bend rejected 5,801. We
looked at the other 48. None of them changes an answer. Most are in a branch for a
value that cannot exist. The others put in an equal value, or change one that the
program never uses.

## A difference in float patterns

Bend can distinguish two NaNs by their bits. The target gives every NaN
bits `2143289344`. In the `float literal bits` probe, the spec thus returns
`3` for both `2143289344` and `2143289345`. Bend returns `3` and `5`.
The translator refuses an explicit case for a different NaN. This case
matches the canonical NaN, with a default for other inputs. The reader
reports `outside`: the target cannot distinguish the two inputs.

To reproduce it, save this file under `contrast/` next to the probe's
`probe.bend`, then check it with `--verdict`:

```bend
import Base
import ../probe.bend as K

def from_bits(x: U32) -> F32:
  match x:
    case U32{w}:
      F32{w}

law canonical:
  {K.probe(from_bits(2143289344)) == 3 : U32}
def canonical():
  {==}

law adjacent:
  {K.probe(from_bits(2143289345)) == 5 : U32}
def adjacent():
  {==}
```

Both the core and the reader report `outside` for `F32.bits` and for any
packing or unpacking between `F32` and raw bits that can construct or observe a
NaN payload (as well as any law that depends on it). Pure `F32` re-wraps that
never inspect the bits, such as `F32.min` and `F32.round`, stay confirmed.

## Limits

Rattle checks the target code against the spec. Bend checks that the
original functions satisfy the equations the reader recovered. To connect
the two, we use the fact that exhaustive equations with terminating
recursion have one solution. AnTT checks termination of the definitions.
The comparison applies where the target preconditions hold.

For crates checked by the Bend core (`core`), trust the 3,312-line Bend core
(`syntax.bend`, `meaning.bend`, `bin_spec.bend`, `ranges.bend`, `f32.bend`,
`guards.bend`, `contracts.bend`, `laws_core.bend`), the per-crate table of names, `checker/crate.ts`,
and `checker/book.ts` (1,019 lines with their imports). For crates that fall
back to `reader`, trust the fallback TypeScript reader (`checker/`), including its treatment of
data and its table of primitives. Without `--verdict`, trust Bend's checker.
With `--verdict`, trust the translation from Bend's checked book to the text
the kernel reads. That step has no proof. To inspect it, run `bun BEND_DIR/bend2/main.ts
out/roundtrip/Back.bend -o back.bendtt` and read the law in `back.bendtt`.
The Lean proof for the kernel in `bend2/bendtt.lean` says that no definition
it accepts has type `Empty` and that live code halts.

This check does not establish the host's behavior, the accuracy of a math
library or that `fits` holds for a particular input. Use a trusted compiler,
local inputs and a private output directory. A manifest cannot authenticate
the files it describes.
