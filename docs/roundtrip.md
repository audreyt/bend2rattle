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
When the Bend core confirms every function, `Back.bend` is the self-contained
one-tree proof file (which also keeps the plain equality laws such as
`back_bump_1` and `back_sum_1` for inspection):

```bend
import Base
import ./Original.bend as K

law back_bump_1:
  for n: Nat
  {K.bump(n) == Nat.add(n, 1n) : Nat}
def back_bump_1(n):
  {==}

law back_say_1:
  for s: String
  {K.say(s)(Unit, v => Emit{v}) == IO.print(s)(Unit, answer0 => Emit{answer0}) : IO.OP<Unit>}
def back_say_1(s):
  {==}
```

`bump` has one equation for every `n`. For `say`, the reader follows the
request to its `resume` case and binds the reply. It compares the next IO
operation, including what to do with the reply. It never prints `s`.

Change the `1` to `2` in the right side of `bump` in `out/specs/Lib.antt`.
Then run just the reader, with
`bun checker/roundtrip.ts --kernel kernel.bend --out out`. Bend rejects the new
equation, and the command exits nonzero. A file with `# Unread`, `# Outside` or
`# Unconfirmed` is a diagnostic. Even if Bend accepts its remaining laws, it is not a
successful round trip.

## The one-tree core in Bend

When `specs/Lib.antt` has a standard prelude header, `checker/roundtrip.ts`
runs the Bend core first (`checker/core/spec.ts`, then `checker/core/effects_core.ts`
for IO, closures and indexed types) and checks laws with `checker/core/laws.ts`.
None of these TypeScript generators has to be trusted: Bend checks every proof
file they write against the trusted Bend core and the original module.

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
  the original Bend functions, using canonical binary naturals (`bin.bend`) for
  `U32`, `Char`, `Word(n)`, and `2^64` bounds.

For laws, `checker/core/laws_core.bend` keeps one syntax tree on each side,
proves exact printing and readability of both `src/laws.rt` (or labeled
`ensures` in `src/kernel.rt`) and `LAWS.bend`, and proves that the two claims
follow from each other parametrically over opaque operations before grounding
them at the real module.

AnTT has one `ListNat` for `List<&1, Nat>` and `List<&2, Nat>`. The law core
takes the quantity from Bend: from the signatures of the functions a law calls,
from the fields of the records it uses and from the types the law writes down.
`List<T>` is `List<&1, T>` there, `+List<T>` is `List<&2, T>`, and `A & B` is
`Pair(A, B)`. The text proof keeps the spelling of `LAWS.bend`. Laws that need
different readings of one AnTT type cannot share a table, so each group gets a
file of its own (`LawsCore.bend`, `LawsCore2.bend` and so on), and Bend checks
every file.

The core decides which laws it cannot state before Bend sees any of them, each
law by itself, and only those go to the reader. `core_laws` counts the laws in
files that Bend accepted, and `reader_laws` the laws that the reader proved.
If Bend refuses a proof that the core wrote, the read-back stops: the law is
not tried again with the reader.

### What is trusted now

For every crate and law reported as `core`, you do not trust the TypeScript
reader or proof emitters. You trust:

| Component | Lines | Role |
| --- | ---: | --- |
| `checker/core/syntax.bend` | 428 | Whole-file `SpecFile` AST, exact printer, pinned imports, constructor/head checks, AnTT readability |
| `checker/core/meaning.bend` | 132 | Strict operational semantics, fail-closed `decided` patterns, lazy dispatch |
| `checker/core/bin.bend` | 259 | Canonical binary naturals, `2^32`/`2^64` arithmetic, `Word(n)`/`U32`/`Char` conversions, `fits_u64` |
| **Spec core subtotal** | **819** | **Zero `@unsafe`, zero `sorry`, zero axioms, zero holes** |
| `checker/core/laws_core.bend` | 757 | One-tree law ASTs, exact printers, readability, parametric equivalence |
| **Total trusted Bend core** | **1,576** | **All four trusted `.bend` modules** |
| Per-crate name table | generated | Maps spec names to Bend definitions; Bend typechecks every entry against the original module |
| `checker/contracts.ts` | 178 | Reads `src/kernel.rt`, `src/laws.rt`, `src/lib.rt`, `BUILD.bazel`, `bend2rattle.manifest.json` |
| `checker/guards.ts` | 135 | Checks that `_fits` guards ask only for `u64` room and callee preconditions |
| `checker/book.ts` | 321 | Runs the pinned Bend compiler and loads the original module |

Everything else in `checker/core/` is untrusted: `bin_lemmas.bend` (3,433 lines),
`word_lemmas.bend` (1,838 lines), `u32_lemmas.bend` (923 lines), `spec_common.ts`
(686 lines), `spec.ts` (5,501 lines), `effects_core.ts` (6,514 lines), and
`laws.ts` (2,440 lines). Bend rejects any bad proof they generate.

The fallback TypeScript reader (`checker/*.ts`, 3,831 lines across all checker
support, certificate replay, and fallback modules) is trusted only when output
reports `reader`.

### What the core does not do

When a crate uses a shape outside the core, the core still verifies the whole
file (`syntax.bend`) and then hands the crate to the fallback reader with an
explicit reason:

* **IEEE 754 `F32` floats** (50 of the 106 fallback small libraries): float
  operations, bit casts, and `NaN` bit patterns stay in the fallback reader.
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
* **Very large literal tables, unary `Nat` literals, or helpers** (7 libraries):
  Word bit-split tables above 300 cases (`1,089` and `2,628` cases), unary `Nat`
  literals above 40,000, `lit_table`, `probe-calls`, and generated `turn_U32_add`.
* **Mixed container quantities**: if function signatures need two Bend types
  for the same AnTT container, the reader checks the functions. The law core
  can still check laws that each need only one of those types.
* **Laws about `Char` or `U32`**: the law core reads `ℕ` as `Nat`, so a law
  that calls a function with a `Char` or `U32` in its signature, or uses a
  record with such a field, goes to the reader.
* **`Bool.pick`**: AnTT's `cond` has no type argument, and the table of the
  law core has one type for each operation.
* **Natural literals above 4,000**: the law core counts a numeral up from its
  digits, and Bend runs out of stack between 6,000 and 7,000.
* **Most successors**: the core proves `f(..) == 1n+x`, where Rattle has
  `x + 1`. A successor anywhere else goes to the reader. So does one whose `x`
  holds a variable that the proof may use only once: an erased one, or a
  linear one whose type is not `Data`, such as `List<T>`.
* **Repeated erased-proof records in one law**: when a record with an erased
  proof field appears more than once in the same claim, Bend 2 cannot equate two
  distinct erased proof witnesses, so that law falls back to `checker/laws.ts`.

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
  `checker/guards.ts` checks each of them. It may ask only that a sum or a
  product that the function computes fits in a `u64`, and that a call meets the
  condition of the function it calls. It may rule out a case only if the types in
  Bend make it impossible.
* Some target expressions have several readings. For example `x * 2` may
  come from `Nat.mul` or `Nat.double`. Bend must accept the chosen reading.
  A literal table needs a proof for the default too. For a word, the first
  bit that differs from all keys leaves the rest of the word arbitrary.
* For an inlined helper, follow `EXPANDED` to the caller laws that cover its
  uses. They say nothing about other inputs to the helper. An unused generic
  has no instance to prove. Neither adds a confirmed equation of its own.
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

The two laws need not look the same. Rattle has two conditions for `P & Q`. If a record
has a proof in it, Rattle has its fields instead, and the proof is a condition.

But any two true laws follow from each other, if Bend can compute that they are true. So
the reader also compares each condition and the conclusion with yours, and computes
nothing for that. They have to call the same functions with the same arguments.

Rattle's law can still say more than yours. It has one type, `ℕ`, for `Nat`, `U32` and
`Char`, so a law about each `U32` is about larger numbers too. And a proof deeper inside a
value, such as in the items of a list, is gone. The reader takes these types for the ones
in `LAWS.bend`.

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

CI runs the 102 checker tests and the 18-library sample. The full surveys measure
coverage; expect a nonzero exit if a generated crate is unread, a mutation
survives, or a requested kernel verdict is missing. `LIST.json` is an array of
paths to local `.bend` files. The driver writes under the printed `Artifacts:`
directory. See `report.json` for each input, its `Back.bend` path, attribution,
problems and verdict. Every library in a full survey runs in its own isolated
process across 8 workers (`--timeout SEC`, default 60 seconds for the 778-probe
survey and 20 seconds for `--official`). Each passing library prints `CORE` or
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

On 2026-12-23, with Bend 2.0.41:

* **Examples (`transfer`, `laws`, `lists`, `checkin`, `press`)**: the Bend core
  checks every function (**103 of 103**, 262 equations) and every law
  (**148 of 148**) with zero fallback (`reader=0`, `reader_laws=0`).
* **Sample (`bun scripts/readback.ts --sample --mutate`)**: 18 of 18 confirmed,
  **17 of 18** in the Bend core (`27` core functions, `2` fallback functions for
  `a list of hidden values`), and 18 of 18 mutations rejected (`17` in core) in
  12.8 seconds.
* **Red-team checks and forgeries**: the core refuses all red-team syntax,
  import, scoping, guard, contract, and law attacks, direct AST forgeries
  (`lost_parentheses`, `number_as_pattern`, `constructor_as_input`, and law
  application without spaces), and every mutation of `scripts/readback-mutation.ts`
  next to an honest passing version.

| | [Probes](coverage.md) (2026-12-23) | [Programs in Bend's repository](official.md) (2026-12-22, fallback reader) |
| --- | --- | --- |
| Translated | 778 | 1,372 |
| Read in full, and Bend proved every equation | 732 | 1,032 |
| Checked in full by the Bend core | 626 (1,985 of 2,255 functions) | — |
| Checked by the fallback TypeScript reader | 106 (270 functions, each named with reason) | 1,032 |
| Of those, also accepted by the kernel proved in Lean | 719 (previous run) | 923 |
| Outside the comparison | 29 | 37 |
| Not read in full | 17 | 303 |
| Equations proved | 9,794 of 9,808 | 26,034 of 27,059 |
| Mutations rejected (`--mutate`) | 732 of 732 (626 of 626 in core) | — |

The full 778-probe survey with mutations runs in 224.8 seconds (8 workers,
isolated processes).

### CI timing before and after

Measured locally on Linux ARM (12 cores) with `bun run verify:local`:

| Stage | Time | Notes |
| --- | ---: | --- |
| Before (baseline without AnTT or Bend core) | 3m12s (192 s) | 32 checker tests, legacy TypeScript reader |
| After Step 2 (without AnTT) | 5m36s (336 s) | +144 s for 88 checker tests, 5 examples in Bend core, and 17/18 sample probes in core |
| Pinned AnTT comparison (`scripts/antt-eval.ts`) | +1m14s (74 s) | 12.1 s inside AnTT; cached `antt` binary rebuilt only when `antt.lock.json` changes |
| Total with cached AnTT | ~6m50s (410 s) | Well inside `.github/workflows/check.yml`'s `timeout-minutes: 25` limit |

A program that is not read in full is no sign of an error. Most often, its first
problem is the 12 second limit (57 programs), an equation that Bend cannot settle by
computing (52) or a value that is too large for it to compare (24).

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

The reader takes the target's own bits operation for `F32.bits`. That is exact
for every float except such a NaN.

## Limits

Rattle checks the target code against the spec. Bend checks that the
original functions satisfy the equations the reader recovered. To connect
the two, we use the fact that exhaustive equations with terminating
recursion have one solution. AnTT checks termination of the definitions.
The comparison applies where the target preconditions hold.

For crates checked by the Bend core (`core`), trust the 1,576-line Bend core
(`syntax.bend`, `meaning.bend`, `bin.bend`, `laws_core.bend`), the per-crate
table of names, and `checker/contracts.ts`, `checker/guards.ts`, and
`checker/book.ts` (634 lines in total). For crates that fall back to `reader`,
trust the fallback TypeScript reader (`checker/`), including its treatment of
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
