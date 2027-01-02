# Changelog

## Unreleased

* A type named `Wire`, `Flat`, `Words`, `Shelf` or `Place` keeps its name again.
  Since 0.3.0 it got a number (`Place2`), so a handwritten `--wire` file that
  says `kernel::Place` no longer compiled. The WebAssembly glue has types with
  these names, but outside the kernel module. A constructor named `Flat` is
  still written `MkFlat`.

## 0.9.0 (2027-01-02)

EVM bytecode, as an experiment. **Not for real money**: the laws are about the
Bend rule, nothing proves that the bytecode follows it, and nobody outside has
audited the translator. The Rattle output has not changed: for all 794 libraries
in our tests it is byte for byte that of 0.8.1.

* `--structural --evm` writes creation and runtime bytecode for pure `Nat` and
  `Bool` functions, one nonpayable contract for each, with no Solidity or Yul
  step. It has no storage, calls or ownership. See [EVM](docs/evm.md).
* `--evm-state` writes one contract from a function named `step`. It keeps
  fields between calls and pays only the people named at creation. The
  contract refuses every chain but the local test chain 31337. The new
  [escrow example](examples/escrow/kernel.bend) has eight laws.
* The EVM artifact names the memory that each runtime uses, and emission
  refuses a runtime that touches more. This matters only to somebody who
  inlines a body in a larger program.

## 0.8.1 (2027-01-01)

* Read-back no longer rejects a valid `Bool.pick` just because its condition
  is `False{}`. A false condition selects the second branch. A guard that
  returns false for a valid input still fails the check.

## 0.8.0 (2026-12-31)

* [CPU pools](docs/cpu.md): generate Python column batches and lazy process
  pools, add `createAutoPool` to the optional Wasm worker entry, and dispatch
  eligible parallel bindings through `pool.call` on both targets. The existing
  synchronous entry points still run locally.

* `--structural --python` writes a self-contained Python 3.9+ module. In
  addition to the scalar and text kernels, it handles structural data,
  recursion, shared arrays and F32. `--compare native,wasm,rust,python`
  includes it in execution evidence. `bun run verify:python` checks the
  CPU entry points callable through Wasm's JavaScript interface. See
  [Python](docs/python.md) for the value types and proof boundary.
* `--require-core` now checks the implicit U32 guard even for laws like
  `identity(x) == x` that have no numeral in the source.
* Call-free, non-strict let chains ending in a scalar literal no longer
  introduce preconditions for arithmetic that Bend never evaluates.
* The checker no longer imports anything from `src/`. The rule for `@unsafe`
  Base definitions, which both sides use, moved to `checker/policy/`. A rule
  proved in Bend now decides which directory may import which, and a test
  applies it to the imports that it can find.
* `--require-core` no longer refuses a valid law file that imports another
  module as `K` and the kernel under a different name.
* Read-back accepts laws that name an F32 comparison themselves, such as
  `K.matches(a, b) == Bool.not(F32.is_lt(a, b))`. Versions 0.5.0 to 0.7.0
  refused them. The TypeScript reader checks these laws, so `--require-core`
  still refuses them and now says why.
* With three or more workers, read-back stops all parallel lanes when one of
  them fails. In 0.6.0 and 0.7.0 the others went on to parts of a failed
  candidate that a serial check never reaches. The `text` kernel of Pocket
  Polis then took more than 14 GB. It now reads back in 16 s on four cores.
  Read-back with several workers can take up to about 12 percent longer.
* The generated proofs find laws again that 0.2.0 proved and 0.3.0 to 0.7.0
  did not. For Pocket Polis that is 31 laws in four kernels. They ended as
  `not found`. This could not prove a false law, as AnTT checks each proof.
* A build no longer overwrites or deletes a `wasm/index.wasm` that you
  changed. Versions 0.2.0 to 0.7.0 did that without a message. With `--wasm`
  the build now exits 1 and changes no file; without it the module stays and
  `b2r` says `KEPT`. A [Bend rule](src/retention/kernel.bend) with nine proved
  laws decides this. Files that you pass as input are never overwritten either.
* **If you already have a directory built with `--wasm`:** its manifest has no
  digest of the module. Build once before you change the program or `rustc`.
  If that build stops and you did not change the module, delete it and build
  again. The `--check` of 0.7.0 refuses a directory that 0.8.0 built with
  `--wasm`, so build and check with the same version.

**Limits.**

* Laws that say two F32 comparisons agree, such as
  `F32.is_lt(a, b) == F32.is_gt(b, a)`, are still refused by read-back.
* `b2r prove` cannot load a crate that uses the bits of an `F32`. Rattle can.
* We did not test 0.8.0 on phones, on Windows 11 or on a real GPU. Only Rattle
  proves machine code, and it ran on a part of the generated libraries: see
  the [test record](docs/verification.md#results-by-version).

## 0.7.0 (2026-12-30)

Eleven batches extend the Bend core read-back checker (`--read-back`,
`b2r verify --require-core`, `b2r receipt --require-core`) so many more
programs and laws are verified inside Bend rather than falling back to the
TypeScript reader or failing strict checks. All CLI commands, flags, the
`b2r-assurance-v1` receipt format, Wasm/JS interfaces and compiler pins
(Bend 2.0.41, AnTT `3237c1496bb7`, Lean 4.37.1) are unchanged; existing
caches work without re-running `setup`.

### Bend core read-back and lowering

* **Laws in the core.** The Bend core now reads back string laws, character
  patterns, split literal proofs, local `let` bindings, erased arguments,
  binary law lemmas and bounded or indexed law statements.
* **Programs in the core.** The core now proves indexed calls, literal
  constructor fields, callback lists and captured frames, shared word
  tables, view updates and reply continuations, indexed carriers, bounded
  dependent calls, two-index transitions, open `Nat` spines, `Nat.show`
  decimal replies, stored continuations and guarded dependent-pair
  projections.
* **Dependent-pair guard soundness.** Projected dependent pairs and their
  guards are checked against the actual scrutinee and the consumer's
  overflow bound. Enclosing scalar calls that still rely on the fallback
  reader keep `reader` attribution, so `--require-core` refuses them.
* **Lowering fixes in `src/`.** `src/ir.ts` shares closed `Window.close`
  (`x => Emit{x}`) continuations in `App.loop` so an unvisited branch does
  not block read-back. `src/specialize.ts` keeps `F32.square` as
  `F32.mul(x, x)` without introducing a round trip through float bits.

* **Faster start of each read-back.** Eight small checks of the trusted core
  matched on long names such as `"RattleIeee.Float"`. Bend splits a literal
  pattern on every bit of every character, so these few lines took more time
  to load than the rest of the core. They now look at one character at most
  and compare the rest, and give the same answers. On a two-core x86-64 Linux
  machine, `b2r verify` of a two-law rule with one mutation went from
  **23.4 s to 15.2 s** (medians of five alternating runs). The survey below
  ran before this change.
* **Faster name lookups in the core.** `String.eq` orders two characters
  through all 32 bits before it says that they differ. The evaluator and its
  tables now stop at the first bit that differs. Bend proves that the answers
  are those of `String.eq`. On the same machine, the read-back of a stored
  `Nat` continuation went from **19.7 s to 10.2 s** (one run each).
* **Compositional opaque read-back for closed laws.** `checker/segments.ts`,
  `checker/book.ts` and `checker/core/spec.ts` validate closed laws with
  opaque summaries (`validateBookOpaque`), so whole-program closed selection
  laws confirm in the Bend core instead of exhausting memory or timing out.
* **List-head literal patterns in the core.** Core read-back and lowering now
  accept `Nat`, `U32` and `String` literals inside list head patterns.
* **Per-law skipping for unsupported custom-proposition laws.** `src/ir.ts`
  skips custom-proposition laws it cannot translate instead of rejecting the
  entire `LAWS.bend` file, reports `skippedLaws` in receipts and CLI output
  (`skipped-laws=N`), and still rejects files with no translatable laws or
  forged `skipped_laws` manifests during read-back.
* **Reject `@unsafe` definitions and stray `law` declarations.** Loading,
  translation and read-back now refuse `@unsafe` definitions in any input
  module and `law` declarations outside `--laws`.
* **Refuse `Array.get_unchecked` and guard Base `@unsafe` definitions.**
  A Bend-proved policy (`src/policy/base_unsafe.bend`, 26 core laws proved in
  Bend and AnTT) now refuses Base `@unsafe` `Array.get_unchecked` across
  loading, lowering, read-back, Wasm, Rust, and `b2r verify` instead of
  certifying or compiling it as wrapping `Array.get`, while keeping safe
  `Array.get` accepted across all paths. `Array.fork` and `Array.join` remain
  accepted only in lawless `--structural` shared-array mode and are refused in
  non-structural modes, with `--laws`, in `b2r verify`, and in read-back
  without `Cells`.
* **Enforce the 1,024-entry `Nat` literal match table bound without stack
  overflow.** `src/loader.ts` iteratively unwraps `Succ`/`Zero` match chains
  and `src/specialize.ts` enforces the Bend-proved 1,024-entry table limit,
  refusing deep `Nat` literal matches (`case 1024n:` and above, including
  `5000n` and `6000n`) cleanly instead of overflowing the JavaScript call stack
  in `--structural`.

### Coverage, read-back survey and trusted lines

* `docs/coverage.md` adds 10 probes (629 to **639** entries): **627**
  translate and match Bend's answers on every generated input, **10** are
  proof only, **1** (`hole`) is intentionally incomplete and **1**
  (`Array.get_unchecked`, Base `@unsafe`) is refused.
* In a paired x86-64 Linux full read-back survey (two cores, 90 s per case,
  `verdict=off`), on the 786 original entries core-confirmed programs rose
  from **656 to 722 (+66)** and total confirmed rose from **731 to 741
  (+10)**. Including the 10 new probes (all core-confirmed), **751 of 796**
  confirm (**732 core**, **19 reader**), with **31** outside scope, **3**
  unread (`F32.to_nat.wide`, `F32.to_nat`, `App.run`), **10** timeouts and
  **1** incomplete `hole`. The full survey still exits 1.
* **Timing regression on 90 s two-core x86-64:** In that paired survey,
  `text with a common prefix` moved from core-confirmed at **82.168 s** in
  0.6.0 to timing out at **90.008 s** from batch 4 onward. Batch 11 did not
  cause it: the emitted `Back.bend` grew by 11.7 KB (+0.72%, 37 lines)
  between 0.6.0 and batch 4 and is byte-for-byte identical across batches
  4, 10 and 11. On Linux arm64, the same case confirms by core in **15.7 s**
  (236/236 equations, vs 15.1 s in 0.6.0).
* The trusted Bend core counted by `bun scripts/trusted-lines.ts --check`
  grows from **3,105 to 3,331 lines (+226)** across 8 files, and trusted
  TypeScript grows from **1,005 to 1,317 lines (+312)** across 6 files
  (4,648 lines total). `docs/roundtrip.md` also clarifies what proof
  generators select before Bend checks a proof.

### Limits

* We did not run Rattle for 0.7.0, so no new machine-code proof covers this
  release. Earlier Rattle proofs belong to 0.4.0 and 0.5.0; `src/` changed
  for `App.loop` `Window.close`, `F32.square`, Base `@unsafe` refusal and the
  `Nat` literal table bound.
* We did not test 0.7.0 on phones, macOS, Windows 11 or discrete GPUs.
  WebGPU tests ran in sandboxed headless Chromium on SwiftShader.
* In a separate standalone `bend --verdict` audit of 16 actual generated
  files from batch 11 under default BendTT fuel and stack limits, 9 passed
  in full, 5 hit fuel limits (4 passed `--verdict` after manual proof
  decomposition not yet merged into the generator) and 2 hit stack limits
  while passing `--check-only`.
* `b2r verify`, Rust projection, WebAssembly and WebGPU checks do not prove
  compiled binaries equivalent to Bend.

## 0.6.0 (2026-12-28)

The WebAssembly version now shares immutable parts of recursive values
instead of copying whole trees. Existing calls still work. If you make
many updates before reading the answer, `retain` can keep the state inside
one module instance. Neither interface needs threads or special headers.
An optional `pool.js` splits independent scalar batches.

On a shared Linux desktop (Core Ultra 9 285K, Bun 1.4.4, JIT on), a board
replayed 6,000 synthetic events in 30 chunks and returned the same JSON.
Ordinary calls took **11.19 s in 0.5.0 and 0.482 s in 0.6.0** (about 23×).
The new retained-state interface took **0.154 s** (about 73× compared
with the old ordinary calls). Each was one timed run, not a phone result.

`--workers` and `B2R_WORKERS` bound concurrent verification. `b2r batch`
emits and compiles independent modules from a JSON translation plan.
`--checker legacy` keeps the original unsplit Bend route. The checker
continues to verify the same compiler pins. On the same Linux host, a
fresh check of nine board rules took 34 min 6 s in 0.5.0 and 12 min 58 s
with three independent lanes in 0.6.0. Across 18 reports the verdicts and
answers matched; the producer version and WebAssembly artifact hashes
differed. The receipts are not byte-identical across releases.

One worker was slower. For translation with read-back of those nine rules,
the first series measured 80.128 s versus 111.605 s under different loads.
Four alternating rounds with matching CPU settings gave medians of 75.281 s
and 76.061 s, about 1% slower rather than 39%. With the automatic worker
limit, `place_links` took 13.660 s, down from 23.345–24.164 s in 0.5.0.
`quiet_history` showed no clear gain: 6.203 s was within the old range
of 6.132–6.777 s. These are medians of three runs per setting on the same
desktop. See `docs/verification.md` for the comparisons.

The trusted TypeScript count rises **from 872 to 1,005 lines (+133)**.
The process adapter must preserve which definitions Bend can see at each
step, run the pinned checker on every range and join only matching results.
This version does that in the host, not in a proved Bend partitioner.
The 3,105-line trusted Bend core is unchanged.

`b2r verify --reuse DIR` can reuse successful evidence in a private local
cache and identifies the original verification time. Reuse is off by default.
`--release` always verifies afresh. See `docs/verify.md` for the trust
assumptions and `docs/wasm.md` for the optional runtime interfaces.

**Limits:** We did not test 0.6.0 on a phone or run Rattle for this
release. Earlier Rattle results apply to the versions that were tested.
These checks do not prove a WebAssembly binary or GPU code correct.

## 0.5.0 (2026-12-27)

The new `b2r verify` takes a rule from source to receipt in one command. Bend
reads the translation back and AnTT proves the laws. If you ask, the command
also breaks the rule on purpose and compares native Bend, Rust and WebAssembly
on your cases. The receipt keeps what was proved apart from what was tested.

`verify` does not run Rattle, so it proves nothing about machine code.
Agreement on the cases you supply does not prove that the programs are
equivalent.

The commands and options of 0.4.0 are all still there. The pinned Bend and
AnTT have not changed, so you do not have to run `setup` again. `verify` needs
AnTT, so run `b2r setup --antt` once if you never have. We generated the 787
test libraries and examples once more, and all 4,460 files that Rattle reads
are byte for byte those of 0.4.0. The proofs from that release still apply.

### Verify a rule

* **Bring your own proof.** List your AnTT proofs in `clients.json`. To use
  one for a law, name that law under `bindings`. The proof has to prove
  exactly the law in your source. A weaker statement, an extra assumption, a
  second binding for the same law or a name that does not exist is rejected.
  A proof that names no law is an extra check and adds nothing to the count
  of proved laws.
* **Test the proof.** `--mutations` edits a copy of the rule, and AnTT has to
  refute the law you named. "Not found" does not count. If you named a proof
  that no longer type-checks, that is not enough either: you also give a case
  whose answer changes on all three backends. The receipt lists other laws
  and proofs that the edit broke.
* **Compare the programs.** `--compare native,wasm,rust` takes cases that mix
  `Nat`, `Bool`, `U32` and `F32`. Floats compare bit for bit, including the
  sign of zero, and all NaNs count as one. For lists and data types, or a
  program that imports your own files, add `--compare-harness FILE.bend`. It
  runs small probes without adding exports to your program.
* **Read the result from another program.** Success and refusal have
  [documented JSON formats](docs/assurance-v1.md). A success also has the
  hashes of the inputs and outputs. Version 1 can gain fields and new kinds
  of refusal, but will not change the ones it has.

### Prove from scripts

* `b2r prove CRATE --clients DIR` checks the same list of proofs and proves
  everything again each time. If the list binds proofs to laws, add `--kernel`
  and `--laws`.
* `b2r prove CRATE --proof FILE --only-theorems` checks your theorems and the
  specification, and skips the generated laws. The result says that they
  were skipped. `b2r verify` has no such option.

### More laws stay in the Bend core

* A law can call functions from other modules: nested and recursive calls,
  data constructors and generic functions whose types you write out. Two
  functions with the same name in different modules stay apart. If two uses
  of a function differ only in how often a list may be used and the
  translation merges them, `--require-core` refuses the law.
* A law can use a constant from another module. Bend checks its value
  against the imported definition.
* A law can take `F32` inputs and compare `Bool` results. `verify` and
  `--require-core` still refuse equality between two `F32` values.
* Functions that match several list items at once while counting now read
  back in the core. So do laws written without empty lines between them.
* A large product such as `Nat.mul(Nat.add(65n, p), 256n)` now reads back in
  about a second. Before, it did not finish.
* The Bend core that you trust grew from 3,052 to 3,105 lines, and the
  TypeScript with it from 854 to 872.

### WebAssembly

* You call the module as before. In a program without `!`, functions that take
  and return only `Bool`, `Nat`, `U32` and `F32` now skip an encoding step.
  The module also exports `stock`, which keeps the earlier path for comparison,
  and `batch`, which runs those same functions on whole columns in one call if
  they take an argument. `bun run bench:abi`
  [measures all three](docs/abi-benchmark.md) in a checkout.

### Known limits

* A program and its `LAWS.bend` cannot define helpers with the same name.
* `--mutations` and `--compare-harness` follow local imports, not packages
  from the Bend package store.
* With `--require-core`, a law that passes a function to another module needs
  a small named function for that case. A law also can't write a pair as
  `(x, y)`. Call a function that returns the pair.
* In a program with `IO`, read-back of `Nat.mul(Nat.add(65n, p), 256n)` still
  does not finish. Put the constant first: `Nat.mul(256n, Nat.add(65n, p))`.
  If you add `U32.to_nat(x)` to a product that large, read-back can fail in
  either order. [Read why](docs/roundtrip.md#binary-numbers).

## 0.4.0 (2026-12-26)

This release separates three questions: did the translation
match the source, which checker confirmed it, and did AnTT prove the law?
On BisonFold's attention planner, the Bend core now checks all 28 law
statements, up from 13. A separate uncached AnTT run proved all 28.
Neither result verifies the model's answers or the executable.

On x86-64 Linux, Rattle checked the typing and theorems for all 785 test
libraries and the transfer and permissions examples. The 4,460 input
files matched the corresponding 0.3.0 proof inputs byte for byte.

* `b2r receipt` compares an existing translation with fresh source and
  reports which functions and laws needed the fallback reader. Use `--json`
  for a machine-readable result. `--require-core` on a receipt or structural
  read-back rejects any fallback. `--check` now compares bytes even when
  two different files decode to the same text.
* `b2r prove` distinguishes a rejected custom AnTT declaration from a
  failed proof search. Passing the wrong proof term does not refute the
  statement. Mutation tests can read `diagnostic.kind` in `--json` and
  use `diagnostic.anttKind` to identify a type mismatch.
* The Bend core checks multiple list and option types in one law, explicit
  list arguments, both branches of `Bool.pick`, `Nat.is_gt`, successors
  inside calls and hypotheses, and quotient/remainder pairs passed to a
  function. It can prove closed parts of a large specification while still
  checking the whole file. Large natural literals in specifications and laws
  use bounded binary proofs. The counted Bend core grew from 2,979 to 3,052 lines.
* `b2r lean` now emits concrete lists and proves all 13 laws of the list
  and tree example with Lean 4.37.1 and `Std`. Removing the sorted-input
  premise from insertion makes verification fail. Stateful folds can change
  the accumulator and the element type. Pure string readers can distinguish
  exact labels and classify their results. Lean can prove non-strict order
  through natural products and quotient/remainder reconstruction without
  assuming that remainder is monotone. A failed proof reports the first
  elaboration error before any `sorryAx` introduced by Lean's error recovery.
* The offline BendHub survey records failures and unattempted stages as
  well as passes. In a paired run on 385 package origins, complete
  read-backs rose from 98 to 103 and core-only read-backs from 51 to 55.

## 0.3.0 (2026-12-26)

The package is still `bend2rattle`. Use `b2r` at the command line. Both names
run the same executable. `b2r demo` shows a transfer law that survives a
translation and a deliberate change that does not.

### What is being checked?

* `b2r prove` checks the translated specification and attempts the laws in
  AnTT without the Rattle compiler. With `--kernel` and `--laws` it compares
  against fresh source. A refutation is different from a tactic finding no proof.
  You can supply additional AnTT theorems with `--proof`.
* `b2r mathlib` checks a local AnTT project, including the dependency modules
  it uses. It checks the actual imported specifications and requires explicit
  approval of the project's axioms and native extensions. `--source-laws`
  brings in definitions needed to reproduce the specification; it does not
  prove those laws.
* `b2r lean` checks a generated Lean 4.37.1 library and reports the axioms
  used by its theorems. The library imports only `Std`. A separate Mathlib
  client uses its transfer theorem to prove conservation for a batch
  and for the binary tree that Bend sends to a GPU with `!`. We checked
  the balances of 16,384 transfers on Metal, CUDA and CPU. The proof is
  about the Lean functions, not execution on any of those devices.
  Start with `Nat`, `Bool`, pairs and monomorphic data types. Lists,
  strings, machine words, floats and IO are not supported by this backend.
* A transfer that does nothing still preserves the total. A separate
  finite comparison with Bend catches this error in the Lean example.
  It can find discrepancies, not establish universal equivalence.
* None of these commands verifies an executable. `--read-back` independently checks
  the translation, not the truth of a law. Rattle's machine-code check is a
  separate step on x86-64 Linux.

### Translation and portability

* Structural laws can use generic types, conjunctions, implications and
  witnesses. The translator now carries bounds for inputs such as `U32`
  and the width of `Word(n)` into proofs. Read-back checks those conditions.
* Read-back distinguishes escaped constructors from real names starting
  with `Mk`, handles reserved binder names and checks specialized law helpers
  with the typed reader. Regenerate into a fresh directory when upgrading:
  the manifest can now include more constructor mappings.
* Windows 11 can run setup, translation, read-back and the demo. The pinned
  AnTT prover and its Mathlib workflow still require macOS or Linux.
* Rattle on x86-64 Linux proved the contracts of 785 test libraries, plus
  the transfer and permissions examples. The writer now provides exact
  copy evidence for recursive calls that need it and avoids confusing
  equation variables with constructors such as `Approved`.
* The guard pass reads back its own 58 functions and 405 equations in the
  Bend core. The checker bounds expanded literals separately from file size.

## 0.2.0 (2026-12-26)

WebAssembly and WebGPU, and repairs of mistakes in 0.1.0. **If you use 0.1.0, read the next part first.**

### What was wrong in 0.1.0

Before this release we looked for cases in which bend2rattle says something that is not true. We found
some in 0.1.0. They are repaired here, each with a test.

**It could confirm a false law, or give a wrong answer, and not tell you:**

* **A law with something behind its name was not compared.** `law total: # important` is enough. So is a
  space before the colon, a dot in the name, the statement on the same line, or a file with Windows line
  ends. Such a law was translated, and Rattle proves the translation. But `--read-back` did not check that
  the translation says the same as your law, and did not say so.
  *Does it concern you?* `--read-back` prints two lines with `laws=`. The one that starts with `ROUNDTRIP` says
  how many laws were compared, and the last one, with `EMITTED`, how many were translated. If the first number
  is smaller, it concerns you. Now Bend counts the laws, and any difference is an error.
* **The bits of a NaN.** Bend knows many NaNs with different bits. Rattle knows one. So a false law about
  these bits could be confirmed, and proved.
  *Does it concern you?* If your program or your laws use `F32.bits`, build an `F32{w}`, or take one apart.
  Now `--read-back` does not confirm these, and names the function.
* **Without `--structural`, two names could become one.** `aB` and `a_b` are both `a_b` in Rust. When a `+`
  binding or a match got the name of another variable, the program calculated with the wrong one. When a
  variable of a law had the name of a parameter, the condition of the law could become impossible, and then
  every claim holds. The specification had the same mistake, so the proof does not find it.
  *Does it concern you?* If you translated without `--structural`, and one function has two such names, or a
  law uses the name of a parameter. Translate it again and compare.
* **One array under two names** (`Array.fork`, `Array.join`, `@unsafe`). A match on a number, a character or a
  text changed the array in all of its branches, not only in the one that it takes. An array from a function
  without arguments was made twice. `Bool.pick` between two functions ran both.
  *Does it concern you?* Only if you use such arrays without `--read-back`. It has always refused them.

**Somebody who changes the files by hand could get past `--read-back`.** What bend2rattle itself wrote is not
affected. A condition that is never true, a law in a comment, a smaller number type in the Rust code, a
`LAWS.bend` that belongs to another program: these are refused now. For one more, a hole in the core about
the width of a `Word`, another check stood behind it.

**It refused or broke what is right:**

* `--read-back` refused programs with `U32.max` and mutual recursion, a comment behind `for +n: Nat`, and a
  program imported under another name than `K`.
* Without `--structural`, some programs were translated to Rust that does not compile, and `Nat.sub(0n, x)`
  stopped the program. It is 0 now, as in Bend.
* A type of yours called `Vec`, `Box` or `String`, or a name that starts with `b2r_`, could meet one of ours.
* The example on the front page did not run when you copied it. `bend2rattle` without arguments printed an
  error, and many messages did not say what to do next.
* Files from an earlier run stayed in `--out`. Now bend2rattle keeps a list of what it wrote, and removes only
  that. It does not touch your files, and it refuses to write over one that you have changed.

### What is written differently

11 of the 778 small libraries and 34 of the 1,372 programs from Bend's repository are translated to other
text than in 0.1.0. None is lost. Nearly all of them have a type or a constructor with a name that Rust or our
own support code uses, such as `Vec`, `Box`, `Ok` or `Send`, and it is renamed now. The others have a name that
starts with `b2r_`, a call without arguments whose answer is used more than once, or `Bool.pick` between
functions. If yours is one of these, prove it again. We did: Rattle proves all 11 libraries and 29 of the 34
programs. It did not prove the other five in 0.1.0 either. They belong to a 3D game and a network game. For all
others the Rattle code, the specification and the proofs are the same to the last byte, and what Rattle proved
still holds.

`--read-back` confirms 730 of the small libraries and 1,033 of the programs. 0.1.0 confirms
732 and 1,035 on the same Mac. The five that it confirms and this version does not all look at the bits of a float.

The notes of 0.1.0 say that we changed each of the 732 libraries once, and that all were refused. That was true,
but the test did not show it: its copies lacked a file, and were refused for that. The test is repaired, and lets
an unchanged copy pass first. We ran it again on both versions, and every changed library is refused for what was
changed.

### What is new

```sh
rustup target add wasm32-unknown-unknown
bend2rattle --structural --wasm --kernel kernel.bend --crate-name example --out example
```

* **WebAssembly.** `--wasm` writes a module that a web page, Node or Bun can import, with types for
  TypeScript. Values look as in the module that Bend itself writes. We compared 24,571 answers of the 778
  small modules with Bend's, and 5,841,800 answers of 2,600 random programs. See
  [WebAssembly](https://github.com/audreyt/bend2rattle/blob/v0.2.0/docs/wasm.md).
* **WebGPU.** Calls that Bend marks with `!` can run on a graphics card, with `gpu` or `onGpu`. When a call
  does not fit, it runs in WebAssembly, and you get the reason. The answer is the same.
* **Long runs do not freeze the screen.** A kernel aims to give the card back within a quarter of a second,
  and then goes on. The longest that we measured is 284 ms, on an NVIDIA RTX 5090. If the card stops
  answering, the call ends in WebAssembly, and `onGpu({ signal })` cancels it. See
  [Long runs and timeouts](https://github.com/audreyt/bend2rattle/blob/v0.2.0/docs/wasm.md#long-runs-and-timeouts).
* **Floats on the card, if you allow it.** With `approximate: true`, normal numbers round as in Bend for `+`,
  `-`, `*`, `/`, `sqrt`, comparisons and conversions. We tried every normal `sqrt` and `1 / x`, and found no
  difference.
* **Tried on real cards.** On an Apple M5 Max, all 50 sizes of 11 programs run on the card, each
  with the right answer. All 68 programs with `!` in Bend's repository were tried there too: 24 run on the
  card, 37 in WebAssembly, and 7 could not be compared. The same 50 sizes and 68 programs gave no wrong
  answer on an NVIDIA RTX 5090 and an NVIDIA GB10. See
  [What was measured where](https://github.com/audreyt/bend2rattle/blob/v0.2.0/docs/wasm.md#what-was-measured-where).

### Before you rely on it

What 0.1.0 says under this heading still holds. New:

* **No proof covers WebAssembly or WebGPU.** Rattle proves things about x86-64 code. The rest is tested.
* **Without `--structural` there is no `--read-back`.** Use `--structural` when you can.
* **Very small floats become 0 on a card**, below 2^-126, with `approximate: true`. Functions such as
  `F32.sin` stay in WebAssembly.
* **A `Nat` that goes to or from JavaScript ends at 2^53 - 1.** Above that you get an error, and no rounded
  number.
* **We did not try cards from AMD or Intel, or phones.**
* **A loop inside a loop does not pause.** One that runs for seconds holds the card for that long.
* **You trust a little more than before**: 2,595 lines of Bend (2,475 before) and 1,079 of TypeScript (904
  before), 2,159 with laws (1,741 before).
* **`--wasm` needs `rustc`** with `wasm32-unknown-unknown`. The rest is as in 0.1.0: Bun 1.4.4 or later, Bash,
  and Bend 2.0.41.

## 0.1.0 (2026-12-25)

The first release. bend2rattle takes a program in [Bend 2](https://github.com/bendlang/bend)
and laws about it, and writes them in [Rattle](https://github.com/anthropics/rattle).
Rattle proves the laws, down to the bytes of an x86-64 executable. Bend proves that the
translation says the same as your program.

```sh
bun add --global bend2rattle
bend2rattle setup
bend2rattle --structural --read-back --kernel kernel.bend --crate-name example --out example
```

You need [Bun](https://bun.sh) 1.4.4 or later and Bash, on macOS or Linux. `setup` downloads
the source of Bend 2.0.41 and checks each file. Rattle itself runs on x86-64 Linux only, and
you need it only for the last step, the proofs.

### What works

* **Most of Bend 2.** None of the 629 forms and library definitions that we tried is
  refused. Of the 1,388 programs in Bend's own repository that have something to run, 1,372
  are translated. The other 16 cannot be shown to terminate, or need endlessly many types. Of 385
  packages from [BendHub](https://github.com/audreyt/bend2rattle/blob/v0.1.0/docs/verification.md#packages-from-bendhub),
  199 are translated and 66 are refused. Bend 2.0.41 itself refuses 65, and 45 have nothing that runs.
* **Laws, often without a proof.** The translator sets up the induction, and Rattle's tactic
  does the rest. In [one example](https://github.com/audreyt/bend2rattle/tree/v0.1.0/examples/lists)
  it proves 13 laws about lists and trees this way, among them that a sort is right.
* **Real proofs.** Rattle proved all 778 small test libraries that this version writes, and 1,354 of the
  1,372 made from Bend's programs, with no axioms. For 16 of the others its tactic finds no proof, and 2
  very large ones ran out of memory. It proved 144 of the 199 packages. Then we changed the specification
  of each small library once. Rattle rejected 777 of them, and the other one still means the same.
* **A check of each translation.** With `--read-back`, Bend proves that the result says the
  same as your program, or nothing is written. This works for 732 of the 778 small libraries, for
  1,032 of the 1,372 programs with 20 seconds for each, and for 81 of the 199 packages. For each
  function and law, the output names what checked it: `core`, a small checker in Bend, or `reader`, an
  older one in TypeScript. The core checks 667 of the small libraries and 374 of the programs alone. We
  changed each of the 732 libraries once, and all 732 changed ones were refused.

### Before you rely on it

* **No proof says that the translator is right for every program.** That is what `--read-back`
  is for. Without it, you have our tests.
* **Rattle can reject a true law about a `U32`.** A number in its laws has no upper limit. So it says that
  `a + 0 == a` fails at `a` = 4294967296, which is no `U32`. Add the limit to your law,
  `for fits: {U32.is_le(a, 4294967295) == True{} : Bool}`, and Rattle proves it. `Char`, a record with a
  `U32` in it, and a type with a size, such as `Word(n)`, have the same gap. What Rattle does prove also
  holds in Bend.
* **`--read-back` refuses many correct programs.** It then says why, and writes nothing. Most are too
  large, or use what neither checker covers. Without the option you get the translation, but no such proof.
* **A law has to name its types.** A law about every type, as with `for -A: Data`, is refused. State it for
  the types that you use.
* **You still trust something, and it is more than we want.** For `core`, that is 2,475 lines of Bend
  (1,495 for a program without laws and floats), a table for each program that Bend checks in part, and
  904 lines of TypeScript, or 1,741 with laws. The TypeScript reads the contracts and the laws, and runs
  Bend. For `reader`, it is that reader. In both cases it is also Bend's checker and
  [what Rattle trusts](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md).
  The [whole list](https://github.com/audreyt/bend2rattle/blob/v0.1.0/docs/roundtrip.md#what-is-trusted-now)
  is in the documentation.
* **Floats are the weakest part.** For F32, the core has a fixed table of what each operation is
  called on both sides. Nobody proved that table. `min`, `max`, `clamp`, `lerp`, `square`, `hypot`,
  `round` and `to_nat` still need the reader.
* **Laws are about the program, not about the world.** A host carries out the IO, and no proof
  covers it.
* **Only for source code that you trust**, and only with Bend 2.0.41.
* **The command is the interface.** The modules inside the package can change at any time.

If you used a checkout of `main` from 23 December 2026 on: its core did not check that a `U32`
or a `Char` is below 2^32, so Bend accepted a forged proof for a specification with a number that is
too large. The TypeScript around it refused the one that we made, and we know of no translation that was
confirmed wrongly. This release checks it in Bend (fa63918 and 8c8226c). The same `main` also refused
correct programs without `import Base`, and many correct laws, such as one with `Nat.min`. This release
accepts them.

### Check what you downloaded

The package is built on GitHub, on three kinds of machine that have to agree on every byte.
GitHub signs where it came from:

```sh
curl -LO https://registry.npmjs.org/bend2rattle/-/bend2rattle-0.1.0.tgz
gh attestation verify bend2rattle-0.1.0.tgz --repo audreyt/bend2rattle
```

Or [build it yourself](https://github.com/audreyt/bend2rattle/blob/v0.1.0/docs/RELEASING.md#check-a-release)
and compare. A signature says where a package was built. It does not say that the program is right.

Found a wrong translation that passes `--read-back`? That is the most useful
[report](https://github.com/audreyt/bend2rattle/issues) you can send.
