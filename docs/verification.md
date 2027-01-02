# Translation validation and test record

## What `--validate-scalars` checks

Pass this flag to the CLI to check a particular translation before writing
it. [The validator](../src/validate.ts) takes the same IR as the Rattle
emitter. It reconstructs each eligible definition in Bend, redirects calls
to the other reconstructed definitions and asks the pinned checker to prove
pointwise equality with the original. It checks the source digest before
running the proof. Use a self-contained kernel that imports only Base.

For example, the proof for `plus` compares two different programs for
arbitrary naturals. The original uses a partially applied adder and a
callback. The reconstructed body uses `Nat.add`:

```python
def ir8(+p0: Nat, +p1: Nat) -> Nat:
  Nat.add(p0, p1)

law check_ir8:
  for p0: Nat
  for p1: Nat
  {K.plus(p0, p1) == ir8(p0, p1) : Nat}
```

Inspect `validation/kernel.bend` and `validation/equivalence.bend` in
the output. The `VALIDATED` line lists the checked functions. `--check`
with the same flag regenerates the proofs as well as the crate files.
The bootstrap keeps its own certificate in `seed/validation/`.

The check covers concrete entry points over `Nat`, `String`, `Bool`
and enums without payloads. It splits on Boolean and enum arguments
(up to 256 combinations) and keeps numbers and strings symbolic. Template
instances can appear in the reconstructed bodies. They have no separate
source entry point. The validator skips signatures with lists, options or
payload types. It fails if no eligible function remains or if it cannot
reconstruct or prove a selected definition. Recursive scalar definitions,
general nested matches and local lets are outside this proof generator.

The checker establishes equality in Bend, conditional on the IR
reconstruction. It does not prove the Rust or AnTT pretty-printers, the
machine representation of naturals, or a theorem about every possible
input module. Inspect the generated proof to audit that boundary.

## String prefixes

`String.starts_with(s, p)` asks whether `s` begins with `p`, not whether
`p` occurs anywhere in `s`. Empty and exact prefixes succeed. A longer
prefix fails. Comparison is case-sensitive, with no Unicode normalization.
For Unicode scalar strings, a complete prefix encodes to a UTF-8 byte
prefix and conversely. The compiler rejects non-scalar character literals.
NUL is a byte, not a terminator.

The [example](../examples/prefix) uses two parameters, either literal
position, two literals and a nested predicate. Rust compares the two
`as_bytes()` slices. In `specs/Lib.antt`, `str-starts-with` uses Rattle's
`Sequences.Search.starts_with` with `eqb`: compare the prefix with the
first `length p` bytes of the input. The helper is emitted only when used.

Run `bash scripts/prefix.sh --rust`. The CLI checks eight source laws
(including the empty prefix for every string) and five pointwise IR
equalities, then regenerates the files with `--check`. In the printed
directory, compare `bend` with `native` for the same `texts` corpus.
The script checks Bend's answers against JavaScript expectations and
requires a compiled suffix mutant to disagree (`suffix.diff`). It also
rejects a non-string argument, a surrogate and a source mutation that
swaps the two arguments under the original proof.

These checks do not prove the UTF-8 correspondence or the target code.
`bash scripts/prefix.sh --rattle` requires a bootstrapped `RATTLE_ROOT`
and runs the separate target proof gate before comparing the executable.

## Back to Bend

`bun scripts/roundtrip.ts KERNEL` turns the generated `src/kernel.rt` back
into Bend and puts it in one program with its source. That program makes
inputs from a seed, runs both versions and counts the answers that differ.
It uses all CPU cores. Add `--depth 20` for 2^20 inputs per function.
Do not confuse it with [the round trip of the specs](roundtrip.md): there Bend
proves equations, here it computes answers.

[plain-bend.ts](../scripts/plain-bend.ts) reads only the text of the kernel.
It knows nothing of the IR, so a mistake in the translation is still there
afterwards. It stops at a form it does not know.

The script compares the functions of the file itself, and those of Base that
it uses, if they take and return data. It lists the ones it leaves out: they
take or return functions, or their types have erased fields or proofs.
Numbers are close to the literals of the program or below 4,000. Texts are
often literals of the program. If a type has few values, inputs repeat.

`--mutants 30` changes one operator, Boolean or number of the translation at
a time, in up to 30 places. In 13 programs it noticed 208 of 231 changes. Of
the others, 17 cannot change an answer, such as `>=` to `>` in a maximum. Five
are in functions that the script leaves out. One needs a number above 2^32.

A match says nothing about compiled Rust, the contracts or the proofs. If the
way back misreads the target just as the translator miswrote it, both agree.

## Changed specifications

Does the read-back notice when a translation is wrong? This changes one small thing at a time in
`specs/Lib.antt`, and asks again:

```sh
bun scripts/readback.ts --official LIST.json --changes 20 --seed 1 --timeout 60
```

[`LIST.json`](roundtrip.md#run-a-survey) names the programs. A change adds one to a number, swaps
`true` and `false`, or puts another operator, comparison or constructor in the place of one. Each
program gets up to 20, no two of one kind in one function. The same list and seed pick the same places.

On 2026-12-24 we did this with a sorted list of the 1,372 of [Bend's own programs](official.md) that
are translated. The read-back confirms 1,032 of them, and 145 of these have nothing to change. Each
change got 60 seconds. A busy computer runs out of time more often.

| Seed | Commit | Changes | Refused | Too slow | Accepted |
| ---: | --- | ---: | ---: | ---: | ---: |
| 1 | 45ce0a9 | 9,628 | 9,443 | 2 | 183 |
| 2 | dd530cd | 9,628 | 9,457 | 3 | 168 |
| 3 | f558efa | 9,628 | 9,439 | 8 | 181 |
| | together | 28,884 | 28,339 | 13 | 532 |

To accept a change is right if it leaves the meaning alone, as `leb 2 5` for `ltb 2 5` does. 366 of
the 532 are different from each other. We put each next to the original and asked AnTT whether they
give the same answer for every input. We read the 39 that it does not decide.

| Changed | Different | Why the program stays the same |
| --- | ---: | --- |
| a function | 247 | AnTT says so for 231. 15 are about an input that cannot occur, such as a value of `Empty`. The last one hands the same function to a foreign effect, in another shape |
| a text in the program | 65 | AnTT says so, for each function that uses it, for 64. The last text is never read |
| a precondition | 54 | AnTT says so for 32. 20 say `true` for `false`, so they rule out less. Of the last two, one is about a value of `Empty`, and one does not depend on the number |

The checkers of seeds 2 and 3 had a hole, and no change of this kind finds it: a precondition could
rule out a constructor called `FooHandle` in a function called `start_it`. We found it with programs
written for the purpose. Main never had it, 4d16588 fixes it, and `checker/core/guards.test.ts` has
the program.

On 2026-12-25, at commit d2dcbb4 (with contracts, `src/laws.rt`, and law ADTs moved into the Bend
core and a 4 GB per-program memory limit), we repeated seed 1 over the same 1,372 programs in
chunks of up to 200 programs across 4 workers with a 60-second limit. The read-back confirmed 1,040
programs (374 core, 666 reader; 37 outside, 295 unread including 24 stopped at 4 GB and 26 timed
out) and tested 9,761 changes: 9,544 refused, 27 too slow, 2 stopped at 4 GB, and 188 accepted (184
unique). AnTT proved 159 of the 184 unique changes equivalent by `refl` (116 of 125 functions, all
30 of 30 texts across their callers, and 13 of 29 preconditions). We read all 25 remaining: 15
preconditions change `false` to `true` (ruling out less), 9 (8 functions and 1 precondition) sit in
unreachable branches for `Empty` or impossible indexed-family inputs, and 1 (`closure_slab_drop.bend`)
hands the same `U32 -> U32` function to a foreign effect in another array shape. None changes what
any program does.

## Downstream read-back

These are checks of the same inputs with 0.3.0 (`1a7fcc7`) and the
development checkout (`e404271`), using Bun 1.4.4 and Bend 2.0.41.
Each fraction counts functions or law statements that Bend checked
through the core, out of all those read back. Both runs confirmed all
the equations and all the statements. None were outside or unread.

| Source | Equations | Core functions, before → after | Core laws, before → after |
| --- | ---: | ---: | ---: |
| [Pocket Polis](https://github.com/audreyt/pocket-polis/tree/f2e73030068f96342b32acaade29739071e6b0db/core), 14 kernels | 2,128 | 116 → 582 / 825 | 324 → 420 / 536 |
| [BisonFold](https://github.com/audreyt/bisonfold/tree/4d2a73ca8369c6a209918fe82a27b9d1861bd5c4/skeleton), planner only | 102 | 58 → 58 / 58 | 13 → 28 / 28 |

Use the linked revisions. Set `POLIS` and `BISON` to the respective
checkout roots and run this from each bend2rattle checkout:

```sh
set -e
work=$(mktemp -d)
for m in axes ballot chance diverse door evidence gate ledger locale map privacy random screen text; do
  d="$POLIS/core/$m"
  bun src/cli.ts --structural --read-back --laws-module \
    --kernel "$d/kernel.bend" --laws "$d/LAWS.bend" --proof "$d/PROOF.bend" \
    --crate-name "polis_$m" --out "$work/$m"
done
k="$BISON/skeleton"
bun src/cli.ts --structural --read-back --laws-module --allow-unproved-laws \
  --kernel "$k/kernel.bend" --laws "$k/LAWS.bend" --crate-name bison --out "$work/bison"
```

Read `core` and `core_laws` on each `ROUNDTRIP` line. To enforce complete
core coverage on the planner, add `--require-core` to the last command
in the development checkout. The planner comparison deliberately supplies
law headers without proofs. It does not check the server, model weights,
tokenizer or numerical inference. Neither comparison runs Rattle.

To prove the planner laws, keep `work` and `k` from the commands above.
After `bun run setup:antt`, run a separate [AnTT check](prove.md):

```sh
bun src/cli.ts prove "$work/bison" --kernel "$k/kernel.bend" \
  --laws "$k/LAWS.bend" --no-cache --json
```

On the same planner inputs, AnTT accepted 112 spec declarations and
proved all 28 laws with no holes or axioms. Both `source.checkedSpec` and
`source.checkedLaws` were true. This run used the trusted native `nat`
extension, not a cached proof. It proves the planner laws, not the
compiled code or the model's answers.

## Packages from BendHub

For the [paired 385-origin survey](bendhub.md#paired-package-results-2026-12-26),
we reran 0.3.0 and the development code on a single reconstructed list with
fixed resource limits. Its entry selection and preflight rules differ from
the historical run below. Compare the two arms of that survey, not their
raw counts with the December 24 results.

How does it do with programs that we did not pick? On 2026-12-24 we took the newest version of each
project on [BendHub](https://hub.bend-lang.com) without C or JavaScript, 389 of 618. We left out 4
for their size, and tried `--structural` on the other 385. If a package has a `LAWS.bend` about its own
code, we added its laws.

| Packages | Count |
| --- | ---: |
| **translated** | **199** |
| only lemmas, types or generic definitions, so nothing runs | 45 |
| refused by Bend 2.0.41 itself | 65 |
| refused by the translator, as below | 66 |
| a file or a package is missing | 4 |
| import a package of more than 150 files, or take more than a minute | 6 |

| Why the translator refuses | Count |
| --- | ---: |
| it cannot show that a function terminates. 21 of these need `@unsafe` in Bend too | 28 |
| a law or a function is about every type | 11 |
| a law has a shape that it cannot state, such as "there is a value" | 11 |
| generic definitions that nothing uses at a type | 9 |
| something else | 7 |

`--read-back` confirms 81 of the 199.

| Rattle on the 199 | Count |
| --- | ---: |
| **it proves everything** | **144** |
| its tactic finds no proof of a contract or a law | 47 |
| it [rejects a law that is true in Bend](../README.md#limits) | 5 |
| it does not accept a name or a pattern that we write | 3 |

49 of the 199 have laws. Rattle proves everything in 27 of these, with 464 laws.

The 385 packages have 5,946 different laws. 22% of them name a `U32` or a `Char`, and 12% are about
every type.

## AnTT computes the specs

`bun scripts/antt-eval.ts` asks AnTT itself to compute closed answers of
`specs/Lib.antt` and compares them with Bend's own runtime. The commit of
`anthropics/rattle` and the checksums of the AnTT standard library and Rattle
spec files stand in [antt.lock.json](../antt.lock.json). Run `bun run setup:antt`
once to fetch, check, build and cache that exact `antt` executable.

For each example and small library, the script imports the generated
`specs/Lib.antt` unchanged and checks closed equalities by `refl` in AnTT.
For IO programs, host callbacks and returned closures, it drives a bounded
observer on both sides with the same scripted host replies. It runs the
10 examples (`transfer`, `laws`, `lists`, `checkin`, `press`, `prefix`,
`higher`, `recursive`, `brackets` and `probe`) and all 778 small libraries,
including the ones that [the reader](roundtrip.md) marks `outside` or `unread`.
Nine libraries are left out with their reason: Bend's JavaScript compiler
refuses their open `Array` element types.

In the same run, the script changes 28 specifications next to 24 honest ones:
arithmetic, branches, slot boundaries, permissions, float operations, IO
replies and an import alias (`*` imported as `+`). AnTT has to accept every
honest specification and refuse every changed one.

AnTT shares no code with the translator or with `checker/`. It parses the real
imports and syntax of `specs/Lib.antt`, so it catches mistakes that every
reader of ours could share. Still, this is a test over sampled inputs, not a
proof: a bug on an unsampled input or an untested host reply can pass, and it
says nothing about `src/kernel.rt`, `src/laws.rt` or Rattle's proofs.

`bun run verify:local` runs `bun scripts/antt-eval.ts --if-available`. On a
machine without AnTT it prints that it skips the comparison and exits zero.
Locally, the full run adds about 70 seconds (about 10 seconds of it in AnTT
itself). CI caches the built `antt` executable keyed on `antt.lock.json`, so it
builds AnTT only when the pin changes.

## How callbacks disappear

`src/specialize.ts` retains each argument with its lexical environment.
It applies lambdas to known arguments and pushes calls through branches,
so runtime data can select a callback without a target function pointer.
Curried results acquire explicit parameters. The checker enforces Bend's
use restrictions before this transformation. The pass has depth and
expansion limits. An open helper without a concrete caller fails.

`src/templates.ts` uses the concrete instances that the pinned Bend
frontend already created, and puts each function before its callers. The
loader makes every call name its instance. List recursion remains
explicit. Copying a remaining slice into an owned vector can be costly;
the examples do not establish a complexity bound.

## On a real GPU

By default, `bun run verify:gpu` and `bun scripts/gpu-programs.ts` start headless Chrome with SwiftShader
(WebGPU computed on the CPU), so they run anywhere without a GPU driver. Pass Chrome flags in `CHROME_FLAGS`
to run the same checks on a real GPU (and set `CHROME` if neither `chromium` nor `google-chrome` is on
`PATH`):

**macOS (Apple Silicon / Metal):**

```sh
CHROME_FLAGS="--enable-unsafe-webgpu" bun run verify:gpu
CHROME_FLAGS="--enable-unsafe-webgpu" bun scripts/gpu-programs.ts path/to/bend --json
```

**Linux (NVIDIA Vulkan):**

```sh
export VK_DRIVER_FILES=/usr/share/vulkan/icd.d/nvidia_icd.json
export CHROME_FLAGS="--enable-unsafe-webgpu --use-angle=vulkan --enable-features=Vulkan --disable-vulkan-surface"
bun run verify:gpu
bun scripts/gpu-programs.ts path/to/bend --json
```

Headless Chromium on Linux falls back to SwiftShader without an error if Vulkan cannot open the card, so
verify `adapter.info.vendor` and `adapter.info.isFallbackAdapter` (see
[Checking the adapter](wasm.md#checking-the-adapter)) before trusting a real-GPU run. The tests that expect
no WebGPU adapter pass `--disable-gpu`, which disables WebGPU on both macOS and Linux.

## Results by version

Each result names the version that measured it. Later versions did not
repeat every run.

### Python, structural CPU interface

`bun run verify:python` adds a CPU comparison. This is not a count of GPU
kernels, all source functions, or proofs. The 806 inventory entries include
10 proof-only entries, two rejected before emission and 188 with no callable
JavaScript export. For each remaining entry the driver must load the actual
Python file and call the same function through Wasm's JavaScript host. A missing entry fails the check.

On Linux arm64 with CPython 3.9.25, 606 of 606 passed. Bend's JavaScript
provided answers for 597; Bend's checker decided the remaining nine involving
open array element types. Of the 21,765 rows, 21,699 had matching values and
66 were refused: the checker confirmed that the halves of an array had
different lengths. No row went unchecked. The earlier 21,237-row baseline at 9fd0ebf loaded 187
modules: 184 passed, three differed on 24 character conversions, and the
other 419 entry points had no Python module.

**0.9.0 (2027-01-02).** The checks ran on Linux arm64 and, in CI, on x86-64
Linux. We did not run Rattle, the full read-back survey, Pocket Polis, phones,
Windows 11 or a real GPU for this release.

* `verify:local` passed with 739 source and example tests, 653 checker tests
  and 34 tests of `scripts/`. CI has neither Anvil nor eth-rattle and skips the
  two tests that need them, so only the arm64 run executed EVM bytecode.
* `verify:wasm` passed 146 tests and compared 25,466 answers from 794 probes.
  `verify:python` compared 606 of 606 callable functions. In CI, `verify:gpu`
  passed 67 tests and compared 210 answers, `verify:lean` passed all 36
  required cases and `verify:cpu` passed. None of them found a difference.
* The escrow example has 8 proved laws, 8 refused changes and 45 answers that
  agree in native Bend, WebAssembly and Rust. The opcode policy has 13, 12
  and 19. On Anvil 1.7.1, 1,500 pseudorandom calls of the escrow contract agree
  with Bend's JavaScript. [EVM](evm.md#evidence-for-a-contract-with-state) says
  what else was tried and what was not.
* Rattle: version 0.8.1 and this one write the same bytes for all 794 generated
  libraries, so there was nothing new to prove. Rattle doesn't see the EVM
  output.

**0.8.0 (2026-12-31).** The checks ran on Linux arm64, except for Rattle and
WebGPU, which ran on x86-64 Linux. We did not test phones, Windows 11 or a
real GPU for this release.

* `verify:local` passed with 729 source and example tests, 652 checker tests
  and 34 tests of `scripts/`. The AnTT evaluation agreed on 21,988 answers
  from 795 libraries and refused 28 of 28 changed specifications.
* `verify:wasm` passed 146 tests and compared 25,466 answers from 794 probes.
  `verify:python` compared 606 of 606 callable functions on CPython 3.9.25.
  `verify:gpu` passed 67 tests and compared 210 answers in sandboxed Chromium
  on SwiftShader. None of them found a difference.
* `verify:lean` passed all 36 required cases with Lean 4.37.1. Of 12
  exploratory cases, 8 are supported and 4 are refused.
* `verify:cpu` proved the 16 laws of the policy that splits work over cores and
  the 3 laws of its example, all read back in the core. All 19 changed rules
  were refuted. The 26 test cases agree in native Bend, WebAssembly, Rust and
  Python. This does not prove the pools or a speedup.
* The rule for files under `--out` has 9 proved laws. All 9 wrong rules were
  refuted, and its 88 answers agree in native Bend, WebAssembly and Rust.
* Rattle: of the 794 generated libraries, 778 have the same proof inputs as in
  0.4.0. It proved the other 16, six changed and ten new, and the check-in
  example with its 31 laws. It refused a copy of that example with a false law.
* The 15 kernels of [Pocket Polis](https://github.com/audreyt/pocket-polis)
  read back in full with 585 laws, 486 in the core and 99 in the reader.
  Version 0.7.0 does not read back two of them, `chance` and `text`.
  Rattle proved 14 of the 15 crates. `recount` has laws that need a proof by
  hand, as they did with 0.2.0.
* The full read-back survey ran for 0.7.0 and 0.8.0 side by side on one
  x86-64 Linux machine, each with two cores, eight programs at a time and a
  90 s limit. Version 0.7.0 (at c1f37e4) confirmed 756 of 796 and 0.8.0
  confirmed 755. The one difference, `Set.from_list.go`, ran out of time. In
  three alternating runs alone it passed in 11 to 13 s with both versions.
  All five programs that ran out of time with 0.8.0 pass alone, in the core.
  The survey still exits 1: 31 programs are outside its scope, 3 are too large
  for Bend to compare and 2 are refused before translation.
* The 14 `b2r verify` receipts of 0.7.0 were made again. They prove the same
  175 laws and confirm the same 314 equations, all in the core.

**0.7.0 (2026-12-29).** Release verification ran on Linux arm64 (Bun 1.4.4,
Rust 1.93.1 with `wasm32-unknown-unknown`, Lean 4.37.1, Clang 23.1.5,
sandboxed Chromium on SwiftShader) alongside the paired x86-64 Linux full
read-back survey. We did not run Rattle or test phones, macOS, Windows 11
or discrete GPUs for this release.

* `verify:local` passed with 567 source/example tests and 610 checker tests,
  31 check-in laws with 8 mutant rejections, 639 coverage entries (628
  tested, 10 proof-only, 1 incomplete `hole`, 0 refused), sampled read-back
  mutation checks (18 programs, 18 rejected mutants), bootstrap fixed point,
  and AnTT differential evaluation.
* `verify:wasm` passed 83 tests and compared 24,942 answers across 795
  probes (zero differences, zero stopped calls). `verify:gpu` passed 67
  tests and 210 answers across 6 probes in sandboxed Chromium on
  SwiftShader. `verify:lean` passed all required Lean 4.37.1 acceptance and
  lifetime checks, and the downstream `examples/lean-mathlib` build
  completed cleanly.
* In the paired x86-64 Linux full read-back survey (two cores, 90 s per
  case, `verdict=off`), core confirmations on the 786 original entries rose
  from 656 to 722 (+66), and total confirmations from 731 to 741 (+10).
  Including 10 new probes (all core), 751 of 796 confirmed (732 core, 19
  reader), 31 remained outside scope, 3 unread, 10 timed out and 1 (`hole`)
  was incomplete; the full survey still exits 1. `text with a common prefix`
  moved from 82.168 s in 0.6.0 to timing out at 90.008 s starting in batch 4
  (byte-identical `Back.bend` across batches 4, 10 and 11; confirms by core
  in 15.7 s on arm64 vs 15.1 s in 0.6.0).
* In a separate standalone `bend --verdict` audit of 16 actual generated
  files from batch 11 under default BendTT fuel and stack limits, 9 passed
  in full, 5 hit fuel limits (4 passed after manual proof decomposition not
  merged into the generator) and 2 hit stack limits while passing
  `--check-only`.
* Trusted lines counted by `scripts/trusted-lines.ts --check` rose from
  3,105 to 3,331 lines of Bend (+226, 8 files) and from 1,005 to 1,317
  lines of TypeScript (+312, 6 files), 4,648 lines total.

**0.6.0 (2026-12-28).** The desktop measurements below used a shared
x86-64 Linux machine, Core Ultra 9 285K and Bun 1.4.4. We did not test
phones or run Rattle for this release. A test of the Rust projection, WebAssembly or
GPU output is not a proof of the executable.

* For 785 generated programs, every complete read-back report agreed with
  0.5.0. 740 confirmed all equations with no outside or unread items.
  31 reported outside items and 14 unread items. The deliberate hole was
  refused before generation and is not one of those 785. The Wasm suite
  compared 24,747 answers across 785 probes, with zero differences.
* On nine board rules the fresh integrated check took 2,045.535 s in
  0.5.0 and 777.976 s in 0.6.0 using three lanes, one run each. All 18
  receipts agreed after accounting for the version and Wasm artifact
  hashes, including dependent file inventories. This is not byte identity.
* Individual translation-with-read-back times (seconds, medians of three
  per setting) follow. The old CLI ignores the worker setting, so all
  three old measurements matter. `all` is the automatic limit within the
  CPU mask. The series overlapped different workloads on this shared host.

| Input | 0.5 / 1 | 0.5 / 4 | 0.5 / all | 0.6 / 1 | 0.6 / 4 | 0.6 / all |
|---|---:|---:|---:|---:|---:|---:|
| `quiet_history` | 6.313 | 6.132 | 6.777 | 9.373 | 11.331 | 6.203 |
| `place_links` | 23.377 | 23.345 | 24.164 | 32.907 | 20.487 | 13.660 |
| Nine rules, summed per round | 80.128 | 79.356 | 82.716 | 111.605 | 85.189 | 63.076 |

`quiet_history` did not show a clear gain: 6.203 s is within the old
range. `place_links` fell from a range of 23.345–24.164 s to 13.660 s
at the automatic limit. The initial single-worker series was 39% slower.
To compare under the same CPU allocation, we then alternated the two
versions for each rule on CPUs 0–7, nice 10, one at a time. Four complete
rounds gave medians of 75.281 s (0.5.0) and 76.061 s (0.6.0). The new
version was slower in all four rounds, but by about 1% overall. These
are measurements, not a guarantee of equal background load.

For the [two Wasm interfaces](wasm.md#avoid-moving-the-state-on-every-call),
replaying a 6,000-event synthetic ledger in 30 chunks and returning the full
JSON took 11.19 s with ordinary 0.5.0 calls, 0.482 s with ordinary 0.6.0
calls, and 0.154 s with the new retained state (one run each, JIT on).
These desktop results cannot establish phone performance.

The trusted Bend count stayed at 3,105 lines. The TypeScript dependency
closure counted by `scripts/trusted-lines.ts` grew from 872 to 1,005 lines:
130 in `checker/segments.ts` and three net new lines in `checker/book.ts`.
The host runs separate processes and reconstructs a mutable compiler book.
Which prior bodies are visible and how results are joined affect correctness;
these decisions are trusted in this version. A proof about ticket indices is
not a proof that the implementation preserves Bend's declaration semantics.
Use `--checker legacy` to avoid partitioning.

**0.5.0.** On 2026-12-27 we generated the 785 test libraries and the transfer
and permissions examples again. All 4,460 files that Rattle reads matched
those of 0.4.0 byte for byte, so its proofs still apply. On x86-64 Linux,
Rattle also proved the whole check-in program with its 31 laws, and the
executable matched its verdict byte for byte. `scripts/checkin.sh --rattle`
repeats that. Two libraries with one false law each were refused. These are
our own runs. CI does not run Rattle.

On the same Linux machine we ran the README's commands from an empty cache,
from `setup` to `verify`. They passed, and AnTT refuted the transfer without
its balance check. The library's receipt had the same 364 values as on macOS,
except for the hash of the WebAssembly file, which depends on the version of
`rustc`. In the WebAssembly comparison, all 24,747 answers from 785 probes
matched Bend's.

**0.4.0.** Rattle on x86-64 Linux proved the generated contracts for
785 of 785 test libraries, plus the transfer and permissions examples. On
2026-12-26 we compared all 4,460 proof inputs with those of 0.3.0. They
matched byte for byte. We reran the typing and theorem checks for all 787
libraries. Libraries have no executable verdict. A proof against a generated
specification does not show that the specification says what the Bend source
says.

**0.3.0.** We reran the [629 language probes](coverage.md): 618 translated and
matched the Rust projection, 10 were proof-only and one was an intentional
hole that Bend itself refuses to run. These are not machine-code proofs.

**0.2.0**, with Bend 2.0.41. The Rattle rows distinguish the original runs
from the smaller reruns on libraries whose translations changed.

| Tried | Result |
| --- | --- |
| [Every form in Bend's syntax reference and every definition in its library](coverage.md), 629 in all | None is refused. 618 give the same answers as Bend, 10 hold only proofs, and 1 is an unfinished program that Bend refuses to run too |
| [Every program in Bend's own repository](official.md) that has something to run, 1,388 in all | 1,372 are translated. The other 16 cannot be shown to terminate, or need endlessly many types |
| The 1,089 of these that have a plain `main` | 1,036 gave the same answer as Bend, and none gave another. 53 could not be compared |
| Rattle on Linux, with 778 small test libraries, on 2026-12-24 | It proved all of them, with no axioms. Rattle also proved the 11 that 0.2.0 translated differently |
| Rattle on Linux, with 1,372 libraries made from Bend's programs, on 2026-12-24 | It proved 1,354. For 16 its tactic found no proof, and 2 ran out of memory. Of the 34 that 0.2.0 translated differently, Rattle proved 29 again. The same 5 remained unproved in both versions |
| The 778 small libraries, each with one change in its specification, on 2026-12-24 | Rattle rejected 777. The other one still means the same |
| 49 libraries with one false equation or law | Rattle rejected all of them |
| [`--read-back`](roundtrip.md#results) on the 778 small libraries | It confirmed 730, 665 of them with the Bend core alone, and refused a changed copy of each of the 730 |
| `--read-back` on the 1,372 programs, with 20 seconds for each | It confirmed 1,033, 374 of them with the Bend core alone |
| [385 packages](#packages-from-bendhub) from [BendHub](https://hub.bend-lang.com), on 2026-12-24 | 199 are translated, and 45 more have nothing that runs. Bend 2.0.41 itself refuses 65, and we refuse 66. The other 10 miss a file, or are too large or slow for this test |
| `--read-back` on these 199 | It confirms 81 |
| Rattle on Linux, with these 199 | It proved 144, among them 27 of the 49 that have laws. For most of the others its tactic finds no proof |

**0.1.0.** We made [28,884 changes](#changed-specifications) to the
translations of the 1,032 programs that passed read-back then. Bend accepted
532 changes and 13 timed out. On inspection, none of the 532 changed what the
program did.

## Reference results

Run `bun run check` and `bun run verify:local` after setup. The following
results use the local Rust projection, not a Linux Rattle verdict.

| Scenario | Observed result |
| --- | --- |
| `bun run test` | 114 passing tests, including AnTT lock checks and a rejected IR mutation that reverses a captured comparison |
| `bun scripts/antt-eval.ts` | 10 examples (144 functions, 2,256 answers) and 769 of 778 small libraries (19,371 answers) proved by `refl` in AnTT, 9 open-Array libraries left out, 28 changed specifications refused next to 24 honest ones (~74 s total, 12.1 s in AnTT) |
| Press fixture | 98 named contracts, 60,438 matching answers; five reply faults and six malformed frames rejected |
| `bun scripts/differential.ts` | 778 modules in `--structural` mode, 24,571 matching answers from Bend's runtime and the Rust projection. An IO program is compared request by request, against a scripted host. Bend cannot run eight inner helpers of its array operations by themselves, so its checker confirms the 280 answers of those |
| `bun scripts/differential.ts --wasm` | The same modules and answers as [WebAssembly](wasm.md). 586 modules go through the JavaScript interface that `--wasm` writes. It needs the `wasm32-unknown-unknown` target of Rust, so it is in `bun run verify:wasm` |
| `bun run verify:gpu` | The WGSL kernels for what Bend marks with `!`, in Chrome, with a GPU that Chrome computes on the CPU. Each answer has to be that of WebAssembly, and each case that a GPU cannot do has to say why |
| `bun scripts/gpu-programs.ts BEND_REPOSITORY` | The same for each program of Bend's repository with a `!`, at the small size that its comments give |
| `bun scripts/roundtrip.ts --depth 20` | 172 functions in 13 programs, 180,355,072 comparisons and no difference. CI does not run it: it needs clang |
| `bun scripts/official.ts` | Every program in Bend's own repository, translated and, if it has a `main`, run in both. It downloads the repository, so CI does not run it; see [the result](official.md) |
| `bun scripts/survey.ts OUT`, then Rattle | 778 of 778 of the same modules proved as generated. Forty-nine copies with a false equation or law were rejected; see [structural mode](structural.md) |
| `bun scripts/readback.ts --mutate` | The specs of 730 of the same modules read back in full (665 in the one-tree Bend core, 65 in the fallback TypeScript reader), with 730 of 730 changed copies rejected (665 of 665 in core); see [the round trip](roundtrip.md#results) |
| `bash scripts/transfer.sh` | The example in the README, translated and checked in the Bend core (2 functions, 1 law). Each block of code in the README is compared with the output. Without its balance check, Bend rejects the law |
| `bash scripts/laws.sh` | 147 laws and 101 functions across `laws`, `lists`, `checkin`, and `press`, all checked in full by the one-tree Bend core (zero fallback). 18 of the laws have no proof in Bend, 13 about lists and trees and 5 that show [what a law can say](../examples/laws/LAWS.bend). With `--rattle`, Rattle proves these 18 and rejects two copies with one false law each |
| `bash scripts/checkin.sh` | 31 laws in one generated file; 51,508 matching values from Bend, native code and independent JavaScript expectations; eight mutated kernels, each rejected by one named law that accepts the original. Pointwise validation is off: nested matches are outside it |
| `bash scripts/higher.sh` | 13 pointwise proofs; 2,201 matching values from Bend, native code and independent JavaScript expectations |
| `bun run bootstrap` | 7/7 backend definitions checked, 47 forms, 8 named contracts; identical Rattle and AnTT output at stages 0, 1 and 2 |
| Independent brackets module | 3/3 definitions checked, 2 contracts, 8 correct UTF-8 results from the second output |
| Bootstrap controls | 5 malformed streams rejected; changing a Boolean instruction or a contract equality changes the output |
| `bash scripts/recursive.sh` | 656 expression trees, 3,280 matching values, five rejected translations |
| `bash scripts/closures.sh` | 149 matching values, six rejected inputs and two rejected Rust uses |
| `bash scripts/dependent.sh` | 8,341 matching values, four invalid modules rejected; changing `<` to `<=` trips the index test |
| `bash scripts/certificates.sh` | 7 backend and 13 example equalities rechecked independently, 14 rejection cases |
| `bash scripts/source-bootstrap.sh` | Three generations agree on three source files. Two local binaries agree byte for byte. Recompiled emitter reproduces the checked pair and the independent checker accepts it. |

On 2026-12-22 a bootstrapped Linux Rattle also proved two crates generated
with `--laws-module`: check-in (31 laws) and the press kernel without its
wire (98 laws). A copy of the check-in crate with one false law failed, and
Rattle printed a counterexample.

The higher-order oracle covers all Boolean lists through length six with
both initial values. Implication distinguishes the two fold directions.
Natural-number cases include repeated elements, an empty list, a filter
and a fold that constructs a new list. These are differential tests of
collection behavior, not an induction proof over all lists.
