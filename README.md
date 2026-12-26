# bend2rattle (`b2r`)

**0.5 development** · [Try it](#try-it) · [Verify a rule](docs/verify.md) · [Run on the web](docs/wasm.md) · [Release notes](CHANGELOG.md)

**When a rule changes, how many programs do you have to edit?**
If Python does the analysis, Rust runs the service, JavaScript powers the
calculator and Lean describes the math, a change to the rule can mean
four edits. Which version did you prove something about?

Change the rule once in Bend. Run it natively, ship it to the browser via
WebAssembly, and check its properties against definitions generated from
the same source. Keep the Rust service. Give it the same rule as the
calculator.

### The second month's bill

A library has 120 to spend, but must keep 80 in reserve. The
[rule](examples/reserve/finance.bend) pays a bill in full or skips it.
The first bill is 40. Should the library pay another 1 next month?

| Rule | Native Bend | Rust | Wasm |
| --- | ---: | ---: | ---: |
| Carry the reserve into month two | 80 | 80 | 80 |
| [Forget it in month two](examples/reserve/mutants/mutations.json) | 79 | 79 | 79 |

All three implementations agree **even on the bug**. And the three
[automatic laws](examples/reserve/LAWS.bend) still hold. The missing
question is whether *both* months end with at least the reserve, provided
the library started with enough. An [external AnTT proof](examples/reserve/proofs/Reserve.antt)
establishes that for the original generated definitions. With the bug,
the proof no longer type-checks. The run that returns 79 supplies a
concrete counterexample.

From this development checkout, with Bun, Clang and Rust installed:

```sh
bun install --frozen-lockfile
bun src/cli.ts setup --antt
rustup target add wasm32-unknown-unknown
cd examples/reserve
bun ../../src/cli.ts verify finance.bend --proof antt --require-core \
  --clients proofs/ --mutations mutants/ --compare native,wasm,rust \
  --receipt assurance.json
```

Choose a new receipt path on each run. [Read the receipt](docs/verify.md)
to see which functions and law statements Bend checked, which propositions
AnTT proved, and what each target returned on the 13 test cases. The
comparisons **do not prove binary equivalence**. To keep a browser module
instead of a test build, follow the [Wasm instructions](docs/verify.md#use-the-same-rule-in-a-browser).

### Translation or proof?

**Can a transfer create money?** In [Bend 2](https://github.com/bendlang/bend)
you can write both the [function](examples/transfer/kernel.bend) and the
law it should obey:

<!-- from examples/transfer/LAWS.bend -->
```python
# A transfer neither makes money nor loses any.
law transfer_keeps_total:
  for +amount: Nat
  for +payer: Nat
  for +payee: Nat
  {K.sum(K.transfer(amount, payer, payee)) == Nat.add(payer, payee) : Nat}
```

bend2rattle translates the program and law into Rattle code and an AnTT
specification. With `--read-back`, an independent reader asks Bend to prove
that the specification and translated law match your source. On your laptop,
AnTT can prove the law about **that same generated specification**, not a
handwritten copy of `transfer`.

* **Change the program.** Remove the balance check and translate again.
  Read-back agrees: the translation kept the bug. AnTT finds a counterexample.
  Send `1` from an account with `0` to one with `2`. Subtraction stops at
  zero, but the other account still gets `1`. The total goes from `2` to `3`.
* **Change only the translation.** Replace `payer + payee` with `payer + payer`
  in the translated law. Now read-back rejects it: the original law counts
  both accounts.

**Already using Lean?** [`b2r lean`](docs/lean.md) generates a Lake library
and checks the law with Lean 4.37.1. A separate Mathlib project imports the
result and proves that a whole batch preserves the total. Run the
[same Bend batch on Metal or CUDA](docs/lean.md#run-the-same-batch-on-metal-or-cuda)
to check both balances. The total alone cannot tell you whether any money moved.

Translation and read-back run on **macOS and Linux** (ARM64 or x86-64)
and **Windows 11** (tested on ARM64 with x64 Bun). Standalone AnTT proofs
and AnTT Mathlib checks require macOS or Linux. Checking machine code against the specification takes
[full Rattle](https://github.com/anthropics/rattle) on **x86-64 Linux**.
No proof covers [WebAssembly or GPU kernels](docs/wasm.md#on-a-gpu).

## Try it

### Catch a changed translation

Use [Bun](https://bun.sh) 1.4.4 or later. The **0.4.0** [package](docs/RELEASING.md#check-a-release)
is called `bend2rattle`. Its command is `b2r`. Both `b2r` and `bend2rattle`
run the same CLI, so existing scripts keep working. On Windows 11 use PowerShell
for the commands below. The shell scripts in this repository require Bash.

```sh
bun install -g bend2rattle@0.4.0
b2r setup
b2r demo
```

Version 0.2.0 uses the long command only and has neither `demo` nor `prove`.
To run from a [repository checkout](https://github.com/audreyt/bend2rattle)
instead, run these commands at its root:

```sh
bun install --frozen-lockfile
bun src/cli.ts --version
bun src/cli.ts setup
bun src/cli.ts demo
```

`setup` downloads and checks the pinned Bend compiler. `demo` first reports
`2/2 equations and 1 law matched`. Then it counts the payer twice and shows
why Bend rejects `transfer_keeps_total`. This checks the translation without
AnTT or Rattle. It does not prove the law.

### Prove the law

For the [transfer example](examples/transfer), start at the checkout root.
You need Git and [Rust](https://rustup.rs) with Cargo. This builds the
standalone prover using the toolchain in [`antt.lock.json`](antt.lock.json):

```sh
bun src/cli.ts setup --antt
```

Run the next three blocks in the same Bash session. The first command in
`check_transfer` translates and checks the result against the source.
`--allow-unproved-laws` lets you [leave out the Bend proof](#leave-out-the-proof).
The second command asks AnTT to prove the law.

```sh
work=$(mktemp -d)
check_transfer() {
  bun src/cli.ts --structural --read-back --laws-module --allow-unproved-laws \
    --crate-name transfer --kernel "$1/kernel.bend" --laws "$1/LAWS.bend" --out "$2" &&
  bun src/cli.ts prove "$2" --kernel "$1/kernel.bend" --laws "$1/LAWS.bend"
}
check_transfer examples/transfer "$work/good"
```

Look for `confirmed=2` and `core_laws=1` on the `ROUNDTRIP` line, then:

```text
law     proved     transfer_keeps_total
```

AnTT proves the equation for **all** natural numbers. The
[generated `u64` code](#what-goes-in-what-comes-out) has additional
conditions to prevent overflow.

From this checkout, you can also check the files on disk without writing
anything to the crate. This [receipt](docs/receipt.md) command is new since
0.3.0. `--require-core` rejects a translation if any function or law needs
the TypeScript fallback reader. It does not require or run an AnTT proof.

```sh
bun src/cli.ts receipt --json --require-core --laws-module --allow-unproved-laws \
  --crate-name transfer --kernel examples/transfer/kernel.bend \
  --laws examples/transfer/LAWS.bend --out "$work/good"
```

### Break the program, then test the reader

Remove just the balance check in a copy. Keep the law unchanged.

```sh
mkdir "$work/careless"
cp examples/transfer/LAWS.bend "$work/careless/"
sed 's/Nat\.is_le(amount, payer)/True{}/' examples/transfer/kernel.bend > "$work/careless/kernel.bend"
check_transfer "$work/careless" "$work/bad"
```

Read-back still succeeds. AnTT exits with status `1` and prints a line
starting with:

```text
law     refuted    transfer_keeps_total
```

The counterexample follows on the same line. The numbers can vary. `not found`
would mean the prover found no proof, **not** that it found a counterexample.
Here `Source:` says it could not check all law statements: there is no
accepted proof to compare with the original law.

Now keep the original source but give the reader the specification of the
buggy program. Run it on a copy so you keep both sets of proof files:

```sh
cp -R "$work/bad" "$work/mismatch"
bun checker/roundtrip.ts --kernel examples/transfer/kernel.bend \
  --laws examples/transfer/LAWS.bend --out "$work/mismatch"
```

This time Bend rejects `back_transfer_1` (exit `1`): the original branches on
the balance, but the translated function always pays. Compare
`$work/good/specs/Lib.antt` with `$work/bad/specs/Lib.antt`, or see
[the equation Bend checks for `sum`](#who-checks-the-translator).

### Choose what to check or run

* **Bend without AnTT:** `bun run setup` gets Bend alone. Run
  `bash scripts/transfer.sh` to check the [example](examples/transfer) with
  its supplied [Bend proof](examples/transfer/PROOF.bend). The script prints
  the directory containing `transfer/src/laws.rt` and `transfer/roundtrip/Back.bend`.
* **Your own theorem:** [Prove laws without Rattle](docs/prove.md) shows how
  to import `transfer` from the generated spec and prove that a whole list
  of transfers preserves the total. Use `prove DIR --proof theorems.antt`.
* **Advanced: [a local AnTT project with Mathlib](docs/mathlib.md).**
  `b2r mathlib PROJECT --mathlib DIR --crate DIR` checks a prepared
  project and the dependencies it imports, including the generated spec.
  Review the project's axioms and native extensions. This does not import
  Lean proofs or prove arbitrary theorems for you.
* **[Native Lean and Mathlib](docs/lean.md):** generate `B2R.lean` from a
  small pure kernel, check the laws and inspect the axiom report. Use
  `import B2R` in a separate Lake project. This checkout also proves the
  [13 list and tree laws](docs/lean.md#prove-the-list-and-tree-laws) by induction.
* **Full Rattle:** on x86-64 Linux, [bootstrap Rattle](docs/BOOTSTRAP.md#rattle-verification)
  and set `RATTLE_ROOT`. `bash scripts/transfer.sh --rattle` checks the library.
  For an executable, see [the reminder example](#laws-for-a-language-model).
* **Web:** add `--wasm` when translating. Call the module from JavaScript or
  use its `gpu` export for eligible `!` calls, including calls on lists and
  trees. [Check where each call ran](docs/wasm.md#on-a-gpu): a call can fall
  back to WebAssembly. These are execution paths, not proofs.

### Your own program

For translation and read-back alone, even the 0.2.0 package works. If you
already ran setup, skip the first two commands. In a checkout, substitute
`bun src/cli.ts` for `b2r`. With 0.2.0, use `bend2rattle` instead of `b2r`.

```sh
bun add --global bend2rattle
b2r setup
b2r --structural --read-back --kernel kernel.bend --crate-name example --out out/example
```

`kernel.bend` is your program. For laws, add `--laws LAWS.bend --laws-module`
and either `--proof PROOF.bend` or `--allow-unproved-laws`.
See [how much of Bend works](#how-much-of-bend-works) and [the limits](#limits).

## Laws for a language model

A reminder asks two people, three times a day, to say that they are safe. A
language model reads their messages, and [31 laws](examples/checkin/LAWS.bend)
limit what its answer can do. A clear report counts, for one slot on one day.
Doubt never cancels a reminder. Nobody answers for somebody else, with one named
exception:

<!-- from checkin/src/laws.rt -->
```rust
// The exception: the helper may vouch for the first person only.
#[total]
pub fn helper_cannot_answer_for_second()
    ensures {
        (reading : Reading) → (sent minute : ℕ) → (slot : Slot) → (today now : ℕ) →
        counts reading ByHelper Second sent minute slot today now ≡ false
    }
{}
```

`bash scripts/checkin.sh` checks the Bend proofs, translates the laws and
compares the decisions with Bend. The 0.2.0 run compared 51,508 decisions and
rejected eight plausible mistakes, each on the law that names it. With
`--rattle`, the script checks the generated program with Rattle and compares
the executable's answers. The laws do not say that the model reads a message
correctly.

## Limits

* **Which numbers does a law cover?** In 0.2.0, Rattle could reject
  `a + 0 == a` for a `U32` at `a = 4294967296`. The translated law allowed
  every natural number unless you wrote the bound yourself. Version 0.3.0
  adds `a ≤ 4294967295` to the law. During [read-back](docs/roundtrip.md#read-the-laws-back),
  Bend proves that every `U32` meets that bound. The translator also adds
  bounds for `Char` and length conditions for `Word(n)`, including inside
  [supported records and containers](docs/structural.md#laws).
* **A law can range over types.** Version 0.3.0 supports `for -A: Data` in
  laws about generic functions and records. [Read-back](docs/roundtrip.md#what-the-core-does-not-do)
  uses the TypeScript reader for these laws. A law about every function still
  needs concrete functions to stand in for that argument.
* **One CPU thread in Rattle.** A parallel call, or one for the GPU with `!`, becomes an
  ordinary call. [In a web page](docs/wasm.md#on-a-gpu) it can run on a GPU. Programs that share an array run in a
  [fixed order](docs/structural.md#shared-arrays).
* **Everything has to terminate.** Rattle proves that each function does, so the
  translator refuses one that it cannot show to terminate, even with `@unsafe`. It also refuses
  some that Bend accepts, such as a function on a JSON tree that goes on from `Arr{Con{x, xs}}`
  to `Arr{xs}`.
* **IO is left to a host.** A program in `IO` becomes a list of requests. A host
  carries them out, and no proof covers the host.
* **[Some answers can differ](docs/structural.md#where-the-two-can-differ)**, such
  as the last digit of `F32.sin`.
* **Only for source code that you trust.** Setup downloads the Bend compiler that
  the [lock](bend-compiler.lock.json) names, and runs it.

## What goes in, what comes out

[`examples/transfer`](examples/transfer) moves money between two accounts:

<!-- from examples/transfer/kernel.bend -->
```python
import Base

# Move money from one account to another, if there is enough.
def transfer(+amount: Nat, +payer: Nat, +payee: Nat) -> Nat & Nat:
  Bool.pick(Nat & Nat, Nat.is_le(amount, payer),
    (Nat.sub(payer, amount), Nat.add(payee, amount)),
    (payer, payee))

def sum(accounts: Nat & Nat) -> Nat:
  (a, b) = accounts
  Nat.add(a, b)
```

The `+` allows more than one use of a value. The law at the top is about this module, which it
calls `K`.

bend2rattle writes each function in Rattle:

<!-- from transfer/src/kernel.rt -->
```rust
#[total]
pub fn transfer(amount: u64, payer: u64, payee: u64) -> PairNatNat
    requires fits { specs.transfer_fits (amount) (payer) (payee) ≡ true }
    ensures def_eq { result ≡ specs.transfer (amount) (payer) (payee) }
{
    if amount <= payer {
        PairNatNat { fst: payer.saturating_sub(amount), snd: payee + amount }
    } else {
        PairNatNat { fst: payer, snd: payee }
    }
}
```

and the law, with its comment:

<!-- from transfer/src/laws.rt -->
```rust
// A transfer neither makes money nor loses any.
#[total]
pub fn transfer_keeps_total()
    ensures {
        (amount payer payee : ℕ) →
        sum (transfer amount payer payee) ≡ (payer + payee)
    }
{}
```

* **AnTT or Rattle can prove this law automatically.** You can also [write a proof in
  Bend](examples/transfer/PROOF.bend), and then Bend checks the law first.
* **The translator adds `fits`.** A `Nat` in Bend has no upper limit, and a `u64`
  has one. `fits` says when nothing overflows, and every caller has to show it.

## Leave out the proof

[`examples/lists`](examples/lists) has an insertion sort and these two laws, among
others:

<!-- from examples/lists/LAWS.bend -->
```python
# So the list from sort is sorted.
law sort_sorted:
  for +xs: List<&2, Nat>
  {K.sorted(K.sort(xs)) == True{} : Bool}
```

<!-- from examples/lists/LAWS.bend -->
```python
# And it has every number as often as before.
law times_sort:
  for +n: Nat
  for +xs: List<&2, Nat>
  {K.times(n, K.sort(xs)) == K.times(n, xs) : Nat}
```

Together they say that `sort` works. You do not have to write either proof.
The translator sees on which argument the functions recurse and sets up the
induction. Rattle's tactic proved all 13 laws in the 0.2.0 example, using the
laws higher up in the file as lemmas. If it finds no proof, state a
step on the way as a law of its own, or [write the proof](docs/structural.md#laws).

## How much of Bend works?

In 0.3.0 we reran the [629 language probes](docs/coverage.md): 618 translated
and matched the Rust projection, 10 were proof-only and one was an intentional
hole that Bend itself refuses to run. These are not machine-code proofs.

For 0.4.0, Rattle on x86-64 Linux proved the generated contracts for
**785 of 785 test libraries**, plus the transfer and permissions examples.
On 2026-12-26 we compared all 4,460 proof inputs with those of 0.3.0.
They matched byte for byte. We reran the typing and theorem checks for all
787 libraries. Libraries have no executable verdict. A proof against a
generated specification is not a proof that it says what the Bend source says.

The table below gives **0.2.0 reference results** with Bend 2.0.41.
The Rattle rows distinguish the original runs from the
smaller reruns on libraries whose translations changed.

| Tried with Bend 2.0.41 | Result |
| --- | --- |
| [Every form in Bend's syntax reference and every definition in its library](docs/coverage.md), 629 in all | None is refused. 618 give the same answers as Bend, 10 hold only proofs, and 1 is an unfinished program that Bend refuses to run too |
| [Every program in Bend's own repository](docs/official.md) that has something to run, 1,388 in all | 1,372 are translated. The other 16 cannot be shown to terminate, or need endlessly many types |
| The 1,089 of these that have a plain `main` | 1,036 gave the same answer as Bend, and none gave another. 53 could not be compared |
| Rattle on Linux, with 778 small test libraries, on 2026-12-24 | It proved all of them, with no axioms. Rattle also proved the 11 that 0.2.0 translated differently |
| Rattle on Linux, with 1,372 libraries made from Bend's programs, on 2026-12-24 | It proved 1,354. For 16 its tactic found no proof, and 2 ran out of memory. Of the 34 that 0.2.0 translated differently, Rattle proved 29 again. The same 5 remained unproved in both versions |
| The 778 small libraries, each with one change in its specification, on 2026-12-24 | Rattle rejected 777. The other one still means the same |
| 49 libraries with one false equation or law | Rattle rejected all of them |
| [`--read-back`](docs/roundtrip.md#results) on the 778 small libraries | It confirmed 730, 665 of them with the Bend core alone, and refused a changed copy of each of the 730 |
| `--read-back` on the 1,372 programs, with 20 seconds for each | It confirmed 1,033, 374 of them with the Bend core alone |
| [385 packages](docs/verification.md#packages-from-bendhub) from [BendHub](https://hub.bend-lang.com), on 2026-12-24 | 199 are translated, and 45 more have nothing that runs. Bend 2.0.41 itself refuses 65, and we refuse 66. The other 10 miss a file, or are too large or slow for this test |
| `--read-back` on these 199 | It confirms 81 |
| Rattle on Linux, with these 199 | It proved 144, among them 27 of the 49 that have laws. For most of the others its tactic finds no proof |

In an earlier test of **0.1.0**, we made
[28,884 changes](docs/verification.md#changed-specifications) to the translations
of the 1,032 programs that passed read-back then. Bend accepted 532 changes and
13 timed out. On inspection, none of the 532 changed what the program did.

## Who checks the translator?

AI agents wrote most of this project, directed by [Audrey Tang](https://github.com/audreyt).
There is no proof that the TypeScript translator is right for every program.
Instead, [`checker/`](checker) reads a particular translation without importing
the translator from `src/`.

| Question | Who checks it? |
| --- | --- |
| Does `specs/Lib.antt` describe your program? | With `--read-back`, Bend checks the equations against your source. [The Bend core](docs/roundtrip.md#the-one-tree-core-in-bend) ties the exact spec text to its meaning. A TypeScript reader handles some other cases. |
| Did the translation keep the law? | Read-back compares `src/laws.rt` with `LAWS.bend`. Bend checks that each statement follows from the other, subject to [differences in how types are represented](docs/roundtrip.md#read-the-laws-back). |
| Does the law hold? | Standalone AnTT checks the specification and proofs of the translated laws. This proves nothing about generated Rust or an executable. |
| Does the machine code implement the specification? | Full Rattle on x86-64 Linux checks termination and the contracts, including the laws. The guarantees apply only when the `requires` conditions hold. |

With `--kernel` and `--laws`, `prove` also uses the translator to regenerate
the specification and law statements. It compares the spec with `specs/Lib.antt`
and asks AnTT to check that each accepted proof in `proofs/Lib.antt` proves
the regenerated statement. This catches stale output. It is **not** independent
read-back. Without those options, `prove` checks the output as it stands.
You trust AnTT's kernel and the native extensions listed on its `Trust:` line
(`nat` by default). The kernel does not check the native arithmetic.

With `--read-back`, each function and law is labeled `core` or `reader`.
If Bend cannot prove the correspondence, the translator writes no output.
This is what the checker proves for `sum`, for each pair of
accounts:

<!-- from transfer/roundtrip/Back.bend -->
```python
law back_sum_1:
  for v0: Nat
  for v1: Nat
  {K.sum(Tuple{v0, v1}) == Nat.add(v0, v1) : Nat}
```

A refusal can mean the checker ran out of time or cannot read a construct.
Skipping `--read-back` loses the independent check against your source.
[Comparing answers with Bend](docs/verification.md) is useful but covers only
the inputs tested. For example, the 0.2.0 checks compared
[21,627 answers computed by AnTT](docs/verification.md#antt-computes-the-specs)
with Bend across 10 examples and 769 small libraries. That was a test, not a
law proof.

### What you still trust

For crates checked by `core`, you trust the **3,094-line Bend core**
(`checker/core/syntax.bend` 530 lines, `meaning.bend` 132 lines, `bin_spec.bend` 184 lines
excluding proofs, `ranges.bend` 345 lines, `guards.bend` 405 lines,
`contracts.bend` 383 lines, `f32.bend` 211 lines —
2,190 lines for specs — and `laws_core.bend` 904 lines for laws), the per-crate table
of names, the crate and loader checks (`checker/crate.ts` and `checker/book.ts`,
872 lines of TypeScript with all that they import)
and Bend's checker. See [what the reader trusts](docs/roundtrip.md#what-is-trusted-now)
and, for machine code, [what Rattle trusts](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md).
Bend cannot compute `F32`, so `f32.bend` is
[a table that you trust](docs/roundtrip.md#f32). For anything labeled `reader`,
you also trust the TypeScript fallback reader.

In the [downstream comparison](docs/verification.md#downstream-read-back),
the core checks 582 of 825 functions in 14 Pocket Polis kernels, up from
116 in 0.3.0. The reader checks the other 243. All 28 laws of BisonFold's
attention planner now pass the core check, up from 13. That tells you the
law statements survived translation. It says nothing about a model's answers.

In the [0.2.0 results](docs/roundtrip.md#results), the core checked all five
examples (`transfer`, `laws`, `lists`, `checkin`, `press`: 103 functions and
148 laws) and 2,029 of 2,253 functions in the small libraries. The 65 libraries
that needed the reader included `F32` bit operations (8), multi-step IO, handle
or UI continuations (30), dependent, mutually recursive or `Hidden` types (15),
closures (4) and large tables or unary `Nat` literals (8).
[Some laws](docs/roundtrip.md#what-the-core-does-not-do) also needed the reader.
See [the original timing comparison](docs/roundtrip.md#ci-timing-before-and-after)
for the cost of the additional checks.

## Read on

* [Who approved the send?](docs/permissions.md) Prove that a model's
  suggestion alone cannot authorize a send. The host still has to enforce
  the decision.
* [Read a receipt](docs/receipt.md): check one translation against the
  original files and see which checks ran.
* [BendHub comparison](docs/bendhub.md): see what translated, read back
  and was proved on the same 385 package origins, including skipped inputs.
* [Structural mode](docs/structural.md): how types, functions, closures, IO and
  arrays look in Rattle.
* [WebAssembly and WebGPU](docs/wasm.md): call your functions from a web page, and run what Bend
  marks with `!` on a GPU. No proof covers that code.
* [Verification](docs/verification.md): every test, what it covers and what not.
* [The round trip](docs/roundtrip.md): from a definition back to a law in Bend.
* [Other modes](docs/modes.md): smaller translators for special cases, from before
  `--structural`, and certificates that a separate checker replays.
* [Bootstrap](docs/BOOTSTRAP.md): the CLI uses a proved Bend pass to derive
  overflow checks and count recursive calls. A separate example reproduces
  its own generated source byte for byte.

## License

[CC0 1.0 Universal](LICENSE) for the original project code. See [NOTICE](NOTICE)
for external tools and the generated Bend runtime.
