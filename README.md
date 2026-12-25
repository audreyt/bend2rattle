# bend2rattle

Write down a law that your program has to obey. Get code with a machine-checked proof
that it does, down to the bytes of an x86-64 executable. If the program breaks the law, you
often get the input that shows it.

<!-- from examples/transfer/LAWS.bend -->
```python
# A transfer neither makes money nor loses any.
law transfer_keeps_total:
  for +amount: Nat
  for +payer: Nat
  for +payee: Nat
  {K.sum(K.transfer(amount, payer, payee)) == Nat.add(payer, payee) : Nat}
```

Forget the balance check in [`transfer`](examples/transfer), and 8 seconds later you read:

```text
The hypotheses hold, and the goal fails, where it asks for
`specs.sum (specs.transfer amount payer payee) ≡ payer + payee`, at
`payer - amount` = `0`, `amount` = `1`, `payer` = `0`, `payee` = `0`
```

Somebody with nothing sends 1, and 1 appears. Put the check back, and the law is proved for
every amount that fits in 64 bits, [without a proof from you](#leave-out-the-proof).

You write in [Bend 2](https://github.com/bendlang/bend), a small functional language.
bend2rattle translates [most of it](#how-much-of-bend-works) into
[Rattle](https://github.com/anthropics/rattle), which is close to Rust and proves things about
machine code.

## You do not have to trust the translator

AI agents wrote most of this project, directed by [Audrey Tang](https://github.com/audreyt).
No proof says that their translator is right for every program. So two others check each
translation:

* **Bend proves that the translation says the same as your program.** With `--read-back`,
  nothing is written if it cannot. It can for 1,033 of the 1,372 programs that we translate from
  Bend's own repository, but only for 81 of 199 from [BendHub](https://hub.bend-lang.com).
* **Rattle proves that the machine code does what the translation says**, and that the laws hold.

We try to get wrong translations past them. In three rounds we made
[28,884 changes](docs/verification.md#changed-specifications) to the translations of the 1,032
programs that 0.1.0 confirmed then. Bend's check let 532 through, and 13 ran out of time. We went through all 532: none
changes what the program does.

You still trust [some code of ours](docs/roundtrip.md#what-is-trusted-now), and Bend and Rattle.
[More about each check](#who-checks-the-translator).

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

`bash scripts/checkin.sh` proves the laws, translates them, compares 51,508
decisions and checks that each of eight plausible mistakes is rejected by the law
that names it. With `--rattle`, Rattle proves the whole program and builds an
executable, which makes the same decisions. The laws do not say that the model reads
a message correctly.

## Try it

You need [Bun](https://bun.sh) 1.4.4 or later and Bash, on macOS or Linux. You do not need
Rattle for this:

```sh
bun add --global bend2rattle
bend2rattle setup
bend2rattle --structural --read-back --kernel kernel.bend --crate-name example --out out/example
```

`kernel.bend` is your program. If you have laws, add `--laws LAWS.bend --laws-module`, and either
`--proof PROOF.bend` or `--allow-unproved-laws`. To run the proofs you need x86-64 Linux and
[a bootstrapped Rattle](docs/BOOTSTRAP.md#rattle-verification). Once you have it, the example
at the top takes about 8 seconds. You can
[check the package](docs/RELEASING.md#check-a-release) that you downloaded.

For the example at the top, take the source:

```sh
git clone https://github.com/audreyt/bend2rattle
cd bend2rattle
bun install --frozen-lockfile
bun run setup
bash scripts/transfer.sh
```

It prints a directory. Look at `transfer/src/laws.rt` and
`transfer/roundtrip/Back.bend` there. In the source, write `bun src/cli.ts` for `bend2rattle`.

## Limits

* **Rattle can reject a true law about a `U32`.** A number in its laws has no upper limit. So it
  says that `a + 0 == a` fails at `a` = 4294967296, which is no `U32`. Add the limit to your law,
  `for fits: {U32.is_le(a, 4294967295) == True{} : Bool}`, and Rattle proves it. `Char`, a record
  with a `U32` in it, and a type with a size, such as `Word(n)`, have the same gap. What Rattle
  does prove also holds in Bend.
* **A law has to name its types.** A law about every type, as with `for -A: Data`, is
  refused. State it for the types that you use. On
  [BendHub](docs/verification.md#packages-from-bendhub), 12% of the laws are of this kind.
* **One CPU thread.** In Rattle a parallel call, or one for the GPU with `!`, becomes an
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

* **Rattle finds the proof by itself.** You can also [write one in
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

Together they say that `sort` works. There is no proof of them, neither in Bend nor in
Rattle. The translator sees on which argument the functions recurse and sets up the
induction. Rattle's tactic does the rest, with the laws higher up in the file as
lemmas. It proves all 13 laws of the example this way. If it finds no proof, state a
step on the way as a law of its own, or [write the proof](docs/structural.md#laws).

## How much of Bend works?

| Tried with Bend 2.0.41 on 2026-12-22 | Result |
| --- | --- |
| [Every form in Bend's syntax reference and every definition in its library](docs/coverage.md), 629 in all | None is refused. 618 give the same answers as Bend, 10 hold only proofs, and 1 is an unfinished program that Bend refuses to run too |
| [Every program in Bend's own repository](docs/official.md) that has something to run, 1,388 in all | 1,372 are translated. The other 16 cannot be shown to terminate, or need endlessly many types |
| The 1,089 of these that have a plain `main` | 1,036 gave the same answer as Bend, and none gave another. 53 could not be compared |
| Rattle on Linux, with 778 small test libraries, on 2026-12-24 | It proved all of them, with no axioms. 0.2.0 writes 11 of them differently, and Rattle proved these again on 2026-12-26 |
| Rattle on Linux, with 1,372 libraries made from Bend's programs, on 2026-12-24 | It proved 1,354. For 16 its tactic finds no proof, and 2 ran out of memory. 0.2.0 writes 34 of them differently. On 2026-12-26 Rattle proved 29 of these again, and the other 5 it had not proved before |
| The 778 small libraries, each with one change in its specification, on 2026-12-24 | Rattle rejected 777. The other one still means the same |
| 49 libraries with one false equation or law | Rattle rejected all of them |
| [`--read-back`](docs/roundtrip.md#results) on the 778 small libraries, on 2026-12-26 | It confirms 730, 665 of them with the Bend core alone, and refuses a changed copy of each |
| `--read-back` on the 1,372 programs, with 20 seconds for each, on 2026-12-26 | It confirms 1,033, 374 of them with the Bend core alone |
| [385 packages from BendHub](docs/verification.md#packages-from-bendhub), on 2026-12-24 | 199 are translated, and 45 more have nothing that runs. Bend 2.0.41 itself refuses 65, and we refuse 66. The other 10 miss a file, or are too large or slow for this test |
| `--read-back` on these 199 | It confirms 81 |
| Rattle on Linux, with these 199 | It proved 144, among them 27 of the 49 that have laws. For most of the others its tactic finds no proof |

## Who checks the translator?

The translator is written in TypeScript, and no proof says that it is right for every
program. You do not have to trust it, because each translation can be checked:

| Question | Who checks it? |
| --- | --- |
| Does the Rattle code terminate, and compute what its definition in `specs/` says? | Rattle proves it, for every input that meets `requires` |
| Does that definition say the same as your program? | Bend proves it. [A one-tree core in Bend](docs/roundtrip.md#the-one-tree-core-in-bend) prints the exact spec text and proves its meaning; a TypeScript fallback reader handles the remaining shapes |
| Do the laws in `laws.rt` say the same as yours? | [The law core in Bend](docs/roundtrip.md#the-one-tree-core-in-bend) proves that each follows from the other, apart from [some differences](docs/roundtrip.md#read-the-laws-back) |

With `--read-back`, Bend's proofs come before you get anything, and each function
and law is labeled `core` or `reader`. If a proof is missing, the translator
writes no file. This is what the checker proves for `sum`, for each pair of
accounts:

<!-- from transfer/roundtrip/Back.bend -->
```python
law back_sum_1:
  for v0: Nat
  for v1: Nat
  {K.sum(Tuple{v0, v1}) == Nat.add(v0, v1) : Nat}
```

The Bend core checks all five examples in full (`transfer`, `laws`, `lists`,
`checkin`, and `press`: 103 functions and all 148 laws) and **665 of the 778**
small libraries (`2,029` of `2,253` functions). With the fallback reader,
`--read-back` confirms **730 of the 778** small libraries (and rejects a changed
spec for all 730) and **1,033 of the 1,372** programs. A refusal does not have to mean an
error: for some of the other programs the core needs more than 20 seconds. For
[the others](docs/roundtrip.md#results), leave it out and rely on
[the tests](docs/verification.md), which compare the answers with Bend's own runtime.
[AnTT itself](docs/verification.md#antt-computes-the-specs) also computes 21,627
closed answers of `specs/Lib.antt` across 10 examples and 769 of the 778 small
libraries and compares them with Bend, sharing no code with our checker; that is a
test over sampled inputs, not a proof.

For crates checked by `core`, you trust the **2,595-line Bend core**
(`checker/core/syntax.bend` 504 lines, `meaning.bend` 132 lines, `bin.bend` 259
lines, `ranges.bend` 322 lines, `guards.bend` 401 lines, `f32.bend` 207 lines —
1,825 lines for specs — and `laws_core.bend` 770 lines for laws), the per-crate table
of names, the contract and loader checks (`checker/contracts.ts` and `checker/book.ts`,
1,079 lines of TypeScript with all that they import, and 1,080 more for laws), Bend's checker, and
[what Rattle trusts](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md).
Bend cannot compute `F32`, so `f32.bend` is
[a table that you trust](docs/roundtrip.md#f32). The core does not cover an `F32` taken
apart into its bits (8 of the 65 fallback libraries), some multi-step IO/handle/UI
continuations (30), a few dependent/mutual/`Hidden` (15) or closure (4) shapes, very
large literal tables or unary `Nat` literals (8), or
[some laws](docs/roundtrip.md#what-the-core-does-not-do); those fall back to the
TypeScript reader (`checker/`). Adding the Bend core and cached AnTT raises
`bun run verify:local` from 3m12s before to 5m36s without AnTT (~6m50s with
cached AnTT), within the 25-minute CI limit.

## Read on

* [Structural mode](docs/structural.md): how types, functions, closures, IO and
  arrays look in Rattle.
* [WebAssembly and WebGPU](docs/wasm.md): call your functions from a web page, and run what Bend
  marks with `!` on a GPU. No proof covers that code.
* [Verification](docs/verification.md): every test, what it covers and what not.
* [The round trip](docs/roundtrip.md): from a definition back to a law in Bend.
* [Other modes](docs/modes.md): smaller translators for special cases, from before
  `--structural`, and certificates that a separate checker replays.
* [Bootstrap](docs/BOOTSTRAP.md): a core written in Bend that writes its own
  Rattle code again, byte for byte.

## License

[CC0 1.0 Universal](LICENSE) for the original project code. See [NOTICE](NOTICE)
for external tools and the generated Bend runtime.
