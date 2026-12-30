# bend2rattle (`b2r`)

Write a rule once in [Bend 2](https://github.com/bendlang/bend), a language
that also checks proofs. `b2r` translates it for Rust and WebAssembly, and
`b2r verify` tells you what has been proved about the rule, what has only been
tested and what breaks when someone changes it.

[Try it](#try-it) · [What each check tells you](#what-each-check-tells-you) · [Your own rule](#your-own-rule) · [Limits](#limits) · [Release notes](CHANGELOG.md)

## The second month's bill

A library has 120 to spend and must keep 80 in reserve. Its
[rule](examples/reserve/finance.bend) pays a bill in full or skips it. This
month's bill is 40. Should the library pay another 1 next month?

| Balance after two months | Native Bend | Rust | WebAssembly |
| --- | ---: | ---: | ---: |
| Keep the reserve in both months | 80 | 80 | 80 |
| [Forget it in the second month](examples/reserve/mutants/mutations.json) | 79 | 79 | 79 |

All three programs agree, even on the bug. The three
[laws that came with the rule](examples/reserve/LAWS.bend) still hold too.
Nobody had asked whether *both* months end with the reserve intact.

[This theorem](examples/reserve/proofs/Reserve.antt) says that they do, for
every opening balance that covers the reserve, and it comes with a proof.
Forget the reserve in the second month and the proof is rejected, while the
case above shows the answer going from 80 to 79. `b2r verify` checks all of
that in one command and writes a receipt.

## Try it

You need [Bun](https://bun.sh) 1.4.4 or later.

```sh
bun install -g bend2rattle@0.7.0
b2r setup
b2r demo
```

`setup` downloads the pinned Bend compiler and checks it. `demo` translates a
bank transfer and its law, and Bend confirms that the translation says the
same as the source. Then the demo counts the payer twice, and Bend rejects
the change.

Now verify the library's rule. This part runs on macOS and Linux and needs
Git, Clang 14 or later and [Rust](https://rustup.rs). `setup --antt` builds
AnTT, the separate program that proves laws. That takes about eight minutes
the first time.

```sh
git clone --branch v0.7.0 https://github.com/audreyt/bend2rattle
cd bend2rattle/examples/reserve
b2r setup --antt
rustup target add wasm32-unknown-unknown
b2r verify finance.bend --proof antt --require-core \
  --clients proofs/ --mutations mutants/ \
  --compare native,wasm,rust --receipt assurance.json
```

[Read the receipt](docs/verify.md#read-the-evidence) to see each law, who
checked it and what every program returned on the 13 test cases. From this
directory you can also write `bun ../../src/cli.ts` in place of `b2r`.

## What each check tells you

| Question | How `b2r` answers | What it leaves open |
| --- | --- | --- |
| Does the translation match my source? | Bend proves that the generated definitions and laws say the same as yours. This is called read-back. | Whether your law is true. A false law can be translated faithfully. |
| Is the law true for every input? | AnTT proves it about the translated definitions. | The Rust, WebAssembly, native and Python programs. |
| Would we notice if the rule changed? | `--mutations` edits a copy of the rule. AnTT has to refute the law you named, or reject the proof you named while a test case changes its answer. | Changes that you did not list. |
| Do the programs return the same answers? | `--compare` runs native Bend, Rust, WebAssembly and optionally Python on your cases. | Every other input. Agreement on cases is not a proof. |
| Does the machine code follow the definitions? | [Rattle](https://github.com/anthropics/rattle), a language whose proofs reach the compiled program, proves it on x86-64 Linux as a [separate step](docs/BOOTSTRAP.md#rattle-verification). | WebAssembly and GPU code, which no proof covers. |

`b2r verify` always does the first two. It does the next two when you pass
their flags. Its receipt always says that Rattle was not run and that the
programs were not proved equivalent.

`--require-core` makes read-back stricter. A small checker written in Bend has
to confirm every function and law, or the command fails. Without the flag, a
larger checker written in TypeScript may handle some of them, so you trust
more code. The receipt says which one did.

## Python 3.9+

`b2r --structural --python --kernel kernel.bend --out out` writes an
importable `out/python/kernel.py` for supported kernels. The module only
needs Python's standard library. Use `--compare native,wasm,rust,python`
to test it alongside the three original targets. See [Python types, limits
and examples](docs/python.md).

## Your own rule

Put the program in `kernel.bend`. A `+` lets a value be used more than once.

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

Put what must always be true in `LAWS.bend`, which calls the program `K`:

<!-- from examples/transfer/LAWS.bend -->
```python
import Base
import ./kernel.bend as K

# A transfer neither makes money nor loses any.
law transfer_keeps_total:
  for +amount: Nat
  for +payer: Nat
  for +payee: Nat
  {K.sum(K.transfer(amount, payer, payee)) == Nat.add(payer, payee) : Nat}
```

Then run `b2r verify` beside them. Both files are in
[`examples/transfer`](examples/transfer), next to the library's rule:

```sh
cd ../transfer
b2r verify kernel.bend --proof antt --require-core
```

Replace the condition `Nat.is_le(amount, payer)` with `True{}` and run it
again. AnTT refutes the law with a counterexample: someone with 0 sends 1. The
subtraction stops at 0, the other account still gets 1, and the total goes up.
If a result says `not found`, the prover found neither a proof nor a
counterexample.

You often don't have to write a proof. [`examples/lists`](examples/lists) has
an insertion sort with 13 laws, among them these two, and AnTT proves all 13:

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

When the prover needs help, [write the proof yourself](docs/verify.md#bind-a-handwritten-proof-to-a-law)
and bind it to the law by name. It has to prove exactly the law you wrote. A
weaker statement or an extra assumption is rejected.

### Laws for a language model

A reminder asks two people, three times a day, to say that they are safe. A
language model reads their messages, and [31 laws](examples/checkin/LAWS.bend)
limit what its answer can do. Doubt never cancels a reminder. Nobody answers
for somebody else, with one named exception. In the generated code, that law
reads:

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

From the repository root, `bash scripts/checkin.sh` tries eight plausible
mistakes, and the law that names each mistake rejects it. The laws don't say
that the model reads a message correctly.

## Where to go next

| You want to | Read |
| --- | --- |
| Test a rule change, a list or a data type | [Verify one rule](docs/verify.md) |
| Prove laws and your own theorems on a laptop | [Prove laws without Rattle](docs/prove.md) |
| Use the rule in a web page or on a GPU | [WebAssembly and WebGPU](docs/wasm.md) |
| Work in Lean 4 or Mathlib | [Prove a law in Lean](docs/lean.md) |
| Check an existing translation against its source | [Read a receipt](docs/receipt.md) |
| Read receipts from another program | [The JSON contract](docs/assurance-v1.md) |
| Prove x86-64 machine code | [Run Rattle](docs/BOOTSTRAP.md#rattle-verification) |
| Keep a model from approving its own request | [Who approved the send?](docs/permissions.md) |

For how it works, read about [structural mode](docs/structural.md), [the round
trip back to Bend](docs/roundtrip.md) and [the older modes](docs/modes.md). For
an AnTT project that uses Mathlib, see [this guide](docs/mathlib.md).
[Made with Rattle](https://madewithrattle.com/p/bend2rattle) lists other
compilers that target Rattle.

## Limits

* **Platforms.** Translation and read-back run on macOS and Linux. We last
  tried them on Windows 11 with version 0.3.0. `verify` runs on macOS and
  Linux, but AnTT's authors vouch for its answers only on x86-64 Linux. Rattle
  needs Linux on an x86-64-v3 processor.
* **Numbers.** A `Nat` has no upper limit in the proofs. The generated code
  uses `u64`, so the proofs describe it only while every sum and product fits.
  WebAssembly stops with an error when one doesn't, and Rattle makes each
  caller prove that it does. A compiled Bend program stops above 2^48 - 1.
* **Floats.** A law can take `F32` inputs and compare yes-or-no results.
  `verify` doesn't yet accept a law that two `F32` values are equal, as Bend
  has many NaNs and Rattle has one. A [few answers](docs/structural.md#where-the-two-can-differ)
  can differ in the last digit.
* **Imports.** A law can call functions from other modules, including generic
  ones when you write out the types. With `--require-core`, a law that passes
  a function as an argument needs a small named function for that case. Your
  program and `LAWS.bend` can't define helpers with the same name. If your
  program imports your own files, use `--compare` with
  [`--compare-harness`](docs/verify.md#probe-a-list-or-an-algebraic-data-type).
* **Termination.** Every function has to end, and the translator refuses one
  that it can't show to end.
* **Input and output.** A program in `IO` becomes a list of requests for a
  host to carry out. No proof covers the host.
* **Runtime and speed.** The Wasm and GPU executables are tested, not
  proved. We did not test 0.7.0 on phones or run Rattle. Repeated state updates
  can avoid conversions with `retain`; a single traversal can still be
  faster in Bend's JavaScript. Desktop results do not establish phone speed.
  One-worker read-back was slightly slower in the paired desktop test.
* **Trusted source only.** `verify` runs the Bend compiler on your files, and
  with `--compare` it runs your program too. Don't point it at code you don't
  trust.

## How much of Bend works?

Each number is from the version that last measured it. The
[test record](docs/verification.md#results-by-version) has the rest.

| What we tried | Result | Measured in |
| --- | --- | --- |
| [639 forms and library definitions](docs/coverage.md) of Bend | 1 refused (`Array.get_unchecked`). 627 gave Bend's answers, 10 hold only proofs and 1 is an unfinished program | 0.7.0 |
| [1,388 runnable programs](docs/official.md) in Bend's own repository | 1,372 translated | 0.2.0 |
| [385 packages](docs/bendhub.md) from BendHub | 270 could be tried. 166 became running code, and 103 of those read back in full | 0.4.0 |
| 787 generated libraries, on x86-64 Linux | Rattle proved the contracts of all 787 in that run. Not repeated for 0.7.0 | 0.4.0 |
| 796 generated programs, read back on x86-64 Linux (90 s cap, two cores) | 751 confirmed (732 core, 19 reader; 656 -> 722 core on original 786). 31 outside, 3 unread, 10 timeouts (incl. `text with a common prefix` at 90 s; 15.7 s on arm64), 1 hole | 0.7.0 |
| WebAssembly compared with Bend on arm64 Linux | 24,942 answers from 795 probes; no differences or stopped calls | 0.7.0 |
| Nine board rules, x86-64 Linux | 18 reports agreed on evidence apart from producer version and Wasm artifact hashes | 0.6.0 |

## What you still trust

AI agents wrote most of this project, directed by
[Audrey Tang](https://github.com/audreyt). Nothing proves that the translator
is right for every program. That is why [`checker/`](checker) reads each
translation back without using the translator's code.

With `--require-core` you trust the **3,331-line Bend core**, a table of names
written for each program, 1,317 lines of TypeScript with all that they import
and Bend's own checker. [The details](docs/roundtrip.md#what-is-trusted-now)
explain each part, and `bun scripts/trusted-lines.ts` lists the files. For
`F32` you also trust [a table](docs/roundtrip.md#f32) of what each operation
means. For the proofs you trust AnTT's kernel, its native arithmetic on
natural numbers, and its elaborator, which decides what each statement means.
For machine code, see
[what Rattle trusts](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md).

## License

[CC0 1.0 Universal](LICENSE) for the original project code. See [NOTICE](NOTICE)
for external tools and the generated Bend runtime.
