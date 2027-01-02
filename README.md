# bend2rattle (`b2r`)

Some decisions in a program must be right every time: whose vote counts,
which tool call an agent may make, how much work one paste may cause. Write
such a decision in [Bend 2](https://github.com/bendlang/bend), a language that
also checks proofs, together with the laws that it must obey.

`b2r` translates both, checks that the translation still says the same, and
has the laws proved for every input. It also writes the decision as a file
that your program can load: Python, WebAssembly, WebGPU or Rust, and, as an
experiment, EVM bytecode. The rest of your program stays in the language that
it is in.

[Where it is used](#where-it-is-used) · [Which output to choose](#which-output-to-choose) · [Try it](#try-it) · [What each check tells you](#what-each-check-tells-you) · [EVM contracts](#evm-contracts-experimental) · [Your own rule](#your-own-rule) · [Limits](#limits) · [Release notes](CHANGELOG.md)

## Where it is used

| Project | What is decided in Bend | What `b2r` does there |
| --- | --- | --- |
| [Pocket Polis](https://github.com/audreyt/pocket-polis), public deliberation at [polis.tw](https://polis.tw/en) | How votes are weighed, when a group is too small to publish its counts, and what an AI moderator may not do alone. 15 kernels, 585 laws | **Checks.** The site runs the JavaScript that Bend itself emits. CI has `b2r` translate every kernel with its laws and compare the result with the source. On 24 December 2026 Rattle, given the translation of `b2r` 0.1.0, [proved the 14 kernels of that time](https://github.com/audreyt/pocket-polis/blob/main/core/README.md) and refused all 28 broken versions |
| [FreeHand](https://github.com/audreyt/FreeHand/tree/fleet), a harness for AI agents (`fleet` branch) | Whether a tool call belongs to this session, was offered and is not a replay. Whether a turn is complete. How large a snapshot may grow | **Supplies the code.** FreeHand imports the generated [`.py` files](https://github.com/audreyt/FreeHand/blob/fleet/src/freehand/acp_binding.py) |
| [EtherCalc](https://github.com/audreyt/ethercalc/tree/main/packages/worker/b2r), a shared spreadsheet (`main` branch, not yet in a release) | What a paste, an import or a merged cell costs, and when to refuse it. 52 laws | **Supplies the code.** The Worker loads a 14 KB `.wasm` built from the generated Rust. CI rebuilds it and compares every byte |

All three keep network, storage and parsing in ordinary code. That code asks
the kernel and carries out the answer. No law covers it.

## Which output to choose

The outputs exist because these programs run in different places. They come
from one source, so nobody has to write the rule twice.

| Output | Choose it when | Why it exists |
| --- | --- | --- |
| [Python, `.py`](docs/python.md) | The host has Python and you can't install anything else | FreeHand also runs inside task containers. One file that needs only the standard library goes in with it. There is no Bun, Rust or second process |
| [WebAssembly, `.wasm`](docs/wasm.md) | The host is a web page, Node, Bun or a Worker, and calls the rule often | Without WebGPU the module imports nothing. It can also [keep state between calls](docs/wasm.md#avoid-moving-the-state-on-every-call): replaying 6,000 events took 0.154 s that way and 0.482 s with ordinary calls, in one desktop run each |
| [WebGPU](docs/wasm.md#on-a-gpu) | One call splits into thousands of equal pieces of arithmetic | You mark the call with `!` in Bend. If the GPU can't run it, WebAssembly does. An early prototype drew 262,144 fractal pixels in 20 ms against 4.5 s in WebAssembly, but sorted trees about half as fast. None of the projects above uses it |
| Rust | The host is a native program | It is also the source of the `.wasm` |
| [Rattle](docs/BOOTSTRAP.md#rattle-verification) | The machine code itself needs a proof | This is the only output whose compiled program is proved, on x86-64 Linux |
| [Lean 4](docs/lean.md) | A theorem needs Mathlib | The theorem is about the same definitions |
| [EVM bytecode](docs/evm.md), experimental | Several people have to rely on the rule and none of them should run it alone | There is no Solidity or Yul step in between. A contract with state works only on a local test chain |

If the JavaScript or native program from Bend already suits you, keep it and
use `b2r` only to check the rule, as Pocket Polis does.

The laws are proved about the definitions, not about the Python, WebAssembly,
WebGPU, Rust or EVM bytecode that runs. For Python, WebAssembly and Rust, `b2r verify` can run
your test cases and compare the answers with native Bend.
[What each check tells you](#what-each-check-tells-you) has the details.

## Try it

You need [Bun](https://bun.sh) 1.4.4 or later.

```sh
bun install -g bend2rattle@0.9.0
b2r setup
b2r demo
```

`setup` downloads the pinned Bend compiler and checks it. `demo` translates a
bank transfer and its law, and Bend confirms that the translation says the
same as the source. Then the demo counts the payer twice, and Bend rejects
the change.

Now verify a larger rule. This part runs on macOS and Linux and needs
Git, Clang 14 or later and [Rust](https://rustup.rs). `setup --antt` builds
AnTT, the separate program that proves laws. That takes about eight minutes
the first time.

```sh
git clone --branch v0.9.0 https://github.com/audreyt/bend2rattle
cd bend2rattle/examples/checkin
b2r setup --antt
rustup target add wasm32-unknown-unknown
b2r verify kernel.bend --proof antt --require-core --mutations mutants/ \
  --compare native,wasm,rust --compare-harness probe.bend --receipt assurance.json
```

[`examples/checkin`](examples/checkin) decides when to ask two people again
whether they are safe. The command proves its 31 laws, among them this one:

<!-- from examples/checkin/LAWS.bend -->
```python
# The exception: the helper may vouch for the first person only.
law helper_cannot_answer_for_second:
  for reading: K.Reading
  for sent: Nat
  for minute: Nat
  for slot: K.Slot
  for today: Nat
  for now: Nat
  {K.counts(reading, K.ByHelper{}, K.Second{}, sent, minute, slot, today, now) == False{} : Bool}
```

Then it changes one `False` to `True` in a copy of the rule, and AnTT has to
refute this law. Last, it compares native Bend, WebAssembly and Rust on four
test cases.

[Read the receipt](docs/verify.md#read-the-evidence) to see each law, who
checked it and what every program returned. From this directory you can also
write `bun ../../src/cli.ts` in place of `b2r`.

## What each check tells you

| Question | How `b2r` answers | What it leaves open |
| --- | --- | --- |
| Does the translation match my source? | Bend proves that the generated definitions and laws say the same as yours. This is called read-back. | Whether your law is true: a false law can be translated faithfully. Whether the program that runs follows those definitions: see the last two rows. |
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
importable `out/python/kernel.py` for data functions, including records, lists,
trees, arrays, recursion and binary32 arithmetic. The module only
needs Python's standard library. Use `--compare native,wasm,rust,python`
to test it alongside the three original targets. See [Python types, limits
and examples](docs/python.md).

For many independent rows, use `create_pool()` in Python or `createAutoPool()`
in JavaScript/Wasm. Both also split selected single calls at an explicit Bend
parallel binding. See [the CPU pool examples](docs/cpu.md).

## EVM contracts (experimental)

In [the escrow example](examples/escrow/kernel.bend) a buyer locks a payment
for a seller. The buyer may release it. The seller may return it at any time,
and from the deadline on anybody may return it:

<!-- from examples/escrow/kernel.bend -->
```python
def may_return(seller: Bool, now: Nat, value: Nat, held: Nat, deadline: Nat) -> Bool:
  Bool.and(Bool.or(seller, Nat.is_ge(now, deadline)), Bool.and(Nat.is_gt(held, 0n), Nat.is_eq(value, 0n)))
```

One of its eight laws says that a stranger can then always send all of it back
to the buyer, so a lost key cannot lock the money in:

<!-- from examples/escrow/LAWS.bend -->
```python
law never_stuck:
  for +late: Nat
  for +until: Nat
  for +money: Nat
  for +deadline: Nat
  {K.step(False{}, False{}, Nat.add(deadline, late), 0n, 3n, until, 1n+money, deadline) == K.Step{True{}, 1n+money, 0n, 0n, 0n} : K.Step}
```

This writes the contract to `out/escrow/evm/kernel.json`:

```sh
d=examples/escrow
bun src/cli.ts --structural --read-back --require-core --evm-state \
  --kernel $d/kernel.bend --laws $d/LAWS.bend --proof $d/PROOF.bend --out out/escrow
```

The contract keeps the last fields of `Step` between calls. It can pay only the
people who were named when it was created. If the rule says no, or a payment
fails, the whole call is undone. None of this is special to an escrow: `b2r`
reads the people, inputs and fields from your own `step` function.

**Do not put real money in it.** The laws are about the Bend rule. Nothing
proves that the bytecode follows it, and nobody outside has audited the
translator. The contract therefore refuses to run on any chain but 31337, the
local test chain of Anvil and Hardhat.

For a rule without state, `b2r --structural --evm` writes one contract for each
pure function. [EVM](docs/evm.md) explains both, with what was tested.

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
[`examples/transfer`](examples/transfer), next to the check-in rule:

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

## Where to go next

| You want to | Read |
| --- | --- |
| Test a rule change, a list or a data type, or prove a theorem over several steps | [Verify one rule](docs/verify.md) |
| Prove laws and your own theorems on a laptop | [Prove laws without Rattle](docs/prove.md) |
| Call a kernel from Python 3.9+ | [Python](docs/python.md) |
| Run many rows on several CPU cores, in Python or JavaScript | [CPU pools](docs/cpu.md) |
| Use the rule in a web page or on a GPU | [WebAssembly and WebGPU](docs/wasm.md) |
| Try a rule as a contract on a local test chain | [EVM](docs/evm.md) |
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
* **EVM.** Experimental, and not for real money. In a contract with state a
  `Nat` stops at 2^120 - 1, in a pure one at 2^48 - 1, and a larger number
  undoes the call. No recursion, lists, logs or calls to other contracts.
* **Runtime and speed.** The Wasm and GPU executables are tested, not
  proved. We did not test 0.8.0 on phones. Repeated state updates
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
| 787 generated libraries, on x86-64 Linux | Rattle proved the contracts of all 787 in that run. For 0.8.0 we proved again only the 16 that are new or changed | 0.4.0 |
| 796 generated programs, read back on x86-64 Linux, eight at a time on two cores with a 90 s limit | 755 confirmed (736 core, 19 reader), 31 outside, 5 out of time, 3 too large to compare, 2 refused before translation. The 5 pass in 10 to 14 s when run alone | 0.8.0 |
| WebAssembly compared with Bend on arm64 Linux | 25,466 answers from 794 probes; no differences or stopped calls | 0.8.0 |
| Python 3.9 compared with Bend and WebAssembly on arm64 Linux | All 606 functions that JavaScript can call agree | 0.8.0 |
| 15 kernels of Pocket Polis with 585 laws | All read back, 486 of the laws in the core. Rattle proved 14 kernels; `recount` needs proofs by hand | 0.8.0 |
| Nine board rules, x86-64 Linux | 18 reports agreed on evidence apart from producer version and Wasm artifact hashes | 0.6.0 |

## What you still trust

AI agents wrote most of this project, directed by
[Audrey Tang](https://github.com/audreyt). Nothing proves that the translator
is right for every program. That is why [`checker/`](checker) reads each
translation back without using the translator's code.

With `--require-core` you trust the **3,338-line Bend core**, a table of names
written for each program, 1,326 lines of TypeScript with all that they import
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
