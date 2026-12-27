# Prove laws without Rattle

You do not need Rattle or an x86-64 Linux machine to prove laws about a Bend program.
`b2r prove` checks `specs/Lib.antt` and proves every law with AnTT alone, on
macOS and Linux, ARM and x86-64. AnTT's authors vouch for its answers only on
x86-64 Linux, and say that it is untested on macOS.

With `--read-back`, Bend proves that `specs/Lib.antt` says the same as your Bend
program, and AnTT (a separate Rust program that shares no code with Bend or
bend2rattle) checks `specs/Lib.antt` and proves your laws. You can also write extra
theorems in AnTT — including claims Bend's `LAWS.bend` cannot state, such as
"there is a..." or "after any number of steps".

**What this does not show:** AnTT checks only `specs/Lib.antt`, the laws, and any
theorem files you pass. It proves **nothing** about the generated Rust or WebAssembly
code, or about any compiled executable. Proving that machine code matches the
specification is Rattle's part.

## What you need

Install [Bun](https://bun.sh) 1.4.4+, Bash, `git`, and [Rust](https://rustup.rs)
(`cargo`, pinned to Rust `nightly-2026-08-15` in `antt.lock.json`). Then run setup once:

```sh
b2r setup --antt
```

(In a checkout of this repository, write `bun src/cli.ts` in place of `b2r`.)

`setup --antt` checks the Bend compiler against `bend-compiler.lock.json` and the
listed AnTT and Rattle files against `antt.lock.json`. If they are not cached, it
downloads the compiler and the pinned `anthropics/rattle` revision and builds `antt`
in release mode.

* **Disk:** about 51 MB in cache (`~/.cache/bend2rattle/antt/...`, or under
  `$XDG_CACHE_HOME`), plus about 1.5 GB of temporary scratch space during the Rust
  build (removed automatically when setup finishes).
* **Time:** about 8 minutes on the first build (measured: 8m 07s on ARM64 Linux).
  Later runs verify the checksums and finish in under a second.

## From an empty directory to your first proved law

Create an empty directory and save two files.

```sh
mkdir my-wallet && cd my-wallet
```

First, save `kernel.bend` — a small program that moves money between two accounts
only if the payer has enough:

<!-- doc-file: kernel.bend -->
```python
import Base

# Move money from payer to payee, if payer has enough.
def transfer(+amount: Nat, +payer: Nat, +payee: Nat) -> Nat & Nat:
  Bool.pick(Nat & Nat, Nat.is_le(amount, payer),
    (Nat.sub(payer, amount), Nat.add(payee, amount)),
    (payer, payee))

def sum(accounts: Nat & Nat) -> Nat:
  (a, b) = accounts
  Nat.add(a, b)

def payer_after(accounts: Nat & Nat) -> Nat:
  (a, b) = accounts
  a
```

Second, save `LAWS.bend` — two laws about `kernel.bend`, with **no proofs** written by
you:

<!-- doc-file: LAWS.bend -->
```python
import Base
import ./kernel.bend as K

# A transfer neither makes money nor loses any.
law total_unchanged:
  for +amount: Nat
  for +payer: Nat
  for +payee: Nat
  {K.sum(K.transfer(amount, payer, payee)) == Nat.add(payer, payee) : Nat}

# A transfer never increases the payer's balance.
law payer_never_gains:
  for +amount: Nat
  for +payer: Nat
  for +payee: Nat
  {Nat.is_le(K.payer_after(K.transfer(amount, payer, payee)), payer) == True{} : Bool}
```

Translate with `--read-back` so Bend confirms that `out/specs/Lib.antt` and
`out/src/laws.rt` mean the same as your Bend files:

```sh
b2r --structural --read-back --laws-module --allow-unproved-laws \
  --crate-name wallet --kernel kernel.bend --laws LAWS.bend --out out
```

Now prove both laws with AnTT alone:

```sh
b2r prove out --kernel kernel.bend --laws LAWS.bend
```

You should see:

```text
spec    ok         specs/Lib.antt (8 declarations)
law     proved     total_unchanged
law     proved     payer_never_gains
Summary: spec=ok laws=2/2 proved (0 refuted, 0 not found, 0 unproved) time=0.60s
Trust: native extensions=nat (char and string off; 5 native op/type(s) used); cache=on (--no-cache to recheck all); axioms=0; holes=0
Source: compared specs/Lib.antt and law statements against kernel.bend and LAWS.bend as written by bend2rattle.
Note: checked specs/Lib.antt and laws in AnTT alone. This proves nothing about the Rust or WebAssembly code or any executable; that is Rattle's part.
```

With `--kernel` and `--laws`, `b2r prove` re-emits `specs/Lib.antt` and every
law statement from your Bend files and checks that `out/` matches them. If someone
changes `out/specs/Lib.antt` or weakens a law statement in `out/proofs/Lib.antt`,
`prove` refuses with exit status `1`. You can still replace a law's **proof body** by
hand in `out/proofs/Lib.antt` as long as `specs/Lib.antt` and the law's statement
still match. Without `--kernel` and `--laws`, `prove` checks `out/` as written and
says plainly on the `Source:` line that nothing was compared against Bend source.

### Watch it catch a bug

Break `kernel.bend` by removing the balance check — replace `Nat.is_le(amount, payer)`
with `True{}`.

If you forget to re-translate `out` and run `prove` with `--kernel`:

```sh
b2r prove out --kernel kernel.bend --laws LAWS.bend
```

It refuses at once (exit status `1`):

```text
error: stale specification: kernel.bend has changed since out was generated (re-run b2r to update it)
```

Now re-translate the broken program into `out` and run `prove` again:

```sh
b2r --structural --read-back --laws-module --allow-unproved-laws \
  --crate-name wallet --kernel kernel.bend --laws LAWS.bend --out out
b2r prove out --kernel kernel.bend --laws LAWS.bend
```

`total_unchanged` is **refuted** with a concrete failing input (exit status `1`):

```text
law     refuted    total_unchanged — `grind`: the goal does not follow. The hypotheses hold, and the goal fails, where it asks for `specs.sum (specs.transfer amount payer payee) ≡ payer + payee`, at `payer - amount` = `0`, `amount` = `1`, `payer` = `0`, `payee` = `2`
```

Put `Nat.is_le(amount, payer)` back and re-translate `out` before the next step.

## Your first theorem that Bend cannot state

Some claims go beyond the equations and conditions the `LAWS.bend` translator
accepts. For example, you can write these directly in AnTT:

* **"There is a..."** (an existential witness: for every input, there exists a result
  with certain properties).
* **"After any number of steps..."** (running your function repeatedly over an
  arbitrary list of inputs).
* **"In every arrival order..."** (permutations using `std.List.Permᴰ`).

In AnTT you can state and prove all of these directly against `out/specs/Lib.antt` —
you never copy your program by hand.

Five symbols are enough to read and write a first theorem file:

| Symbol | Meaning |
| --- | --- |
| `ℕ` | natural numbers (`0, 1, 2, ...`, same as Bend's `Nat`) |
| `(x : T) → ...` | for every `x` of type `T` |
| `a ≡ b` | `a` equals `b` (`refl` proves `x ≡ x`) |
| `(y : T) × P` | there exists a `y` of type `T` such that `P` (written `(witness, proof)`) |
| `unfolding f` / `grind` | let AnTT look inside `f`, then ask its tactic to finish the algebra |

Save `theorems.antt` beside `kernel.bend`. Import your translated functions from
`specs` (you can also import from `<crate_name>` or `<crate_name>_spec`; prefer
`specs` when a function has the same name as the crate):

<!-- doc-file: theorems.antt -->
```antt
-- Theorems about wallet that Bend's LAWS.bend cannot state.
from Prim.Native.Nat use ℕ, ◌+◌, ◌≤◌
from std.List use List, [], ◌∷◌
from std.Path use refl, ◌≡◌
from specs use PairNatNat, TupleNatNat, payer_after, sum, transfer

-- 1. "There is a ...": for any transfer, there exists a resulting pair of
--    accounts whose sum is preserved and whose payer balance did not grow.
pub transfer_exists_safe :
    (amount payer payee : ℕ)
    → (after : PairNatNat) × (after ≡ transfer amount payer payee × (sum after ≡ payer + payee × payer_after after ≤ payer))
unfolding transfer sum payer_after
transfer_exists_safe amount payer payee =
    (transfer amount payer payee, (refl, (grind, grind)))

-- 2. "After any number of steps": run a whole list of transfers in sequence.
unfoldable pub run_transfers : List ℕ → PairNatNat → PairNatNat
run_transfers [] accounts = accounts
run_transfers (amount ∷ rest) (TupleNatNat payer payee) =
    run_transfers rest (transfer amount payer payee)

-- After ANY number of transfers, the sum across both accounts never changes.
pub many_transfers_keep_total :
    (steps : List ℕ) (accounts : PairNatNat)
    → sum (run_transfers steps accounts) ≡ sum accounts
unfolding run_transfers transfer sum
many_transfers_keep_total [] accounts = refl
many_transfers_keep_total (amount ∷ rest) (TupleNatNat payer payee) =
    grind (many_transfers_keep_total rest (transfer amount payer payee))
```

Check your laws and both extra theorems together with the same command:

```sh
b2r prove out --kernel kernel.bend --laws LAWS.bend --proof theorems.antt
```

You get:

```text
spec    ok         specs/Lib.antt (8 declarations)
law     proved     total_unchanged
law     proved     payer_never_gains
theorem proved     theorems.antt:transfer_exists_safe
theorem proved     theorems.antt:run_transfers
theorem proved     theorems.antt:many_transfers_keep_total
Summary: spec=ok laws=2/2 proved (0 refuted, 0 not found, 0 unproved) theorems=3/3 proved time=0.57s
Trust: native extensions=nat (char and string off; 5 native op/type(s) used); cache=on (--no-cache to recheck all); axioms=0; holes=0
Source: compared specs/Lib.antt and law statements against kernel.bend and LAWS.bend as written by bend2rattle.
Note: checked specs/Lib.antt and laws in AnTT alone. This proves nothing about the Rust or WebAssembly code or any executable; that is Rattle's part.
```

You can repeat `--proof`, pass `--proof DIR`, or put files in `out/theorems/`
for automatic discovery. Directory scans check top-level `.antt` files except
`Lib.antt`. The output lists checked definitions, including helpers such as
`run_transfers`. Check that it names the theorem you intended to prove.

Here `--proof` means an AnTT file, not the Bend `--proof PROOF.bend` used during
translation. AnTT checks the statement you write against the translated spec.
It does not import Lean files, check Mathlib proofs, or establish that your
statement matches a theorem in Mathlib.

If you break `kernel.bend` again and re-translate `out`, `b2r prove out
--kernel kernel.bend --proof theorems.antt` immediately rejects both
`transfer_exists_safe` (`refuted`) and `many_transfers_keep_total` (`not found`) with
exit status `1`. Your own crate's spec, laws, and theorem files are always checked
fresh by AnTT's kernel, so an old proof never passes by accident after the program
changes.

### Client manifests and isolated probes

```sh
b2r prove out --kernel kernel.bend --laws LAWS.bend --clients proofs/ --json
b2r prove out --kernel kernel.bend --laws LAWS.bend --proof probes.antt \
  --only-theorems --no-cache --json
```

`--clients` uses the same [client manifest and binding rules](verify.md#bind-a-handwritten-proof-to-a-law)
as `verify`. The files are staged privately, checked without a cache and
audited against the complete declaration inventory. Supply `--kernel` and
`--laws` for bindings. Do not combine `--clients` with `--proof`.

For mutant sweeps, `--only-theorems` requires an explicit `--proof` and
does not apply bindings. It checks `specs/Lib.antt`, compares the supplied
sources for freshness and checks external declarations. It does not run
AnTT on `proofs/Lib.antt`. A successful result has `lawsSkipped: true`,
`laws: []` and `source.checkedLaws: false`. It is not evidence for the
generated laws. Empty probe files fail. `verify` rejects this option.

## Reading the output and exit codes

Each law or theorem gets one status:

* `proved` — kernel-checked by AnTT with zero axioms, zero holes, and zero unproved
  dependencies.
* `refuted` — AnTT found a counterexample showing the statement is false.
* `not found` — AnTT's tactic did not find a proof (the statement may still be true;
  try adding a smaller helper law above it in `LAWS.bend`, or proving it in an `.antt`
  file).
* `unproved` — missing, rejected, or rests on an axiom, a hole, or an unproved declaration.
  `b2r prove` never reports `proved` for anything that depends, directly or
  transitively, on an axiom, a hole, or an unproved lemma.
* `limit` — hit a step or memory limit (`--step-limit`, `--memory-limit`).

Read the reason after the name (`detail` in `--json`). An expected law absent
from `proofs/Lib.antt` gets `missing from proofs/Lib.antt`. For a custom theorem,
`declaration rejected (TypeMismatch)` means you need to check the statement or
the proof term. A type error does not refute the statement. If the tactic
finds neither a proof nor a counterexample, the reason starts with
`proof not found` and the status stays `not found`.

For mutation tests, use the optional `diagnostic` object in `--json` instead
of parsing `detail`. Its `kind` is `missing-declaration` for an absent
expected law, `declaration-rejected` for a rejected custom declaration
(`anttKind` gives the original error, e.g. `TypeMismatch`), or
`proof-not-found` for an unsuccessful custom proof search. A custom file
doesn't list the names you expected to see. Check `theorems[].declName`
against your own list to detect a deleted theorem. If AnTT stops before it
can report declarations, the error belongs to `(file)`.

Exit statuses for scripts (add `--json` for machine-readable output):

| Exit status | Meaning |
| --- | --- |
| `0` | `specs/Lib.antt` accepted, every requested law and theorem `proved`, 0 axioms, 0 holes. With `--only-theorems` no generated laws were checked. |
| `1` | At least one law or theorem failed, was refuted, or rested on an axiom/hole; or `specs/Lib.antt` failed; or `--kernel`/`--laws` is stale |
| `2` | Invalid arguments, missing directory or `specs/Lib.antt`, AnTT not installed, or crate has no standalone law proofs |
| `3` | Resource limit or indeterminate checker result |

## Native extensions and the cache

AnTT can evaluate closed operations on `nat`, `char`, and `string` with native Rust
code that is **trusted and not checked by the kernel**.

* **Default (`nat` on; `char` and `string` off):** `b2r prove` enables only
  `nat` by default and prints the active extensions on the `Trust:` line. Generated
  specs represent Bend `Char` as `ℕ` and `String` as `Text` (`SNil` / `SCon`), so
  turning `char` and `string` off costs nothing (0 proofs lost across all 171 laws
  and 778 libraries; `examples/lists` takes 1.72 s cold with `nat` alone vs 1.66 s
  with `nat,char,string`).
* **Cost of turning `nat` off (`--no-native`):** `specs/Lib.antt` imports
  `Prim.Native.Nat` (and Rattle's core specs), and AnTT's `grind` and `omega` tactics
  require `nat`. With `--no-native`, AnTT refuses `specs/Lib.antt` outright. Even in a
  standalone pure-`std.Nat` file with no native extensions, unary arithmetic scales
  linearly with the value:

| Closed equation | Unary (`--no-native`) | Native (`nat`) |
| --- | --- | --- |
| `100 + 100 ≡ 200` | 234 kernel steps (0.40 ms) | 12 kernel steps (0.10 ms) |
| `1,000 + 1,000 ≡ 2,000` | 2,423 kernel steps (1.70 ms) | 12 kernel steps (0.11 ms) |
| `2,000 + 2,000 ≡ 4,000` | 4,852 kernel steps (3.34 ms) | 12 kernel steps (0.08 ms) |
| `5,000 + 5,000 ≡ 10,000` | 12,138 kernel steps (8.77 ms) | 12 kernel steps (0.08 ms) |

  Every `U32` spec uses `4294967296`, which takes 12 steps with `nat` and is not
  practical in unary. If a theorem file of your own needs native `char` or `string`,
  pass `--native-ext nat,char,string`.
* **Cache:** By default, AnTT caches checked `std`, `native`, and Rattle core spec
  modules (typically 0.3–0.7 s per crate warm), while your own `specs/Lib.antt`, laws,
  and theorem files are always checked fresh. Pass `--no-cache` to recheck every
  dependency from scratch (1.6–1.8 s on `transfer`, `lists`, `checkin`, and `press`).

## Earlier measurements

These results are from the original standalone prover branch on ARM64 Linux,
not an acceptance run of this port. That branch used a range assumption for
`U32` law inputs that this port omits. The measurements used
`bun scripts/antt-prove-survey.ts`, `nat` only, zero axioms, and zero holes:

| Suite | Proved / Accepted | Time | False laws refused (1 change per law) |
| --- | --- | --- | --- |
| `examples/transfer` | 1 / 1 laws | 0.41 s warm | 1 / 1 (1 refuted) |
| `examples/laws` | 5 / 5 laws | 0.42 s warm | 5 / 5 (5 refuted) |
| `examples/lists` | 13 / 13 laws | 0.38 s warm | 13 / 13 (13 refuted) |
| `examples/checkin` | 31 / 31 laws | 0.41 s warm | 31 / 31 (31 refuted) |
| `examples/press` | 98 / 98 laws | 0.43 s warm | 98 / 98 (95 refuted, 3 not found) |
| `examples/prefix` | 8 / 8 laws | 0.32 s warm | 8 / 8 (8 refuted) |
| `examples/higher` | 3 / 3 laws | 0.42 s warm | 3 / 3 (3 refuted) |
| `examples/recursive` | 2 / 2 laws | 0.32 s warm | 2 / 2 (2 refuted) |
| `examples/brackets` | 2 / 2 laws | 0.38 s warm | 2 / 2 (2 refuted) |
| `examples/probe.bend` | spec ok (0 laws) | 0.22 s warm | — |
| `boot/` | 8 / 8 laws | 0.56 s warm | 8 / 8 (8 refuted) |
| **Examples + boot total** | **171 / 171 laws** | **4.27 s warm** | **171 / 171 refused (168 refuted, 3 not found, 0 accepted)** in 49.19 s |
| 778 small test libraries | **778 / 778 specs** (0 laws) | **9.49 s** AnTT (62.15 s emit) | — |
| Bend's repository (1,991 files) | **1,372 / 1,372 specs**; **8,849 / 8,905 laws** across **117** law programs (87 all proved, 56 not found, **0 refuted**) | **55.55 s** specs, **40.42 s** laws | — |
