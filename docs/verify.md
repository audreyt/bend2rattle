# Verify one rule

By default `b2r verify` builds a fresh private
crate, runs independent checks and removes the crate. To inspect a crate
that already exists, use [`b2r receipt`](receipt.md) instead.

The commands on this page run from a checkout. With the installed package,
write `b2r` in place of `bun src/cli.ts` or `bun ../../src/cli.ts`.

## Work and evidence in 0.6

`--workers N` takes precedence over `B2R_WORKERS`. One is serial. `all`
and the default leave four logical CPUs and 12 GiB free where possible,
budgeting 2.5 GiB per checker and never returning less than one slot.
An explicit number overrides the memory estimate, up to available CPUs.
Do not give every nested process a full machine budget. A mutant can run
at the same time as another; results and the first diagnostic stay in input
order. All requested comparison targets must answer. `--checker legacy`
disables book partitioning; combine it with `--workers 1` for the serial route.

`--reuse DIR` is opt-in. Use a **trusted, private, owner-only directory**
outside the source tree and the client directory. On a miss this writes a
successful result and its original verification time. A hit adds `reuse` with
`reused: true`, `verifiedAt` and `key`. The original AnTT `cacheUsed` field
still describes that original proof run, not a new run. `--receipt` is always
a new file. `--release`, `B2R_RELEASE=1`, release workflows and tag builds
bypass both cache reads and writes.

The key binds resolved source bytes, law and proof inputs, clients, mutations,
cases and harness, evidence options, compiler locks, the b2r implementation,
the verified Bend tree, AnTT executable and libraries, and runtime/tool
identity. Output paths and scheduling width are not evidence. Invalidated or
missing inputs cannot authorize a hit. The checksum detects corruption. It is
not a signature: a person who can rewrite the cache and its checksum is trusted.

The [schedule example](../examples/schedule) proves per-index coverage,
commutation of distinct result slots, and the fail-closed hash/release
decisions in Bend. It does not prove the JS adapter, OS, file system or hash
function. Run `bash examples/schedule/check.sh` for the proofs.

## Run the example

Use Bun, Clang 14 or newer and Rust on macOS or Linux. If you put Lean's
toolchain first on `PATH`, set `CC` to the absolute path of the host Clang
(for example, `/usr/bin/clang` on macOS). Lean's private Clang may not
find the system headers. From the checkout root:

```sh
bun install --frozen-lockfile
bun src/cli.ts setup --antt
rustup target add wasm32-unknown-unknown
cd examples/reserve
bun ../../src/cli.ts verify finance.bend \
  --proof antt --require-core \
  --clients proofs/ --mutations mutants/ \
  --compare native,wasm,rust --receipt assurance.json
```

To include [Python 3.9+](python.md) use `--compare native,wasm,rust,python`.
This is optional; three-target comparisons need no Python interpreter.

`LAWS.bend` and `cases.json` default to siblings of the kernel. Override
them with `--laws FILE` and `--cases FILE`. Other paths are relative to
the working directory. `--proof antt` selects the prover for this command;
it does not name a Bend proof file. At least one law or client declaration
must be checked. Omit `--compare` to skip execution and `--mutations` to
skip the deliberate changes. Neither step is implicit.

On success the command prints JSON or creates a **new** `--receipt` file.
It refuses to replace an existing file. A failed check exits nonzero,
writes a diagnostic to stderr and issues no success report. Always check
the exit status: an older file at that path is not a result for this run.

For machine-readable output, see the [v1 success and refusal contracts](assurance-v1.md).
Read `stage` and `kind` on failure, not the English text of `reason`.

## Read the evidence

In [`finance.bend`](../examples/reserve/finance.bend), each bill is paid
in full or skipped. The decision uses what remains *after setting aside
the reserve*. Try the last row of [`cases.json`](../examples/reserve/cases.json).
After paying 40 from 120 the library has 80 left. Paying the next bill of
1 would take it below its reserve of 80.

The `b2r-assurance-v1` report answers separate questions:

| Question | Evidence |
| --- | --- |
| Which inputs and generated files? | `version`, `locks`, `translation.bendInputs` and `translation.files` record versions and SHA-256 digests. Each expected text file was compared with fresh output. |
| Did the translation preserve the source? | `readBack` records equations, function and law attribution, expansions and fallback reasons. `--require-core` refuses missing or reader attribution. `omittedGenerics` lists uninstantiated templates; they are not checked functions. |
| Did Bend prove the laws? | `sourceProof` distinguishes proofs in the source from allowed unproved law headers. The example supplies headers. Read-back alone would also accept a faithfully translated false statement. |
| Did AnTT prove them? | `coverage` has one row per source law. `antt` records the source comparison, law and client outcomes, and trust in native operations. Checks use `--no-cache`; axioms and holes are not accepted. |
| What happened when the rule changed? | `mutations.results` identifies the changed kernel and spec, the exact target, any refutations, and any separate proof rejection and concrete witness. |
| What did the programs return? | `comparison.results` gives each input, expected answer and all observed answers. `wasm` records the tested binary digest and the export boundary. |

The proof concerns the **generated mathematical definitions**. For the
library, the [client theorem](../examples/reserve/proofs/Reserve.antt)
assumes the opening balance covers the reserve and proves the reserve
survives both months. It doesn't claim that an underfunded account will
recover. A test where the opening balance is 79 and the reserve is 80
checks behavior outside that premise.

Execution uses the pinned Bend compiler's C backend, a `rustc` build of
the Rust projection of `src/kernel.rt`, and the generated Wasm via its
JavaScript interface. The optional Python target imports the fresh standalone
module in an isolated interpreter. Rust and Wasm share translation machinery. Finite
agreement is **not** a proof of binary equivalence. `rattle` is `not-run`
and `binaryEquivalence` is `not-proved`. No browser or GPU is tested by this
command. Treat the receipt as a record to reproduce, not a signed attestation.

### Cases

The cases file is a nonempty JSON array, for example:

```json
[{"fn":"after_two_months","args":[120,80,40,1],"expected":80}]
```

Direct comparison takes a self-contained kernel importing only Base.
Arguments and results can mix `Nat`, `U32`, `Bool` and `F32`.
For `Nat` supply unsigned integer literals from 0 through `2^48 - 1`,
without fractions or exponents, and stay inside the arithmetic bounds
throughout. Write binary32 as `{"f32":"0x80000000"}` for negative zero,
for example. NaNs compare as a class; signed zeros differ. See
[typed comparisons](typed-comparison.md) for exact encoding and limits.
Wrong arity, unsupported types, missing targets or any mismatch fail
the comparison. The [broader Wasm interface](wasm.md) supports more types
than this test driver.

### Probe a list or an algebraic data type

Keep the kernel exports unchanged. Put scalar probes in a separate
`.bend` file that imports the kernel directly. For example, the
[locked probe](../examples/locked/probe.bend) builds a list of edits and
returns the pending flag:

```sh
bun src/cli.ts verify examples/locked/kernel.bend --proof antt --require-core \
  --crate-name locked --clients examples/locked/proofs \
  --compare native,wasm,rust --compare-harness examples/locked/probe.bend
```

The [cases](../examples/locked/cases.json) name the probe, not the imported
function. The default `cases.json` stays next to the kernel. Only Base and
one direct local import of the verified kernel are allowed in the harness.
The restricted loader rejects unsafe and foreign implementations. Use
simple filenames (letters, digits, `_`, `-` and `.`) for the probe path.
The harness and kernel run from a private source snapshot. The harness
gets a separate read-back crate under the same `--require-core` policy.
AnTT checks the original crate, not the probes. Review the probe itself:
its answers establish only what that code observed on these inputs.

## Bind a handwritten proof to a law

The [one-story example](../examples/one_story) starts with an occupied
slot. Four updates should leave one slot with revision 4. Appending
every update makes five slots. Ignoring every update preserves the
count but loses the new revision.

From the checkout root:

```sh
cd examples/one_story
bun ../../src/cli.ts verify kernel.bend --proof antt --require-core \
  --crate-name one_story --clients proofs/
```

`--crate-name` keeps an existing client's `Rattle.one_story.specs` import
working. For new clients, `from specs use ...` does not depend on the crate
name. Put `clients.json` and the listed `.antt` files alone in the directory:

```json
{
  "format": "b2r-clients-v1",
  "modules": [{"file": "one.antt", "theorems": ["law-one_slot"]}],
  "bindings": [{"file": "one.antt", "theorem": "law-one_slot", "law": "one_slot"}]
}
```

List every declaration reported under `theorems` by [`b2r prove`](prove.md),
including reported helper definitions. A file and declaration name must
match exactly. The optional `bindings` array names the Bend laws to prove
with those declarations. The external proof must type-check at the fresh
generated signature. A similar name, a weaker true statement or an extra
premise does not qualify. The original proof search does not rescue a bad
binding. Without a binding a client is an additional check, not a substitute
for a missing law proof.

Here `one_slot` has a handwritten proof. The other two laws use generated
proofs. That makes **three of three** laws, not four. `antt.theorems` and
`clients` identify the separately checked declarations and files. Do not
add their counts to `coverage`.

For a proof by hand that uses an induction, try the
[locked queue](../examples/locked) from the checkout root:

```sh
bun src/cli.ts verify examples/locked/kernel.bend --proof antt --require-core \
  --crate-name locked --clients examples/locked/proofs
```

Since 0.8.0 `b2r` proves all seven laws by itself. The proof by hand is for
the seventh, which says an already pending item stays pending through a list
of edits while locked. Generalizing the
starting flag from `true` to an arbitrary Boolean asks too much: an empty
list with `false` would break that stronger claim. That isn't a refutation
of the original law. The [induction proof](../examples/locked/proofs/debt.antt)
keeps `true` fixed, and the binding checks it at the original signature.

## Test the tests

From `examples/one_story`, run two closed instances of the general laws:

```sh
bun ../../src/cli.ts verify kernel.bend --proof antt --require-core \
  --crate-name one_story --laws Cases.bend --mutations mutants/
```

[`mutations.json`](../examples/one_story/mutants/mutations.json) gives
each edit a name, a literal `find` that occurs exactly once, its `replace`
text and a target. Edits start from separate copies of the original kernel.
Local imports, subdirectories and relative paths between modules are
supported. The verifier stages the entire hashed input graph for each
trial. Only the kernel may change; its imports must remain the same.
Package-store imports are not staged. Use a self-contained local tree.
The original must pass first. Each changed program must still translate,
pass read-back under the same policy and have an accepted specification.

* `{"law":"one_slot"}` requires a refutation of that law.
  `{"file":"Client.antt","theorem":"name"}` names a client instead.
  Failure to find a proof on an arbitrary trace is inconclusive. The
  [closed cases](../examples/one_story/Cases.bend) use the four actual
  revisions to distinguish wrong counts from lost updates.
* A [different test](../examples/reserve/mutants/mutations.json) asks
  for `rejection: "TypeMismatch"` on a named client. It also requires a
  one-based `case` and an explicitly different `changed` answer. All requested
  targets must reproduce that answer for the same inputs. Here case 13
  returns 80 originally and 79 after removing the second month's reserve.
  The rejection is **not** reported as an AnTT refutation.

A syntax error, unmatched edit, missing declaration, timeout or failure
of an unrelated check cannot satisfy the requested outcome. Other
declarations may lose their proofs when the targeted rule changes.
`rejected`, `notFound` and `blocked` record those outcomes separately;
only actual refutations appear in `refuted`. A blocked binding must point
to the exact rejected client declaration. Unexplained failures still stop
the trial. For a `TypeMismatch` witness the unchanged harness, if supplied,
is rebuilt against the changed kernel and runs the same case on all requested
backends. A different answer on just one backend fails the check.

## Use the same rule in a browser

To retain a module, run the translation command from the checkout root:

```sh
bun src/cli.ts --structural --read-back --require-core --wasm \
  --kernel examples/reserve/finance.bend --out out/reserve
```

Serve `out/reserve/wasm/` together. From a JavaScript module at the root:

```js
import library from "./out/reserve/wasm/index.js";
console.log(library.after_two_months(120, 80, 40, 1)); // 80
```

This is a separate build. A receipt for a temporary test build doesn't
certify the bytes you deploy.

## Other inputs to try

From the checkout root, run each command separately. These are tests of
specific programs, not guarantees for every program of the same type.

```sh
bun src/cli.ts verify examples/lists/kernel.bend --proof antt --require-core
bun src/cli.ts verify scripts/lean-fixtures/stateful/kernel.bend --proof antt --require-core
bun src/cli.ts verify scripts/lean-fixtures/colors/colors.bend --laws scripts/lean-fixtures/colors/laws.bend --proof antt --require-core
bun src/cli.ts verify examples/scaled/kernel.bend --proof antt --require-core --compare native,wasm,rust
```

The first three check 13 list and tree laws, nine stateful laws and
three exact string laws. The stateful example changes element type:
requests go in, replies come out. Splitting a batch must thread the first
batch's final state into the second.

The [scaled example](../examples/scaled) stores a nonnegative amount as
an integer count of hundredths. AnTT proves that the quotient times 100
plus the remainder recovers the count. Six cases check the two parts at
99, 100 and 101. This is not a decimal type with signed values or a
rounding policy.

### What would stronger claims require?

`verify` does not invoke Rattle. A claim about a particular executable
would need [Rattle's checks](BOOTSTRAP.md#rattle-verification) on that
target, a link to the exact bytes, and an account of the trusted host.
A library theorem is not an executable verdict. The command reuses no
proof verdict from a previous run; it rechecks the original and mutant
sources after use.

None of the comparisons above requests a GPU. Before optimizing a GPU
path, measure a real batch end to end, including transfer costs. Check
the [dispatch report](wasm.md#on-a-gpu) to distinguish GPU work from a
Wasm fallback, and compare the answers to the CPU run.
