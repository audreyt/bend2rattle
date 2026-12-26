# Fixed-input BendHub survey

## Packages: one public origin, one row

The [frozen origin list](bendhub-packages.json) contains 385 distinct Hub
hashes (169 named versions, 216 unnamed objects; 210 blank `entry` fields).
SHA-256: `d7d258dfe2e28845d96a8fb32ebbba041c3e91912d7d7947c27dd2ac91bbbfdf`.
It is a reconstruction from public Hub metadata, **not an authenticated
copy of the original December 24 job list**. The separate module/control
measurement below is not a package survey.

### Paired package results (2026-12-26)

With the same inputs, five more packages passed complete read-back and
four more passed without the TypeScript reader. No package that passed
a stage in the first run lost that pass in the second.

| Stage | 0.3.0 (`1a7fcc7`) | Development (`e79c160`) |
| --- | ---: | ---: |
| Translation with at least one runtime definition | 166 / 270 | 166 / 270 |
| Complete read-back | 98 / 166 | 103 / 166 |
| Core only, among complete read-backs | 51 / 98 | 55 / 103 |
| All declared source laws checked by Bend | 50 / 56 | 50 / 56 |
| All emitted laws proved by AnTT with both source checks | 27 / 29 | 27 / 29 |
| Rattle machine-code verdict | Not run | Not run |

Each denominator is the number of **attempts** at that stage, not the
number of packages that declared a law. Across all 385 origins, complete
read-back went from 25.5% to 26.8%, core only from 13.2% to 14.3%.
Preflight excluded the same 115 inputs from compilation: 65 missing
dependencies or files, 45 unsafe inputs, three over a limit and two without
an entry point. Of the other 270, 46 emitted no runtime definitions, 54
failed translation, two timed out and two hit the memory limit.

Among the 166 translations, the read-back failures broke down as follows:
51 → 43 rejections, 14 → 16 memory limits and three → four timeouts.
These counts depend on the host and budgets. A failure is not a refutation.
The passing source rows account for 933 of 1,037 inventoried laws in each
run; the passing AnTT rows account for 591 of 612 emitted laws with a
separate law file. This gives credit for whole passing rows only.

### Reproduce the comparison

The snapshot takes the 1,979 entries at or before `1798090784735` ms UTC
from BendHub's public index, newest first. Keep the first occurrence of
each project name (or hash for unnamed objects). Of 618 projects, 389 had
neither `native` nor `native_via`; four of those listed over 150 files.
For each of the 385 remaining hashes, stage the original manifest as
`$STORE/<hash>/.manifest` and each published file below the same directory.
The only extra dependency objects in this run were
`0x040b6c79c72da50288552227f006b061` and
`0x6c784a08486e2e02415e89c5249e9e8a`. We supplied no additional alias file.
The independent byte audit verified all 387 manifests and all 2,556 files,
including 2,285 Bend files. A match authenticates bytes, not their safety.

Use a fresh checkout at each measured revision. Bring in just the survey
files from `3104a33` with `git restore --source=3104a33 --worktree -- 'scripts/bendhub*.ts' 'docs/bendhub*.json'`.
Run the last command below with that revision's SHA and a fresh output
directory. Both runs used one worker, Bun 1.4.4 on macOS arm64, the pinned
Bend compiler and the same AnTT binary. `meta.json` records all tool digests.
Compare revisions, not `--version`: the development checkout still reported
0.3.0. The later `--hashes` command is a separate preflight.

| SHA-256 of the measured output | `1a7fcc7` | `e79c160` |
| --- | --- | --- |
| `rows.jsonl` | `c15bb1ba86bb263f3891084ee30fefdb3f2c9d23cb828d2fb3810232f0c525e1` | `58adde84368ffa0d5cbce5ea69b273755dc186e7615d884ca778b07234866688` |
| `summary.json` | `299ae13dd4dc1affe397854c975745e8aca7dc17de20ae422f0e1b59189ac604` | `a50d4845f5274576ffb2e5714a9c762462409ad0f939f45877bd146a3680dea6` |

### Commands and input rules

```sh
bun scripts/bendhub.ts --cohort docs/bendhub-packages.json --store "$STORE" --hashes "$FRESH_HASH_LEDGER"
bun scripts/bendhub.ts --cohort docs/bendhub-packages.json --store "$STORE" --verify-inputs
bun scripts/bendhub.ts --cohort docs/bendhub-packages.json --store "$STORE" --expect-revision 1a7fcc7 --out "$OUT"
```

The first command is a **byte audit only**: it does not load the Bend
compiler, interpret source, resolve imports or run a package. Pass
`--allow-hashes OFFICIAL_IDS.json` to include locally present dependency
directories whose IDs also occur in that frozen official JSON array.
`objects.jsonl` records every raw manifest's expected Hub ID and observed
full SHA-256. `files.jsonl` records each declared path, expected and
observed SHA-256, byte count and status, including missing or changed
bytes. A nonmatching manifest cannot authorize any file reads. Names are
matched case-sensitively, even on a case-insensitive volume. Missing
assets, wrong hashes, unsafe file types and audit bounds do not get a
green status. The hash audit permits files up to 16 MiB (1 GiB total),
so it can authenticate inputs too large for the 1 MiB translation gate.
Audit the final snapshot, not an incomplete download.

Use the identical cohort, runner, store and optional alias map for candidate
comparisons. One origin is one denominator unit even if unavailable, unsafe,
too large, missing dependencies, or lacking a usable entry. `--verify-inputs`
reports blocked inputs and exits nonzero if any are blocked. A full sweep
still records those rows, with `declaredLaws:null` (unknown, **not zero**)
and unattempted stages. An invalid cohort, duplicate hash or conflicting
alias is a protocol error, not 385 package failures.

Input is a JSON array in frozen order. Example from the list:

```json
[{"hash":"0x00ea07e5784260b3d4790e23a83ee685","name":"bend-kit-parse","version":"0.2.0.1","entry":"parse.bend","laws":0,"ts":1796996526224}]
```

`hash` is the Hub content address. `name` and `version` may both be null;
`ts` is the registry time in milliseconds. `laws` is registry inventory
only: a zero does not suppress real declarations and a nonzero value cannot
create a proof. Optional `manifestSha256` pins the full manifest digest.
Optional `kernel`, `lawsPath` and `proofPath` select unchanged `.bend`
files anywhere within that package; a null laws/proof path disables that
role. An invalid explicit selection never falls back to a friendlier program.
For these 385 rows, 144 have positive registry law counts. Of the 175
nonempty explicit paths, three are nested; **213 without a flat entry**
does not mean 213 absent entries. In the 385 official file inventories,
100 have exact `LAWS.bend` at the package root, 101 if matching that
root filename case-insensitively, and 102 have an exact `LAWS.bend`
somewhere in the tree. None of these counts is a proof rate or an
instruction to reinterpret a case variant or unrelated nested law file.

* Use `kernel`, otherwise the nonempty registry `entry`. For a blank entry,
  try the sole directly imported local module in root `LAWS.bend`, then
  `main.bend`, `lib.bend`, `kernel.bend`, `package.bend`, then the first
  ordinary `.bend` path in byte order (not a law/proof filename).
* When not specified, try sibling then root `LAWS.bend`; only pass a
  distinct original file whose import graph reaches the chosen kernel.
  Use the same rule for `PROOF.bend` relative to the selected laws.
  The row records exact roles, the selection rules, and all verified
  manifest hashes. No source is rewritten or supplemented.
* Stage the exact official `https://hub.bend-lang.com/<hash>/manifest`
  bytes at `$STORE/<hash>/.manifest`, plus the exact source bytes at their
  relative paths. The raw manifest SHA-256 must match the `0x` prefix;
  each file used must match its full SHA-256. No unlisted host file is
  passed to the compiler. Root programs do not need unrelated assets.
* Hash imports need staged dependencies. `--aliases FILE` optionally adds a
  frozen JSON map of public `name@version` strings to `0x…` hashes.
  Named origin rows already pin their own version. The *whole* imported
  package, including passive README/license files, must be present to
  satisfy b2r's own package hash check. The harness never substitutes a
  newer version, supplies fake files, uses host aliases or downloads.
* No package scripts or native bodies run. Bound each job to 150 manifest
  files per object, 150 reachable modules, 32 objects, 1 MiB per file and
  16 MiB input bytes. Each package gets a fresh private `BEND_LIB` and
  scratch directory, discarded before the next job. Per-stage wall/RSS
  budgets and trust conditions are in the table below.
* In **package mode**, `--proof` is used only by the strict source-proof
  check. Translation and read-back emit the separate law statements with
  `--laws-module --allow-unproved-laws` independently of a failed or absent
  source proof. AnTT still requires concrete emitted laws and a successful
  `prove --kernel --laws` with both source checks. Rattle is not run.

## Earlier module census and regression controls

The [manifest](bendhub-corpus.json) pins two public BendHub package objects, not
the current version of any name. The root is the package whose own README
identifies it as `bend-mathlib@0.8.2.0`. Its `perm.bend` imports the second
object, `bendlib-kernel-list`, by hash. The official object manifest is served at
`https://hub.bend-lang.com/<id>/manifest`. Each line is `SHA256 SPACE filename LF`
in filename order; each file is at `https://hub.bend-lang.com/<id>/<filename>`.
The full manifest SHA-256 and every file SHA-256 are pinned, not just the
128-bit prefix in the public URL. The survey does not resolve aliases, fetch,
install, or execute anything from a package.

**Three separate denominators, fixed before translation:**

* **Hub modules:** every `.bend` file in both packages, including aggregators,
  generic definitions and files with no separate laws: 12 + 1 = 13. One
  unchanged module is the kernel of each job. The unit is *not* a package.
* **Hub law pairs:** additionally try every original file declaring laws
  that imports exactly one non-Base module and that import is local. Pass the
  imported file as `--kernel`, the importing file as `--laws`. This yields
  two pairs (`order.bend`, `u32.bend`), both with `nat.bend`. No invented
  wrapper, law or proof. These are **not** 2 extra independent observations.
* **Controls:** three public b2r examples from the recorded commit: separate
  source proof (`transfer`), law headers without source proofs (`laws`), and
  a kernel supplied without a laws file (`brackets`). These never contribute
  to either Hub rate.

This is a census within one public root's pinned dependency closure. The root
was available offline; it is a proof library, not a random draw from all of
BendHub. The historical [December 24 survey](verification.md#packages-from-bendhub)
used one newest version per project, excluded C/JS and four large projects, and
tried **385 packages**. Its **199 translated, 81 read back, and 144 Rattle
proofs** are historical counts only. We did not recover its exact list of
name/version/hash/entrypoint tuples. Do not subtract these rates, pool the
three groups, or extrapolate a rate for the 385.

### Reproduce the module/control run

Use a trusted b2r checkout with Bun 1.4.4, the installed lock-verified Bend
compiler, Git (including the control commit), and macOS or Linux. For AnTT,
use the trusted build already installed by this project's pinned setup. The
survey never runs setup. Put the two unmodified, complete public package
directories in `STORE` (or use `~/.bend/lib`); no `names/` aliases are used.
You can reconstruct each directory from the immutable `manifest` and filename
URLs above. The tool checks both the exact directory inventory and every byte
before it starts any candidate process. A missing file, symlink, extra file
or changed hash aborts the run rather than changing the denominator.

```sh
bun scripts/bendhub.ts --help
bun scripts/bendhub.ts --verify-inputs --store "$STORE"
bun scripts/bendhub.ts --out "$OUT" --store "$STORE" --expect-revision 1a7fcc7
```

`OUT` must not exist; its parent must exist. To compare another committed
implementation, run the **same** script and corpus in that checkout, replacing
`1a7fcc7` with its SHA. `--expect-revision` checks the actual implementation
files, not just the version string. Controls come from their original Git
blobs, even if that candidate changes the examples. Compare the corpus and
tool SHA-256s in `meta.json` before comparing the rows.

| Stage | A pass requires | Per row |
| --- | --- | ---: |
| Translation | Real `b2r --structural` emits at least one runtime definition with the expected compiler lock. An empty emission is separate. | 20 s |
| All read-back | The same CLI also succeeds with `--read-back`, on matching target files and manifest metadata; nonempty equations, all confirmed, all emitted laws accounted for, zero outside/unread. | 30 s |
| Core-only | A complete read-back explicitly attributes **every function and law** to core. Missing attribution and fallback to the reader have their own statuses. | same read-back; no extra run |
| Source proof | Strict lock-verified Bend loader checks the original sources (with the original `PROOF.bend` if supplied), without permitting open laws. Each declared `law` must have a checked body in the intended namespace. Runs even when translation fails. | 20 s |
| AnTT law proof | After translation with a distinct laws file, `b2r prove DIR --kernel K --laws L --json --no-cache --native-ext nat --memory-limit 512MiB` exits 0; both source checks, clean trust and a nonempty, exact set of proved emitted laws. | 45 s |
| Rattle contracts | **Not run.** Neither emitting `.rt` nor proving an AnTT law checks an x86-64 executable's contracts. | 0 s |

`--laws-module` requests all supplied laws; without a separate proof file,
translation passes `--allow-unproved-laws` **only to emit the statements**.
That flag is never passed to the source-proof worker and earns no proof
credit. Primary module jobs do not invent a distinct laws file for inline
laws; their strict source proof is measurable even when `b2r prove --laws`
is inapplicable. A successful spec check, a missing prover and `0/0` are
never law proofs. Law totals count named `law` declarations, not arbitrary
propositions encoded as typed `def`s. Pair and module totals can overlap.

The harness copies only authenticated `.bend` and package metadata to a
private scratch directory. The closed imports may use Base, pinned sibling
files or an included package hash, never names, absolute paths, native
bodies, package scripts or `@unsafe`. It type-checks and translates source; it
does not run Bend `main`, foreign effects, a generated binary, or any
package build command. The CLI uses its real pinned compiler and AnTT
libraries. The preinstalled Bun and AnTT binaries remain trusted tools;
the AnTT binary hash is recorded, not asserted to follow from source hashes.

One job at a time. Each stage runs in a new POSIX process group with its
own wall clock, 256 KiB combined captured output, and a **sampled** aggregate
RSS limit of 1 GiB (every 200 ms; short peaks can escape sampling). A limit
kills that group, including descendants, not the next job. Tool/cache
overrides and credentials are not inherited; the Hub resolver is disabled.
`calls.jsonl` records argv, bounded stdout/stderr, exit/signal, duration and
peak sampled RSS for each invocation. `$BUN`, `$REPO`, `$WORK` and `$CACHE`
in those records replace workstation paths. `rows.jsonl` is flushed per row;
`summary.json` only exists after the final row. For each group and stage it
gives passed, attempted, total and statuses. Core's attempted denominator
is the complete read-backs that could be attributed; report its numerator
against **all** group rows as well. AnTT's credited law count only includes
passing complete rows; see its individual JSON reports for partial results.

The two raw manifest hashes normally **differ**: `--read-back` adds
`roundtrip/*.bend` entries to `generated_files`. Both inventories are checked
against actual file bytes (up to 256 files and 32 MiB per crate). For the
target comparison, only these additional read-back entries are set aside;
all other manifest fields and every target digest must still match. The
raw manifest hashes and read-back receipt hashes remain in each successful row.

### Module/control baseline, 0.3.0, 2026-12-26

`1a7fcc71feb09e35c5906f7fab708d0363d8df65`, Bun 1.4.4, macOS arm64.
Counts below are **passed / attempted**. `—` means no attempt, not a
failed proof. The header gives the full denominator for each cohort.

| Stage | Hub modules (13) | Supplementary law pairs (2) | Controls (3) |
| --- | ---: | ---: | ---: |
| Translated | 2/13 | 0/2 | 3/3 |
| Complete read-back | 2/2 | — | 3/3 |
| Core-only read-back | 1/2 | — | 3/3 |
| Strict Bend source proof, whole law set | 3/9 | 0/2 | 1/2 |
| Source-checked AnTT proof, whole emitted law set | — | — | 2/2 |
| Rattle contracts | — | — | — |

Against **all 13 modules**, translation and complete read-back are each
2/13 (15.4%); core-only is 1/13 (7.7%). `bool.bend` confirms four equations
in core. In the dependency's `list.bend`, the reader confirms eight
equations for three functions; none of those functions is attributed to
core. Of 11 translation rejections, eight report the same upstream Bend
check at `div_mod_eq` in `nat.bend`; the other three are translator refusals
(`equal.bend`, `maybe.bend`, `perm.bend`). No time or memory limit fired.

Bend checked 112 of 851 declared laws in fully passing primary modules
(76 in `bool`, 6 in `equal`, 30 in `maybe`). This is whole-file credit,
not 739 individually refuted laws. Both supplementary pairs were rejected
before emitting their 77 law headers. **No independent Hub AnTT rate was
measured.** Among controls, AnTT proved all six emitted laws against their
sources, including five open *in Bend*. Transfer is the one control with
a verified source proof. No Rattle verdict was requested or inferred.

Two fresh runs produced identical [metadata](bendhub-0.3.0/meta.json),
[row hashes and outcomes](bendhub-0.3.0/rows.jsonl), and
[counts](bendhub-0.3.0/summary.json). The [39 invocation records](bendhub-0.3.0/calls.jsonl)
include the negative diagnostics and both complete AnTT JSON reports. Times
and sampled RSS are observations, not expected constants. Diagnostic
excerpts from the two Hub packages retain their [upstream license](bendhub-0.3.0/UPSTREAM-LICENSE).
