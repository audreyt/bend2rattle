# Check a local AnTT project with Mathlib

Use `b2r mathlib` on macOS or Linux when your proofs already form an AnTT
project. It checks **all modules of your project and the dependencies they
reach**, not every file in Mathlib. It does not install anything, change your
project, or use AnTT's proof cache. `prove` and `prove --proof` still run
their separate, axiom-free checks.

With the `bend2rattle` package installed (or replace `b2r` with `bun src/cli.ts` in a checkout):

```sh
b2r mathlib ./proofs --mathlib ./lib/mathlib \
  --crate ./crates/ledger --kernel ./ledger.bend \
  --crate ./crates/tally --kernel ./tally.bend \
  --native-ext nat --json
```

Use the paths and trust lists for **your** project. Paths on the command
line start at the working directory. Supply at least one `--crate`. Each
`--kernel` belongs to the preceding crate. After it, you can give either
`--laws FILE` or `--source-laws FILE` for that crate, never both.

## What must already be on disk

* The AnTT installation for `antt.lock.json`, and the pinned Bend compiler
  if you pass `--kernel`. This command uses the same local resolver as
  `prove`. It verifies the locked files and reports the executable path,
  SHA-256 and lock revision. You trust the local executable and its build:
  the lock does not authenticate the binary.
* A project with `antt-project.json` and one `src/` tree, including
  `src/Lib.antt`. List every module in the module tree. Do not put
  symlinks in this source tree.
* A prepared local Mathlib project and any other dependencies, including
  the libraries imported by your generated specs. The `mathlib` mount must
  resolve to the directory given by `--mathlib`. The check must reach
  modules under that library's source root. No Mathlib release or other
  local mount is authenticated by this command. Review their paths and
  contents yourself.
* Each translated crate must have `bend2rattle.manifest.json` and
  `specs/Lib.antt`. Mount the crate directory under its manifest
  `crate_name`. In the crate's own `antt-project.json`, use that name and
  `"src": "specs"` with the dependency mounts needed by the translation.
  A separate copy of the spec under `src/` does not count.

For the example above, these are entries in `proofs/antt-project.json`.
Keep the other mounts the libraries need. Mount paths are relative to the
file that declares them.

```json
{
  "name": "accounts",
  "mounts": {
    "mathlib": "../lib/mathlib",
    "ledger": "../crates/ledger",
    "tally": "../crates/tally"
  },
  "native-extensions": ["nat"]
}
```

## Choose the Bend source check for each crate

Without `--kernel`, AnTT checks the mounted spec as written. With
`--kernel FILE`, the command checks the recorded input hashes and compares
`specs/Lib.antt` byte for byte with a fresh structural translation.

If a definition used by your project comes from `LAWS.bend`, supply that
file too. For example:

```sh
bun src/cli.ts mathlib ./proofs --mathlib ./lib/mathlib \
  --crate ./crates/tally --kernel ./tally.bend --source-laws ./LAWS.bend \
  --native-ext nat --json
```

* `--source-laws` checks both source files against the manifest and uses
  both to rebuild the spec. It does **not** check `proofs/Lib.antt` or
  prove the laws. The project can pass even if a law is false. In JSON,
  the crate has a `sourceLaws` path, `standaloneLaws: null` and
  `standaloneLawsChecked: false`.
* `--laws` also requires the separate, uncached `prove` check, including
  the proofs in `proofs/Lib.antt` and their statements against the Bend
  laws. On success, `standaloneLaws` gives the path to the Bend laws,
  `standaloneLawsChecked` is true and `sourceLaws` is null. A failure
  stops the command. It never retries with a different mode.

Neither option checks a Bend `PROOF` file or compares the project's own
theorems with the Bend laws. Both still require the AnTT project to pass.
The `prove` command has no `--source-laws` option.

## Read the result

The two trust lists default to empty. `--allow-axioms` and `--native-ext`
must match the project's lists exactly, even for unused entries. They
approve the configuration; they do not enable extra features. For example,
only if you accept these assumptions and these are your project's lists:

```sh
bun src/cli.ts mathlib ./proofs --mathlib ./lib/mathlib --crate ./crates/ledger \
  --allow-axioms Prim.Axiom.ac,Prim.Axiom.lem,coded.Choice.eps \
  --native-ext nat,char,string --memory-limit 12GiB --json
```

`allowedAxioms` is the permission list. `usedAxioms` is what AnTT says the
project declares or rests on. `reachedAxioms` also covers the modules it
imports. `nativeExtensions` lists enabled native code; `nativeAnswers` and
`nativeUsed` describe the kernel items answered and the literals and
operations involved. You trust those computations. An accepted result with
axioms is conditional on them.

The command runs `antt report --no-cache PROJECT/src` without interfaces
or permission for holes. It checks the process exit and JSON verdict,
accounts for the project files, module counts and admitted declarations,
and checks each module, including dependencies. An omitted file, skipped
check, hole, rejection, unapproved assumption or missing spec import fails
the run. A zero-declaration index module is fine; an empty project is not.
AnTT's default limits apply unless you set `--memory-limit` per task.
The directory report has a 30-minute timeout.

* **Imports:** AnTT must report each supplied crate's actual
  `specs/Lib.antt` among the reached modules. This includes indirect
  imports. It does not show that any particular theorem mentions a
  particular function.
* **Project statements:** AnTT checks what the project says now. It
  cannot detect that a different, valid claim replaced one you meant.
  After reviewing the statements, save `projectSha256` separately. Pass
  `--expect-sha256 HEX` on later runs to reject changes to the project
  configuration or any `.antt` source under `src/`, including proof edits.
  This fingerprint does not cover dependencies. Each supplied spec has
  its own digest. Keep inputs stable during the check.

Exit 0 means the checks passed. Exit 1 means a refusal or other failure,
2 means incorrect command arguments, and 3 means the AnTT directory
check was interrupted or could not decide. With `--json`, read the result
on stdout and errors on stderr. Always check the exit code. None of these
checks proves anything about Rust, WebAssembly or machine code.
