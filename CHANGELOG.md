# Changelog

## 0.2.0 (2026-12-26)

WebAssembly and WebGPU. With `--wasm`, bend2rattle now writes a WebAssembly module that a web
page, Node or Bun can import, with types for TypeScript. Calls that Bend marks with `!` can run on
a GPU through WebGPU, or fall back to WebAssembly with the reason when they cannot.

```sh
rustup target add wasm32-unknown-unknown
bend2rattle --structural --wasm --kernel kernel.bend --crate-name example --out example
```

For the 778 small libraries, 767 write the exact same bytes as 0.1.0, none are lost, and 11 change
because of the fixes below (5 rename user types colliding with Rust's prelude such as `Vec` and
`Box`, 5 escape user names starting with `b2r_` — one overlaps with `Box`, 1 fixes `Bool.pick`
returning a function, and 1 binds a zero-argument call once). For the programs of Bend's repository
compared locally (1,370 translated on both), 1,336 write the same bytes, none are lost, and 34
change (29 rename types or constructors colliding with Rust prelude or support names, and 5 bind
zero-argument or array-producing calls once).

### Fixed since 0.1.0

* **Shared-array literal `match` ran every branch.** In programs with `Array.fork` or `@unsafe`
  aliased arrays, matching on number, character, or string literals (or a lazy `if` over shared
  arrays) evaluated every arm before picking the result, producing wrong answers in both
  `specs/Lib.antt` and `src/kernel.rt`. Only programs with shared arrays and a literal `match` (or
  lazy `if` such as `Nat.divmod` over shared arrays) were affected; `--read-back` already refused
  shared arrays.
* **Zero-argument array producers and literals were duplicated.** Binding a zero-argument function
  that allocates an array (such as `+a = fresh()`), an `ALeaf`/`ANode` constructor, or a curried
  array argument and using it more than once created distinct arrays instead of sharing one, in both
  `specs/Lib.antt` and `src/kernel.rt`. Only `@unsafe` programs that aliased such a binding (or
  bound a non-constant zero-argument call expecting it to run once) were affected; `--read-back`
  already refused `@unsafe` shared arrays.
* **`Bool.pick` returning a function and unused higher-order call arguments over shared arrays.**
  Applying `Bool.pick(A -> B, c, f, g)(arg)` duplicated `arg` and ran both branches, and an unused
  argument to an inlined higher-order function could drop its shared-array effect. Only shared-array
  programs using `Bool.pick` on functions or unused higher-order call arguments were affected. (In
  0.2.0, the GPU backend also now evaluates `Bool.pick` strictly left-to-right and keeps user names
  disjoint from WGSL and glue internals.)
* **User names colliding with internal Rust bindings.** User variables named `s` or `v` inside
  boot-mode `String.append`/`List.append`/list operations, or user names starting with `b2r_` or
  `rt_list_`, could shadow translator-generated bindings. Only programs with those exact variable or
  definition names were affected.
* **User types colliding with Rust prelude, primitive, or support names.** User types named `Vec`,
  `Box`, `Option`, `Result`, `usize`, `std`, `Model`, or other Rust prelude/primitive/support names
  could collide with Rust's standard library or support types in generated Rust (and broke `--wasm`
  flat-array compilation in 0.2.0). Any program defining a type with one of those names now gets a
  disambiguated target name (such as `Vec2`, `Box2`, `OwnString`) or is rejected in boot mode.
For all 778 small libraries (5,185 generated files) and all 1,372 translated programs of Bend's
repository, the Rattle code, specifications and proofs that `--structural` writes have **not
changed** (1,370 of 1,372 write the exact same bytes, and the other 2 change only
`bend2rattle.manifest.json` to drop an internal ` runtime` suffix), so everything that Rattle
proved for 0.1.0 still counts. Outside those crates, this release fixes edge cases in
`--read-back`, default mode, and the CLI listed below.

### What works

* **WebAssembly (`--wasm`).** Writes `index.js`, `index.d.ts`, `index.wasm`, `host.js`, and the
  Rust sources behind them. Values look as in the module that Bend itself writes, flat arrays are
  held as one block of memory, and tail self-calls compile as loops so deep tail recursion does not
  grow the call stack. We compare 24,571 answers across the 778 small modules with Bend (586
  through `index.js`, 192 printed from inside). See
  [WebAssembly](https://github.com/audreyt/bend2rattle/blob/v0.2.0/docs/wasm.md).
* **WebGPU (`gpu` and `onGpu`).** Runs what Bend marks with `!` as a WGSL compute kernel, and falls
  back to WebAssembly with a reason when a call does not fit: no WebGPU, a lost device or one that
  does not answer in time, recursive types or functions, a `Nat` above 2^32-1, a race on a shared array, a buffer or stack limit, or
  `F32` without `approximate: true`. Buffers grow up to `maxBuffer` (default 512 MiB, clamped to
  the adapter), kernels remember sizes they needed, flat parameters past 255 words are packed into
  an array, join nodes are reused across sequential solo rounds, and a freshly started browser that
  says once that there is no adapter is asked again. Multiple generated modules imported into the
  same page share one WebGPU device and release buffers that later runs do not need.
* **Long runs give the GPU back.** A kernel that needs longer puts each lane aside after a bounded
  number of steps and goes on in the next dispatch, with the same answer. The number follows the
  speed of the card and aims below a quarter of a second for one dispatch. If the GPU stops
  answering, the call ends in WebAssembly with the reason, and the next call opens a fresh device.
  `onGpu({ signal })` cancels a call. See
  [Long runs and timeouts](https://github.com/audreyt/bend2rattle/blob/v0.2.0/docs/wasm.md#long-runs-and-timeouts).
* **Normal `F32` rounding with `approximate: true`.** Normal numbers (`|x| >= 2^-126`) round to
  nearest even as Bend does across `+`, `-`, `*`, `/`, `sqrt`, `neg`, `abs`, `floor`, `ceil`,
  `trunc`, comparisons and integer conversions, and `0.0 / subnormal` returns signed `0.0` rather
  than `NaN`. Each kernel checks at run time whether `fma` rounds once; where it does not (as on
  SwiftShader on x86-64), `/` and `sqrt` use the integer remainder path for every input. Measured
  with 0 differences across all 16,777,216 normal `sqrt` mantissas, all 8,388,608 normal `1 / x`
  reciprocals, and millions of random and closest-to-midpoint `/` pairs on NVIDIA RTX 5090 and
  SwiftShader on x86-64.
* **Tested on real GPUs and SwiftShader.** Verified on Apple M5 Max (macOS Metal), NVIDIA GB10
  (ARM64 Linux Vulkan), NVIDIA RTX 5090 (x86-64 Linux Vulkan) and SwiftShader (x86-64 Linux CPU):
  all 68 programs in Bend's repository with `!` (21 on GPU, 3 on GPU with `approximate: true`, 37
  in WebAssembly, 7 not compared, 0 different), and 49 benchmark sizes across 11 modules on one
  page on the RTX 5090 (49 on GPU, 0 different). See
  [What was measured where](https://github.com/audreyt/bend2rattle/blob/v0.2.0/docs/wasm.md#what-was-measured-where).

### Fixed since 0.1.0

* **False `--read-back` refusals and missing dispatchers for shared arrays.** In `--structural`
  mode, five valid shapes could fail: (1) programs with closures or mutual recursion that used
  `U32` or `F32` helpers wrote names ending in ` runtime` into `bend2rattle.manifest.json`, causing
  `--read-back` to stop with `misnamed specification ... runtime`; (2) passing a guarded expression
  such as `U32.max(a, b)` into `U32.div`, `U32.mod`, `U32.shln`, `U32.shrn`, or `F32.atan2` caused
  `--read-back` to refuse the guard as too strong (`asks for more than the function needs`);
  (3) combining `Array.fork` with `IO.spawn` or stored closures omitted the public `start_*` or
  `apply_*` dispatcher from `src/kernel.rt`, so a Rust host failed to compile against it; (4) a
  `#` comment or trailing spaces behind a `for` binder in `LAWS.bend` caused `--read-back` to fail
  parsing the generated proof file; and (5) importing the kernel module under a name other than `K`
  in `LAWS.bend` (such as `import ./kernel.bend as Prog`) caused `--read-back` to fail with
  `expected : Empty`. This concerned you only if `--read-back` printed one of those refusals or
  your Rust host failed to find `start_*`/`apply_*`; it never let a wrong translation pass.
* **Broken Rust, missing specs, colliding names, and panicking `Nat.sub` in default mode.** Without
  `--structural`, some accepted programs printed `EMITTED` yet wrote Rust or AnTT that failed to
  compile or computed the wrong answer: functions returning borrowed `String`, `Maybe<String>` or
  `List<String>` lacked lifetime parameters on arguments (`rustc` error `E0621`); `List<String>` or
  `Maybe<String>` signatures referenced `specs.deref_strs` or `specs.opt_str_now` without defining
  them in `specs/Lib.antt`; two constructor fields or `let` bindings that normalized to the same
  snake_case name (such as `aB` and `a_b`) either failed to compile (`E0124`/`E0416`) or silently
  shadowed each other; combining `List.last` or `List.contains` with owned string or list
  operations failed to compile (`E0308`); and `Nat.sub(0, x)` emitted `-` instead of
  `saturating_sub`, panicking on underflow at run time. Default mode now fixes the first four,
  saturates `Nat.sub`, and refuses the unsupported `List.last`/`List.contains` combination with a
  pointer to `--structural`. This concerned you only if you translated without `--structural`;
  check `src/kernel.rt` for bare `-` on `u64` or duplicate snake_case bindings, and re-translate.
* **README example, CLI guidance, stale output files, and `plainRust`.** Copying the front-page
  `transfer` snippet from `README.md` failed because it omitted `import Base`; running
  `bend2rattle` with no arguments or `-h` errored instead of showing usage; omitting `--crate-name`
  silently used `press_gen` instead of deriving a name from `--kernel`; `--closures` and
  `--dependent` either blamed `--validate-scalars` when given `--laws` with `--allow-unproved-laws`
  or silently ignored `--laws` with `--proof`; re-emitting into an existing `--out` directory left
  stale generated files such as `src/laws.rt` behind; and `plainRust` left column-0
  `ghost { ... };` blocks and multiline contract clauses unstripped. All seven are fixed, and
  CLI/loader errors now state what to do next. Each run now lists the files it wrote (and their
  digests) in `bend2rattle.manifest.json`, commits atomically with rollback on error, removes only
  unmodified stale generated files (never user files, directories, or symlinks), keeps modified
  stale files with a `KEPT` notice, and refuses to overwrite user-edited or non-generated files.
  This concerned you if you re-emitted into an existing output directory (check for leftover files
  such as `src/laws.rt` or `roundtrip/`), omitted `--crate-name` (check `bend2rattle.manifest.json`
  for `press_gen`), or passed `--laws` with `--closures` or `--dependent`.

### Before you rely on it

* **No proof covers the WebAssembly or WebGPU code.** Rattle proves things about x86-64 code;
  `index.wasm` is compiled by `rustc` without contracts, and the WGSL kernels are tested against
  WebAssembly and Bend rather than proved.
* **Subnormals flush to zero with `approximate: true`.** WGSL allows GPUs to flush subnormal
  inputs and results (`0 < |x| < 2^-126`) to zero, and Metal, NVIDIA and SwiftShader on x86-64 do.
  Omit `approximate: true` when bit-exact subnormals or strict IEEE 754 on untested drivers are
  required. Elementary `F32` functions such as `F32.sin` stay in WebAssembly.
* **AMD, Intel and phones were not tried.** Only Apple M5 Max, NVIDIA GB10, NVIDIA RTX 5090 and
  SwiftShader have been tested.
* **A loop inside a loop does not pause.** Only the outermost loop of a function and its recursion
  can stop halfway. A call that stays in one inner loop for seconds holds the GPU for as long; when
  it takes longer than the watchdog allows, the call ends in WebAssembly.
* **`--wasm` needs `rustc` with `wasm32-unknown-unknown`.** Everything else stays as in 0.1.0:
  Bun 1.4.4 or later, Bash, and Bend 2.0.41.

### Fixed since 0.1.0

* **Laws with a comment, space, or CRLF on the header were silently skipped by `--read-back`.**
  A `LAWS.bend` header such as `law foo: # note`, `law foo :`, or CRLF line endings was translated
  into `src/laws.rt` while `--read-back` checked zero laws and exited 0. `--read-back` now counts
  laws directly from Bend's own parsed book and rejects any missing or unchecked law, and also
  checks single-quoted `BUILD.bazel` names and unlisted laws in `src/laws.rt`. If a 0.1.0 run
  reported fewer `laws=` than `LAWS.bend` declared, re-check the crate with 0.2.0.
* **`F32` bit packing/unpacking (`F32{w}` / `case F32{w}:`) lost NaN payloads while `--read-back` confirmed them.**
  Because Rattle canonicalizes every NaN to `0x7fc00000` while Bend distinguishes NaN payloads,
  translating `F32{w}` from arbitrary bits or extracting `w` from `F32{w}` made a false `Bool` law
  provable in Rattle/AnTT and confirmed by `--read-back`. `--read-back` now reports `outside` for
  any `F32` bit-level pack/unpack that can construct or observe a NaN payload (and for any law that
  depends on it), while keeping pure `F32` re-wraps such as `F32.min` and `F32.round` confirmed.
  Check whether your 0.1.0 kernel matches on `F32{w}` or builds `F32{w}` from a `Word(32n)`.
* **`F32.bits` was assumed exact in the core and reader, allowing a false law about all `F32` to pass `--read-back`.**
  Because the target maps every NaN to `0x7fc00000` while Bend's `F32.bits` returns each NaN's
  payload, a `Bool` law such as "every NaN has bits `0x7fc00000`" was provable in AnTT and
  confirmed in `core` by `--read-back` even though Bend refutes it on `0x7fc00001`. `#bits` has
  been removed from `checker/core/f32.bend`, and `--read-back` now reports `outside` whenever a
  function or law uses `F32.bits`. Check whether your 0.1.0 kernel or `LAWS.bend` calls `F32.bits`.
* **Default-mode law contracts could capture function parameters or local binders.**
  Without `--structural`, an extra law quantifier, duplicate law binder, `let`/`match` binder, or
  executable witness parameter that shared a name with a function parameter could shadow it and
  collapse distinct variables (turning a false premise such as `a != b` into `a != a`), and a call
  under a shadowing `let`/`match` could be replaced by `result`. Default-mode law lowering now
  alpha-renames binders away from function parameters, `result`, and live environment identifiers,
  and never lifts a call whose arguments reference locally shadowed variables. Check any 0.1.0
  default-mode `ensures` clause where a law binder shared a name with a function parameter.
* **Guard checking allowed dead-`let` overflow, constant-overflowing `ltb`, and duplicate `_fits_here` guards.**
  A forged `specs/Lib.antt` could make `requires fits` identically `false` (and thus every Rust
  return value vacuously provable) via an unused `let` overflow, a constant-overflowing `ltb` such
  as `4294967296 * 4294967296 < 2^64`, or a decoy `f_fits_here` shadowing `f_fits = false`.
  `checker/core/guards.bend` ignores dead `let` bindings and hands guarded functions with dead
  `let` bindings to the fallback reader, where `checker/guards.ts` and `checker/dead_guards.ts`
  allow an unused `let` to justify a guard only when Bend proves by `{==}` that the Bend program
  computes that exact operation on those exact operands in that branch; guards also require every
  `ltb` operand to be plausibly below `2^64` with numerals below `2^64`, reject duplicate guards
  per function, and verify every open guard is proved unreachable. This only affects forged or
  hand-edited `specs/Lib.antt` files; unmodified 0.1.0 crates are unaffected.
* **Word-width checking in `checker/core/ranges.bend` could unify sentinel widths (`?`, `""`, `*`).**
  `rg_chosen` did not exclude sentinel width bases when rewriting an `elim` scrutinee to `0` or
  `p + 1`, so an unknown width `"?"` (such as `0 * 0`) could retype a `Word(1n)` value as
  `Word(0n)` inside Bend's proof core; similarly, `rg_wide_both` widened `None` (`*`) with a
  concrete or unknown width back to `*`. `wd_swap` and `rg_chosen` now rewrite only real variable
  names, `wd_add`/`wd_tail` reject sentinel bases, `wd_fits` enforces asymmetric width subtyping,
  and `rg_wide_both` computes the proper join. This only affects forged proof/spec files;
  unmodified 0.1.0 crates are unaffected.
* **`checker/contracts.ts` ignored Rust parameter, return, and ADT field types.**
  Narrowing a Rust function parameter or ADT field (for example `u8` instead of `u32`, or `u32`
  instead of `u64` for `Nat`) still satisfied Rattle's `Model` and passed `--read-back` with
  `core=1` while dropping part of the Bend input domain. `checker/contracts.ts` and
  `checker/catalog.ts` now parse every Rust parameter, return, struct field, and enum variant type
  in `src/kernel.rt` and verify exact agreement with both `specs/Lib.antt` and Bend's types. This
  only affects hand-edited or forged `src/kernel.rt` files; unmodified 0.1.0 crates are unaffected.
* **Inline `//` comments and `{ }` in `src/laws.rt` could bypass `laws_core`.**
  `extractRtBlocks` previously stripped only full-line `//` comments and required `{}` with no
  space, so a commented-out law on a non-empty line plus a tautology ending in `{ }` passed
  `core_laws=1` while Rattle saw only the tautology. `extractRtBlocks` now uses the exact same
  Rust lexer (`stripRustCode`) as `checker/contracts.ts`, accepts whitespace inside `{ }`, and
  checks exact normalized body parity against `contracts.ts`. This only affects hand-edited or
  forged `src/laws.rt` files; unmodified 0.1.0 crates are unaffected.
* **Import alias spoofing and comment/blank-line truncation in `LAWS.bend` could bypass `laws_core`.**
  `laws_core` previously assumed alias `K` always meant the kernel and stopped scanning a law at
  any column-0 `#` comment or blank line without checking its parsed law against Bend's actual
  `L.<name>` declaration, so `import ./other.bend as K` or a `#` comment before `& ...` could pass
  `core_laws=1` for a false or weakened law. `extractBendLawBlocks` no longer truncates across
  comments or blank lines, and `checkLawsCore` now checks every `core` law directly against Bend's
  own `L.<name>` declaration via `source.agree`. Check any 0.1.0 `LAWS.bend` that imported another
  file as `K` or put a column-0 comment or blank line inside a law.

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
