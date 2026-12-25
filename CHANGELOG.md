# Changelog

## Unreleased

* **WebAssembly.** `--wasm` also writes a module that a web page, Node or Bun can import, with types for
  TypeScript. Values look as in the module that Bend itself writes. It needs `rustc`. No proof covers this
  code. We compare 24,571 answers with Bend. See
  [WebAssembly](https://github.com/audreyt/bend2rattle/blob/main/docs/wasm.md).
* **WebGPU.** In that module, `gpu` has the same functions with promises, and runs what Bend marks with
  `!` on a GPU. The answer is that of WebAssembly, or the call falls back to it and says why. `F32` needs
  `approximate: true`. See [On a GPU](https://github.com/audreyt/bend2rattle/blob/main/docs/wasm.md#on-a-gpu).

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
