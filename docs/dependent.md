# Checked dependent boundaries

`--dependent` lowers a closed Bend kernel to first-order Rattle and an
executable AnTT model. Unlike a precondition on a function that assumes a
valid caller, the generated functions return `None` for invalid data.
For example, `lookup(2, &[5, 8], 1)` returns `Some(8)`. Both
`lookup(3, &[5, 8], 1)` and `lookup(2, &[5, 8], 2)` return `None`.

After the pinned compiler is available, run from the repository root:

```sh
bun run check
bash scripts/dependent.sh --rust
```

The script prints its artifact directory. To generate a library instead
of a test binary, omit `--wire`:

```sh
bun src/cli.ts --dependent --compiler-lock bend-compiler.lock.json \
  --kernel examples/dependent/kernel.bend --crate-name dependent --out out/dependent
```

Repeat the command with `--check` to compare the generated files. Inspect
`src/kernel.rt`, `specs/Lib.antt`, `proofs/Invariants.antt` (when recursive),
`dependent.json` (source domains, quantities, erased and specialized
definitions), and `bend2rattle.manifest.json` in the output directory.

## Open implementations

Add `--implementation lookup` to that command to generate
`src/callbacks.rt`. A source name, not a renamed target symbol, selects
the function. The example's signature in the Rust dialect is:

```rust
pub fn checked_lookup(
    implementation: fn(u64, &[u64], u64) -> u64,
    n: u64, xs: &[u64], i: u64,
) -> Option<u64>
```

It evaluates the reference first. On `None` it returns without invoking
the pointer. Otherwise it runs the implementation once and requires
exact agreement. Inputs may be booleans, naturals and slices of these
scalars. Results must be scalar. The caller supplies the pointer; the
compiler does not inspect its body. This is a runtime refinement check
at an unconfined boundary, not a proof about arbitrary foreign code.

The [wire](../examples/dependent/wire.rt) covers a correct implementation,
an incorrect implementation and one that panics if called on bad inputs.
Use `--implementation lookup` when compiling this wire.

## What crosses the boundary

The [example kernel](../examples/dependent/kernel.bend) defines
`Vector<n>` as a list and evidence that its length equals `n`, and
`Fin<n>` as a natural and evidence that it is strictly below `n`.
The compiler instantiates the checked constructor telescope with the
family parameters and earlier fields. It does not recognize those family,
constructor or field names specially. The same mechanism handles Base
`Sigma` and `Exists` (`&x: A -> B`).

| Example | Generated behavior |
| --- | --- |
| `lookup`, `offset` | Check length and bound, call recursive `seek`, propagate rejection. `via` specializes a dependent function argument to `lookup`. |
| `implicit` | Erase `-n`. Recover the index from an explicit equation between the visible list's length and that variable. Use the recovered length for the `Fin` check. |
| `prepend`, `transport` | Erase rewrite evidence and its motive. Check the input equations and validate the returned vector at the new index. |
| `certify`, `refined`, `bump` | Drop proof payloads, not their predicates. A pair with only one computational field has that field's representation. |
| `witness`, `unpack` | Keep both computational fields of `&m: Nat -> Fin<m>` in `DepNatNat`. Validate the second against the first, including on input from Rust. |
| `same` | Check the premise and conclusion on the supplied naturals. `Some(true)` means those checks succeeded; it is not a proof object. |
| `keep`, `truth`, `erase` | Specialize a family `@-m: Nat -> Kind(a)`, a dependent lambda and polymorphic identity. Drop an unused erased argument. The Bend checker enforces affine and reusable binders before lowering. |

`emitDependent(bundle, crateName, wire?)` consumes the result of
`loadVerifiedBendBundle`. The optional wire is source text. It uses
`def.e` for checked bodies and `term_lower` on signatures and constructor
types. Applications and lets retain lexical environments. Concrete calls
remain calls, with `None` propagated to the enclosing function. The
ordinary Rattle emitter consumes the resulting IR, so the predicates and
result checks occur in both the code and its `ensures def_eq` model.

## Verification and limits

The script compares the pinned Bend JavaScript runtime, independent
expected results, and the native Rust projection on all 127 lists over
`{3, 17}` through length six and every valid index. The fixture also
checks empty vectors, inconsistent lengths, out-of-range indices, invalid
pairs, unequal transport endpoints and overflow. It checks 8,341 output
values. Three separate inputs fail Bend checking: a wrong length, a
bound violation and repeated affine use. A fourth checks in Bend but
cannot be compiled: `Fin<n>` alone does not determine an erased `n`.
A temporary mutation changes `Nat.is_lt` to `Nat.is_le` in the source
predicate. The mutated kernel still checks and compiles; the independent
native boundary test must exit with code 41.

* This is a representation-preserving subset, not a general dependent
  type checker. Runtime data are `Nat`, `Bool`, scalar lists and
  single-constructor families. Products with several surviving fields
  require scalar representations. There is no general recursive indexed
  sum, list of refined elements, or pair containing both a list and a
  live size. Structural recursion is limited to plain, first-argument
  list or natural matches supported by the shared emitter.
* Equalities are over `Nat` or `Bool` with lowerable endpoints. Predicate
  aliases and closed type applications may reduce at compile time.
  `Type`, `Data`, `Kind` and `Quant` are handled by the pinned checker
  and specialization, not mapped to a runtime universe or an AnTT
  universe hierarchy. No open callback ABI, arbitrary type-level pattern
  evaluation, or external `--laws` / `--proof` files are supported here.
* The arithmetic subset includes comparisons, successor, addition,
  truncated subtraction, min and max. The generated `u64` addition
  guards reject overflow; allocation and stack limits still apply.
  Specialization has a reduction budget; lets can duplicate pure work.
* `scripts/rust-view.ts` strips contracts before `rustc`. This checks
  runtime behavior, **not** the Rattle contracts, AnTT typing, termination
  of the target, or semantic preservation of the translation. No Rattle
  verdict is claimed. The generated proof scaffolding is not a certificate.
