# Runtime closures and checked callbacks

After the normal pinned Bend setup, run:

```sh
bash scripts/closures.sh --rust
```

To inspect a library instead of the example binary, omit `--wire`:

```sh
bun src/cli.ts --closures --compiler-lock bend-compiler.lock.json \
  --kernel examples/closures/kernel.bend --crate-name closures --out out/closures
```

Add `--wire examples/closures/wire.rt` for a binary. Repeat the same command
with `--check` to compare generated files. Use a fresh directory for each
variant. The [kernel](../examples/closures/kernel.bend) and
[wire](../examples/closures/wire.rt) show the two different calling conventions.

## A Bend function value

```python
def choose(flag: Bool, left: Bool, right: Bool) -> Bool -> Bool:
  Bool.pick(Bool -> Bool, flag, x => Bool.and(left, x), Bool.or(right))
```

`choose` consumes three arguments and **returns a value**. Its caller can
store that value, move it through another function or choose between two
values before applying either. The ordinary frontend specializes callbacks.
`--closures` instead uses the checked declaration's arity and the remaining
arrow type to construct a first-order IR:

* Each arrow has its own move-only enum. Each lambda, function reference
  or partial application contributes a tag. Lambda payloads store only free
  variables, identified by lexical binding rather than spelling. A partial
  application stores its already evaluated arguments.
* The dispatcher consumes the enum and an argument. It matches the tag,
  binds its payload and executes that site's body. For example, `freeze`
  captures both a `Nat → Bool` value and a number in a `Bool → Bool` value.
  Its arm calls the other dispatcher.
* The normal backend emits `src/kernel.rt`, a `Model` per enum, the
  corresponding AnTT data and eliminations in `specs/Lib.antt`, and
  `ensures def_eq` contracts. The manifest lists dispatchers, tags and
  payload types. Site numbers are local to a build, not a stable ABI.

Bend checks usage before conversion. Arrow values cannot be bound as
unrestricted parameters or lets. The generated environments have neither
`Copy` nor `Clone`. The guarantee is about using a value, not secrecy:
the caller can construct a fresh value with the same scalar data.

## A host function pointer

An `external_NAME` definition declares a boundary, not an ordinary
function callable from the kernel. It must accept one leading affine
`A → B` and one or more scalar parameters, then return exactly `f(request)`.
`request` can be a nontrivial expression. Supply both checked predicates:

```python
def requires_clip(x: Bool) -> Bool:
  x

def ensures_clip(x: Bool, y: Nat) -> Bool:
  Bool.and(x, Nat.is_le(y, 10n))

def external_clip(f: Bool -> Nat, x: Bool) -> Nat:
  f(Bool.not(x))
```

This emits `callbacks::external_clip(callback: fn(bool) -> u64, p1: bool)
-> Option<u64>`. The contract applies to the **actual request**, here `!p1`.
For `p1 = true` the pointer is never called. For `p1 = false`, returning
3 yields `Some(3)`, returning 10 yields `Some(10)` and returning 11 yields
`None`. No substitute implementation computes the callback's answer.

1. The Rattle kernel computes the request and evaluates `requires_NAME`.
2. The generated Rust-dialect adapter in `src/callbacks.rt` returns `None`
   on failure. Otherwise it invokes the supplied safe Rust function
   pointer exactly once, synchronously.
3. The Rattle result gate returns `Some(observed)` only when both predicates
   hold for the request and the actual observation. Otherwise it returns
   `None`. The AnTT specification defines this same conditional result.

This is enforcement on every call, not certification of a foreign function
on all inputs. The adapter and handwritten wire are unconfined. The host
must trust the callback to return normally and accept its side effects.
There is no assertion of purity, panic recovery, termination, C ABI support
or a Rattle proof about arbitrary pointer code. Checking the result cannot
undo an effect. A missing or mistyped predicate, a non-tail callback use,
an escaping pointer or an internal call to the boundary is rejected.

## Supported subset and tests

Use one checked kernel importing Base, with local snake_case definitions.
`external_`, `requires_`, `ensures_` and `b2r_` are reserved prefixes.
Use `Bool`, `Nat` (represented by `u64`) and affine arrows over these
types. Host pointer inputs and outputs are scalar only. The mode accepts
Boolean literals, natural literals, `Bool.and/or/not/pick`, `Nat.is_eq`,
`Nat.is_lt/le/gt/ge`, explicit two-arm Boolean matches, lets, calls and
contextually typed lambdas. A bare lambda without a known arrow type is
rejected. Unbounded arithmetic, erased or dependent signatures, user
data types, recursive environments and cyclic dispatch are outside this
mode. Each emitted arrow needs a concrete site. There is no separate
laws/proofs input or scalar translation validation in this mode.

`--rust` compares the optimized native projection to the pinned Bend
runtime, including two coexisting environments, reversed consumption
order, a captured closure and valid and invalid pointer results. A
callback that would panic detects failure to check the precondition first.
Compile-fail cases check the source use restriction, typed move-only ABI,
contracts and unsupported shapes. Rust projection removes proof syntax;
it does **not** verify AnTT or Rattle.

On a [bootstrapped Linux proof host](BOOTSTRAP.md#rattle-verification),
run `bash scripts/closures.sh --rattle`. This calls `scripts/prove.sh`
and compares the verdict binary's output to the same Bend oracle. A
successful verdict concerns the confined kernel against the generated
specifications, not the unconfined adapter or correctness of the translator.
