# Python 3.9 execution target

Run these commands from a checkout after `b2r setup`. Use `bun src/cli.ts`
in place of `b2r` to test the current checkout.

```sh
b2r --structural --python --read-back --require-core \
  --kernel examples/reserve/finance.bend --out out/reserve
cd out/reserve/python
python3 -B -c 'from kernel import after_month; print(after_month(120, 80, 40))'
cd ../../..
b2r receipt --python --require-core --kernel examples/reserve/finance.bend --out out/reserve
```

The answer is `80`. Copy `python/kernel.py` alone to the application. It uses
Python's standard library, not Bun, Rust, a native extension or a subprocess.
Python isn't needed for generation. The file is generated from structural
IR, never from examples or expected answers. Use positional arguments.
`FUNCTIONS` maps runtime names to callables, including dotted names and
Python keywords. Public ASCII identifiers also have module aliases when
they don't conflict with a module binding. Uncalled generic templates do
not become runtime definitions.

## What runs

* `Bool` requires an exact Python `bool`. `Nat` and `U32` require exact
  `int` values, not Booleans. Negative and oversized inputs are errors.
* `Nat` uses the native Bend range `[0, 2**48)`, checks intermediate
  addition and multiplication, and saturates subtraction at zero. Only use
  division and remainder with nonzero divisors for `Nat`.
* `U32` arithmetic wraps at 32 bits; shifts by 32 or more return zero.
  Word division by zero returns zero; word remainder by zero returns the dividend.
* `Char` is an integer Unicode scalar. `String` is a Python `str` without
  surrogate code points. Structural `SNil` and `SCon` keep their Bend
  semantics, including character-by-character recursion.
* Local bindings, ordinary calls, strict selection, conditional branches,
  Boolean and successor matches are supported. Calls use Python's stack;
  deep recursion (including long strings) can hit its recursion limit.
  Evaluation is sequential; parallel scheduling is not reproduced.
* Unsupported runtime definitions refuse the **whole** Python output before
  staging files. These include `F32`, arbitrary ADTs, lists, shared cells
  and IO. The command does not interpret a supplied host wire as Python.

## How to test it

With pinned AnTT, a host C compiler, Rust and its `wasm32-unknown-unknown`
standard library available:

```sh
B2R_PYTHON=python3.9 b2r verify examples/reserve/finance.bend \
  --proof antt --require-core --clients examples/reserve/proofs \
  --mutations examples/reserve/mutants --compare native,wasm,rust,python --release

b2r verify examples/python/kernel.bend --proof antt --require-core \
  --compare native,wasm,rust,python --compare-harness examples/python/probe.bend \
  --mutations examples/python --release
```

The three original executors remain mandatory for comparison. Adding
`python` runs the fresh module with `B2R_PYTHON` (one executable, default
`python3`) using `-I -S -B`. The driver receives arguments, never the expected
answers. A missing interpreter, one older than 3.9, an error, an omitted row
or an answer of the wrong type or value fails verification. The comparison
wire supports `Nat`, `Bool` and `U32` here. The second example checks Unicode
via two Boolean probes; a harness cannot make unsupported IR translatable.

Look for `python` and `pythonBackend` on each result and `python/kernel.py`
in `translation.files` or `comparison.harness.files`. Replayed mutation
witnesses also use all requested targets. The cache key includes the Python
executable when requested. `--check` and `receipt --python` compare the
module byte for byte but do not execute it. Bend read-back and AnTT concern
the checked definitions, **not** this printer, the Python runtime or binary
equivalence. Keep `binaryEquivalence: "not-proved"` distinct from the case results.
