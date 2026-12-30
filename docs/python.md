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
Python's standard library. Only the optional [CPU pool](cpu.md) starts child processes.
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
  Wasm's JavaScript host can handle larger safe integers. Only compare the
  targets within their common range. An unused let does not run; if a let
  is used in one branch, it runs before the choice.
* `U32` arithmetic wraps at 32 bits; shifts by 32 or more return zero.
  Word division by zero returns zero; word remainder by zero returns the dividend.
* `F32` takes an exact Python `float` (not an `int`). The module rounds
  inputs and operation results to binary32, preserves the sign of zero and
  canonicalizes NaN to `0x7fc00000`. Elementary functions use the platform
  math library; a last bit can differ across systems.
* `Char` inputs are integer Unicode scalars. `String` inputs are Python
  `str` values without surrogate code points. Inside a Bend function,
  `Char.from_u32(x)` retains every bit, even inside a string. A non-scalar
  becomes `0xfffd` (U+FFFD) only when returned as `Char` or part of a
  `String`, matching the output of the Wasm host.
* For a record, sum, tuple, list or tree use a `dict` with `'$'` set to the
  constructor tag and one key for each field. The tags and field names match
  the [Wasm JavaScript API](wasm.md); a `Char` **field** is still an integer
  in Python. Arguments erased by the compiler take no slot. A proof that
  still occurs as data is `None`.
* An `Array` is a Python `list` of 1, 2, 4, 8, … elements. This is distinct
  from a Bend `List`, whose constructors are `Nil` and `Con`. Shared writes
  through `Array.fork` are visible inside the call. Inputs are not modified;
  mutable results are fresh copies. A tree with unequal array halves cannot
  be returned as a flat list. An array result must have fewer than `2**32`
  elements.

For example, from the checkout:

```sh
b2r --structural --python --kernel examples/python/kernel.bend --out out/entries
cd out/entries/python
python3 -B - <<'PY'
# not Bend: call the exported function from a Python application.
from kernel import first, through_text
xs = {'$': 'Con', 'head': {'$': 'Missing'}, 'tail':
      {'$': 'Con', 'head': {'$': 'Value', 'number': 7}, 'tail': {'$': 'Nil'}}}
assert first(xs, 99) == 7
assert first({'$': 'Nil'}, 99) == 99
assert through_text(0xd800) == 0xd800
PY
cd ../../..
```

The module rejects cycles, unknown tags, missing or extra fields, incorrect
scalar types and out-of-range inputs. For a shared input subtree, budget
space for each copy in the result. The converter walks the data iteratively.
The emitter uses loops for tail calls and an explicit stack for recursive
calls that have to wait for another result. More than `2**20` waiting calls
raise `RecursionError`. It does not change Python's recursion limit. Long
computations can still take a long time or run out of memory.

The default calls are sequential. Eligible scalar kernels also expose
`BATCH`, `create_pool` and `FORKS` for [multicore CPU execution](cpu.md).
The module does not provide a GPU, a Wasm
instance, or a Python implementation of an IO wire. IO programs, host handles
and modules with no callable definition fail before files are staged.
Specialized callbacks and dependent values can be used inside a kernel.
Calling an external function argument lowers to an IO request: this rejects
**the entire module**, even if another entry is pure. This differs from
storing a function as data without invoking it.
Functions that still require a function, a dependent type or a private cell
store at the boundary are not callable from Python. When this happens,
`UNAVAILABLE` maps their names to the reasons. Check `FUNCTIONS` to see
what the module exports.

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
wire accepts `Nat`, `Bool`, `U32` and [F32 bit objects](typed-comparison.md).
For other types, use a scalar harness. The second example tests Unicode and
a list of tagged values, including a missing entry, zero and the largest
native `Nat`, raw character codes inside strings and a dead let chain
whose product would overflow. A harness cannot make unsupported IR translatable.

Look for `python` and `pythonBackend` on each result and `python/kernel.py`
in `translation.files` or `comparison.harness.files`. Replayed mutation
witnesses also use all requested targets. The cache key includes the Python
executable when requested. `--check` and `receipt --python` compare the
module byte for byte but do not execute it. Bend read-back and AnTT concern
the checked definitions, **not** this printer, the Python runtime or binary
equivalence. Keep `binaryEquivalence: "not-proved"` distinct from the case results.

## Differential tests

From a checkout, `bun run verify:python` runs the negative controls and the
full differential inventory. To test just two entries:

```sh
bun scripts/differential.ts --python Char.from_u32 Array.swap.lo
```

The inventory uses the same structural inputs and JavaScript export check
as the Wasm tests. It calls both the emitted Python module and the compiled
Wasm module through JavaScript. It also compares against Bend's own JavaScript
output. Where Bend cannot compile an open array, the Bend checker checks
concrete equalities for the returned values. For a rejected result it must
confirm that the tree has unequal halves and cannot be flattened. Missing
modules, wrong values, timeouts, unchecked cases and unknown probe names
fail the command. Exclusions and checked refusals have separate counts.

See the [test record](verification.md#python-structural-cpu-interface) for
counts and exclusions. The six laws in `examples/python` concern the Bend
definitions; the comparison also exercises the generated artifacts. For
example, `ignore_unused_chain` states a constant result for every input. The
probe passes `2**24` so evaluating its unused square would overflow and fail.
This is not a proof of equivalence for Python or Wasm binaries.
