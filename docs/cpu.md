# CPU pools for Python and JavaScript/Wasm

Use a **batch** for many independent rows. Use **call** for one expensive
function that has an explicit parallel binding in Bend. Ordinary calls and
ordinary imports still run without starting a worker. This is execution of a
generated kernel, not `b2r batch`, which runs independent compilations.

```sh
b2r --structural --kernel examples/cpu/kernel.bend --python --wasm --out out/cpu
```

The example does a data-dependent mix of a U32 word `n` times. The two
branches of `both` share `n`, not their results. The last step subtracts the
second result from three times the first, so order matters.

```python
def both(+n: U32, x: U32, y: U32) -> U32:
  a b = work(n, x) work(n, y)
  combine(a, b)
```

## Python 3.9+

Save this as `out/cpu/python/run.py` next to `kernel.py`, then run
`python3 out/cpu/python/run.py`. The workers load the generated file,
not your main script. No NumPy, native extension or Bun is required.

```python
# not Bend: call the emitted Python module from an application.
import kernel as k

if __name__ == '__main__':
    steps, seeds = [256] * 4096, list(range(4096))
    with k.create_pool() as pool:
        rows = pool.batch['work'](steps, seeds)
        answer = pool.call['both'](100000, 7, 3)
    assert rows == k.BATCH['work'](steps, seeds)
    assert answer == k.both(100000, 7, 3)
    print(k.FORKS, answer)
```

`BATCH` is local. Call with one list or tuple per argument, of equal
length. Results are a new list in input order. The [Python scalar rules](python.md)
still apply, including the 48-bit `Nat` range. `create_pool(4)` requests
four processes; `create_pool(min_rows=64)` keeps the automatic worker limit
but changes the minimum chunk size. Context exit closes the pool. Reuse it
across calls to amortize startup.

Each worker is a fresh CPython interpreter (isolated mode, no site packages),
not a thread running the kernel under the parent GIL. The parent uses
threads only to move whole chunks over private pipes. Workers need a
trusted, unchanged `.py` file on disk and a usable interpreter. Use
`BATCH` when running from memory. Workers read the source, not a cached
`.pyc`. A mismatch between the generated build identifiers of the parent
and a worker fails the job. This detects mixed builds, not malicious edits. Automatic mode reads available CPUs,
affinity where supported and the Linux cgroup v2 quota at
`/sys/fs/cgroup/cpu.max` when present. A single lane runs locally.

A kernel exception names the zero-based input row. The same pool can
run the next batch. If a worker dies during a job, that job fails; the
pool can start fresh processes on the next submission. `close()` waits
for work on the pipes from another thread and joins the workers.
The reserved API names take precedence over module aliases; the original
functions remain in `FUNCTIONS`.

## JavaScript/Wasm

Save this as `run.mjs` in the checkout and run `bun run.mjs`, or use a
module script on a server that serves the generated `wasm/` directory.
For Node, use `node run.mjs` with `"type": "module"` in the nearest
`package.json` so the generated `.js` files are ES modules.

```js
// not Bend: call the emitted WebAssembly module from JavaScript.
import k, { batch } from './out/cpu/wasm/index.js';
import { createAutoPool, forks } from './out/cpu/wasm/pool.js';

const steps = new Uint32Array(4096).fill(256);
const seeds = Uint32Array.from(steps, (_, i) => i);
const pool = createAutoPool();
try {
  const rows = await pool.batch.work(steps, seeds);
  const answer = await pool.call.both(100000, 7, 3);
  const expected = batch.work(steps, seeds);
  if (rows.length !== expected.length || !rows.every((x, i) => x === expected[i]) ||
      answer !== k.both(100000, 7, 3)) throw new Error('unexpected result');
  console.log(forks, answer);
} finally {
  pool.close();
}
```

`batch` is synchronous. Pool operations return promises. The pool copies
[typed columns](wasm.md#scalar-calls-and-batches) before transferring them,
so they remain usable. No `SharedArrayBuffer` or cross-origin isolation is
needed. `createAutoPool({maxWorkers: 4, minRows: 64})` limits concurrency
and sets the minimum chunk size. `createPool(4)` retains the explicit
worker API, including one worker for a one-row batch.

Automatic mode uses the host's reported CPU count. Without a core count it
uses `maxWorkers` or one. On Node with `process.getBuiltinModule` (22.3+ or 20.16+),
it uses `node:worker_threads` if there is no Web `Worker`. Without either
interface or if construction fails before dispatch, it runs locally. A worker
failure **after** dispatch rejects pending jobs and closes the pool. It
does not silently rerun a job. A kernel trap rejects the job, not the pool.
`close()` rejects outstanding work; call it even on failure. If several
columns contain invalid values, different splits can report different
invalid columns. Check the exception class, not the message.

A deeply recursive Wasm call that is not a loop can exhaust the native
stack. Stack budgets and engine optimizations can differ between a worker
and the main thread: the same input may finish on one and trap on the other.
Prefer a tail-recursive loop for unbounded depth; do not rely on a particular
recursion limit or automatic retries.

## What runs in parallel

* The batch table lists the eligible entries: calls with at least one
  argument, no currying or proof slots and only `U32`, `Bool`, `F32` or `Nat` arguments and result.
  Programs with a GPU `!` do not expose these pools. A batch is partitioned
  by row, not by estimated time. Its workers never create subpools.
* An automatic pool uses at most eight workers and defaults to 1,024 rows
  **per worker**. Fewer than 2,048 rows therefore stay local by default.
  Empty batches start no workers. Explicit sizes are 1 to 256 and default
  to a minimum of one row. The threshold applies to batches only.
* `call` has the same keys as the batch table. Only names in `FORKS`
  (Python) or `forks` (JS) can split a single call. The shared compiler
  looks for an outer parallel binding of independent, direct scalar calls
  followed by a named join. The branches take the original parameters;
  the join takes parameters and/or branch results. This path only uses
  `U32` and `Bool`: no host float conversion or change to an intermediate
  `Nat` range. Each worker runs its branch normally, including recursion.
  The caller joins the answers in source order. There is no recursive
  worker creation, speculative execution or splitting a dependency chain.
  Calls not in this list run locally.

Use `bun run bench:cpu` to measure **your** crossover point. It checks each
answer and emits JSON lines for local, 1, 2, 4, 8 and automatic runs. Each
mode starts a new interpreter. The first batch includes startup; the single
call reuses the pool. `rows_s` measures three warm trials. Compare modes on
the **same host**: the Wasm benchmark does more mixing per row. In a quiet,
dedicated Linux cgroup v2, `cpu_s / wall_s` estimates average cores in use;
`anon_bytes` samples anonymous memory of the whole group, not peak RSS.
Cheap arithmetic can be faster without workers.

## Assurance

The [Bend policy](../src/policy/cpu/kernel.bend) supplies worker limits,
thresholds, lane counts and cuts to both hosts. `bun scripts/build-policy.ts
--check` checks the pinned proofs and both generated fragments.
`bun run verify:lean` checks [five Lean Std theorems](../src/policy/cpu/Partition.lean)
over fresh generated definitions. For a nonempty batch with a positive budget and grain, the
partition covers every row exactly once, adjacent cuts increase, and sizes
differ by at most one. For fewer than 2^40 rows and at most 256 lanes,
`rows * i` fits in 48 bits. To check both source proofs with read-back, the AnTT proofs, the
mutations and the four execution targets:

```sh
bun run verify:cpu  # prints a fresh receipt path for each check
```

The policy proofs are not proofs of the planner, worker startup, scheduling
by the OS, transport, compiler equivalence, speedup or machine code.
`bun run verify:wasm` exercises real workers and the generated public APIs;
`bun run verify:local` also checks the Python pool and compiler analysis.
