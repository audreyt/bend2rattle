// not Bend: integration tests running b2r's emitted Python, real worker processes and signals.
import { afterAll, beforeAll, expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pythonCommand, pythonPath } from "./python.ts";
import { pythonBatch } from "./python_batch.ts";

const cli = join(import.meta.dir, "cli.ts");
const python = Bun.which(pythonCommand());
const posix = process.platform !== "win32";
const aliases = "\nfor _name, _function in FUNCTIONS.items():";

// Some public names shadow builtins or the batch ABI.
const program = (step: string) => `import Base

def len(n: Nat) -> Nat:
  Nat.add(n, ${step})

def list(b: Bool) -> Bool:
  Bool.not(b)

def range(x: U32, n: Nat) -> U32:
  U32.shln(x, n)

def str(n: Nat, m: Nat) -> Nat:
  Nat.mul(n, m)

def create_pool(n: Nat, m: Nat) -> Nat:
  Nat.sub(n, m)

def depth(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      Nat.add(1n, depth(p))

def mix(n: Nat, seed: U32) -> U32:
  match n:
    case 0n:
      seed
    case 1n+p:
      mix(p, U32.xor(U32.mul(seed, 1664525), 1013904223))

def watch(n: Nat, ms: Nat) -> Nat:
  Nat.add(n, ms)
`;
const names = ["len", "list", "range", "str", "create_pool", "depth", "mix", "watch"];

// Only the "watched" module has this. It replaces one kernel so that a test can
// see which process ran a row, hold it there, trap it or kill it.
const instrument = `
def _watch(p0, p1):
    import os, time
    time.sleep(p1 / 1000)
    if p0 == 7:
        os._exit(7)
    if p0 == 9:
        raise _b.OverflowError('trap after %d ms' % p1)
    return os.getpid()


FUNCTIONS['watch'] = _watch
`;

const prelude = `# not Bend: exercise the emitted Python batch ABI.
import importlib.util, os, sys, time

def load(path, name='kernel'):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def raises(kind, text, call, *args, **options):
    try:
        call(*args, **options)
    except Exception as error:
        assert type(error) is kind and text in str(error), (type(error), str(error), kind, text)
        return str(error)
    raise AssertionError((kind, text, args))

def pids(pool):
    return [worker.pid for worker in pool._workers]

real, watched, other = sys.argv[1:4]
`;

let dir = "";
let paths: string[] = [];

function run(cmd: string[], options: { cwd?: string; env?: Record<string, string | undefined> } = {}) {
  return Bun.spawnSync(cmd, { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 60_000, ...options });
}

function emit(name: string, step: string): string {
  const kernel = join(dir, `${name}.bend`);
  writeFileSync(kernel, program(step));
  const crate = join(dir, name);
  const result = run([process.execPath, cli, "--structural", "--python", "--kernel", kernel, "--out", crate]);
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  return readFileSync(join(crate, pythonPath), "utf8");
}

function joined(source: string, extra = ""): string {
  expect(source.split(aliases).length).toBe(2);
  return source.replace(aliases, () => extra + aliases);
}

function save(name: string, source: string): string {
  mkdirSync(join(dir, name), { recursive: true });
  const path = join(dir, name, "kernel.py");
  writeFileSync(path, source);
  return path;
}

let scripts = 0;
function script(body: string, options: Parameters<typeof run>[1] = {}, flags = ["-I", "-S", "-B"]) {
  const path = join(dir, `probe ${scripts++}.py`);
  writeFileSync(path, prelude + body);
  return run([python!, ...flags, path, ...paths], options);
}

function passes(body: string, options?: Parameters<typeof run>[1]) {
  const result = script(body, options);
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  // Workers inherit stderr. Nothing a caller did not ask for may appear there.
  expect(result.stderr.toString()).toBe("");
  return result.stdout.toString();
}

beforeAll(() => {
  dir = mkdtempSync(join(tmpdir(), "b2r python batch 臺灣 "));
  const source = emit("first", "1n");
  paths = [
    save("real", joined(source)), save("watched", joined(source, instrument)),
    save("other", joined(emit("second", "2n"))),
  ];
}, 60_000);
afterAll(() => rmSync(dir, { recursive: true, force: true }));

const check = test.if(Boolean(python));

test("the emitted text is a function of the ordered allowlist", () => {
  expect(pythonBatch(names)).toBe(pythonBatch([...names]));
  expect(pythonBatch(["b", "a'\"\\\n"])).toContain('_POOL_NAMES = (\n    "b",\n    "a\'\\"\\\\\\n",\n)\n');
  expect(pythonBatch([])).toContain("_POOL_NAMES = (\n)\n");
  expect(pythonBatch(names)).toMatch(/^# not Bend: /);
});

check("only private globals; every builtin goes through _b; no eval, exec or pickle", () => {
  passes(`
import dis
source = open(real, encoding='utf-8').read()
start = source.index('# not Bend: batch ABI')
code = compile(source[start:source.index('for _name, _function in FUNCTIONS')], 'batch', 'exec')
api = {'FUNCTIONS', 'BATCH', 'create_pool'}
seen = set()
def visit(code):
    for op in dis.get_instructions(code):
        if op.opname in ('LOAD_GLOBAL', 'LOAD_NAME', 'STORE_NAME', 'STORE_GLOBAL', 'DELETE_NAME'):
            if not (code.co_name == '_Pool' and op.opname == 'STORE_NAME'):
                seen.add(op.argval)
    assert not {'eval', 'exec', 'compile', 'pickle', '__import__'} & set(code.co_names), code.co_names
    for value in code.co_consts:
        if hasattr(value, 'co_code'):
            visit(value)
visit(code)
assert api <= seen, seen
assert all(name.startswith('_') or name in api for name in seen), seen
`);
}, 60_000);

check("isolated import starts and imports nothing; the kernel's own names keep their meaning", () => {
  passes(`
before = set(sys.modules)
k = load(real)
assert set(sys.modules) - before <= {'keyword', 'marshal'}, set(sys.modules) - before
assert k.len(4) == 5 and k.list(True) is False and k.range(1, 5) == 32 and k.str(6, 7) == 42
assert k.FUNCTIONS['create_pool'](5, 3) == 2      # The ABI keeps its public name.
assert list(k.BATCH) == ${JSON.stringify(names)}
assert k.BATCH['create_pool']([5, 1], (3, 2)) == [2, 0]
with k.create_pool(2) as pool:
    assert list(pool.batch) == list(k.BATCH)
    assert pool.batch['len']([1, 2, 3]) == [2, 3, 4]
    assert len(pids(pool)) == 2 and os.getpid() not in pids(pool)
raises(KeyError, 'cpu_lanes', lambda: k.BATCH['cpu_lanes'])
`);
}, 60_000);

check("serial, pool and scalar calls agree on answers, types, order and traps", () => {
  passes(`
import random
k = load(real)
pick = random.Random(20261231)
nat, word = lambda: pick.randrange(1 << 48), lambda: pick.randrange(1 << 32)
make = {'len': (nat,), 'list': (lambda: pick.random() < .5,), 'range': (word, lambda: pick.randrange(40)),
        'str': (lambda: pick.randrange(1 << 24), lambda: pick.randrange(1 << 24)), 'create_pool': (nat, nat),
        'mix': (lambda: pick.randrange(60), word)}
bad = [True, -1, 1 << 48, 1 << 200, 0.0, -0.0, float('nan'), float('inf'), 1]
trapped = 0
def outcome(call):
    try:
        return call()
    except Exception as error:
        return type(error), str(error)
def scalar(name, columns):
    answers = []
    for row, args in enumerate(zip(*columns)):
        try:
            answers.append(k.FUNCTIONS[name](*args))
        except Exception as error:
            return type(error), '%s: row %d: %s' % (name, row, error)
    return answers
for workers in (1, 2, 3, 5):
    with k.create_pool(workers) as pool:
        for rows in (0, 1, 2, 3, 4, 7, 64, 257):
            for name, kinds in make.items():
                for faults in (0, 0, 1, 3):
                    columns = [[kind() for _ in range(rows)] for kind in kinds]
                    for _ in range(faults if rows else 0):
                        pick.choice(columns)[pick.randrange(rows)] = pick.choice(bad)
                    columns = [pick.choice((list, tuple))(column) for column in columns]
                    copies = [column[:] for column in columns]
                    expected = scalar(name, columns)
                    trapped += type(expected) is tuple
                    for batch in (k.BATCH, pool.batch):
                        found = outcome(lambda: batch[name](*columns))
                        assert found == expected, (workers, rows, name, columns, found, expected)
                        if type(found) is list:
                            assert list(map(type, found)) == list(map(type, expected))
                    assert all(map(lambda a, b: type(a) is type(b) and list(map(id, a)) == list(map(id, b)), columns, copies))
        assert len(pids(pool)) == (workers if workers > 1 else 0)
assert trapped > 50, trapped
`);
}, 60_000);

check("shape and type errors reach neither a kernel nor a worker", () => {
  passes(`
import collections, enum
k = load(real)
class Sneaky(int):
    def __index__(self): raise AssertionError('called')
    __int__ = __reduce__ = __reduce_ex__ = __str__ = __repr__ = __index__
class Kind(type):
    def __eq__(self, other): raise AssertionError('compared')
    def __hash__(self): raise AssertionError('hashed')
class Column(list):
    def __iter__(self): raise AssertionError('iterated')
Level = enum.IntEnum('Level', 'low')
with k.create_pool(4) as pool:
    for batch in (k.BATCH, pool.batch):
        for columns in ([], [[1]], [[1]] * 3, [[]], [[], [], []]):
            raises(TypeError, 'str: expected 2 columns, got %d' % len(columns), batch['str'], *columns)
        raises(ValueError, 'str: columns[1] has 1 rows, expected 2', batch['str'], [1, 2], [1])
        raises(ValueError, 'str: columns[1] has 1 rows, expected 0', batch['str'], [], (1,))
        for column in (None, 1, 'ab', b'ab', {1: 2}, {1}, range(3), iter([1]), Column([1]),
                       collections.namedtuple('P', 'x')(1)):
            message = raises(TypeError, 'len: columns[0] must be a list or tuple, got ', batch['len'], column)
            assert message.endswith(type(column).__name__), message
        for value in (None, '1', b'1', 1j, [1], (1,), len, object(), Sneaky(1), Level.low, Kind('K', (), {})()):
            message = raises(TypeError, 'str: columns[1][2] must be a plain int, bool or float, got ',
                             batch['str'], [1, 2, 3], [1, 2, value])
            assert message.endswith(type(value).__name__), message
        raises(TypeError, 'keyword', batch['len'], n=[1])
        # The kernel owns each parameter's own type and range.
        raises(TypeError, 'len: row 2: expected Nat', batch['len'], [1, 2, True, 4])
        raises(TypeError, 'len: row 1: expected Nat', batch['len'], [1, 2.0])
        raises(TypeError, 'list: row 3: expected Bool', batch['list'], [True, True, False, 1])
        raises(OverflowError, 'range: row 0: U32 outside', batch['range'], [1 << 32, 1], [0, 0])
        assert batch['str']([], ()) == []
    assert len(pids(pool)) == 4
for workers, kind in ((0, ValueError), (-1, ValueError), (257, ValueError), (True, TypeError),
                      (2.0, TypeError), ('2', TypeError)):
    raises(kind, 'workers must be', k.create_pool, workers)
for rows, kind in ((0, ValueError), (1 << 48, ValueError), (True, TypeError), (1.0, TypeError)):
    raises(kind, 'min_rows must be', k.create_pool, 2, min_rows=rows)
raises(TypeError, 'positional', k.create_pool, 2, 1)
k.create_pool(256).close()
`);
}, 60_000);

check("workers never import __main__, a same-named module or a file that shadows the library", () => {
  const decoys = join(dir, "decoys");
  mkdirSync(decoys, { recursive: true });
  for (const name of ["kernel", "keyword", "marshal", "signal", "importlib", "builtins", "_b2r_worker", "enum"]) {
    writeFileSync(join(decoys, `${name}.py`), `raise SystemExit("decoy ${name}")\n`);
  }
  // No main guard: multiprocessing's own spawn would run this file again.
  const out = passes(`
import types
print('top')
sys.modules['kernel'] = types.ModuleType('kernel')
one, two = load(real), load(other)
assert one.__name__ == two.__name__ == 'kernel'
with one.create_pool(2) as a, two.create_pool(2) as b:
    for _ in range(3):
        assert a.batch['len'](list(range(9))) == list(range(1, 10))
        assert b.batch['len'](list(range(9))) == list(range(2, 11))
    assert len(set(pids(a) + pids(b))) == 4
os.chdir(os.path.dirname(real))
relative = load('kernel.py', 'relative')
os.chdir(os.path.dirname(os.path.dirname(real)))
with relative.create_pool(2) as pool:
    assert pool.batch['len']([1, 2]) == [2, 3]
`, { cwd: decoys, env: { ...process.env, PYTHONPATH: decoys } });
  expect(out.trim()).toBe("top");
}, 60_000);

check("code pasted into the kernel file cannot start pools recursively", () => {
  // The marker bounds this to a few processes should the guard ever fail.
  const path = save("pasted", `${readFileSync(paths[0]!, "utf8")}
_nest = _os.environ['B2R_NEST'] = _os.environ.get('B2R_NEST', '') + 'x'
_b.print('nest ' + _nest, file=_sys.stderr)
if _nest != 'xxxx':
    create_pool(2).batch['len']([1, 2])
`);
  const result = run([python!, "-I", "-S", "-B", path]);
  const stderr = result.stderr.toString();
  expect(result.exitCode, stderr).toBe(1);
  expect(stderr).toContain("RuntimeError: a pool worker cannot create a pool");
  expect(stderr).toContain("RuntimeError: pool worker exited with code 1");
  expect(stderr).toContain("nest xx");
  expect(stderr).not.toContain("nest xxx");
}, 60_000);

check("rows run at once in persistent processes that survive traps and are replaced after a crash", () => {
  passes(`
import threading
k = load(watched)
pool = k.create_pool(4)
watch = pool.batch['watch']
assert pids(pool) == []                                   # Lazy
assert watch([1], [0]) == [os.getpid()] and pids(pool) == []  # One lane is local
assert watch([], []) == [] and pids(pool) == []
found = watch([0] * 8, [150] * 8)
workers = pids(pool)
assert sorted(set(found)) == sorted(workers) and len(workers) == 4 and os.getpid() not in found
assert found[::2] == found[1::2]                          # Contiguous lanes
started = time.monotonic()
watch([0] * 8, [250] * 8)
elapsed = time.monotonic() - started
assert elapsed < 1.5, elapsed                             # 2 s in sequence
assert set(watch([0] * 2, [50] * 2)) < set(workers) and pids(pool) == workers
for _ in range(300):                                      # No thread outlives its batch
    pool.batch['len']([1, 2, 3, 4])
    assert threading.active_count() == 1
assert pids(pool) == workers

# The earliest row wins even if a later lane traps first.
for _ in range(3):
    raises(OverflowError, 'watch: row 1: trap after 200 ms', watch, [0, 9, 0, 0, 0, 9, 9, 0], [0, 200, 0, 0, 0, 0, 0, 0])
raises(TypeError, 'len: row 5: expected Nat', pool.batch['len'], [1, 2, 3, 4, 5, False])
assert pids(pool) == workers and set(watch([0] * 4, [100] * 4)) == set(workers)

raises(RuntimeError, 'pool worker exited with code 7', watch, [0, 0, 7, 0], [5000, 5000, 50, 5000])
assert pids(pool) == []
assert pool.batch['len'](range(8) and list(range(8))) == list(range(1, 9))
replaced = pids(pool)
assert not set(replaced) & set(workers)
victim = pool._workers[1]
victim.kill()
victim.wait()
assert pool.batch['len'](list(range(8))) == list(range(1, 9))
assert len(set(pids(pool)) & set(replaced)) == 3 and len(pids(pool)) == 4

processes = list(pool._workers)
for _ in range(3):
    pool.close()
assert pids(pool) == [] and all(p.returncode is not None and p.stdin.closed and p.stdout.closed for p in processes)
for call in (lambda: watch([1, 2], [0, 0]), lambda: watch([], []), lambda: pool._fork([]), pool.__enter__):
    raises(RuntimeError, 'closed', call)

class Stop(Exception): pass
try:
    with k.create_pool(2) as pool:
        pool.batch['len']([1, 2])
        processes = list(pool._workers)
        raise Stop
except Stop:
    pass
assert all(p.returncode is not None for p in processes)
k.create_pool(3).close()
`);
}, 60_000);

check("fork sends one request per task, balances them, keeps order and traps like the scalar call", () => {
  passes(`
k = load(watched)
with k.create_pool(2) as pool:
    fork = pool._fork
    assert fork([]) == [] and fork([('len', (4,))]) == [5] and pids(pool) == []
    assert fork([('len', (1,)), ('list', (True,)), ('range', (1, 31)), ('str', (6, 7))]) == [2, False, 1 << 31, 42]
    assert fork(tuple(('len', (i,)) for i in range(50))) == list(range(1, 51))
    found = fork([('watch', (0, 800))] + [('watch', (0, 5))] * 5)
    assert set(found) == set(pids(pool)) and len(set(found[1:])) == 1 and found[0] != found[1], found
    raises(OverflowError, 'trap after 100 ms', fork, [('watch', (0, 0)), ('watch', (9, 100)), ('watch', (9, 0)), ('watch', (7, 0))])
    assert raises(TypeError, '', fork, [('len', (1,)), ('len', (True,))]) == raises(TypeError, '', k.len, True)
    workers = pids(pool)
    assert len(workers) == 2
    for name in ('cpu_lanes', '_check', '', None, 3, [], print):
        raises(ValueError, 'not an approved pool function', fork, [('watch', (7, 0)), (name, (1,))])
    raises(TypeError, 'must be a tuple', fork, [('watch', (7, 0)), ('len', [1])])
    raises(TypeError, 'expected 1 columns, got 2', fork, [('watch', (7, 0)), ('len', (1, 2))])
    raises(TypeError, 'must be a plain int', fork, [('watch', (7, 0)), ('len', ('1',))])
    assert pids(pool) == workers                          # Checked before anything ran
with k.create_pool(1) as pool:                            # Local, and stops at the first trap
    raises(OverflowError, 'trap after 0 ms', pool._fork, [('watch', (9, 0)), ('watch', (7, 0))])
    assert pool._fork([('len', (i,)) for i in range(3)]) == [1, 2, 3] and pids(pool) == []
`);
}, 60_000);

check("large frames, caller threads, the recursion limit and float bits survive the pipes", () => {
  passes(`
import io, struct, threading
k = load(real)
rows = 120000                                             # Far beyond any pipe buffer
left, right = [(1 << 47) + i for i in range(rows)], list(range(rows))
with k.create_pool(3) as pool:
    assert pool.batch['create_pool'](left, right) == [1 << 47] * rows
    # Non-tail recursion uses the generated stack, not the interpreter stack.
    sys.setrecursionlimit(500)
    assert pool.batch['depth']([1, 2000, 3]) == k.BATCH['depth']([1, 2000, 3]) == [1, 2000, 3]
    workers, found = pids(pool), {}
    def caller(i):
        found[i] = [pool.batch['len'](list(range(i, i + 40))) for _ in range(20)]
    threads = [threading.Thread(target=caller, args=(i,)) for i in range(8)]
    for thread in threads: thread.start()
    for thread in threads: thread.join()
    assert found == {i: [list(range(i + 1, i + 41))] * 20 for i in range(8)} and pids(pool) == workers
bits = [0, 1 << 63, 1, 0x7ff0000000000000, 0x7ff8000000000000, 0xfff8000000000123, 0x3fb999999999999a]
frame = io.BytesIO()
k._pool_send(frame, tuple(struct.unpack('<d', struct.pack('<Q', b))[0] for b in bits))
frame.seek(0)
assert [struct.unpack('<Q', struct.pack('<d', x))[0] for x in k._pool_receive(frame)] == bits
for size in (0, 7, 8, len(frame.getvalue()) - 1):         # A dead peer, never a partial value
    assert k._pool_receive(io.BytesIO(frame.getvalue()[:size])) is None
`);
}, 60_000);

check("automatic pools stay small, follow affinity and keep short batches local", () => {
  passes(`
k = load(real)
with k.create_pool() as pool:
    assert 1 <= pool._capacity <= 8 and pool._min_rows == 1024
    assert pool.batch['len'](list(range(1024))) == list(range(1, 1025)) and pids(pool) == []
with k.create_pool(min_rows=2) as pool:
    assert pool._min_rows == 2
with k.create_pool(3) as pool:
    assert pool._capacity == 3 and pool._min_rows == 1
with k.create_pool(3, min_rows=10) as pool:
    assert pool.batch['len']([0] * 19) == [1] * 19 and pids(pool) == []
    assert pool.batch['len']([0] * 20) == [1] * 20 and len(pids(pool)) == 2
if hasattr(os, 'sched_setaffinity'):
    os.sched_setaffinity(0, [min(os.sched_getaffinity(0))])
    with k.create_pool() as pool:
        assert pool._capacity == 1
        assert pool.batch['len']([0] * 5000) == [1] * 5000 and pids(pool) == []
`);
}, 60_000);

check("a missing or changed kernel file stops the pool, not the serial batch", () => {
  const path = save("changed", readFileSync(paths[0]!, "utf8"));
  passes(`
path = ${JSON.stringify(path)}
k = load(path)
source = open(path, encoding='utf-8').read()
with k.create_pool(2) as pool:
    assert pool.batch['len']([1, 2]) == [2, 3]
    open(path, 'a', encoding='utf-8').write('\\n')
    assert pool.batch['len']([1, 2]) == [2, 3]            # Existing workers keep the original
with k.create_pool(2) as pool:
    raises(RuntimeError, 'changed after import', pool.batch['len'], [1, 2])
    os.remove(path)
    raises(RuntimeError, 'changed after import', pool.batch['len'], [1, 2])
assert k.BATCH['len']([1, 2]) == [2, 3]
space = {'__name__': 'memory'}
exec(compile(source, 'memory', 'exec'), space)
assert space['BATCH']['len']([1, 2]) == [2, 3]
with space['create_pool'](2) as pool:
    raises(RuntimeError, 'regular file', pool.batch['len'], [1, 2])
import multiprocessing.spawn
multiprocessing.spawn.set_executable('')
with load(real).create_pool(2) as pool:
    raises(RuntimeError, 'no Python interpreter', pool.batch['len'], [1, 2])
`);
}, 60_000);

check("no worker outlives its owner: exit without close, collection, abrupt death", () => {
  passes(`
import gc, subprocess
k = load(real)
pool = k.create_pool(2)
pool.batch['len']([1, 2])
processes = list(pool._workers)
del pool
gc.collect()
assert all(p.returncode is not None for p in processes)
child = '''
import importlib.util, os, sys
spec = importlib.util.spec_from_file_location('kernel', sys.argv[1])
k = importlib.util.module_from_spec(spec)
spec.loader.exec_module(k)
pool = k.create_pool(3)
print(pool.batch['len']([1, 2, 3]), flush=True)
'''
for ending in ('', 'raise SystemExit(0)', 'os._exit(0)'):
    # Workers hold this stderr pipe, so run() returns only once all have gone.
    done = subprocess.run([sys.executable, '-I', '-S', '-B', '-X', 'dev', '-c', child + ending, real],
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20)
    assert (done.returncode, done.stdout.split(), done.stderr) == (0, [b'[2,', b'3,', b'4]'], b''), done
`);
}, 60_000);

test.if(Boolean(python) && posix)("Ctrl-C, a closing signal handler and a forked copy neither hang nor leak", () => {
  passes(`
import signal
k = load(watched)
pool = k.create_pool(3)
watch = pool.batch['watch']
def interrupted(kind, number, handler, call):
    previous = signal.signal(number, handler)
    signal.setitimer(signal.ITIMER_REAL, 0.4)
    started = time.monotonic()
    processes = []
    try:
        call(processes)
    except kind as error:
        assert time.monotonic() - started < 10
        signal.signal(number, previous)
        return error
    raise AssertionError('not interrupted')
def slow(call):
    def start(processes):
        assert pool.batch['len']([1, 2, 3]) == [2, 3, 4]
        processes.extend(pool._workers)
        try:
            call()
        finally:
            assert len(processes) == 3 and all(p.returncode is not None for p in processes)
            assert pids(pool) == []
    return start
# A terminal sends SIGINT to the whole group, workers included.
def ctrl_c(*_):
    for pid in pids(pool):
        os.kill(pid, signal.SIGINT)
    os.kill(os.getpid(), signal.SIGINT)
for call in (lambda: watch([0] * 3, [30000] * 3), lambda: pool._fork([('watch', (0, 30000))] * 9)):
    interrupted(KeyboardInterrupt, signal.SIGALRM, ctrl_c, slow(call))
workers = watch([0] * 3, [50] * 3)
assert workers == pids(pool)                              # Usable again
for pid in workers:                                       # Ctrl-C belongs to the owner
    os.kill(pid, signal.SIGINT)
# Check a caller fork while the pool is idle. Even on 3.13 the OS may
# briefly list an exiting thread after join(); do not dispatch again
# between the signal observation window and fork, or mask any warnings.
time.sleep(0.3)
import threading
assert threading.active_count() == 1
pid = os.fork()
if not pid:
    code = 1
    try:
        raises(RuntimeError, 'another process', watch, [0, 0], [0, 0])
        pool.close()
        pool._stop()
        code = 0
    finally:
        os._exit(code)
assert os.waitpid(pid, 0)[1] == 0
assert watch([0] * 3, [50] * 3) == workers == pids(pool)  # Both SIGINT and the copy left them alone

nested = []
def handler(*_):
    try:
        watch([0, 0], [0, 0])
    except RuntimeError as error:
        nested.append(str(error))
    pool.close()
error = interrupted(RuntimeError, signal.SIGALRM, handler, slow(lambda: watch([0] * 3, [30000] * 3)))
assert 'pool worker exited' in str(error) and 'already running' in nested[0], (error, nested)
raises(RuntimeError, 'closed', watch, [0, 0], [0, 0])
pool.close()
`);
}, 60_000);

check("a failure starting the second lane leaves no workers and permits a retry", () => {
  passes(`
k = load(real)
start = k._pool_start
with k.create_pool(2) as pool:
    def fail_after_one():
        if pool._workers:
            raise OSError('no second worker')
        return start()
    k._pool_start = fail_after_one
    raises(OSError, 'no second worker', pool.batch['len'], [2, 7])
    assert pids(pool) == []
    k._pool_start = start
    assert pool.batch['len']([2, 7]) == [3, 8]
`);
}, 60_000);

check("real auto capacity obeys the checked Bend policy, including a cgroup v2 quota", () => {
  passes(`
k = load(real)
with k.create_pool() as pool:
    if os.path.exists('/sys/fs/cgroup/cpu.max'):
        with open('/sys/fs/cgroup/cpu.max') as f:
            quota, period = f.read().split()
        if quota != 'max':
            assert pool._capacity <= max(1, int(quota) // int(period)), pool._capacity
k._cpu_workers = lambda *args: 2
k._cpu_grain = lambda auto: 17 if auto else 4
with k.create_pool() as pool:
    assert pool._capacity == 2 and pool._min_rows == 17
with k.create_pool(3) as pool:
    assert pool._capacity == 3 and pool._min_rows == 4
`);
}, 60_000);

check("each first chunk has its own process even if one sender runs before all others", () => {
  passes(`
import threading
k = load(watched)
with k.create_pool(2) as pool:
    start = threading.Thread.start
    def skew(thread):
        start(thread)
        thread.join(timeout=1)
    try:
        threading.Thread.start = skew
        assert pool.batch['watch']([0, 0], [0, 0]) == pids(pool)
        assert pool._fork([('watch', (0, 0))] * 2) == pids(pool)
    finally:
        threading.Thread.start = start
`);
}, 60_000);

check("same-size rebuild in one second: workers ignore stale pyc and refuse a different parent build", () => {
  passes(`
from pathlib import Path
import py_compile, runpy, tempfile
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / 'kernel.py'
    def install(src):
        path.write_bytes(Path(src).read_bytes())
        os.utime(path, (1800000000, 1800000000))
    install(other)
    size = path.stat().st_size
    py_compile.compile(str(path), doraise=True, invalidation_mode=py_compile.PycInvalidationMode.TIMESTAMP)
    install(real)
    assert path.stat().st_size == size
    fresh = runpy.run_path(str(path))
    with fresh['create_pool'](2) as pool:
        assert pool.batch['len']([1, 2]) == fresh['BATCH']['len']([1, 2]) == [2, 3]
    stale = load(str(path))
    assert stale.len(1) == 3  # importlib accepted the stale bytecode
    with stale.create_pool(2) as pool:
        raises(RuntimeError, 'different kernel build', pool.batch['len'], [1, 2])
        assert not pids(pool)
`);
}, 60_000);
