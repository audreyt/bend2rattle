// not Bend: b2r's TypeScript backend prints Python host glue; lane policy stays in Bend.
// Text to join after FUNCTIONS and before the public aliases of python/kernel.py.
// It calls the generated _cpu_lanes(rows, capacity, min_rows) and
// _cpu_cut(rows, lanes, i), so it holds no scheduling arithmetic of its own.
// Aliases may later rebind any public name, hence `_b.` on every builtin.
const runtime = `
_POOL_MAX = 256
_POOL_PLAIN = _b.frozenset((_b.id(_b.int), _b.id(_b.bool), _b.id(_b.float)))
_POOL_ERRORS = {_kind.__name__: _kind for _kind in (
    _b.TypeError, _b.ValueError, _b.OverflowError, _b.ZeroDivisionError,
    _b.ArithmeticError, _b.RecursionError, _b.MemoryError, _b.RuntimeError)}


# Private protocol. A worker is a fresh isolated interpreter that loads this
# file by path under a private name. It never imports __main__, consults
# sys.path for the kernel, or receives code. Each frame on its stdin and stdout
# is an 8-byte little-endian size and that many bytes of marshal version 2:
#   request: (recursion limit, approved name, tuple of columns)
#   reply:   False for a different build, otherwise a list of answers, or (row, error class, message) at the first trap
# A batch sends one request per lane. A fork sends one request per task, as
# columns of one row. A worker has at most one request in flight; end of input
# stops it.
_POOL_BOOT = (
    "import signal, sys; signal.signal(signal.SIGINT, signal.SIG_IGN); "
    # -B disables writes only. Read source even on a same-size, same-second rebuild.
    "import runpy; m = runpy.run_path(sys.argv[1], run_name='_b2r_worker'); "
    "m['_pool_serve'](sys.argv[2])")


def _pool_stat(path):
    try:
        info = _os.stat(path)
    except (_b.OSError, _b.TypeError, _b.ValueError):
        return None
    return info.st_mtime_ns, info.st_size


# Resolved at import: the working directory or the file may change later.
_POOL_FILE = _b.globals().get('__file__')
if _POOL_FILE is not None:
    _POOL_FILE = _os.path.abspath(_POOL_FILE)
_POOL_STAT = _pool_stat(_POOL_FILE)


def _pool_send(stream, value):
    data = _marshal.dumps(value, 2)
    stream.write(_b.len(data).to_bytes(8, 'little'))
    stream.write(data)
    stream.flush()


def _pool_receive(stream):
    head = stream.read(8)
    if _b.len(head) < 8:
        return None
    size = _b.int.from_bytes(head, 'little')
    data = stream.read(size)
    return _marshal.loads(data) if _b.len(data) == size else None


def _pool_columns(name, columns):
    # Snapshot, then check: only exact scalars reach a kernel or a worker.
    arity = FUNCTIONS[name].__code__.co_argcount
    if _b.len(columns) != arity:
        raise _b.TypeError('%s: expected %d columns, got %d' % (name, arity, _b.len(columns)))
    checked = []
    for i, column in _b.enumerate(columns):
        if _b.type(column) is not _b.list and _b.type(column) is not _b.tuple:
            raise _b.TypeError('%s: columns[%d] must be a list or tuple, got %s'
                               % (name, i, _b.type(column).__name__))
        column = _b.tuple(column)
        if checked and _b.len(column) != _b.len(checked[0]):
            raise _b.ValueError('%s: columns[%d] has %d rows, expected %d'
                                % (name, i, _b.len(column), _b.len(checked[0])))
        # Compare identities in C; never run a method of an unchecked value.
        if not _POOL_PLAIN.issuperset(_b.map(_b.id, _b.map(_b.type, column))):
            for row, value in _b.enumerate(column):
                if _b.id(_b.type(value)) not in _POOL_PLAIN:
                    raise _b.TypeError('%s: columns[%d][%d] must be a plain int, bool or float, got %s'
                                       % (name, i, row, _b.type(value).__name__))
        checked.append(column)
    return _b.tuple(checked)


def _pool_rows(name, columns):
    # Shared by the serial, local and worker paths, so all trap alike.
    function = FUNCTIONS[name]
    answers = []
    try:
        for args in _b.zip(*columns):
            answers.append(function(*args))
    except _b.Exception as error:
        kind = _b.type(error).__name__
        if kind in _POOL_ERRORS:
            return _b.len(answers), kind, _b.str(error) or kind
        return _b.len(answers), 'RuntimeError', kind + ': ' + _b.str(error)
    return answers


def _pool_answers(name, reply, start):
    if _b.type(reply) is _b.tuple:
        row, kind, message = reply
        raise _POOL_ERRORS[kind]('%s: row %d: %s' % (name, start + row, message))
    return reply


def _pool_serial(name, columns):
    return _pool_answers(name, _pool_rows(name, _pool_columns(name, columns)), 0)


def _pool_bind(function, name):
    return lambda *columns: function(name, columns)


BATCH = {_name: _pool_bind(_pool_serial, _name) for _name in _POOL_NAMES}


def _pool_serve(parent_build):
    try:
        while True:
            request = _pool_receive(_sys.stdin.buffer)
            if request is None:
                return
            if parent_build != _POOL_BUILD:
                _pool_send(_sys.stdout.buffer, False)
                return
            limit, name, columns = request
            _sys.setrecursionlimit(limit)
            _pool_send(_sys.stdout.buffer, _pool_rows(name, columns))
    except _b.OSError:
        _os._exit(1)  # The parent has gone; there is nobody to tell.


def _pool_start():
    import subprocess
    # Honors multiprocessing.set_executable() for embedded interpreters.
    from multiprocessing.spawn import get_executable
    if _POOL_STAT is None:
        raise _b.RuntimeError('a process pool needs this kernel in a regular file; use BATCH')
    if _pool_stat(_POOL_FILE) != _POOL_STAT:
        raise _b.RuntimeError('the kernel file changed after import; import it again')
    python = _os.fsdecode(get_executable() or '')
    if not python or _b.getattr(_sys, 'frozen', False) and python == _sys.executable:
        raise _b.RuntimeError('no Python interpreter for a process pool; '
                              'call multiprocessing.set_executable() or use BATCH')
    return subprocess.Popen(
        [python, '-I', '-S', '-B', '-c', _POOL_BOOT, _POOL_FILE, _POOL_BUILD],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        creationflags=_b.getattr(subprocess, 'CREATE_NO_WINDOW', 0))


def _pool_stop(owner, workers):
    # Workers hold no state, so killing cannot lose anything or wait on a
    # request. A forked copy of the owner must leave them alone.
    if _os.getpid() != owner:
        return
    for worker in workers:
        worker.kill()
    for worker in workers:
        worker.wait()
        for stream in (worker.stdin, worker.stdout):
            try:
                stream.close()
            except _b.OSError:
                pass  # An unsent request.
    workers.clear()


def _pool_call(worker, request):
    try:
        _pool_send(worker.stdin, request)
        reply = _pool_receive(worker.stdout)
    except _b.OSError:
        reply = None
    if reply is False:
        raise _b.RuntimeError('different kernel build in parent and worker; reload the source')
    if reply is None:
        raise _b.RuntimeError('pool worker exited with code %s' % worker.wait(5))
    return reply


def _pool_lane(worker, limit, job, pending, replies, finished):
    # Each lane owns its first chunk even when another pipe is faster.
    try:
        while True:
            index, (name, columns) = job
            replies[index] = _pool_call(worker, (limit, name, columns))
            if _b.type(replies[index]) is _b.tuple:
                pending.clear()  # Earlier requests are already assigned.
                break
            try:
                job = pending.popleft()
            except _b.IndexError:
                break
        finished.put(None)
    except _b.BaseException as error:
        finished.put(error)


class _Pool:
    def __init__(self, capacity, min_rows):
        import threading
        import weakref
        self._capacity = capacity
        self._min_rows = min_rows
        self._owner = _os.getpid()
        self._lock = threading.RLock()
        self._active = False
        self._closed = False
        self._workers = []
        # Also runs at interpreter exit or when an unclosed pool is collected.
        self._stop = weakref.finalize(self, _pool_stop, self._owner, self._workers)
        self.batch = {name: _pool_bind(self._batch, name) for name in _POOL_NAMES}
        self.call = {name: _cpu_call(self, name) for name in _POOL_NAMES}

    def __enter__(self):
        self._ready()
        return self

    def __exit__(self, *_):
        self.close()

    def close(self):
        """Stop and join the workers. A batch in another thread finishes first."""
        if _os.getpid() != self._owner:
            self._closed = True
            return
        with self._lock:
            self._closed = True
            if self._active:
                # A signal handler interrupted this thread's own batch, which
                # sees its workers exit, cleans up and raises.
                for worker in self._workers:
                    worker.kill()
            else:
                self._stop()

    def _ready(self):
        if _os.getpid() != self._owner:
            raise _b.RuntimeError('this pool belongs to another process')
        if self._closed:
            raise _b.RuntimeError('this pool is closed')

    def _batch(self, name, columns):
        self._ready()
        columns = _pool_columns(name, columns)
        rows = _b.len(columns[0])
        if rows >= 1 << 40:
            raise _b.OverflowError("pool batches need fewer than 2**40 rows")
        lanes = _cpu_lanes(rows, self._capacity, self._min_rows)
        if lanes <= 1:
            return _pool_answers(name, _pool_rows(name, columns), 0)
        cuts = [_cpu_cut(rows, lanes, i) for i in _b.range(lanes + 1)]
        replies = self._run([(name, _b.tuple([column[start:stop] for column in columns]))
                             for start, stop in _b.zip(cuts, cuts[1:])], lanes)
        answers = []
        for start, reply in _b.zip(cuts, replies):
            answers.extend(_pool_answers(name, reply, start))
        if _b.len(answers) != rows:
            raise _b.RuntimeError('%s: expected %d answers, got %d' % (name, rows, _b.len(answers)))
        return answers

    def _fork(self, tasks):
        # Private: independent scalar calls [(approved name, args tuple), ...].
        # Answers keep their order; the first failing task raises exactly what
        # its direct call would. A single lane runs here instead of a worker.
        self._ready()
        jobs = []
        for name, args in tasks:
            if _b.type(name) is not _b.str or name not in BATCH:
                raise _b.ValueError('not an approved pool function: %r' % (name,))
            if _b.type(args) is not _b.tuple:
                raise _b.TypeError('%s: task arguments must be a tuple' % name)
            jobs.append((name, _pool_columns(name, [(value,) for value in args])))
        lanes = _cpu_lanes(_b.len(jobs), self._capacity, 1)
        replies = self._run(jobs, lanes) if lanes > 1 else (_pool_rows(*job) for job in jobs)
        answers = []
        for reply in replies:
            if _b.type(reply) is _b.tuple:
                raise _POOL_ERRORS[reply[1]](reply[2])
            answers.extend(reply)
        return answers

    def _run(self, jobs, lanes):
        # Replies in job order. One thread per lane blocks on its worker's
        # pipes, which is portable and cannot deadlock on a full pipe.
        with self._lock:
            self._ready()
            if self._active:
                raise _b.RuntimeError('this pool is already running a batch in this thread')
            self._active = True
            try:
                return self._dispatch(jobs, lanes)
            finally:
                self._active = False
                if self._closed:
                    _pool_stop(self._owner, self._workers)

    def _dispatch(self, jobs, lanes):
        import collections
        import queue
        import threading
        workers = self._workers
        for worker in _b.list(workers):
            if worker.poll() is not None:  # Killed while idle.
                workers.remove(worker)
                _pool_stop(self._owner, [worker])
        pending = collections.deque(_b.enumerate(jobs[lanes:], lanes))
        replies = [None] * _b.len(jobs)
        finished = queue.SimpleQueue()
        threads = []
        try:
            while _b.len(workers) < lanes:
                workers.append(_pool_start())
            for i, worker in _b.enumerate(workers[:lanes]):
                thread = threading.Thread(target=_pool_lane, daemon=True, args=(
                    worker, _sys.getrecursionlimit(), (i, jobs[i]), pending, replies, finished))
                thread.start()
                threads.append(thread)
            waiting = lanes
            while waiting:
                try:
                    error = finished.get(timeout=0.1)
                except queue.Empty:
                    continue  # Windows notices Ctrl-C only between waits.
                if error is not None:
                    raise error
                waiting -= 1
        except _b.BaseException:
            # Unread replies make every worker unusable. The next batch starts
            # new ones; this one leaves no process or thread behind.
            pending.clear()
            for worker in workers:
                worker.kill()
            for thread in threads:
                thread.join()
            _pool_stop(self._owner, workers)
            raise
        for thread in threads:
            thread.join()  # No sender may outlive the batch.
        return replies


def _pool_capacity():
    # Pass raw host limits to the same Bend policy as JS. An unlimited or
    # missing cgroup does not constrain the host's reported capacity.
    count = _b.getattr(_os, 'process_cpu_count', _os.cpu_count)() or 1
    limit = _POOL_MAX
    if _b.hasattr(_os, 'sched_getaffinity'):
        try:
            limit = _b.len(_os.sched_getaffinity(0))
        except _b.OSError:
            pass
    quota, period = _POOL_MAX, 1
    if _sys.platform == 'linux':
        try:
            with _b.open('/sys/fs/cgroup/cpu.max', 'rb') as stream:
                q, p = stream.read(128).split()
            if q != b'max':
                q, p = _b.int(q), _b.int(p)
                if 0 < q < 1 << 48 and 0 < p < 1 << 48:
                    quota, period = q, p
        except (_b.OSError, _b.ValueError):
            pass
    return _cpu_workers(count, limit, quota, period)


def create_pool(workers=None, *, min_rows=None):
    """Return a pool whose batch[name](*columns) equals BATCH[name](*columns).

    Explicit workers (1 to 256) split any batch by default. Automatic workers
    follow the usable CPUs, at most 8, and keep batches under 2048 rows local.
    Processes start on first use and live until close() or the end of a with.
    """
    if __name__ == '_b2r_worker':
        # Also stops recursion when code pasted into this file makes a pool.
        raise _b.RuntimeError('a pool worker cannot create a pool')
    if min_rows is None:
        min_rows = _cpu_grain(workers is None)
    if _b.type(min_rows) is not _b.int:
        raise _b.TypeError('min_rows must be an int')
    if not 1 <= min_rows < 1 << 48:
        raise _b.ValueError('min_rows must be positive and below 2**48')
    if workers is None:
        workers = _pool_capacity()
    if _b.type(workers) is not _b.int:
        raise _b.TypeError('workers must be an int or None')
    if not 1 <= workers <= _POOL_MAX:
        raise _b.ValueError('workers must be from 1 to 256')
    return _Pool(workers, min_rows)
`;

/** Python source of the serial and multi-process batch ABI for these scalar functions. */
export function pythonBatch(names: readonly string[]): string {
  return `# not Bend: batch ABI and process lifetime around the generated functions.
import marshal as _marshal
import os as _os
import sys as _sys

_POOL_NAMES = (${names.map(name => `\n    ${JSON.stringify(name)},`).join("")}
)${runtime}`;
}
