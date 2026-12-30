# not Bend: time the real generated CPython ABI, including process transfer.
import json
import runpy
import sys
from time import perf_counter


def sample(file, key):
    # Optional. Only meaningful in a dedicated cgroup v2, with no other jobs.
    try:
        with open('/sys/fs/cgroup/' + file, encoding='ascii') as stats:
            for line in stats:
                if line.startswith(key + ' '):
                    return int(line.split()[1])
    except OSError:
        pass
    return None


def measure(path, mode, label, n, steps, run, expected):
    start = perf_counter()
    if run() != expected:
        raise RuntimeError('wrong cold result')
    first = perf_counter() - start
    cpu = sample('cpu.stat', 'usage_usec')
    start = perf_counter()
    for _ in range(3):
        if run() != expected:
            raise RuntimeError('wrong warm result')
    wall = perf_counter() - start
    used = None if cpu is None else (sample('cpu.stat', 'usage_usec') - cpu) / 1e6
    print(json.dumps(dict(host='python', version=sys.version.split()[0], mode=mode,
                          path=path, label=label, rows=n, steps=steps, first_ms=first*1000,
                          trials=3, rows_s=n*3/wall, wall_s=wall, cpu_s=used,
                          anon_bytes=sample('memory.stat', 'anon'))), flush=True)


def main():
    module, mode = sys.argv[1:]
    k = runpy.run_path(module)
    if 'both' not in k['FORKS']:
        raise RuntimeError('missing fork')
    n, steps, depth = 8192, 256, 1048576
    columns = ([steps]*n, list(range(1, n+1)))
    args = (depth, 7, 3)
    rows = k['BATCH']['work'](*columns)
    both = k['both'](*args)
    pool = None if mode == 'local' else k['create_pool'](None if mode == 'auto' else int(mode))
    try:
        batch = pool.batch if pool else k['BATCH']
        call = pool.call if pool else k['FUNCTIONS']
        measure('batch', mode, 'work', n, steps, lambda: batch['work'](*columns), rows)
        measure('call', mode, 'both', 1, depth, lambda: call['both'](*args), both)
    finally:
        if pool:
            pool.close()


if __name__ == '__main__':
    main()
