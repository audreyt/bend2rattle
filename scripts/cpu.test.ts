// not Bend: drive both emitted hosts, their real workers and the compiler CLI.
import { afterAll, beforeAll, expect, test } from "bun:test";
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { pythonCommand } from "../src/python.ts";

const root = mkdtempSync(join(tmpdir(), "b2r-cpu-"));
const out = join(root, "two targets");
const kernel = join(root, "kernel.bend");
const uri = (path: string) => pathToFileURL(join(out, path)).href;
const source = readFileSync(join(import.meta.dir, "../examples/cpu/kernel.bend"), "utf8");
const args = [process.execPath, join(import.meta.dir, "../src/cli.ts"), "--structural", "--kernel", kernel,
  "--wasm", "--python", "--out", out];

function run(command: string[]) {
  const p = Bun.spawnSync(command, { timeout: 30000 });
  expect(p.exitCode, p.stderr.toString() + p.stdout.toString()).toBe(0);
  return p.stdout.toString();
}

beforeAll(() => {
  writeFileSync(kernel, source + `
def invert(x: Bool) -> Bool:
  Bool.not(x)

def gate(x: Bool, y: Bool) -> Bool:
  Bool.and(x, Bool.not(y))

def gated(x: Bool, y: Bool) -> Bool:
  a b = invert(x) invert(y)
  gate(a, b)

def serial(+n: U32, x: U32, y: U32) -> U32:
  a = work(n, x)
  b = work(n, y)
  combine(a, b)

def sure(+x: U32, e: {x == x : U32}) -> U32:
  x

def proved(+x: U32, +y: U32) -> U32:
  a b = sure(x, {==}) sure(y, {==})
  combine(a, b)

def square(+n: Nat) -> Nat:
  Nat.mul(n, n)

def real(x: F32) -> F32:
  x


def text(x: String) -> String:
  x
`);
  run(args);
  run([...args, "--check"]);
}, 65000);
afterAll(() => rmSync(root, { recursive: true, force: true }));

test("real fork: send both branches to distinct workers, join in source order, or stay local", async () => {
  const { default: k } = await import(uri("wasm/index.js"));
  const { createPool, forks } = await import(uri("wasm/pool.js"));
  expect(forks).toEqual(["both", "gated"]);
  const workers = new Set<Worker>();
  const original = Worker.prototype.postMessage;
  Worker.prototype.postMessage = new Proxy(original, {
    apply(target, worker, args) {
      workers.add(worker);
      return Reflect.apply(target, worker, args);
    },
  });
  const pool = createPool(2);
  try {
    expect(pool._fork).toBeUndefined();
    expect(pool.call.text).toBeUndefined();
    expect(pool.call.sure).toBeUndefined();
    expect(await pool.call.proved(7, 3)).toBe(18);
    expect(await pool.call.serial(0, 7, 3)).toBe(18);
    await expect(pool.call.gated(0, true)).rejects.toBeInstanceOf(TypeError);
    await expect(pool.call.both(0, true, 3)).rejects.toBeInstanceOf(TypeError);
    expect(workers.size).toBe(0);
    expect(await pool.call.both(0, 7, 3)).toBe(18);
    expect(workers.size).toBe(2);
    for (const [x, y] of [[true, false], [false, true], [true, true], [false, false]]) {
      expect(await pool.call.gated(x, y)).toBe(k.gated(x, y));
    }
    const inputs = [[0, -1, 2 ** 33 + 17], [20, 7, 3], [100000, 9, 88], [1, 0, 1]];
    expect(await Promise.all(inputs.map(a => pool.call.both(...a)))).toEqual(inputs.map(a => k.both(...a)));
    expect(workers.size).toBe(2);
  } finally {
    Worker.prototype.postMessage = original;
    pool.close();
  }
  await expect(pool.call.serial(0, 7, 3)).rejects.toThrow();
  await expect(pool.call.both(0, 7, 3)).rejects.toThrow();
}, 30000);

test("CPython spawn, fork, fallback, no loose coercions, no implicit process on import", () => {
  const probe = join(root, "probe.py");
  writeFileSync(probe, `# not Bend: exercise the generated Python API under spawn.

import runpy
import sys


def main():
    k = runpy.run_path(sys.argv[1])
    assert tuple(k['FORKS']) == ('both', 'gated')
    assert 'text' not in k['BATCH']
    assert "sure" not in k["BATCH"] and "sure" in k["FUNCTIONS"]
    with k['create_pool'](2) as pool:
        assert pool.call['serial'](0, 7, 3) == 18
        assert pool.call["proved"](7, 3) == 18
        for name, args in [('both', (0, True, 3)), ('gated', (0, False)), ('both', (2, 3))]:
            try:
                pool.call[name](*args)
            except TypeError:
                continue
            raise AssertionError('not rejected')
        assert not pool._workers
        assert pool.call['both'](0, 7, 3) == 18
        assert len(pool._workers) == 2
        for x in [True, False]:
            for y in [True, False]:
                assert pool.call['gated'](x, y) is k['gated'](x, y)
        for n in [0, 1, 100000]:
            assert pool.call['both'](n, 7, 3) == k['both'](n, 7, 3)
        assert pool.batch['both']([0, 0, 1, 1], [7, 3, 0, 7], [3, 7, 1, 3]) == [18, 2, 2048144789, 1788099462]
    assert not pool._workers
    for name in ('serial', 'both'):
        try:
            pool.call[name](0, 7, 3)
        except RuntimeError:
            continue
        raise AssertionError('closed call accepted')


if __name__ == '__main__':
    main()
`);
  run([pythonCommand(), "-ISB", probe, join(out, "python/kernel.py")]);
}, 35000);

test("changing only the private emitted policy affects both actual pool callers", async () => {
  cpSync(join(out, "wasm"), join(out, "changed"), { recursive: true });
  const path = join(out, "changed/cpu-policy.js");
  const old = readFileSync(path, "utf8");
  const changed = old.replace('"lanes": run_lib', '"lanes": () => { throw new Error("mutant"); }, "old": run_lib');
  expect(changed).not.toBe(old);
  writeFileSync(path, changed);
  const { createPool } = await import(uri("changed/pool.js"));
  const pool = createPool(2);
  try {
    await expect(pool.batch.invert(Uint8Array.of(1, 0))).rejects.toThrow("mutant");
    await expect(pool.call.both(0, 7, 3)).rejects.toThrow("mutant");
  } finally { pool.close(); }
  run([pythonCommand(), "-ISB", "-c", `# not Bend: inject a failing scheduling policy in this process only.
import runpy, sys
k = runpy.run_path(sys.argv[1])
def broken(*args):
    raise AssertionError('mutant')
k['create_pool'].__globals__['_cpu_lanes'] = broken
with k['create_pool'](2) as pool:
    for work in (lambda: pool.batch["invert"]([True, False]), lambda: pool.call["both"](0, 7, 3)):
        try:
            work()
        except AssertionError as e:
            assert str(e) == "mutant"
        else:
            raise AssertionError("bypassed the policy")
`, join(out, "python/kernel.py")]);
}, 35000);

test("an automatic pool splits a single call even below the batch threshold, unless capped at one", async () => {
  const { createAutoPool } = await import(uri("wasm/pool.js"));
  const original = Worker.prototype.postMessage;
  const cores = Object.getOwnPropertyDescriptor(navigator, "hardwareConcurrency");
  const workers = new Set<Worker>();
  const messages: string[] = [];
  Object.defineProperty(navigator, "hardwareConcurrency", { configurable: true, value: 4 });
  Worker.prototype.postMessage = new Proxy(original, {
    apply(target, worker, args) {
      workers.add(worker);
      messages.push(args[0].name);
      return Reflect.apply(target, worker, args);
    },
  });
  const pool = createAutoPool({ maxWorkers: 2 });
  const local = createAutoPool({ maxWorkers: 1 });
  try {
    expect(await local.call.both(1, 7, 3)).toBe(1788099462);
    expect(await pool.batch.both(Uint32Array.of(1), Uint32Array.of(7), Uint32Array.of(3)))
      .toEqual(Uint32Array.of(1788099462));
    expect(workers.size).toBe(0);
    expect(await pool.call.both(1, 7, 3)).toBe(1788099462);
    expect(messages).toEqual(["work", "work"]);
    expect(workers.size).toBe(2);
    // A parallel batch of this same function distributes rows, not branches.
    const inputs = new Uint32Array(2048);
    expect(await pool.batch.both(inputs, inputs, inputs)).toEqual(inputs);
    expect(messages).toEqual(["work", "work", "both", "both"]);
    expect(workers.size).toBe(2);
  } finally {
    pool.close();
    local.close();
    Worker.prototype.postMessage = original;
    if (cores) Object.defineProperty(navigator, "hardwareConcurrency", cores);
    else Reflect.deleteProperty(navigator, "hardwareConcurrency");
  }
}, 30000);

test("the same uneven columns on both pools: trap, recovery, and all four scalar types", async () => {
  const probe = join(root, "columns.py");
  writeFileSync(probe, `# not Bend: compare the two emitted CPU interfaces in their native column formats.
import json, runpy, struct, sys

if __name__ == '__main__':
    k = runpy.run_path(sys.argv[1])
    n = 4099
    seeds = list(range(n))
    reals = [-0., 0., float('inf'), -float('inf'), float('nan'), 1.1, 2.**-149]
    with k['create_pool'](3) as pool:
        try:
            pool.batch['square']([0, 1, 1 << 47, 3, 4])
        except OverflowError:
            pass
        else:
            raise AssertionError('accepted overflowing Nat')
        words = pool.batch['work']([5]*n, seeds)
        bits = [struct.unpack('<I', struct.pack('<f', f))[0] for f in pool.batch['real'](reals)]
        out = [words, pool.batch['square'](seeds), pool.batch['invert']([bool(i % 2) for i in seeds]), bits]
        print(json.dumps(out))
`);
  const python = JSON.parse(run([pythonCommand(), "-ISB", probe, join(out, "python/kernel.py")]));
  const { createPool } = await import(uri("wasm/pool.js"));
  const pool = createPool(3);
  try {
    await expect(pool.batch.square(Float64Array.of(0, 1, 2 ** 47, 3, 4))).rejects.toThrow();
    const seeds = Uint32Array.from({ length: 4099 }, (_, i) => i);
    const values: Float32Array = await pool.batch.real(Float32Array.of(-0, 0, Infinity, -Infinity, NaN, 1.1, 2 ** -149));
    const bits = new Uint32Array(values.buffer, values.byteOffset, values.length);
    expect(python).toEqual([
      [...await pool.batch.work(new Uint32Array(seeds.length).fill(5), seeds)],
      [...await pool.batch.square(Float64Array.from(seeds))],
      Array.from(await pool.batch.invert(Uint8Array.from(seeds, i => i % 2)), Boolean),
      [...bits],
    ]);
  } finally { pool.close(); }
}, 45000);
