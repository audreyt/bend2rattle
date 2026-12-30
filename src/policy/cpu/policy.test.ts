// not Bend: exercise the emitted JS policy and b2r's embedded CPython fragment.
import { expect, test } from "bun:test";
import { join } from "node:path";
import cases from "./cases.json";
import { pythonCommand } from "../../python.ts";

const { default: policy } = await import(join(import.meta.dir, "policy.mjs"));

// The Python fragment uses these two names from the shared scalar runtime.
const check = `# not Bend: invoke the generated fragment in isolation.
import builtins as _b
import json, runpy, sys

def _nat(n):
    assert 0 <= n < (1 << 48)
    return n

p = runpy.run_path(sys.argv[1], init_globals=globals())
f = dict(lanes=p['_cpu_lanes'], cut=p['_cpu_cut'], auto_workers=p['_cpu_workers'],
         default_grain=p['_cpu_grain'])
print(json.dumps([f[name](*args) for name, args in json.load(sys.stdin)]))`;

test("both shipped policy artifacts obey the cases and every slice boundary, including near 2^40", () => {
  const inputs: [string, (number | boolean)[]][] = [];
  const answers: number[] = [];
  function apply(fn: string, ...args: (number | boolean)[]) {
    const f = (policy as Record<string, (...args: (number | boolean)[]) => number>)[fn]!;
    const answer = f(...args);
    inputs.push([fn, args]);
    answers.push(answer);
    return answer;
  }
  for (const { fn, args, expected } of cases) expect(apply(fn, ...args)).toBe(expected);
  for (const rows of [0, 1, 2, 3, 11, 257, 2047, 2048, 8193, 2 ** 32 - 1, 2 ** 40 - 1]) {
    for (const cap of [1, 2, 7, 256]) for (const grain of [1, 3, 1024]) {
      const lanes = apply("lanes", rows, cap, grain);
      if (!rows) { expect(lanes).toBe(0); continue; }
      expect(lanes).toBeGreaterThan(0);
      expect(lanes).toBeLessThanOrEqual(cap);
      let prev = apply("cut", rows, lanes, 0);
      expect(prev).toBe(0);
      const sizes: number[] = [];
      for (let i = 1; i <= lanes; i++) {
        const next = apply("cut", rows, lanes, i);
        sizes.push(next - prev);
        prev = next;
      }
      expect(prev).toBe(rows);
      expect(Math.min(...sizes)).toBeGreaterThanOrEqual(lanes === 1 ? 1 : grain);
      expect(Math.max(...sizes) - Math.min(...sizes)).toBeLessThanOrEqual(1);
    }
  }
  const result = Bun.spawnSync([pythonCommand(), "-ISB", "-c", check,
    join(import.meta.dir, "policy.py")], { stdin: Buffer.from(JSON.stringify(inputs)), timeout: 15000 });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  expect(JSON.parse(result.stdout.toString())).toEqual(answers);
}, 20000);
