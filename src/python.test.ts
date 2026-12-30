// not Bend: integration tests invoking b2r, Python and the target comparison runner.
import { expect, test } from "bun:test";
import { existsSync, mkdtempDisposableSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT } from "./antt_lock.ts";
import { pythonCommand, pythonPath } from "./python.ts";
import { parseVerify } from "./verify_args.ts";
import { compareTargets } from "./verify_compare.ts";

const cli = join(import.meta.dir, "cli.ts");
const program = `import Base

def shrink(n: Nat, m: Nat) -> Nat:
  Nat.sub(n, m)

def shift(x: U32, n: Nat) -> U32:
  U32.shln(x, n)

def wrap(x: U32) -> U32:
  U32.add(x, 1)

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def choose(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      k = pred(n)
      shrink(k, 1n)
    case False{}:
      Nat.add(n, 1n)

def negate(b: Bool) -> Bool:
  Bool.not(b)
`;

function run(cmd: string[]) {
  return Bun.spawnSync(cmd, { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
}

function emit(dir: string, source: string, ...extra: string[]) {
  const kernel = join(dir, "sample.bend");
  const crate = join(dir, "test crate");
  const path = join(crate, pythonPath);
  writeFileSync(kernel, source);
  const args = ["--python", "--kernel", kernel, "--out", crate];
  const result = run([process.execPath, cli, "--structural", ...args, ...extra]);
  return { kernel, crate, path, args, result };
}

const python = Bun.which(pythonCommand());
const lib = run([process.env.RUSTC ?? "rustc", "--print", "target-libdir", "--target=wasm32-unknown-unknown"]);
const hasWasm = lib.success && existsSync(lib.stdout.toString().trim());

test("only add Python to the three original verification targets", () => {
  const parse = (targets: string) => parseVerify(["sample.bend", "--laws", "LAWS.bend", "--proof", "antt", "--compare", targets]);
  expect(parse("native,wasm,rust").python).toBe(false);
  expect(parse("python,wasm,rust,native").python).toBe(true);
  for (const invalid of ["python", "wasm,rust,python", "native,python,rust", "native,wasm,python",
    "native,wasm,rust,python,python", "native,wasm,rust,native", "native,wasm,rust,py"]) {
    expect(() => parse(invalid)).toThrow(/once each/);
  }
});

test("Python requires structural lowering; no partial output for unsupported types", () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-"));
  const { args, result, crate } = emit(work.path, `${program}\ndef keep(x: F32) -> F32:\n  x\n`);
  expect(result.stderr.toString()).toMatch(/Bend2Rattle unsupported.*Python.*F32/);
  expect(result.success || existsSync(crate)).toBe(false);
  expect(run([process.execPath, cli, ...args]).stderr.toString()).toContain("--python requires --structural");
});

test.if(Boolean(python))("fresh Python 3.9 module: typed calls, scalar boundaries, lazy arms and Unicode", () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-"));
  const { result, path } = emit(work.path, `${program}
def greet(s: String) -> String:
  "臺灣 " ++ s

def max(x: Nat) -> Nat:
  x
`);
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  const probe = run([python!, "-I", "-S", "-B", "-c", `# not Bend: exercise Python ABI and type errors.
import runpy, sys
k = runpy.run_path(sys.argv[1])
assert k['greet']('🐍') == '臺灣 🐍'
assert k['FUNCTIONS']['max'](8) == 8
assert k['shrink'](1, 8) == 0
assert k['choose'](True, 2**48-1) == 2**48-3
assert k['wrap'](2**32-1) == 0
assert k['shift'](1, 2**48-1) == 0
for fn, args, exc in [('negate', [1], TypeError), ('negate', [0], TypeError),
                      ('pred', [False], TypeError), ('wrap', [True], TypeError),
                      ('pred', [-1], OverflowError), ('pred', [2**48], OverflowError),
                      ('wrap', [2**32], OverflowError), ('wrap', [-1], OverflowError),
                      ('choose', [False, 2**48-1], OverflowError)]:
    try:
        k[fn](*args)
    except exc:
        continue
    raise AssertionError((fn, args))
`, path]);
  expect(probe.exitCode, probe.stderr.toString()).toBe(0);
}, 30_000);

test.if(Boolean(python) && hasWasm)("compare runs the actual Python file; corrupted code fails receipt and comparison", async () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-"));
  const { result, kernel, path, crate, args } = emit(work.path, program, "--read-back", "--wasm");
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  const casesFile = join(work.path, "cases.json");
  const cases = [
    { fn: "negate", args: [false], expected: true },
    { fn: "shift", args: [1, 32], expected: 0 },
    { fn: "wrap", args: [2 ** 32 - 1], expected: 0 },
    { fn: "choose", args: [true, 7], expected: 5 },
    { fn: "choose", args: [false, 7], expected: 8 },
    { fn: "pred", args: [0], expected: 0 },
    { fn: "pred", args: [2 ** 48 - 1], expected: 2 ** 48 - 2 },
  ];
  writeFileSync(casesFile, JSON.stringify(cases));
  const compare = () => compareTargets({ kernel, crate, casesFile, python: true });
  const rows = await compare();
  expect(rows.map(row => row.python)).toEqual(cases.map(c => c.expected));
  expect(rows[0]?.pythonBackend).toMatch(/3\.\d+\.\d+/);
  const receipt = () => run([process.execPath, cli, "receipt", ...args, "--wasm", "--json"]);
  const original = receipt();
  expect(original.exitCode, original.stderr.toString()).toBe(0);
  expect(JSON.parse(original.stdout.toString()).translation.files).toContain(pythonPath);
  writeFileSync(path, readFileSync(path, "utf8") + "\nFUNCTIONS['negate'] = lambda b: b\n");
  expect(receipt().success).toBe(false);
  await expect(compare()).rejects.toThrow(/Case 1 mismatch: .*"python":false/);
}, 90_000);

test.if(Boolean(python) && hasWasm && Boolean(resolveAnTT()))("Unicode probes bind the tested Python bytes to the harness", () => {
  const example = join(import.meta.dir, "../examples/python");
  const child = run([process.execPath, cli, "verify", join(example, "kernel.bend"), "--proof", "antt",
    "--require-core", "--compare", "native,wasm,rust,python", "--compare-harness", join(example, "probe.bend"), "--release"]);
  expect(child.exitCode, child.stderr.toString()).toBe(0);
  const receipt = JSON.parse(child.stdout.toString());
  expect(receipt.comparison.harness.files[pythonPath]).toMatch(/^[0-9a-f]{64}$/);
  expect(receipt.translation.files[pythonPath]).toBeUndefined();
  expect(receipt.comparison.results).toMatchObject([{ python: true }, { python: false }]);
  expect(receipt.binaryEquivalence).toBe("not-proved");
}, 45_000);

test.if(Boolean(python))("Python emitter binds renamed IR parameters (reserved words, camelCase, wildcards, collisions)", () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-"));
  const { result, path } = emit(work.path, `import Base

def helper(x: Nat) -> Nat:
  Nat.add(x, 1n)

def renamed(total: Nat, maxBytes: Nat, _: Nat, helper: Nat) -> Bool:
  Nat.is_le(Nat.add(total, helper), maxBytes)
`);
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  const probe = run([python!, "-I", "-S", "-B", "-c", `# not Bend: verify renamed parameter bindings execute accurately.
import runpy, sys
k = runpy.run_path(sys.argv[1])
assert k['renamed'](3, 5, 99, 2) is True
assert k['renamed'](4, 5, 99, 2) is False
`, path]);
  expect(probe.exitCode, probe.stderr.toString()).toBe(0);
}, 30_000);
