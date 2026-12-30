// not Bend: test the CLI comparison harness with real Bend kernels and broken Python ABI responses.
import { expect, test } from "bun:test";
import { mkdirSync, mkdtempDisposableSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import type { Probe } from "./coverage-probes.ts";
import { differential, type Outcome } from "./differential.ts";
import { checkHost, contrast, judge, missingFeature, refusal, runPython, summary } from "./python_differential.ts";
import { pythonModule, pythonPath } from "../src/python.ts";
import { Bend2RattleUnsupportedError } from "../src/unsupported.ts";

const driver = join(import.meta.dir, "differential.ts");
const probe = (source: string, more: Partial<Probe> = {}): Probe => ({ group: "test", name: "test", source, ...more });
const broken = (body: string) => () => `# not Bend: deliberate bad output for a differential test.
def probe(*args):
${body.replace(/^/gm, "    ")}
FUNCTIONS = {'probe': probe}
`;

async function compare(source: string, body?: string): Promise<Outcome> {
  const [outcome, ...more] = await differential([], [probe(source)], "python", body === undefined ? pythonModule : broken(body));
  expect(more).toEqual([]);
  return outcome!;
}

async function accepts(source: string): Promise<Outcome> {
  const outcome = await compare(source);
  expect(outcome.problem).toBeUndefined();
  expect(outcome.python).toMatchObject({ different: 0, unchecked: 0 });
  expect(outcome.python!.agreed).toBeGreaterThan(0);
  return outcome;
}

async function rejects(source: string, body: string, why: RegExp): Promise<Outcome> {
  const outcome = await compare(source, body);
  expect(outcome.problem).toMatch(why);
  expect(outcome.python!.different + outcome.python!.unchecked).toBeGreaterThan(0);
  return outcome;
}

function cli(...args: string[]) {
  const child = Bun.spawnSync([process.execPath, driver, "--python", ...args], { stdout: "pipe", stderr: "pipe", env: process.env, timeout: 60_000 });
  return { code: child.exitCode, out: child.stdout.toString(), err: child.stderr.toString() };
}

test("the real emitter: supported probes pass, and one changed operator fails", async () => {
  const names = ["Nat.add", "Bool.and", "U32.sub"];
  const good = await differential(names, undefined, "python");
  expect(good.map((o) => [o.name, o.problem, o.python?.missing])).toEqual([...names].sort().map((n) => [n, undefined, undefined]));
  const bad = await differential(["U32.sub"], undefined, "python", (ir) => pythonModule(ir).replaceAll(" - ", " + "));
  expect(bad[0]!.problem).toMatch(/^case \d+ \(.*\): Bend \d+, Python \d+$/);
  expect(bad[0]!.python!.different).toBeGreaterThan(0);
}, 60_000);

test("the command: names, exclusions and unknown names", () => {
  const good = cli("Nat.add", "hole");
  expect(good.err).toBe("");
  expect(good.out).toMatch(/^EXCLUDED hole: refused before both backends: .*unresolved holes/m);
  expect(good.out).toMatch(/ inventory=2 proof_only=0 candidates=2 refused=1 accepted=1 not_exported=0 eligible=1 .* compared=1 passed=1 failed=0 /);
  expect(good.code).toBe(0);
  expect(good.out).toContain("wasm_checked=1 ");

  const unknown = cli("Nat.add", "Nat.ad");
  expect(unknown.out).toContain("UNKNOWN Nat.ad: no probe has this name");
  expect(unknown.code).toBe(1);

  // Nothing but exclusions is no pass.
  const none = cli("hole", "Array.get_unchecked", "Equal.sym", "IO.print");
  expect(none.out).toMatch(/^EXCLUDED Array.get_unchecked: refused before both backends: .*@unsafe/m);
  expect(none.out).toMatch(/^EXCLUDED Equal.sym: proof only: /m);
  expect(none.out).toMatch(/^EXCLUDED IO.print: not callable from JavaScript: it is a program in IO$/m);
  expect(none.out).toContain("NOTHING to compare");
  expect(none.code).toBe(1);
}, 60_000);

test("a missing or an old interpreter stops the command", () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-differential-"));
  const old = join(work.path, "python");
  writeFileSync(old, "#!/bin/sh\necho cpython-3.8.20\n", { mode: 0o755 });
  for (const [exe, why] of [["/no/such/python", "there is no /no/such/python"], [old, "needs Python 3.9 or later"]] as const) {
    const child = Bun.spawnSync([process.execPath, driver, "--python", "Nat.add"], { stdout: "pipe", stderr: "pipe", env: { ...process.env, B2R_PYTHON: exe } });
    expect(child.stderr.toString()).toContain(why);
    expect(child.exitCode).not.toBe(0);
  }
});

test("a missing module, a broken emitter and a refused program are failures", async () => {
  const id = probe("def probe(n: Nat) -> Nat:\n  n");
  const run = async (emit: () => string) => (await differential([], [id], "python", emit))[0]!;
  const unsupported = await run(() => { throw new Bend2RattleUnsupportedError("Python 3.9 (probe)", "type Rope"); });
  expect(unsupported).toMatchObject({ problem: "no Python module: type Rope", python: { missing: "type Rope", oracle: "javascript", agreed: 0, unchecked: 8 } });
  const broken = await run(() => { throw new TypeError("oops"); });
  expect(broken.problem).toBe("no Python module: the emitter failed: TypeError: oops");
  // A program that somebody passes has to be translated. An unsupported one is no exclusion there.
  const [refused] = await differential([], [probe("def probe(a: Array<Nat>, i: U32) -> Array<Nat> & Nat:\n  Array.get_unchecked(Nat, a, i)")], "python");
  expect(refused!.excluded).toBeUndefined();
  expect(refused!.problem).toMatch(/cannot compare: .*\[Bend2Rattle unsupported\]/);
  expect(summary([refused!], [], "x-1.2.3").passed).toBe(false);
}, 30_000);

test("scalars keep their types and their edges", async () => {
  const nat = "def probe(n: Nat) -> Nat:\n  n";
  await accepts(nat);
  await rejects(nat, "return float(args[0])", /Bend 0, Python FAILED not a Nat: float 0.0/);
  await rejects(nat, "return args[0] == 1 or args[0]", /Python FAILED not a Nat: bool True/);
  const char = "def probe(c: Char) -> Char:\n  c";
  await accepts(char);
  await rejects(char, "return chr(args[0])", /Bend 97, Python FAILED not a Char: str 'a'/);
  const f32 = "def probe(x: F32) -> F32:\n  x";
  await accepts(f32);
  // This only loses the sign of the zero.
  await rejects(f32, "return args[0] + 0.0", /^case 1 \(f32\(2147483648\)\): Bend 2147483648, Python 0$/);
  await rejects(f32, "return -args[0] if args[0] != args[0] else args[0]", /Bend nan, Python FAILED not the canonical NaN: fff8/);
  await rejects(f32, "return 0.1 if 0 < args[0] < 1 and args[0] > 0.05 else args[0]", /Python FAILED not rounded to binary32: float 0.1$/);
}, 60_000);

test("text, records, lists and proofs have exactly the shape of the ABI", async () => {
  const string = "def probe(s: String) -> String:\n  s";
  await accepts(string);
  await rejects(string, "return list(args[0])", /Python FAILED not a String: list/);
  const pair = "def probe(x: Nat, c: Char) -> Char & Nat:\n  (c, x)";
  await accepts(pair);
  await rejects(pair, "return (args[1], args[0])", /Python FAILED not a \w+: tuple/);
  await rejects(pair, "return {'$': 'Tuple', 'fst': args[1], 'snd': args[0], 'more': 0}", /Python FAILED not a \w+: dict/);
  await rejects(pair, "return {'$': 'Tuple', 'snd': args[0]}", /Python FAILED not a \w+: dict/);
  await rejects(pair, "return {'$': 'Pair', 'fst': args[1], 'snd': args[0]}", /Python FAILED not a \w+: dict/);
  const nested = "def probe(xs: List<Maybe<Char>>) -> List<Maybe<Char>>:\n  match xs:\n    case Nil{}:\n      Nil{}\n    case h <> t:\n      t";
  await accepts(nested);
  await rejects(nested, "return args[0]", /shares a mutable value/);
  const proof = "def probe(+n: Nat, e: {n == n : Nat}, m: Nat) -> Nat:\n  Nat.add(n, m)";
  // The proof takes no place among the arguments.
  await accepts(proof);
  await rejects(proof, "n, _, m = args\nreturn n + m", /Python RAISED ValueError/);
}, 90_000);

test("arrays are lists of 1, 2, 4, 8, ... items, and an argument stays as it was", async () => {
  const set = "def probe(a: Array<U32>, v: U32) -> Array<U32>:\n  a[0] <- v";
  await accepts(set);
  await rejects(set, "return args[0]", /shares a mutable value/);
  await rejects(set, "return [args[1]] + args[0] + [0]", /Python FAILED not an Array of 1, 2, 4, 8, ... items: list/);
  await rejects(set, "args[0][0] = args[1]\nreturn list(args[0])", /Python FAILED the call changed its arguments/);
  const boxed = "type Box is Type:\n  Put{items: Array<Bool>, count: U32}\ndef probe(a: Array<Bool>, n: U32) -> Box:\n  Put{a, n}";
  await accepts(boxed);
  await rejects(boxed, "return {'$': 'Put', 'items': args[0], 'count': args[1]}", /Python FAILED the answer shares a mutable value with the arguments/);
}, 60_000);

test("where Bend stops there is no answer: the kernel has to refuse too", async () => {
  const big = "def probe(n: Nat) -> Nat:\n  Nat.mul(Nat.mul(Nat.mul(n, 4294967295n), 65536n), 2n)";
  const outcome = await accepts(big);
  expect(outcome.python).toMatchObject({ rows: 8, agreed: 1, stopped: 7, stops: 7 });
  expect(outcome.cases).toBe(1);
  await rejects(big, "return args[0] * 4294967295 * 131072", /Bend STOPPED bend: a Nat past the largest immediate 2\^48-1, Python FAILED/);
  await rejects(big, "return args[0] and 7", /Bend STOPPED .*, Python 7$/);
  await rejects(big, "return args[0] and nothing", /Bend STOPPED .*, Python RAISED NameError/);
  // A wrong answer is not lost behind a crash that comes after it.
  await rejects(big, "if args[0]: raise SystemExit(3)\nreturn 1", /^Python ended with code 3 at case 1 of 8: .*; case 0 \(0\): Bend 0, Python 1$/);
  // To refuse what Bend answers is a mistake as well.
  await rejects("def probe(n: Nat) -> Nat:\n  n", "raise OverflowError('Nat')", /Bend 0, Python RAISED OverflowError: Nat$/);
  const always = await compare("def probe(b: Bool) -> Nat:\n  Nat.mul(Nat.mul(4294967295n, 65536n), 2n)", "raise OverflowError('Nat')");
  expect(always.problem).toBe("no input has an answer to compare: Bend stopped on 2 of 2");
}, 90_000);

// Bend's JavaScript cannot compile `join` by itself, so its checker answers.
const OPEN = `def join(-A: Type, a: Array<A>, b: Array<A> & U32) -> Array<A> & U32:
  (x, n) = b
  (ANode{a, x}, n)
def probe(a: Array<Nat>, b: Array<Nat> & U32) -> Array<Nat> & U32:
  join(Nat, a, b)`;
const JOIN = "a, b = args\nif len(a) != len(b['fst']): raise ValueError('halves')\nreturn {'$': 'Tuple', 'fst': a + b['fst'], 'snd': b['snd']}";

test("Bend's checker decides about open arrays, also about answers that no list can show", async () => {
  const good = await accepts(OPEN);
  expect(good.checker).toBe(true);
  expect(good.python!.oracle).toBe("checker");
  expect(good.python!.unrepresentable).toBeGreaterThan(0);
  expect(good.python!.agreed + good.python!.unrepresentable).toBe(good.python!.rows);

  const wrong = await rejects(OPEN, JOIN.replace("a + b['fst']", "b['fst'] + a"), /^case \d+ \(.*Python Tuple\(ANode.*Bend's checker .*expected/);
  // The claim that is false is known. What the checker did not come to is not a pass.
  expect(wrong.python).toMatchObject({ different: 1, agreed: 0, unrepresentable: 0 });
  const lazy = await rejects(OPEN, JOIN.replace("!= len(b['fst'])", "== len(b['fst'])"), /Python FAILED|Bend's checker .*expected : True/);
  expect(lazy.python!.agreed).toBe(0);
  await rejects(OPEN, "raise ValueError('no')", /Python RAISED ValueError: no, Bend's checker .*expected : True\{\}/);
  await rejects(OPEN, "return missing", /Python RAISED NameError/);
}, 60_000);

// Keep the real ABI and corrupt the numeric result, not the Bend oracle.
test.each([
  "Array.size.node", "Array.swap.lo", "Array.swap.hi", "Array.swap.go", "Array.swap.at",
  "Array.clone.node", "Array.get.go", "Array.get.at", "callback in generic array",
])("%s: Bend's checker takes the right kernel and refuses the wrong one", async (name) => {
  const [good] = await differential([name], undefined, "python");
  expect(good!.problem).toBeUndefined();
  expect(good!.python).toMatchObject({ oracle: "checker", different: 0, unchecked: 0 });
  const [wrong] = await differential([name], undefined, "python", ir => pythonModule(ir) + `
_original = FUNCTIONS['probe']
def _corrupt(value):
    if type(value) is int:
        return value ^ 1
    if type(value) is list:
        return [_corrupt(v) for v in value]
    if type(value) is dict:
        return {k: _corrupt(v) for k, v in value.items()}
    return value
FUNCTIONS['probe'] = lambda *args: _corrupt(_original(*args))
`);
  expect(wrong!.problem).toContain("Bend's checker SOME PROOFS FAIL");
  expect(wrong!.python).toMatchObject({ different: 1, agreed: 0 });
}, 30_000);

test("timeouts, crashes and wrong output say where the process was", async () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-differential-"));
  const run = (script: string, rows = 3, timeout?: number) => {
    mkdirSync(join(work.path, dirname(pythonPath)), { recursive: true });
    writeFileSync(join(work.path, pythonPath), "");
    writeFileSync(join(work.path, "driver.py"), script);
    return runPython(work.path, rows, timeout);
  };
  expect(await run("for n in range(3): print(n, 'x y')")).toEqual({ answers: ["x y", "x y", "x y"] });
  expect(await run("print('0 a', flush=True)\nwhile True: pass", 3, 1_000)).toEqual({ answers: ["a"], problem: "Python timeout after 1 s, at case 1 of 3" });
  expect(await run("print('0 a')\nimport os, sys; sys.stdout.flush(); os.abort()")).toMatchObject({ answers: ["a"], problem: expect.stringContaining("Python ended with SIGABRT at case 1 of 3") });
  expect(await run("raise KeyError('FUNCTIONS')")).toEqual({ answers: [], problem: "Python ended with code 1 at case 0 of 3: KeyError: 'FUNCTIONS'" });
  expect(await run("print('0 a')")).toEqual({ answers: ["a"], problem: "1 answers from Python for 3 inputs" });
  expect((await run("print('0 a'); print('noise'); print('1 b')")).problem).toBe('Python printed "noise" instead of answer 1');
  expect((await run("print('0 a\\n1 b\\n2 c', end='')")).problem).toBe("2 answers from Python for 3 inputs");
  // -I and -S: neither the environment nor the directory is there to import from.
  writeFileSync(join(work.path, "nearby.py"), "");
  expect((await run("import nearby")).problem).toContain("ModuleNotFoundError");
  expect(await run("import sys; print(0, sys.flags.isolated, sys.flags.no_site, sys.flags.dont_write_bytecode)", 1)).toEqual({ answers: ["1 1 1"] });
}, 30_000);

test("each row has one count, and what is not checked is no pass", () => {
  expect(judge(["a", "b"], ["1", "2"], ["1", "2"])).toEqual({ rows: 2, agreed: 2, different: 0, stopped: 0, unrepresentable: 0, unchecked: 0 });
  expect(judge(["a", "b"], ["1", "2"], ["1"])).toMatchObject({ agreed: 1, unchecked: 1, problem: "case 1 (b): no answer from Python" });
  expect(judge(["a", "b"], ["1"], ["1", "2"])).toMatchObject({ agreed: 1, unchecked: 1, problem: "case 1 (b): no answer from Bend" });
  expect(judge(["a"], ["1", "2"], ["1"]).problem).toBe("2 answers from Bend for 1 inputs");
  // An answer that nobody can read agrees with nothing, not even with itself.
  expect(judge(["a"], ["FAILED not a Nat"], ["FAILED not a Nat"])).toMatchObject({ agreed: 0, unchecked: 1 });

  const rows = { rows: 2, agreed: 2, different: 0, stopped: 0, unrepresentable: 0, unchecked: 0 };
  const good = { name: "good", host: true as const, python: { ...rows, oracle: "javascript" as const, stops: 0 } };
  expect(summary([good], [], "x-1.2.3").passed).toBe(true);
  expect(() => summary([{ name: good.name, python: good.python }], [], "x-1.2.3")).toThrow("nothing says so");
  expect(summary([], [], "x-1.2.3").passed).toBe(false);
  expect(summary([good, { name: "bad", problem: "nothing to run" }], [], "x-1.2.3")).toMatchObject({ passed: false });
  expect(() => summary([{ name: "lost", python: { ...rows, agreed: 1, oracle: "javascript", stops: 0 } }], [], "x-1.2.3")).toThrow("do not add up");
  expect(() => summary([{ name: "quiet", python: { ...rows, agreed: 1, unchecked: 1, oracle: "javascript", stops: 0 } }], [], "x-1.2.3")).toThrow("nothing says so");
  expect(() => summary([{ name: "empty" }], [], "x-1.2.3")).toThrow("nothing says so");
});

test("only a refusal is an exclusion, and long answers are cut where they differ", () => {
  expect(refusal(new Bend2RattleUnsupportedError("f", "no"))).toBe("[Bend2Rattle unsupported] f: no");
  expect(refusal(new TypeError("Cannot read properties of undefined"))).toBeUndefined();
  expect(refusal(new Error("Pinned Bend compiler file missing: base.bend"))).toBeUndefined();
  expect(missingFeature(new Bend2RattleUnsupportedError("Python 3.9 (f)", "type F32"))).toBe("type F32");
  const long = "x".repeat(500);
  expect(contrast(`${long}1${long}`, `${long}2${long}`)).toMatch(/^Bend \[460\]…x{40}1x{79}…, Python \[460\]…x{40}2x{79}…$/);
});

test("the fresh Wasm host must answer too, even when Bend checked a Python refusal", () => {
  const reason = "the answer has an Array whose halves differ in length";
  const refusal = `RAISED ValueError: ${reason}`;
  expect(checkHost(["7"], ["7"], ["7"])).toBeUndefined();
  expect(checkHost(["6"], ["7"], ["7"])).toContain("Wasm 6, Python 7");
  expect(checkHost([], ["7"], ["7"])).toContain("0 answers");
  expect(checkHost([`FAILED ${reason}`], [refusal], [])).toBeUndefined();
  expect(checkHost([`FAILED ${reason}`], ["RAISED ValueError: unrelated"], [])).toContain("case 0");
  expect(checkHost(["FAILED unreadable"], [refusal], [])).toContain("case 0");
  expect(checkHost(["FAILED unreadable"], ["FAILED unreadable"], [])).toContain("case 0");
});

test.each([
  ["destructuring let of a constructor", "return args[0]['a']", /Bend 0, Python/],
  ["cons", "return {'$':'Con', 'head':args[0], 'tail':args[1]}", /shares a mutable value with the arguments/],
  ["Array.fork", "y = list(args[0])\nreturn {'$':'Tuple', 'fst':y, 'snd':y}", /two output positions share a mutable value/],
] as const)("%s: a wrong branch or an alias must not pass", async (name, body, why) => {
  const [good] = await differential([name], undefined, "python");
  expect(good!.host).toBe(true);
  const [bad] = await differential([name], undefined, "python", broken(body));
  expect(bad!.problem).toMatch(why);
}, 30_000);

test("binary F32 covers the complete 17 by 17 input grid", async () => {
  const add = await accepts("def probe(a: F32, b: F32) -> F32:\n  F32.add(a, b)");
  expect(add.python!.agreed).toBe(17 * 17);
}, 30_000);
