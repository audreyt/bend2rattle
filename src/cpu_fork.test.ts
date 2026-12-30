// not Bend: tests of the TypeScript fork planner on compiled Bend, and of its plans on the emitted Python and Wasm.
import { describe, expect, test } from "bun:test";
import { existsSync, mkdtempDisposableSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { cpuForks, type CpuFork } from "./cpu_fork.ts";
import { extractIrModule, type IrAdt, type IrDef, type IrExpr, type IrModule, type IrType } from "./ir.ts";
import { defaultLock, loadVerifiedBendBundle } from "./loader.ts";
import { pythonCommand, pythonPath } from "./python.ts";

const read = (path: string) => readFileSync(join(import.meta.dir, "../examples", path), "utf8");

async function lower(source: string): Promise<IrModule> {
  using dir = mkdtempDisposableSync(join(tmpdir(), "b2r-fork-"));
  const kernelPath = join(dir.path, "kernel.bend");
  writeFileSync(kernelPath, source);
  const bundle = await loadVerifiedBendBundle({ compilerLockPath: defaultLock, kernelPath, structural: true });
  return extractIrModule(bundle, { structural: true });
}

/** Every name there is, which no caller may pass. It shows what the planner refuses by itself. */
const all = (ir: IrModule) => ir.defs.map((d) => d.shortName);
const planned = (ir: IrModule, names = all(ir)) => cpuForks(ir, names).map((plan) => plan.name);

// The benchmark's own recursive kernel takes a Nat. These are what a host can call with words.
const bench = read("abi-bench/kernel.bend");
const samples = bench.slice(bench.indexOf("def fold_samples"));
const program = `import Base

${samples}
def spread(+d: Nat, +x: U32) -> U32:
  match d:
    case 0n:
      x
    case 1n+p:
      U32.xor(spread(p, U32.add(U32.mul(x, 5), 1)), spread(p, U32.mul(x, 3)))

def sample(rounds: U32, seed: U32) -> U32:
  fold_samples(U32.to_nat(rounds), seed, 0)

def scatter(depth: U32, seed: U32) -> U32:
  spread(U32.to_nat(depth), seed)

def settle(late: U32, scale: U32, early: U32) -> U32:
  U32.sub(U32.mul(late, scale), early)

def Report.total(+rounds: U32, maxSeed: U32, scale: U32, depth: U32) -> U32:
  early late = sample(rounds, maxSeed) scatter(depth, rounds)
  settle(late, scale, early)

def odd(x: U32) -> Bool:
  U32.is_eq(U32.and(x, 1), 1)

def gate(a: Bool, skip: Bool, b: Bool, c: Bool) -> Bool:
  Bool.or(skip, Bool.and(a, Bool.and(Bool.not(b), c)))

def three(x: U32, skip: Bool, y: U32, z: U32) -> Bool:
  a b c = odd(z) odd(x) odd(y)
  gate(b, skip, c, a)

def square(x: U32) -> U32:
  +n = U32.to_nat(x)
  U32.from_nat(Nat.mul(n, n))

def squares(x: U32, y: U32) -> U32:
  a b = square(x) square(y)
  settle(a, 3, b)

def scaled(x: U32, y: U32, scale: U32) -> U32:
  a b = square(x) square(y)
  settle(b, scale, a)

def twice(+x: U32, +y: U32, scale: U32) -> U32:
  a b = scaled(x, y, x) scaled(y, x, y)
  settle(a, scale, b)

def sure(+x: U32, e: {x == x : U32}) -> U32:
  square(x)

def proved(+x: U32, +y: U32, scale: U32) -> U32:
  a b = sure(x, {==}) sure(y, {==})
  settle(a, scale, b)
`;

const total: CpuFork = {
  name: "Report.total",
  branches: [{ name: "sample", args: [0, 1] }, { name: "scatter", args: [3, 0] }],
  join: { name: "settle", args: [5, 2, 4] },
};
const three: CpuFork = {
  name: "three",
  branches: [{ name: "odd", args: [3] }, { name: "odd", args: [0] }, { name: "odd", args: [2] }],
  join: { name: "gate", args: [5, 1, 6, 4] },
};
const publicWords = ["Report.total", "three", "sample", "scatter", "settle", "odd", "gate", "square", "squares", "scaled", "twice", "proved"];

type Value = number | boolean;
type Run = (name: string, args: readonly Value[]) => Promise<Value>;

/** What a host does with a plan. All calls start before any answer is there. */
async function follow(plan: CpuFork, input: readonly Value[], run: Run): Promise<Value> {
  const call = (values: readonly Value[], name: string, args: readonly number[]) => run(name, args.map((i) => values[i]!));
  const results = await Promise.all(plan.branches.map((b) => call(input, b.name, b.args)));
  return call([...input, ...results], plan.join.name, plan.join.args);
}

const inputs: readonly (readonly [plan: CpuFork, input: readonly Value[]])[] = [
  [total, [300, 7, 11, 9]], [total, [0, 0, 0, 0]], [total, [255, 0xffffffff, 0x80000001, 10]], [total, [1, 2, 3, 4]],
  ...[0, 1, 2, 3, 4, 5, 6, 7].flatMap((bits) => [true, false].map((skip) =>
    [three, [bits & 1, skip, bits >> 1 & 1, bits >> 2 & 1]] as const)),
];

const spawn = (cmd: string[]) => Bun.spawnSync(cmd, { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 60_000 });

function emit(dir: string, target: "--python" | "--wasm"): string {
  const kernel = join(dir, "kernel.bend");
  const out = join(dir, "out");
  writeFileSync(kernel, program);
  const result = spawn([process.execPath, join(import.meta.dir, "cli.ts"), "--structural", target, "--kernel", kernel, "--out", out]);
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  return out;
}

describe("plans of a compiled kernel", async () => {
  const ir = await lower(program);

  test("index the original parameters, then the branch results", () => {
    const plans = cpuForks(ir, publicWords);
    expect(plans.slice(0, 2)).toEqual([total, three]);
    // Data only: it goes into generated JavaScript and Python as it is.
    expect(JSON.parse(JSON.stringify(plans))).toStrictEqual(plans);
    // The benchmark's recursion stays inside one branch, as a call of the serial export.
    expect(ir.defByName.get("fold_samples")?.recursive).toBe(true);
    expect(ir.defByName.get("sample")?.calls).toEqual(new Set(["fold_samples"]));
  });

  test("do not depend on each other: a branch that has a plan is still one serial call", () => {
    const plans = cpuForks(ir, ["twice", "scaled", "settle", "square"]);
    expect(plans.map((p) => p.name)).toEqual(["twice", "scaled"]);
    expect(plans[0]?.branches).toEqual([{ name: "scaled", args: [0, 1, 0] }, { name: "scaled", args: [1, 0, 1] }]);
  });

  test("come in the order of the names, and leave the IR as it was", () => {
    const before = structuredClone(ir);
    const names = [...publicWords].reverse();
    const first = cpuForks(ir, names);
    expect(first.map((p) => p.name)).toEqual(["twice", "scaled", "three", "Report.total"]);
    expect(cpuForks(ir, names)).toEqual(first);
    expect(cpuForks(structuredClone(ir), names)).toEqual(first);
    expect(ir).toEqual(before);
  });

  test("need each step in the list exactly once", () => {
    const names = ["Report.total", "sample", "scatter", "settle"];
    expect(cpuForks(ir, names)).toEqual([total]);
    for (const name of names) {
      expect(cpuForks(ir, names.filter((n) => n !== name))).toEqual([]);
      expect(cpuForks(ir, [...names, name])).toEqual([]);
    }
    // The planner knows a function by its source name only.
    for (const other of ["report_total", "Report_total", "kernel:Report.total", "__proto__", "constructor", ""]) {
      expect(cpuForks(ir, [other, ...names.slice(1)])).toEqual([]);
    }
    expect(cpuForks(ir, [])).toEqual([]);
  });

  test("a constant in a join is a new computation, so `squares` stays serial", () => {
    expect(planned(ir, publicWords)).not.toContain("squares");
  });

  test("only the list can tell that `sure` takes a proof", () => {
    // In JavaScript it is sure(x, null), but here nothing is left of the second parameter.
    expect(ir.defByName.get("sure")?.params).toHaveLength(1);
    expect(planned(ir, publicWords)).not.toContain("proved");
    expect(planned(ir, [...publicWords, "sure"])).toContain("proved");
  });
});

const python = Bun.which(pythonCommand());
// A missing executable makes spawn throw, which would lose the tests that need no compiler.
const rustc = Bun.which(process.env.RUSTC ?? "rustc");
const lib = rustc && spawn([rustc, "--print", "target-libdir", "--target=wasm32-unknown-unknown"]);
const hasWasm = Boolean(lib && lib.success && existsSync(lib.stdout.toString().trim()));

test.if(Boolean(python))("a plan gives the serial answer when every step is a Python process of its own", async () => {
  using dir = mkdtempDisposableSync(join(tmpdir(), "b2r-fork-"));
  const path = join(emit(dir.path, "--python"), pythonPath);
  const run: Run = async (name, args) => {
    await using child = Bun.spawn([python!, "-I", "-S", "-B", "-c", `# not Bend: call one emitted Python function.
import json, runpy, sys
f = runpy.run_path(sys.argv[1])['FUNCTIONS'][sys.argv[2]]
print(json.dumps(f(*json.loads(sys.argv[3]))))
`, path, name, JSON.stringify(args)], { stdin: "ignore", stdout: "pipe", stderr: "pipe" });
    const [code, out, error] = await Promise.all([child.exited, new Response(child.stdout).text(), new Response(child.stderr).text()]);
    if (code) throw new Error(error.trim().split("\n").at(-1));
    return JSON.parse(out) as Value;
  };
  const word = (v: Value) => typeof v === "boolean" ? v : v >>> 0;
  await Promise.all(inputs.slice(0, 10).map(async ([plan, input]) => {
    expect(await follow(plan, input.map(word), run)).toBe(await run(plan.name, input.map(word)));
  }));
  // The join does not commute: with the two results the other way round, the answer is another one.
  const input = [300, 7, 11, 9];
  const crossed = { ...total, join: { name: "settle", args: [4, 2, 5] } };
  expect(await follow(crossed, input, run)).not.toBe(await run(total.name, input));

  // 2^24 squared is no Nat in Python. The plan stops in that branch, with the error of the serial call.
  const scaled = cpuForks(await lower(program), publicWords).find((p) => p.name === "scaled")!;
  for (const failing of [[2 ** 24, 1, 5], [1, 2 ** 24, 5]]) {
    const serial = await run("scaled", failing).catch(String);
    expect(serial).toMatch(/OverflowError/);
    expect(await follow(scaled, failing, run).catch(String)).toBe(serial);
  }
}, 60_000);

test.if(hasWasm)("a plan from the emitted allowlist gives the serial answer on separate Wasm instances", async () => {
  using dir = mkdtempDisposableSync(join(tmpdir(), "b2r-fork-"));
  const wasm = join(emit(dir.path, "--wasm"), "wasm");
  type Column = Uint32Array | Uint8Array;
  type Columns = Record<string, (...columns: Column[]) => Promise<Column>>;
  const { default: kernel, batch } = await import(join(wasm, "index.js")) as
    { default: Record<string, (...args: Value[]) => Value>; batch: object };
  const { createPool } = await import(join(wasm, "pool.js")) as { createPool: (size: number) => { batch: Columns; close: () => void } };

  // This list is the backend's own, and it has already left out the function with a proof.
  const names = Object.keys(batch);
  expect(Object.keys(kernel)).toContain("sure");
  expect(names).not.toContain("sure");
  const plans = cpuForks(await lower(program), names);
  expect(plans.map((p) => p.name).sort()).toEqual(["Report.total", "scaled", "three", "twice"]);

  const lanes = [createPool(1), createPool(1), createPool(1)];
  let next = 0;
  const run: Run = async (name, args) => {
    const lane = lanes[next++ % lanes.length]!;
    const [result] = await lane.batch[name]!(...args.map((v) => typeof v === "boolean" ? Uint8Array.of(Number(v)) : Uint32Array.of(v)));
    return typeof kernel[name]!(...args) === "boolean" ? result === 1 : result!;
  };
  try {
    for (const [plan, input] of inputs) {
      expect(plans).toContainEqual(plan);
      expect(await follow(plan, input, run)).toBe(kernel[plan.name]!(...input));
    }
    for (const plan of plans.filter((p) => p.name === "twice" || p.name === "scaled")) {
      for (const input of [[3, 5, 7], [0xffffffff, 2, 0x10000], [0, 0, 1]]) {
        expect(await follow(plan, input, run)).toBe(kernel[plan.name]!(...input));
      }
    }
  } finally {
    for (const lane of lanes) lane.close();
  }
}, 120_000);

test("names of the source stay apart where the target names of functions and parameters do not", async () => {
  const ir = await lower(`import Base

def runFast(maxBytes: U32) -> U32:
  U32.add(maxBytes, 1)
def run_fast(max: U32) -> U32:
  U32.add(max, 2)
def K.join(a: U32, b: U32) -> U32:
  U32.sub(a, b)
def yield(move: U32, Move: U32) -> U32:
  a b = runFast(Move) run_fast(move)
  K.join(b, a)
`);
  expect(ir.defs.map((d) => d.rustName)).toEqual(["run_fast", "run_fast_2", "k_join", "b_yield"]);
  expect(ir.defByName.get("yield")?.params.map((p) => p.rustName)).toEqual(["b_move", "b_move_2"]);
  expect(cpuForks(ir, all(ir))).toEqual([{
    name: "yield",
    branches: [{ name: "runFast", args: [1] }, { name: "run_fast", args: [0] }],
    join: { name: "K.join", args: [3, 2] },
  }]);
});

const words = `import Base

def f(x: U32) -> U32:
  U32.add(x, 1)
def g(a: U32, b: U32) -> U32:
  U32.sub(a, b)
def good(x: U32, y: U32) -> U32:
  a b = f(x) f(y)
  g(b, a)
`;

test("one compiled module: every other shape stays serial next to one that does not", async () => {
  const ir = await lower(`${words}
def h(a: U32, b: U32, c: U32) -> U32:
  U32.sub(a, U32.mul(b, c))
def seven() -> U32:
  7
def in_order(x: U32, y: U32) -> U32:
  a = f(x)
  b = f(y)
  g(b, a)
def nested(x: U32, y: U32) -> U32:
  g(f(x), f(y))
def built_in(x: U32, y: U32) -> U32:
  a b = f(x) f(y)
  U32.add(a, b)
def later(x: U32, y: U32, +z: U32) -> U32:
  a b = f(x) f(y)
  c = g(a, b)
  g(c, z)
def computed(x: U32, y: U32) -> U32:
  a b = f(U32.add(x, 1)) f(y)
  g(a, b)
def constant(x: U32) -> U32:
  a b = f(x) f(3)
  g(a, b)
def copied(x: U32, y: U32) -> U32:
  a b = f(x) y
  g(a, b)
def folded(x: U32, y: U32) -> U32:
  a b c = f(x) f(y) seven()
  h(a, b, c)
def lost_input(x: U32, y: U32, z: U32) -> U32:
  a b = f(x) f(y)
  g(a, b)
def lost_result(+x: U32, y: U32) -> U32:
  a b = f(x) f(y)
  g(a, x)
def below(c: Bool, x: U32, y: U32) -> U32:
  match c:
    case True{}:
      a b = f(x) f(y)
      g(a, b)
    case False{}:
      0
def walk(+n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      walk(p, f(x))
def nat_input(+n: Nat, x: U32, y: U32) -> U32:
  a b = walk(n, x) walk(n, y)
  g(a, b)
def wide(x: U32) -> Nat:
  U32.to_nat(x)
def narrow(a: Nat, b: Nat) -> U32:
  U32.from_nat(Nat.add(a, b))
def nat_result(x: U32, y: U32) -> U32:
  a b = wide(x) wide(y)
  narrow(a, b)
def float(x: F32) -> F32:
  F32.sqrt(x)
def float_join(a: F32, b: F32) -> F32:
  F32.sub(a, b)
def float_input(x: F32, y: F32) -> F32:
  a b = float(x) float(y)
  float_join(a, b)
def root(x: U32) -> U32:
  F32.bits(F32.sqrt(U32.to_f32(x)))
def float_inside(x: U32, y: U32) -> U32:
  a b = root(x) root(y)
  g(a, b)
def got(p: Array<U32> & U32) -> U32:
  (xs, v) = p
  v
def slot(x: U32) -> U32:
  got(Array.get(U32, Array.new(U32, 2n, x), 0))
def array_inside(x: U32, y: U32) -> U32:
  a b = slot(x) slot(y)
  g(a, b)
def upto(+n: Nat, +x: U32) -> List<U32>:
  match n:
    case 0n:
      []
    case 1n+p:
      x <> upto(p, U32.add(x, 1))
def sum(xs: List<U32>) -> U32:
  match xs:
    case []:
      0
    case x <> rest:
      U32.add(x, sum(rest))
def series(x: U32) -> U32:
  sum(upto(5n, x))
def list_inside(x: U32, y: U32) -> U32:
  a b = series(x) series(y)
  g(b, a)
`);
  // A list that never leaves the kernel is still only arithmetic to the host.
  expect(planned(ir)).toEqual(["good", "list_inside"]);
});

test("a copy of a generic function has a name that the host's list does not", async () => {
  const ir = await lower(`${words}
def keep(-A: Data, x: A) -> A:
  x
def generic(x: U32, y: U32) -> U32:
  a b = keep(U32, x) keep(U32, y)
  g(a, b)
`);
  expect(all(ir)).toContain("keep.U32");
  expect(cpuForks(ir, ["good", "generic", "keep", "f", "g"]).map((p) => p.name)).toEqual(["good"]);
});

describe("a module with its own workers, store or host requests has no plan, even for a function without them", () => {
  test.each([
    ["a marked call", "def far(x: U32) -> U32:\n  f!(x)\n", (ir: IrModule) => ir.defs.some((d) => d.body.kind === "Call" && d.body.bang)],
    ["a mark that lowering lost", "def far(x: U32) -> U32:\n  U32.add!(x, 1)\n", (ir: IrModule) => ir.lostMarks?.includes("U32.add")],
    ["an IO program", "def far(x: U32) -> IO(Unit):\n  IO.print(\"hi\")\n", (ir: IrModule) => ir.programs?.length === 1],
    ["a function from the host", "type Wrap is Type:\n  Hold{h: Nat -> Nat}\ndef far(w: Wrap, n: Nat) -> Nat:\n  match w:\n    case Hold{h}:\n      h(n)\n",
      (ir: IrModule) => ir.adts.some((a) => a.handle && a.given)],
    ["shared arrays", "def far(xs: Array<U32>, ys: Array<U32>) -> Array<U32>:\n  Array.join(U32, xs, ys)\n", (ir: IrModule) => ir.shared && ir.cellStore],
  ] as const)("%s", async (_, extra, has) => {
    const ir = await lower(words + extra);
    expect(Boolean(has(ir))).toBe(true);
    expect(cpuForks(ir, ["good", "f", "g"])).toEqual([]);
  });
});

describe("changed IR", async () => {
  const ir = await lower(`${words}
def deep(+n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      deep(p, f(x))
def work(x: U32) -> U32:
  deep(9n, x)
def flag(x: U32) -> Bool:
  U32.is_eq(x, 0)
def top(x: U32, y: U32, z: U32) -> U32:
  a b = work(x) f(y)
  g(b, g(a, z))
def merge(a: U32, b: U32) -> U32:
  g(a, b)
def main(x: U32, y: U32) -> U32:
  a b = work(x) f(y)
  merge(a, b)
type Pack is Data:
  Put{x: U32}
def open(b: Pack) -> U32:
  match b:
    case Put{x}:
      x
def boxed(x: U32) -> U32:
  open(Put{x})
def boxes(x: U32, y: U32) -> U32:
  a b = boxed(x) boxed(y)
  g(a, b)
`);
  const names = all(ir).filter((name) => name !== "deep" && name !== "open");
  const def = (m: IrModule, name: string): IrDef => m.defByName.get(name)!;
  const fork = (m: IrModule) => def(m, "main").body as Extract<IrExpr, { kind: "Let" }>;
  const call = (e: IrExpr | undefined) => e as Extract<IrExpr, { kind: "Call" }>;
  const branch = (m: IrModule, i = 0) => call(fork(m).bindings[i]?.value);
  const box = (m: IrModule): IrAdt => m.adtByName.get("Pack")!;
  const v = (name: string): IrExpr => ({ kind: "Var", name });
  const wrap = (m: IrModule, name: string, make: (body: IrExpr) => IrExpr) => { def(m, name).body = make(def(m, name).body); };
  const nat: IrType = { kind: "Nat" };
  const u32: IrType = { kind: "U32" };

  test("starts from a module where these have plans", () => {
    expect(planned(structuredClone(ir), names)).toEqual(["good", "main", "boxes"]);
  });

  const changes: readonly (readonly [string, (m: IrModule) => void])[] = [
    ["the let is not parallel", (m) => { delete fork(m).parallel; }],
    ["the let came from an expanded call", (m) => { fork(m).strict = true; }],
    ["one branch is left", (m) => { fork(m).bindings.pop(); call(fork(m).body).args[1] = v("y"); }],
    ["two results have one name", (m) => { fork(m).bindings[1]!.name = fork(m).bindings[0]!.name; }],
    ["a result hides a parameter", (m) => { fork(m).bindings[0]!.name = "x"; call(fork(m).body).args[0] = v("x"); }],
    ["a branch waits for another", (m) => {
      // Every value is still used, so the order of the two calls is the only obstacle.
      const [a, b] = fork(m).bindings;
      branch(m, 1).args[0] = v(a!.name);
      def(m, "merge").params.push({ ...def(m, "merge").params[0]!, name: "c", rustName: "c" });
      call(fork(m).body).args = [v(a!.name), v(b!.name), v("y")];
    }],
    ["a branch captures an unknown name", (m) => { branch(m).args[0] = v("outer"); }],
    ["a result has the type of something else", (m) => { fork(m).bindings[0]!.type = { kind: "Bool" }; }],
    ["a datatype has the name of a word", (m) => { def(m, "main").params[0]!.type = { kind: "Adt", name: "U32" }; }],
    ["a parameter has another word type", (m) => { def(m, "main").params[0]!.type = { kind: "Bool" }; }],
    ["a branch returns another word type", (m) => { branch(m).fn = "flag"; def(m, "main").calls.add("flag"); }],
    ["the join returns another word type", (m) => { def(m, "main").returnType = { kind: "Bool" }; }],
    ["a branch has an argument too many", (m) => { branch(m).args.push(v("y")); }],
    ["the join has an argument too few", (m) => { call(fork(m).body).args.pop(); }],
    ["a branch is marked", (m) => { branch(m).bang = true; }],
    ["a branch has a type argument", (m) => { branch(m).typeArgs = [u32]; }],
    ["a branch has evidence of descent", (m) => { branch(m).patternArgs = ["x"]; }],
    ["a branch calls no definition", (m) => { branch(m).fn = "gone"; }],
    ["the function is recursive", (m) => { def(m, "main").recursive = true; }],
    ["lowering recorded a call that the body does not have", (m) => { def(m, "main").calls.add("flag"); }],
    ["the function is generic", (m) => { def(m, "main").typeParams = ["A"]; }],
    ["a branch is generic", (m) => { def(m, "work").typeParams = ["A"]; }],
    ["a parameter is erased", (m) => { def(m, "main").params[0]!.quant = "None"; }],
    ["a parameter of a branch is erased", (m) => { def(m, "work").params[0]!.quant = "None"; }],
    ["a branch is a generated literal", (m) => { def(m, "work").literal = "table"; }],
    ["two parameters have one target name", (m) => { def(m, "main").params[1]!.rustName = "x"; }],
    ["two parameters of the join have one target name", (m) => { def(m, "merge").params[1]!.rustName = "a"; }],
    ["two definitions have one name", (m) => { m.defs.push({ ...def(m, "work"), rustName: "other" }); }],
    ["two definitions have one target name", (m) => { m.defs.push({ ...def(m, "work"), shortName: "other" }); }],
    ["the index has another definition", (m) => { m.defByName.set("work", { ...def(m, "work") }); }],
    // From here on, the change is in what a branch reaches and not in the function itself.
    ["a helper goes back to the function", (m) => { wrap(m, "deep", () => ({ kind: "Call", fn: "main", args: [v("x"), v("x")] })); }],
    ["only the recorded calls go back to it", (m) => { def(m, "deep").calls.add("main"); }],
    ["a helper calls no definition", (m) => { wrap(m, "deep", () => ({ kind: "Call", fn: "gone", args: [] })); }],
    ["a helper passes too few arguments", (m) => { wrap(m, "deep", () => ({ kind: "Call", fn: "f", args: [] })); }],
    ["a helper has a float", (m) => { wrap(m, "deep", (body) => ({ kind: "Let", bindings: [{ name: "q", value: { kind: "F32Lit", bits: 0 } }], body })); }],
    ["a helper reads a float's bits", (m) => { wrap(m, "deep", () => ({ kind: "Prim", op: "F32.bits", args: [v("x")] })); }],
    ["a helper has an operation without its operand", (m) => { wrap(m, "deep", () => ({ kind: "Prim", op: "U32.add", args: [v("x")] })); }],
    ["a helper has an operation of another mode", (m) => { wrap(m, "deep", () => ({ kind: "Prim", op: "List.length", args: [v("x")] })); }],
    ["a helper has a branch that a proof rules out", (m) => { wrap(m, "deep", (value) => ({ kind: "Impossible", value, resultType: u32 })); }],
    ["a helper calls with a type argument", (m) => { wrap(m, "deep", () => ({ kind: "Call", fn: "f", args: [v("x")], typeArgs: [u32] })); }],
    ["a helper builds an unknown datatype", (m) => { wrap(m, "deep", (body) => ({ kind: "Let", bindings: [{ name: "q", value: { kind: "Ctor", adt: "Gone", ctor: "Go", args: [] } }], body })); }],
    ["a helper builds a generic datatype", (m) => { wrap(m, "deep", (body) => ({ kind: "Let", bindings: [{ name: "q", value: { kind: "Ctor", adt: "Pack", ctor: "Put", typeArgs: [u32], args: [v("x")] } }], body })); }],
    ["a helper takes an unknown datatype apart", (m) => { wrap(m, "deep", (body) => ({ kind: "Match", scrutinee: v("x"), arms: [{ pattern: { kind: "Ctor", adt: "Gone", ctor: "Go", binds: [] }, body }] })); }],
    ["a helper takes a list of another mode apart", (m) => { wrap(m, "deep", (body) => ({ kind: "Match", scrutinee: v("x"), arms: [{ pattern: { kind: "ListNil" }, body }] })); }],
    ["a helper binds a float", (m) => { wrap(m, "deep", (body) => ({ kind: "Let", bindings: [{ name: "q", value: v("x"), type: { kind: "F32" } }], body })); }],
    ["a helper chooses between floats", (m) => { wrap(m, "deep", (body) => ({ kind: "If", resultType: { kind: "F32" }, cond: { kind: "BoolLit", value: true }, thenBranch: body, elseBranch: body })); }],
    ["a helper returns a float", (m) => { def(m, "deep").returnType = { kind: "F32" }; }],
    ["a helper takes a float", (m) => { def(m, "deep").params[1]!.type = { kind: "F32" }; }],
    ["a helper has an erased parameter", (m) => { def(m, "deep").params[0]!.quant = "None"; }],
    ["a helper is generic", (m) => { def(m, "deep").typeParams = ["A"]; }],
  ];
  test.each(changes)("has no plan where %s", (_, change) => {
    const m = structuredClone(ir);
    change(m);
    const after = planned(m, names);
    expect(after).not.toContain("main");
    // The others do not reach the change and keep their plans. Only a mark is about the whole module.
    if (!m.defs.some((d) => d.body.kind === "Let" && d.body.bindings.some((b) => b.value.kind === "Call" && b.value.bang))) {
      expect(after).toEqual(["good", "boxes"]);
    }
  });

  const boxes: readonly (readonly [string, (m: IrModule) => void])[] = [
    ["the host holds the value", (m) => { box(m).handle = true; }],
    ["the host calls it", (m) => { box(m).given = { passed: ["value"], params: [nat], answer: nat, io: false }; }],
    ["there is no value of it", (m) => { box(m).empty = true; }],
    ["it depends on a value", (m) => { box(m).union = true; }],
    ["it is generic", (m) => { box(m).typeParams = ["A"]; }],
    ["it has a type argument", (m) => { def(m, "open").params[0]!.type = { kind: "Adt", name: "Pack", typeArgs: [u32] }; }],
    ["it is a program", (m) => { box(m).fullName = "IO.OP"; }],
    ["it is an array", (m) => { box(m).fullName = "Array"; }],
    ["it is a proof", (m) => { box(m).ctors[0]!.fullName = "EqProof.Shown"; }],
    ["it holds a float", (m) => { box(m).ctors[0]!.fields[0]!.type = { kind: "F32" }; }],
    ["it holds an unknown type", (m) => { box(m).ctors[0]!.fields[0]!.type = { kind: "Adt", name: "Gone" }; }],
    ["there are two of that name", (m) => { m.adts.push({ ...box(m) }); }],
    ["the index has another one", (m) => { m.adtByName.set("Pack", { ...box(m) }); }],
  ];
  test.each(boxes)("has no plan with a datatype inside a branch where %s", (_, change) => {
    const m = structuredClone(ir);
    change(m);
    expect(planned(m, names)).toEqual(["good", "main"]);
  });

  test("a datatype that contains itself does not stop the analysis", () => {
    const m = structuredClone(ir);
    box(m).ctors.push({ fullName: "More", shortName: "More", fields: [{ name: "next", rustName: "next", type: { kind: "Adt", name: "Pack" } }] });
    expect(planned(m, names)).toEqual(["good", "main", "boxes"]);
  });

  test("the other modes have no plan", () => {
    expect(planned({ ...ir, structural: false }, names)).toEqual([]);
    expect(planned({ ...ir, continueAction: "Go" }, names)).toEqual([]);
  });
});
