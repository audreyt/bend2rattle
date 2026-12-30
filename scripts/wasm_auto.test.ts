// not Bend: Bun harness that builds a Bend kernel with the CLI and drives the emitted pool with real module workers.
import { afterAll, afterEach, beforeAll, expect, test } from "bun:test";
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const SOURCE = `import Base

def add(a: U32, b: U32) -> U32:
  U32.add(a, b)

def square(+n: Nat) -> Nat:
  Nat.mul(n, n)

def flip(b: Bool) -> Bool:
  Bool.not(b)

def pick(b: Bool, x: F32, n: Nat) -> F32:
  match b:
    case True{}:
      x
    case False{}:
      U32.to_f32(U32.from_nat(n))

def spin(+n: Nat, +x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      spin(p, U32.add(U32.mul(x, 1664525), 1013904223))

def echo(s: String) -> String:
  s
`;

type Column = Uint32Array | Float64Array | Float32Array | Uint8Array;
interface Batches {
  readonly add: (a: Uint32Array, b: Uint32Array) => Uint32Array;
  readonly square: (n: Float64Array) => Float64Array;
  readonly flip: (b: Uint8Array) => Uint8Array;
  readonly pick: (b: Uint8Array, x: Float32Array, n: Float64Array) => Float32Array;
  readonly spin: (n: Float64Array, x: Uint32Array) => Uint32Array;
}
interface Task { readonly name: string; readonly columns: readonly Column[] }
interface Pool {
  readonly call: { add(x: number, y: number): Promise<number> };
  readonly batch: { readonly [K in keyof Batches]: (...args: Parameters<Batches[K]>) => Promise<ReturnType<Batches[K]>> };
  close(): void;
}
interface Dispatch { _fork(tasks: readonly Task[]): Promise<Column[]> }
interface PoolModule {
  createPool(size: number): Pool;
  createAutoPool(options?: { readonly maxWorkers?: number; readonly minRows?: number }): Pool;
}
interface Policy {
  lanes(rows: number, capacity: number, minRows: number): number;
  cut(rows: number, lanes: number, i: number): number;
}

const dir = mkdtempSync(join(import.meta.dir, ".wasm-auto-"));
const wasm = join(dir, "out/wasm");
const load = (folder: string, file: string) => import(pathToFileURL(join(folder, file)).href);
let entry: PoolModule;
let policy: Policy;
let direct: Batches;

beforeAll(async () => {
  writeFileSync(join(dir, "kernel.bend"), SOURCE);
  const cli = Bun.spawnSync([process.execPath, join(import.meta.dir, "../src/cli.ts"), "--structural", "--wasm",
    "--kernel", join(dir, "kernel.bend"), "--crate-name", "auto", "--out", join(dir, "out")], { env: process.env });
  expect(cli.exitCode, cli.stderr.toString() + cli.stdout.toString()).toBe(0);
  entry = await load(wasm, "pool.js");
  policy = (await load(wasm, "cpu-policy.js")).default;
  direct = (await load(wasm, "index.js")).batch;
}, 60_000);
afterAll(() => rmSync(dir, { recursive: true, force: true }));

/** The emitted files again, as modules of their own, with some of them replaced. */
function variant(name: string, files: Readonly<Record<string, string>>): string {
  const folder = join(dir, name);
  cpSync(wasm, folder, { recursive: true });
  for (const [file, text] of Object.entries(files)) writeFileSync(join(folder, file), text);
  return folder;
}

// Real workers. Only their number and the size of each message are noted.
const RealWorker = globalThis.Worker;
const realCores = Object.getOwnPropertyDescriptor(navigator, "hardwareConcurrency");
let started = 0;
let sent: { readonly worker: number; readonly name: string; readonly rows: number }[] = [];
class NotedWorker extends RealWorker {
  readonly index = started++;
  override postMessage(message: { readonly name: string; readonly columns: readonly Column[] }, transfer: never) {
    sent.push({ worker: this.index, name: message.name, rows: message.columns[0]?.length ?? -1 });
    super.postMessage(message, transfer);
  }
}
/** Null is a host without workers. */
function host(cores: unknown, Worker: typeof RealWorker | null = NotedWorker) {
  started = 0;
  sent = [];
  Object.defineProperty(navigator, "hardwareConcurrency", { configurable: true, get: () => cores });
  Object.defineProperty(globalThis, "Worker", { configurable: true, writable: true, value: Worker ?? undefined });
}
const pools: Pool[] = [];
const auto = (options?: Parameters<PoolModule["createAutoPool"]>[0], from = entry) => {
  const pool = from.createAutoPool(options);
  pools.push(pool);
  return pool;
};
const fixed = (size: number, from = entry) => {
  const pool = from.createPool(size);
  pools.push(pool);
  return pool;
};
afterEach(() => {
  for (const pool of pools.splice(0)) pool.close();
  Object.defineProperty(globalThis, "Worker", { configurable: true, writable: true, value: RealWorker });
  if (realCores) Object.defineProperty(navigator, "hardwareConcurrency", realCores);
  else Reflect.deleteProperty(navigator, "hardwareConcurrency");
});

// Await the promise itself. Bun's rejects matcher cannot drive another worker message.
const failure = (promise: Promise<unknown>) => promise.then((value) => { throw new Error(`no failure, but ${String(value).slice(0, 80)}`); }, (cause: unknown) => cause);
const ramp = (rows: number, from = 0) => Uint32Array.from({ length: rows }, (_, i) => i * 7 + from);
const sizes = (rows: number, count: number) => Array.from({ length: count }, (_, i) => Math.floor((i + 1) * rows / count) - Math.floor(i * rows / count));

test("an automatic pool starts no worker and does not load index.js before a call needs it", async () => {
  const folder = variant("lazy", { "index.js": 'throw new Error("index.js was loaded");\n' });
  host(4);
  const pool = auto({}, await load(folder, "pool.js"));
  expect(await pool.batch.add(new Uint32Array(), new Uint32Array())).toEqual(new Uint32Array());
  expect(await failure(pool.batch.add(new Uint32Array(1), new Uint32Array(2)))).toBeInstanceOf(RangeError);
  expect(await failure(Reflect.apply(pool.batch.add, null, [new Uint32Array(1)]))).toBeInstanceOf(TypeError);
  expect(await failure(Reflect.apply(pool.batch.add, null, [new Int32Array(1), new Uint32Array(1)]))).toBeInstanceOf(TypeError);
  expect(started).toBe(0);
  // A small batch is the first to need it, on this thread.
  expect(await failure(pool.batch.add(new Uint32Array(1), new Uint32Array(1)))).toMatchObject({ message: "index.js was loaded" });
  expect(started).toBe(0);
});

test("small batches stay on this thread, and large ones follow the policy in uneven parts", async () => {
  host(3);
  const pool = auto();
  const small = ramp(1023);
  expect(await pool.batch.add(small, small)).toEqual(direct.add(small, small));
  expect(started).toBe(0);
  for (const rows of [3 * 1024 + 1, 10_000, 65_537]) {
    sent = [];
    const x = ramp(rows);
    expect(await pool.batch.add(x, x)).toEqual(direct.add(x, x));
    const count = policy.lanes(rows, 3, 1024);
    expect(count).toBe(3);
    expect(sent).toEqual(Array.from({ length: count }, (_, i) => ({ worker: i, name: "add", rows: policy.cut(rows, count, i + 1) - policy.cut(rows, count, i) })));
    expect(new Set(sent.map((part) => part.rows)).size).toBeGreaterThan(1);
  }
  // The same three workers served every batch.
  expect(started).toBe(3);
  // Around the default threshold, the policy alone says what is small.
  for (const rows of [1024, 1025, 2047, 2048, 2049, 3071, 3072]) {
    sent = [];
    expect(await pool.batch.add(ramp(rows), ramp(rows))).toEqual(direct.add(ramp(rows), ramp(rows)));
    const count = policy.lanes(rows, 3, 1024);
    expect([rows, sent.length]).toEqual([rows, count === 1 ? 0 : count]);
  }
  expect(await auto({ minRows: 1 }).batch.add(ramp(2), ramp(2))).toEqual(direct.add(ramp(2), ramp(2)));
  expect(started).toBe(5);
});

test("a pool takes no more workers than the cores, the caller's maximum, and eight even with a higher maximum", async () => {
  const x = ramp(20);
  const expected = direct.add(x, x);
  for (const [cores, maxWorkers, workers] of [
    [2, undefined, 2], [64, undefined, 8], [64, 3, 3], [64, 12, 8], [2, 16, 2], [1, 4, 0], [1, undefined, 0], [4, 1, 0],
    // Some hosts do not tell.
    [undefined, undefined, 0], [undefined, 3, 3], [0, 2, 2], [NaN, undefined, 0],
  ] as const) {
    host(cores);
    const pool = auto({ minRows: 1, ...(maxWorkers === undefined ? {} : { maxWorkers }) });
    expect(await pool.batch.add(x, x)).toEqual(expected);
    expect([cores, maxWorkers, started]).toEqual([cores, maxWorkers, workers]);
    pool.close();
  }
}, 30_000);

test("refuses sizes that are not whole numbers in range", () => {
  for (const maxWorkers of [0, -1, 1.5, 257, NaN, Infinity]) expect(() => entry.createAutoPool({ maxWorkers })).toThrow(RangeError);
  for (const minRows of [0, -1, 1.5, NaN, Infinity, 2 ** 31]) expect(() => entry.createAutoPool({ minRows })).toThrow(RangeError);
  for (const size of [0, 257, 1.5]) expect(() => entry.createPool(size)).toThrow(RangeError);
  expect(() => Reflect.apply(entry.createAutoPool, null, [{ maxWorkers: "4" }])).toThrow(RangeError);
});

test("createPool keeps its split, whatever the host says about its cores", async () => {
  host(1);
  for (const [size, rows] of [[3, 17], [5, 2], [1, 9], [4, 1000]] as const) {
    started = 0;
    sent = [];
    const x = ramp(rows, 5);
    expect(await fixed(size).batch.add(x, x)).toEqual(direct.add(x, x));
    const count = Math.min(size, rows);
    expect(started).toBe(count);
    expect(sent.map((part) => part.rows)).toEqual(sizes(rows, count));
  }
});

test("changes to overlapping columns after the call reach neither workers nor this thread", async () => {
  host(4);
  const fresh = await load(variant("snapshot", {}), "pool.js");
  for (const rows of [40, 9_001]) {
    // The first call of the fresh module also waits for index.js.
    const pool = auto({}, fresh);
    const source = ramp(rows + 5, 3);
    const left = source.subarray(0, rows);
    const right = source.subarray(5);
    const expected = direct.add(left, right);
    const job = pool.batch.add(left, right);
    source.fill(0);
    expect(await job).toEqual(expected);
    expect(source.length).toBe(rows + 5);
  }
  const bits = Uint8Array.from({ length: 5000 }, (_, i) => i % 2);
  const x = Float32Array.from({ length: 5000 }, (_, i) => (i % 5 ? i / 3 : i % 10 ? NaN : -0));
  const n = Float64Array.from({ length: 5000 }, (_, i) => i);
  const answer = await auto().batch.pick(bits, x, n);
  expect(answer).toBeInstanceOf(Float32Array);
  expect(new Uint32Array(answer.buffer)).toEqual(new Uint32Array(direct.pick(bits, x, n).buffer));
  expect(await auto().batch.flip(bits)).toEqual(direct.flip(bits));
});

test("answers keep their order when parts and batches finish out of order", async () => {
  host(4);
  const pool = auto({ minRows: 1 });
  // The first part takes the longest.
  const turns = Float64Array.from({ length: 11 }, (_, i) => (i < 3 ? 2_000_000 : i));
  const seeds = ramp(11, 1);
  const quick = ramp(6);
  const [slow, fast] = await Promise.all([pool.batch.spin(turns, seeds), pool.batch.add(quick, quick)]);
  expect(slow).toEqual(direct.spin(turns, seeds));
  expect(fast).toEqual(direct.add(quick, quick));
});

test("a trap rejects one batch and leaves the workers and this thread usable", async () => {
  for (const minRows of [1, 1024]) {
    host(3);
    const pool = auto({ minRows });
    const good = new Float64Array([3, 4, 5, 6, 7]);
    const bad = new Float64Array([3, 4, 5, 6, 2 ** 40]);
    const jobs = [pool.batch.square(bad), pool.batch.square(good), pool.batch.square(new Float64Array([2 ** 27, 2 ** 40, 1])), pool.batch.square(good)] as const;
    expect(await failure(jobs[0])).toMatchObject({ message: expect.stringContaining("square stopped") });
    expect(await jobs[1]).toEqual(new Float64Array([9, 16, 25, 36, 49]));
    // Rows fail in their order: here an answer that is too large, and only then a trap.
    expect(await failure(jobs[2])).toBeInstanceOf(RangeError);
    expect(await jobs[3]).toEqual(new Float64Array([9, 16, 25, 36, 49]));
    expect(started).toBe(minRows === 1 ? 3 : 0);
  }
});

test("a wrong value outranks an earlier trap on any number of cores, as in the direct batch", async () => {
  const mixed = new Float64Array([2 ** 40, 1, 2, 1.5]);
  expect(() => direct.square(mixed)).toThrow(TypeError);
  for (const cores of [1, 2, 4]) {
    host(cores);
    expect(await failure(auto({ minRows: 1 }).batch.square(mixed))).toBeInstanceOf(TypeError);
    expect(started).toBe(cores === 1 ? 0 : cores);
  }
  // createPool still reports the first part that failed.
  const cause = await failure(fixed(4).batch.square(mixed));
  expect(cause).not.toBeInstanceOf(TypeError);
  expect(cause).toMatchObject({ message: expect.stringContaining("square stopped") });
});

test("a worker that fails after dispatch rejects the batch, and nothing runs again here", async () => {
  const noted = `globalThis.b2r_index_loads = (globalThis.b2r_index_loads ?? 0) + 1;\n${readFileSync(join(wasm, "index.js"), "utf8")}`;
  const loads = () => Reflect.get(globalThis, "b2r_index_loads");
  for (const [name, worker] of [
    ["crash", 'self.onmessage = () => { setTimeout(() => { throw new Error("worker crashed"); }); };\n'],
    ["unloadable", 'import "./missing.js";\n'],
  ] as const) {
    const folder = variant(name, { "worker.js": worker, "index.js": noted });
    host(2);
    const pool = auto({ minRows: 2 }, await load(folder, "pool.js"));
    const jobs = [pool.batch.add(ramp(8), ramp(8)), pool.batch.add(ramp(9), ramp(9))].map(failure);
    const [first, second] = await Promise.all(jobs);
    expect(first).toBeInstanceOf(Error);
    if (name === "crash") expect(first).toMatchObject({ message: expect.stringContaining("worker crashed") });
    expect(second).toBe(first);
    // The pool is closed for small batches too, with the same reason.
    expect(await failure(pool.batch.add(ramp(1), ramp(1)))).toBe(first);
    expect(await failure(pool.call.add(0, 0))).toBe(first);
    expect(loads()).toBeUndefined();
  }
  // The counter does count: without workers, the same files do load index.js here.
  host(2, null);
  expect(await auto({}, await load(join(dir, "crash"), "pool.js")).batch.add(ramp(8), ramp(8))).toEqual(direct.add(ramp(8), ramp(8)));
  expect(loads()).toBe(1);
  Reflect.deleteProperty(globalThis, "b2r_index_loads");
});

test("runs here if the host has no Worker or refuses to start one", async () => {
  const x = ramp(9_000);
  const expected = direct.add(x, x);
  host(8, null);
  expect(await auto().batch.add(x, x)).toEqual(expected);
  expect(await auto().call.add(4, 5)).toBe(9);
  expect(await failure(fixed(2).batch.add(x, x))).toBeInstanceOf(Error);

  // The second worker is refused, after the first one started and before either has work.
  let terminated = 0;
  class Refused extends NotedWorker {
    override terminate() { terminated++; return super.terminate(); }
    constructor(...args: ConstructorParameters<typeof RealWorker>) {
      if (started === 1) throw new Error("worker refused");
      super(...args);
    }
  }
  host(8, Refused);
  const pool = auto();
  expect(await pool.batch.add(x, x)).toEqual(expected);
  expect(await pool.batch.add(x, x)).toEqual(expected);
  expect(await pool.call.add(4, 5)).toBe(9);
  expect([started, terminated, sent]).toEqual([1, 1, []]);
  host(8, Refused);
  const strict = fixed(2);
  expect(await failure(strict.batch.add(x, x))).toMatchObject({ message: "worker refused" });
  expect(await failure(strict.batch.add(x, x))).toMatchObject({ message: "worker refused" });
  expect(sent).toEqual([]);
});

test("close rejects what runs, what waits and what comes later, and can be repeated", async () => {
  const closed = { message: "Wasm pool closed" };
  host(2);
  const fresh = await load(variant("close", {}), "pool.js");
  const pool = auto({ minRows: 4 }, fresh);
  const long = new Float64Array(8).fill(20_000_000);
  const jobs = [pool.batch.spin(long, ramp(8)), pool.batch.add(ramp(8), ramp(8)), pool.batch.add(ramp(2), ramp(2)),
    pool.call.add(0, 0)].map(failure);
  pool.close();
  pool.close();
  for (const cause of await Promise.all(jobs)) expect(cause).toMatchObject(closed);
  expect(await failure(pool.batch.add(new Uint32Array(), new Uint32Array()))).toMatchObject(closed);
  expect(await failure(pool.call.add(0, 0))).toMatchObject(closed);
  // Another pool of the same module does not notice.
  expect(await auto({ minRows: 4 }, fresh).batch.add(ramp(8), ramp(8))).toEqual(direct.add(ramp(8), ramp(8)));
});

// Expose the internal task protocol only in a test copy. The real public
// call interface (including the branch planner) is covered in cpu.test.ts.
async function protocol() {
  const folder = variant("protocol", { "fork.js":
    "export function calls(_signatures, _plans, run) { return { _fork: run }; }" });
  return await load(folder, "pool.js") as PoolModule;
}

test("_fork sends single rows in turn and returns them in the order of the tasks", async () => {
  host(3);
  const pool = auto({}, await protocol()).call as unknown as Dispatch;
  const cell = new Uint32Array([40]);
  const tasks: Task[] = [
    { name: "spin", columns: [new Float64Array([3_000_000]), new Uint32Array([1])] },
    { name: "add", columns: [cell, cell] },
    { name: "flip", columns: [new Uint8Array([1])] },
    { name: "square", columns: [new Float64Array([12])] },
    { name: "pick", columns: [new Uint8Array([1]), new Float32Array([-0]), new Float64Array([7])] },
  ];
  const spun = direct.spin(new Float64Array([3_000_000]), new Uint32Array([1]));
  const job = pool._fork(tasks);
  cell.fill(0);
  expect(await job).toEqual([spun, new Uint32Array([80]), new Uint8Array([0]), new Float64Array([144]), new Float32Array([-0])]);
  expect(cell.length).toBe(1);
  // Messages leave when a worker is free, but each worker has its own turns.
  const turns = (worker: number) => sent.filter((part) => part.worker === worker).map((part) => part.name);
  expect([turns(0), turns(1), turns(2)]).toEqual([["spin", "square"], ["add", "pick"], ["flip"]]);
  expect(sent.every((part) => part.rows === 1)).toBe(true);
  // A single lane stays local. The next fork resumes where this one stopped.
  sent = [];
  expect(await pool._fork([{ name: "flip", columns: [new Uint8Array([0])] }])).toEqual([new Uint8Array([1])]);
  expect(sent).toEqual([]);
  const pair = [0, 1].map(b => ({ name: "flip", columns: [Uint8Array.of(b)] }));
  expect(await pool._fork(pair)).toEqual([Uint8Array.of(1), Uint8Array.of(0)]);
  expect(sent.map(part => part.worker).sort()).toEqual([0, 2]);
  expect(started).toBe(3);
  expect(await pool._fork([])).toEqual([]);

  // The first task that failed decides, and the workers go on.
  const cause = await failure(pool._fork([
    { name: "add", columns: [ramp(1), ramp(1)] },
    { name: "square", columns: [new Float64Array([2 ** 40])] },
    { name: "square", columns: [new Float64Array([1.5])] },
  ]));
  expect(cause).toMatchObject({ message: expect.stringContaining("square stopped") });
  expect(await pool._fork([3, 4, 5].map((n) => ({ name: "square", columns: [new Float64Array([n])] })))).toEqual([9, 16, 25].map((n) => new Float64Array([n])));

  // A task that is wrong in itself stops the call before anything is sent.
  sent = [];
  const good = { name: "add", columns: [ramp(1), ramp(1)] };
  expect(await failure(pool._fork([good, { name: "echo", columns: [ramp(1)] }]))).toBeInstanceOf(TypeError);
  expect(await failure(pool._fork([good, { name: "toString", columns: [] }]))).toBeInstanceOf(TypeError);
  expect(await failure(pool._fork([good, { name: "add", columns: [ramp(2), ramp(2)] }]))).toBeInstanceOf(RangeError);
  expect(await failure(pool._fork([good, { name: "add", columns: [ramp(1)] }]))).toBeInstanceOf(TypeError);
  expect(sent).toEqual([]);
});

test("_fork runs here in a pool of one", async () => {
  host(1);
  const tasks = [{ name: "square", columns: [new Float64Array([9])] }, { name: "add", columns: [ramp(1, 1), ramp(1, 2)] }];
  const entry = await protocol();
  for (const p of [auto({}, entry), auto({ maxWorkers: 1 }, entry), fixed(1, entry)]) {
    const pool = p.call as unknown as Dispatch;
    expect(await pool._fork(tasks)).toEqual([new Float64Array([81]), new Uint32Array([3])]);
    expect(await failure(pool._fork([{ name: "square", columns: [new Float64Array([2 ** 40])] }]))).toMatchObject({ message: expect.stringContaining("square stopped") });
  }
  expect(started).toBe(0);
});

test("pool.d.ts has the automatic pool and not the internal method, and index.js never mentions a pool", () => {
  const probe = join(dir, "probe.ts");
  writeFileSync(probe, `
import { batch } from "./out/wasm/index.js";
import { createAutoPool, createPool, type AutoPoolOptions } from "./out/wasm/pool.js";
const options: AutoPoolOptions = { maxWorkers: 2, minRows: 10 };
const pool: ReturnType<typeof createPool> = createAutoPool(options);
createAutoPool();
createAutoPool({});
export const names: Record<keyof typeof batch, true> & Record<keyof typeof pool.batch, true> = { add: true, square: true, flip: true, pick: true, spin: true };
export const answer: Promise<Uint32Array> = pool.batch.spin(new Float64Array(1), new Uint32Array(1));
export const result: Promise<number> = pool.call.add(1, 2);
// @ts-expect-error not a scalar
pool.call.echo("hi");
// @ts-expect-error internal
pool._fork([]);
// @ts-expect-error not an option
createAutoPool({ workers: 2 });
// @ts-expect-error wrong column
pool.batch.add(new Float64Array(1), new Uint32Array(1));
`);
  const check = Bun.spawnSync([process.execPath, "check", "--no-script", probe], { env: process.env });
  expect(check.exitCode, check.stderr.toString() + check.stdout.toString()).toBe(0);
  expect(readFileSync(join(wasm, "pool.d.ts"), "utf8")).not.toContain("_fork");
  expect(readFileSync(join(wasm, "index.js"), "utf8")).not.toMatch(/pool|worker|cpu-policy/i);
  expect(readFileSync(join(wasm, "pool.js"), "utf8")).not.toContain("SharedArrayBuffer");
});

// Simulate a Node host that exposes neither Worker nor getBuiltinModule.
test.skipIf(!Bun.which("node"))("Node runs the same entry without workers", () => {
  const script = join(dir, "node.mjs");
  writeFileSync(script, `
import { createAutoPool } from "./out/wasm/pool.js";
Object.defineProperty(globalThis, "Worker", {value: undefined});
Object.defineProperty(process, "getBuiltinModule", {value: undefined});
const pool = createAutoPool({ maxWorkers: 4, minRows: 1 });
const x = Uint32Array.from({ length: 5000 }, (_, i) => i);
const job = pool.batch.add(x, x);
x.fill(0);
const sum = (await job).reduce((a, b) => a + b, 0);
const one = await pool.call.square(9);
const trap = await pool.batch.square(new Float64Array([2 ** 40])).catch((cause) => cause.message);
pool.close();
console.log(JSON.stringify([sum, one, trap.startsWith("batch.square stopped")]));
`);
  const node = Bun.spawnSync(["node", script], { env: process.env });
  expect(node.stdout.toString().trim(), node.stderr.toString()).toBe("[24995000,81,true]");
});

// No web Worker shim. Observe transfers to real Node worker_threads in both
// pool modes, including an abrupt exit with pending work.
test.skipIf(!Bun.which("node"))("Node with getBuiltinModule distributes work, reuses threads and detects exit", () => {
  const script = join(dir, "native.mjs");
  writeFileSync(script, `// not Bend: inspect the live Node thread protocol.
import { Worker } from 'node:worker_threads';
import { createPool, createAutoPool } from './out/wasm/pool.js';
if (!process.getBuiltinModule) { console.log('old Node'); process.exit(0); }
Object.defineProperty(globalThis, 'Worker', {value: undefined});
Object.defineProperty(globalThis, 'navigator', {value: {hardwareConcurrency: 2}});
const sent = new Set();
const send = Worker.prototype.postMessage;
Worker.prototype.postMessage = function (...args) {
  sent.add(this);
  return send.apply(this, args);
};
const x = Uint32Array.of(3, 4, 5, 6, 7);
for (const p of [createAutoPool({minRows: 1}), createPool(2)]) {
  try {
    if (sent.size) throw new Error('not lazy');
    for (let i = 0; i < 2; i++) {
      const a = await p.batch.add(x, x);
      if (String(a) !== '6,8,10,12,14' || sent.size !== 2) throw new Error('expected two persistent workers: ' + sent.size);
    }
    await Promise.all([...sent].map(w => w.terminate()));
    if (!await p.batch.add(x, x).then(() => false, err => err instanceof Error)) throw new Error('accepted after failure');
  } finally {
    p.close();
    sent.clear();
  }
}
console.log('ok');`);
  const node = Bun.spawnSync(["node", script], { timeout: 10000 });
  expect(node.exitCode, node.stderr.toString()).toBe(0);
  expect(node.stdout.toString().trim()).toMatch(/^(ok|old Node)$/);
}, 15000);
