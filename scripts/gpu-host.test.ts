// What src/gpu-host.js does in a page of headless Chrome, with WebGPU on SwiftShader.
// The kernels are written by hand to the contract that src/gpu.ts emits to.
import { afterAll, beforeAll, expect, test } from "bun:test";
import { readdirSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { NO_GPU, type Page, withBrowser } from "./gpu-browser.ts";

interface Kernel {
  readonly fn: string;
  readonly wgsl: string;
  readonly layout: { readonly args: number; readonly answer: number; readonly task: number; readonly node: number; readonly heap: boolean };
  readonly approximate: boolean;
}
interface Ran { readonly answer?: readonly number[]; readonly heap?: readonly number[]; readonly dispatches?: number; readonly refused?: string }

// `target` is a reserved word of WGSL, so P names it `lanes`.
const COMMON = `
struct Params { lanes: u32, taskCap: u32, nodeCap: u32, heapCap: u32, stepCap: u32, p5: u32, p6: u32, p7: u32 }
@group(0) @binding(0) var<uniform> P: Params;
@group(0) @binding(1) var<storage, read_write> ctl: array<atomic<u32>, 16>;
@group(0) @binding(2) var<storage, read> tin: array<u32>;
@group(0) @binding(3) var<storage, read_write> tout: array<u32>;
@group(0) @binding(4) var<storage, read> ain: array<u32, 4>;
@group(0) @binding(5) var<storage, read_write> aout: array<atomic<u32>, 4>;
@group(0) @binding(6) var<storage, read_write> nodes: array<atomic<u32>>;

fn fail(code: u32) {
  loop {
    let was = atomicCompareExchangeWeak(&ctl[0], 0u, code);
    if (was.exchanged || was.old_value != 0u) { break; }
  }
}
@compute @workgroup_size(1) fn reset() {
  atomicStore(&aout[0], 0u); atomicStore(&aout[1], 1u); atomicStore(&aout[2], 1u); atomicStore(&aout[3], 0u);
}
`;

/** sum(depth, index): the leaves below it are numbered from index << depth, and each is worth its number + 1. */
const SUM: Kernel = {
  fn: "sum",
  layout: { args: 2, answer: 1, task: 8, node: 5, heap: false },
  approximate: false,
  wgsl: `${COMMON}
const TASK = 8u;
const NODE = 5u; // pending, parent, slot, and the two answers
fn push(fid: u32, parent: u32, slot: u32, gen: u32, a: u32, b: u32) {
  let i = atomicAdd(&aout[3], 1u);
  if (i >= P.taskCap) { fail(4u); return; }
  atomicMax(&aout[0], i / 64u + 1u);
  let at = i * TASK;
  tout[at] = fid; tout[at + 1u] = parent; tout[at + 2u] = slot; tout[at + 3u] = atomicAdd(&ctl[4], 1u);
  tout[at + 4u] = gen; tout[at + 5u] = 0u; tout[at + 6u] = a; tout[at + 7u] = b;
}
fn finish(parent: u32, slot: u32, gen: u32, value: u32) {
  if (parent == 0u) { atomicStore(&nodes[0], value); atomicStore(&ctl[1], 1u); return; }
  let base = parent * NODE;
  atomicStore(&nodes[base + 3u + slot], value);
  if (atomicSub(&nodes[base], 1u) == 1u) { push(1u, parent, 0u, gen, 0u, 0u); }
}
@compute @workgroup_size(64) fn step(@builtin(global_invocation_id) lane: vec3u) {
  if (lane.x >= ain[3] || atomicLoad(&ctl[0]) != 0u) { return; }
  let at = lane.x * TASK;
  let parent = tin[at + 1u]; let slot = tin[at + 2u]; let gen = tin[at + 4u];
  if (tin[at] == 1u) {
    // After the join: parent is the node that both answers are in.
    let base = parent * NODE;
    finish(atomicLoad(&nodes[base + 1u]), atomicLoad(&nodes[base + 2u]), gen, atomicLoad(&nodes[base + 3u]) + atomicLoad(&nodes[base + 4u]));
    return;
  }
  let depth = tin[at + 6u]; let index = tin[at + 7u];
  if (depth > 0u && ain[3] < P.lanes) {
    let node = atomicAdd(&ctl[2], 1u);
    if (node >= P.nodeCap) { fail(3u); return; }
    let base = node * NODE;
    atomicStore(&nodes[base], 2u); atomicStore(&nodes[base + 1u], parent); atomicStore(&nodes[base + 2u], slot);
    push(0u, node, 0u, gen + 1u, depth - 1u, 2u * index);
    push(0u, node, 1u, gen + 1u, depth - 1u, 2u * index + 1u);
    return;
  }
  var sum = 0u;
  for (var i = 0u; i < (1u << depth); i++) {
    if (i >= P.stepCap) { fail(8u); return; }
    sum += (index << depth) + i + 1u;
  }
  finish(parent, slot, gen, sum);
}`,
};

/** twice(array, again): doubles the items in place, and answers their sum and a new array of them in reverse. */
const TWICE: Kernel = {
  fn: "twice",
  layout: { args: 3, answer: 3, task: 9, node: 1, heap: true },
  approximate: false,
  wgsl: `${COMMON}
@group(0) @binding(7) var<storage, read_write> items: array<atomic<u32>>;
@group(0) @binding(8) var<storage, read_write> shadow: array<atomic<u32>>;
@compute @workgroup_size(64) fn step(@builtin(global_invocation_id) lane: vec3u) {
  if (lane.x >= ain[3] || atomicLoad(&ctl[0]) != 0u) { return; }
  let first = tin[6]; let n = 1u << tin[7];
  let to = atomicAdd(&ctl[3], n);
  if (to + n > P.heapCap) { fail(5u); return; }
  var sum = 0u;
  for (var i = 0u; i < n; i++) {
    // A word of the shadow that is not 0 was touched before: in this run, or in one that the runtime did not clear.
    if (atomicExchange(&shadow[first + i], 1u) != 0u) { fail(6u); return; }
    let item = 2u * atomicLoad(&items[first + i]);
    atomicStore(&items[first + i], item);
    atomicStore(&items[to + n - 1u - i], item);
    sum += item;
  }
  if (tin[8] == 1u && atomicExchange(&shadow[first], 1u) != 0u) { fail(6u); return; }
  atomicStore(&nodes[0], sum); atomicStore(&nodes[1], to); atomicStore(&nodes[2], tin[7]);
  atomicStore(&ctl[1], 1u);
}`,
};

/** take(n): takes n more words of the heap, and answers where they start. */
const TAKE: Kernel = {
  fn: "take",
  layout: { args: 1, answer: 1, task: 7, node: 1, heap: true },
  approximate: false,
  wgsl: `${COMMON}
@group(0) @binding(7) var<storage, read_write> items: array<atomic<u32>>;
@group(0) @binding(8) var<storage, read_write> shadow: array<atomic<u32>>;
@compute @workgroup_size(64) fn step(@builtin(global_invocation_id) lane: vec3u) {
  if (lane.x >= ain[3] || atomicLoad(&ctl[0]) != 0u) { return; }
  let to = atomicAdd(&ctl[3], tin[6]);
  if (to + tin[6] > P.heapCap) { fail(5u); return; }
  atomicStore(&items[to + tin[6] - 1u], atomicLoad(&shadow[0]) + 5u);
  atomicStore(&nodes[0], to);
  atomicStore(&ctl[1], 1u);
}`,
};

/** stop(code): answers 7 for 0, ends without an answer for 100, and else reports the code. */
const STOP: Kernel = {
  fn: "stop",
  layout: { args: 1, answer: 1, task: 7, node: 1, heap: false },
  approximate: false,
  wgsl: `${COMMON}
@compute @workgroup_size(64) fn step(@builtin(global_invocation_id) lane: vec3u) {
  if (lane.x >= ain[3] || atomicLoad(&ctl[0]) != 0u) { return; }
  let code = tin[6];
  if (code == 100u) { return; }
  if (code != 0u) { fail(code); return; }
  atomicStore(&nodes[0], 7u);
  atomicStore(&ctl[1], 1u);
}`,
};

// Neither a Uint32Array nor a class crosses the DevTools protocol.
const SETUP = `(async () => {
  globalThis.host = await import("/gpu-host.js");
  globalThis.go = async (gpu, kernel, args, heap = [], ...more) => {
    try {
      const { answer, heap: items, dispatches } = await gpu.run(kernel, new Uint32Array(args), new Uint32Array(heap), ...more);
      return { answer: [...answer], heap: [...items], dispatches };
    } catch (error) {
      if (!(error instanceof host.GpuUnavailable)) throw error;
      return { refused: error.message };
    }
  };
  globalThis.goWith = async (options, ...run) => {
    const own = await host.openGpu(options);
    try { return await go(own, ...run); } finally { own.close(); }
  };
  globalThis.gpu = await host.openGpu({ target: 64 });
})()`;

const SRC = join(import.meta.dir, "../src");
const ITEMS = [1, 2, 3, 4, 5, 6, 7, 8];
const TWICE_ITEMS = { answer: [72, 8, 3], heap: [2, 4, 6, 8, 10, 12, 14, 16, 16, 14, 12, 10, 8, 6, 4, 2], dispatches: 1 };
const sum = (d: number, dispatches: number): Ran => ({ answer: [2 ** d * (2 ** d + 1) / 2], heap: [], dispatches });
const urls: string[] = [];
let page: Page;
let leave = () => {};
let closed: Promise<void> = Promise.resolve();

const inPage = <T>(body: string, ...args: unknown[]) => page.evaluate(`(async (...$) => { ${body} })(...${JSON.stringify(args)})`) as Promise<T>;
const run = (kernel: Kernel, args: readonly number[], ...more: unknown[]) => inPage<Ran>("return go(gpu, ...$)", kernel, args, ...more);
const runWith = (options: object, kernel: Kernel, args: readonly number[]) => inPage<Ran>("return goWith(...$)", options, kernel, args);
const why = async (ran: Promise<Ran>) => {
  const { refused } = await ran;
  if (refused === undefined) throw new Error("it was not refused");
  return refused.slice(refused.indexOf(": ") + 2);
};

beforeAll(async () => {
  const opened = Promise.withResolvers<Page>();
  const left = new Promise<void>((done) => { leave = done; });
  closed = withBrowser((it) => { opened.resolve(it); return left; }, SRC);
  closed.catch(opened.reject);
  page = await opened.promise;
  urls.push(page.url);
  await page.evaluate(SETUP);
}, 60_000);
afterAll(async () => {
  leave();
  await closed;
});

// With 64 lanes it forks at 1, 2, ... 32 tasks, runs 64 tasks to their ends, and joins in as many dispatches again.
test.each([[0, 1], [1, 3], [7, 13], [16, 13]])("sums 2^%i leaves in %i dispatches", async (d, dispatches) => {
  expect(await run(SUM, [d, 0])).toEqual(sum(d, dispatches));
});

test("forks down to 16384 tasks with the caps it has by itself", async () => {
  expect(await runWith({}, SUM, [16, 0])).toEqual(sum(16, 29));
});

test("carries the heap in and out, and clears the shadow between runs", async () => {
  for (let i = 0; i < 2; i++) expect(await run(TWICE, [0, 3, 0], ITEMS)).toEqual(TWICE_ITEMS);
  expect(await run(TWICE, [0, 3, 0], ITEMS, 16)).toEqual(TWICE_ITEMS);
});

test("gives each error of a kernel its own reason", async () => {
  const reasons: string[] = [];
  for (const code of [1, 2, 3, 4, 5, 6, 7, 8, 9, 100]) reasons.push(await why(run(STOP, [code])));
  expect(new Set(reasons).size).toBe(reasons.length);
  expect(await why(runWith({ target: 64, nodeCap: 4 }, SUM, [7, 0]))).toBe(reasons[2]!);
  expect(await why(runWith({ target: 64, taskCap: 8 }, SUM, [7, 0]))).toBe(reasons[3]!);
  expect(await why(run(TWICE, [0, 3, 0], ITEMS, 12))).toBe(reasons[4]!);
  expect(await why(run(TWICE, [0, 3, 1], ITEMS))).toBe(reasons[5]!);
  expect(await why(runWith({ target: 1, stepCap: 10 }, SUM, [7, 0]))).toBe(reasons[7]!);
  expect(await run(STOP, [0])).toEqual({ answer: [7], heap: [], dispatches: 1 });
});

test("starts again with more room, unless the caller set a limit", async () => {
  const { answer, heap } = await run(TAKE, [1 << 20], [3, 4]);
  expect(answer).toEqual([2]);
  expect([heap!.length, heap![0], heap![1], heap!.at(-1)]).toEqual([2 + (1 << 20), 3, 4, 5]);
  expect(await why(run(TAKE, [1 << 20], [3, 4], 1 << 16))).toContain("heap");
  // More than any buffer that it would make by itself. What failed must not spoil the next run.
  expect(await why(run(TAKE, [1 << 27], [3, 4]))).toContain("heap");
  expect((await run(STOP, [0])).answer).toEqual([7]);
});

test("grows to the ceiling without stopping short, respects maxBuffer, and remembers needed room", async () => {
  const res = await inPage<{
    atCap: { answer?: number[]; len?: number; last?: number; refused?: string };
    overCap: { refused?: string };
    reach26: { answer?: number[]; refused?: string };
    submits1: number;
    submits2: number;
  }>(`
    const [take] = $;
    const capped = await host.openGpu({ target: 64, maxBuffer: 4 * (1 << 20) });
    const tryRun = async (g, k, args) => {
      try {
        const r = await g.run(k, new Uint32Array(args), new Uint32Array(0));
        return { answer: [...r.answer], len: r.heap.length, last: r.heap.length ? r.heap[r.heap.length - 1] : undefined };
      } catch (e) {
        if (!(e instanceof host.GpuUnavailable)) throw e;
        return { refused: e.message };
      }
    };
    let atCap, overCap;
    try {
      atCap = await tryRun(capped, take, [1 << 20]);
      overCap = await tryRun(capped, take, [(1 << 20) + 1]);
    } finally {
      capped.close();
    }
    const alloc = { ...take, fn: "alloc", layout: { ...take.layout, heapOut: false } };
    const reach26 = await tryRun(gpu, alloc, [1 << 26]);
    const fresh = { ...take, wgsl: take.wgsl + "\\n// remember" };
    const queue = gpu.device.queue;
    const orig = queue.submit.bind(queue);
    let submits = 0;
    queue.submit = (...a) => { submits++; return orig(...a); };
    let submits1 = 0, submits2 = 0;
    try {
      await gpu.run(fresh, new Uint32Array([1 << 20]), new Uint32Array(0));
      submits1 = submits;
      submits = 0;
      await gpu.run(fresh, new Uint32Array([1 << 20]), new Uint32Array(0));
      submits2 = submits;
    } finally {
      queue.submit = orig;
    }
    return { atCap, overCap, reach26, submits1, submits2 };
  `, TAKE);
  expect(res.atCap).toEqual({ answer: [0], len: 1 << 20, last: 5 });
  expect(res.overCap.refused).toContain("heap");
  expect(res.reach26.refused).toBeUndefined();
  expect(res.reach26.answer).toEqual([0]);
  expect(res.submits1).toBeGreaterThan(2);
  expect(res.submits2).toBe(2);
});

test("quotes the error of a kernel that does not compile", async () => {
  expect((await run({ ...STOP, wgsl: STOP.wgsl.replace("fail(code)", "fail(nope)") }, [0])).refused).toContain("nope");
  expect((await run({ ...STOP, wgsl: STOP.wgsl.replace("fn reset", "fn rest") }, [0])).refused).toContain("reset");
  expect((await run(STOP, [0])).answer).toEqual([7]);
});

test("refuses without an adapter", async () => {
  const opened = await withBrowser((plain) => {
    urls.push(plain.url);
    return plain.evaluate(`import("/gpu-host.js").then(({ openGpu, GpuUnavailable }) => openGpu().then((g) => { g.close(); return "opened"; }, (error) => error instanceof GpuUnavailable ? error.message : String(error)))`);
  }, SRC, NO_GPU);
  expect(opened).toMatch(/adapter|WebGPU/);
});

test("asks again when the first answer is that there is no adapter", async () => {
  // Close the page's shared device so the next openGpu must ask for an adapter again.
  const asked = await inPage<number>(`
    const ask = GPU.prototype.requestAdapter;
    let asked = 0;
    gpu.close();
    GPU.prototype.requestAdapter = function (...options) { return asked++ ? ask.apply(this, options) : Promise.resolve(null); };
    try {
      (await host.openGpu()).close();
      return asked;
    } finally {
      GPU.prototype.requestAdapter = ask;
      globalThis.gpu = await host.openGpu({ target: 64 });
    }
  `);
  expect(asked).toBe(2);
});

test("shares one device across copies of the module and drops unneeded buffers", async () => {
  const res = await inPage<{
    sameDevice: boolean;
    afterBigHeapMiB: number;
    afterSmallHeapMiB: number;
    afterNoHeapMiB: number;
    foreignUnavailable: boolean;
    answer: number[];
  }>(`
    const [take, stop] = $;
    const otherMod = await import("/gpu-host.js?other");
    const other = await otherMod.openGpu({ target: 64 });
    const sameDevice = other.device === gpu.device;
    // Track live GPU buffers on this device across a large heap run, a small heap run, and a heapless run.
    const live = new Map();
    let nextId = 1;
    const origCreate = gpu.device.createBuffer.bind(gpu.device);
    gpu.device.createBuffer = (desc) => {
      const buf = origCreate(desc);
      const id = nextId++;
      live.set(id, { size: desc.size, mapRead: (desc.usage & GPUBufferUsage.MAP_READ) !== 0 });
      const origDestroy = buf.destroy.bind(buf);
      buf.destroy = () => { live.delete(id); return origDestroy(); };
      return buf;
    };
    const totalMiB = () => [...live.values()].reduce((a, b) => a + b.size, 0) / (1024 * 1024);
    let afterBigHeapMiB = 0, afterSmallHeapMiB = 0, afterNoHeapMiB = 0, foreignUnavailable = false, answer = [];
    try {
      await other.run(take, new Uint32Array([1 << 20]), new Uint32Array(0));
      // Large readback buffer (> 64 KiB) is destroyed right after read(); heap + shadow remain for reuse.
      if ([...live.values()].some((b) => b.mapRead && b.size > 65536)) throw new Error("large result buffer was kept");
      afterBigHeapMiB = totalMiB();
      // A smaller heap run shrinks oversized heap + shadow buffers.
      await gpu.run(take, new Uint32Array([16]), new Uint32Array(0), 64);
      afterSmallHeapMiB = totalMiB();
      // A heapless run drops heap + shadow completely.
      await other.run(take, new Uint32Array([1 << 20]), new Uint32Array(0));
      const r = await gpu.run(stop, new Uint32Array([0]));
      answer = [...r.answer];
      afterNoHeapMiB = totalMiB();
      // A kernel error from another module copy still arrives as its own GpuUnavailable class.
      try {
        await other.run(stop, new Uint32Array([1]));
      } catch (e) {
        foreignUnavailable = e instanceof otherMod.GpuUnavailable;
      }
    } finally {
      gpu.device.createBuffer = origCreate;
      other.close();
    }
    return { sameDevice, afterBigHeapMiB, afterSmallHeapMiB, afterNoHeapMiB, foreignUnavailable, answer };
  `, TAKE, STOP);
  expect(res.sameDevice).toBe(true);
  expect(res.afterBigHeapMiB).toBeGreaterThanOrEqual(8);
  expect(res.afterSmallHeapMiB).toBeLessThan(1);
  expect(res.afterNoHeapMiB).toBeLessThan(1);
  expect(res.foreignUnavailable).toBe(true);
  expect(res.answer).toEqual([7]);
});

test("queues runs that start at once", async () => {
  const started = "return Promise.all([go(gpu, $[0], [16, 0]), go(gpu, $[1], [0, 3, 0], $[2]), go(gpu, $[0], [7, 0])])";
  expect(await inPage<Ran[]>(started, SUM, TWICE, ITEMS)).toEqual([sum(16, 13), TWICE_ITEMS, sum(7, 13)]);
});

test("shares one device, which outlives all but its last user", async () => {
  const shared = "const other = await host.openGpu(); const same = other.device === gpu.device; other.close(); return [same, await go(other, $[0], [0])]";
  expect(await inPage<[boolean, Ran]>(shared, STOP)).toEqual([true, { refused: expect.any(String) }]);
  expect((await run(STOP, [0])).answer).toEqual([7]);
});

test("refuses on a lost device, and opens a new one after it", async () => {
  const lost = `const old = gpu.device;
    const during = go(gpu, $[0], [16, 0]);
    old.destroy();
    const refused = [await during, await go(gpu, $[0], [1, 0])];
    await old.lost;
    globalThis.gpu = await host.openGpu({ target: 64 });
    return { refused, fresh: gpu.device !== old, again: await go(gpu, $[0], [7, 0]) };`;
  expect(await inPage<object>(lost, SUM)).toEqual({ refused: [{ refused: expect.any(String) }, { refused: expect.any(String) }], fresh: true, again: sum(7, 13) });
});

test("ends a hung GPU call in time, drops the device, and opens a fresh one", async () => {
  const res = await inPage<{ hung: Ran; lost: boolean; after: Ran; fresh: boolean; again: Ran }>(`
    const [sumK] = $;
    const g = await host.openGpu({ target: 64, dispatchMs: 15 });
    const old = g.device;
    const origMap = GPUBuffer.prototype.mapAsync;
    const origPop = GPUDevice.prototype.popErrorScope;
    GPUBuffer.prototype.mapAsync = () => new Promise(() => {});
    GPUDevice.prototype.popErrorScope = () => new Promise(() => {});
    let hung, after;
    try {
      hung = await go(g, sumK, [7, 0]);
      after = await go(g, sumK, [1, 0]);
    } finally {
      GPUBuffer.prototype.mapAsync = origMap;
      GPUDevice.prototype.popErrorScope = origPop;
    }
    const lost = g.lost;
    globalThis.gpu = await host.openGpu({ target: 64 });
    return { hung, lost, after, fresh: gpu.device !== old, again: await go(gpu, sumK, [7, 0]) };
  `, SUM);
  expect(res.hung.refused).toMatch(/did not answer in time/);
  expect(res.lost).toBe(true);
  expect(res.after.refused).toMatch(/did not answer in time/);
  expect(res.fresh).toBe(true);
  expect(res.again).toEqual(sum(7, 13));
});

test("gives a slow GPU headroom and survives sleep or a background tab", async () => {
  const res = await inPage<{ slow: Ran; slept: Ran; hidden: Ran }>(`
    const [sumK] = $;
    const origMap = GPUBuffer.prototype.mapAsync;
    const origNow = Date.now;
    let delays = [];
    let jumpAt = -1;
    let offset = 0;
    let callIdx = 0;
    Date.now = () => origNow() + offset;
    GPUBuffer.prototype.mapAsync = async function(...a) {
      const idx = callIdx++;
      const ms = delays[idx] ?? 0;
      if (ms > 0) {
        if (idx === jumpAt) {
          await new Promise((r) => setTimeout(r, ms / 2));
          offset += 600_000;
          await new Promise((r) => setTimeout(r, ms / 2));
        } else {
          await new Promise((r) => setTimeout(r, ms));
        }
      }
      return origMap.apply(this, a);
    };
    const g = await host.openGpu({ target: 64, dispatchMs: 15 });
    try {
      // 1. Slow machine: baseWatchMs = 300 ms, submit 1 takes 160 ms -> raises watchMs -> submit 2 takes 500 ms and succeeds.
      callIdx = 0; jumpAt = -1; delays = [160, 500];
      const slow = await go(g, sumK, [16, 0]);

      // 2. Computer sleep: wall clock jumps +10 min mid-dispatch; active wait is only ~160 ms, so it succeeds.
      callIdx = 0; jumpAt = 0; delays = [160];
      const slept = await go(g, sumK, [7, 0]);

      // 3. Background tab: document.hidden = true during a 220 ms dispatch still succeeds.
      Object.defineProperty(document, "hidden", { configurable: true, get: () => true });
      callIdx = 0; jumpAt = -1; delays = [220];
      let hidden;
      try { hidden = await go(g, sumK, [7, 0]); } finally { delete document.hidden; }
      return { slow, slept, hidden };
    } finally {
      g.close();
      GPUBuffer.prototype.mapAsync = origMap;
      Date.now = origNow;
    }
  `, SUM);
  expect(res.slow).toEqual(sum(16, 13));
  expect(res.slept).toEqual(sum(7, 13));
  expect(res.hidden).toEqual(sum(7, 13));
});

test("cancels a queued or running call via AbortSignal without losing the device", async () => {
  const res = await inPage<{ pre: string; mid: string; queued: string; first: Ran; lost: boolean; same: boolean; next: Ran }>(`
    const [sumK] = $;
    const origMap = GPUBuffer.prototype.mapAsync;
    let delay = 0;
    GPUBuffer.prototype.mapAsync = async function(...a) {
      if (delay > 0) await new Promise((r) => setTimeout(r, delay));
      return origMap.apply(this, a);
    };
    const before = gpu.device;
    try {
      // 1. Pre-aborted signal rejects immediately.
      const preAc = new AbortController();
      preAc.abort(new Error("already stopped"));
      let pre = "";
      try {
        await gpu.run(sumK, new Uint32Array([7, 0]), new Uint32Array(0), undefined, undefined, preAc.signal);
      } catch (e) { pre = e.message; }

      // 2. Abort mid-run: rejects promptly and keeps the device healthy.
      delay = 80;
      const midAc = new AbortController();
      const midP = gpu.run(sumK, new Uint32Array([16, 0]), new Uint32Array(0), undefined, undefined, midAc.signal);
      setTimeout(() => midAc.abort(new Error("mid stop")), 15);
      let mid = "";
      try { await midP; } catch (e) { mid = e.message; }

      // 3. Abort while queued behind an active run.
      const qAc = new AbortController();
      const firstP = go(gpu, sumK, [7, 0]);
      const queuedP = gpu.run(sumK, new Uint32Array([7, 0]), new Uint32Array(0), undefined, undefined, qAc.signal);
      setTimeout(() => qAc.abort(new Error("queued stop")), 10);
      let queued = "";
      try { await queuedP; } catch (e) { queued = e.message; }
      delay = 0;
      const first = await firstP;
      const next = await go(gpu, sumK, [7, 0]);
      return { pre, mid, queued, first, lost: gpu.lost, same: gpu.device === before, next };
    } finally {
      GPUBuffer.prototype.mapAsync = origMap;
    }
  `, SUM);
  expect(res.pre).toBe("already stopped");
  expect(res.mid).toBe("mid stop");
  expect(res.queued).toBe("queued stop");
  expect(res.first).toEqual(sum(7, 13));
  expect(res.lost).toBe(false);
  expect(res.same).toBe(true);
  expect(res.next).toEqual(sum(7, 13));
});

test("doubles chunk size while submits finish under half the dispatch target", async () => {
  const res = await inPage<{ ran: Ran; maps: number }>(`
    const [sumK] = $;
    const origMap = GPUBuffer.prototype.mapAsync;
    let maps = 0;
    GPUBuffer.prototype.mapAsync = async function(...a) {
      maps++;
      await new Promise((r) => setTimeout(r, 25));
      return origMap.apply(this, a);
    };
    const g = await host.openGpu({ target: 16384, dispatchMs: 100 });
    try {
      // 25 ms is between aimMs/4 (18.75 ms) and aimMs/2 (37.5 ms): chunks should still double 4 -> 8 -> 16.
      const ran = await go(g, sumK, [12, 0]);
      return { ran, maps };
    } finally {
      g.close();
      GPUBuffer.prototype.mapAsync = origMap;
    }
  `, SUM);
  expect(res.ran).toEqual(sum(12, 25));
  expect(res.maps).toBeLessThanOrEqual(4);
});

test("leaves no Chrome, port or profile directory behind", async () => {
  leave();
  await closed;
  const mine = `b2r-gpu-${process.pid}-`;
  expect(readdirSync(tmpdir()).filter((name) => name.startsWith(mine))).toEqual([]);
  expect((await Bun.$`ps -eo args`.text()).split("\n").filter((line) => line.includes(mine))).toEqual([]);
  expect(urls.length).toBe(2);
  for (const url of urls) await expect(fetch(url)).rejects.toThrow();
});
