// The edge between JavaScript and WebGPU: it runs the kernels that bend2rattle writes
// for the calls after `!`. Written by bend2rattle; do not edit.
//
// A kernel is a queue of tasks. One dispatch runs the tasks of one buffer and writes
// those of the next dispatch into the other. Whatever goes wrong becomes a
// GpuUnavailable, and the caller computes the answer in wasm instead: the GPU gives
// the same answer or none.

const CTL = 16;
/** Control buffer has 16 status words copied to the host plus 16 subgroup-stop bitmask words. */
const CTL_WORDS = 32;
const MAX_CHUNK = 256;
const ZERO1 = new Uint32Array(1);
/** Target ceiling for one dispatch in milliseconds; the adaptive step budget aims below it. */
const DEFAULT_DISPATCH_MS = 250;
/** Starting budget in 16-lane-step units: 262,144 for <=16 lanes, 65,536 at 64, 4,096 at 1,024, 256 at 16,384. */
const INITIAL_WORK = 262144;
const MIN_SLICE = 1;
const MAX_SLICE = 0x7fffffff;
/** Watchdog ceilings for opening a device and compiling a shader (SwiftShader can take 20 s on large kernels). */
const CONNECT_TIMEOUT_MS = 10_000;
const COMPILE_TIMEOUT_MS = 60_000;
/** What ctl[0] says, by its code. */
const ERRORS = [
  "",
  "a Nat went above 2^64 - 1",
  "the recursion was too deep for a lane of the GPU",
  "it forked more often than there are join nodes",
  "it made more tasks at once than the queue holds",
  "its arrays or values need more room than the heap has",
  "two branches that run at once may touch the same array item",
  "it reached a branch that the types rule out, or an array with unequal halves",
  "one lane ran for too many steps",
];
/** The caps that were too small, by the error that says so. */
const ROOM = { 3: "nodeCap", 4: "taskCap", 5: "heapCap" };
/** Default ceiling per buffer in bytes when a cap grows by itself; clamped to what the adapter allows. */
const DEFAULT_MAX_BUFFER = 512 * 1024 * 1024;
/** Buffers above this size shrink when a later run needs less than half of them. */
const KEEP_BUFFER = 4 * 1024 * 1024;
/** Readback staging buffers above this size are destroyed as soon as the words are copied. */
const KEEP_RESULT = 64 * 1024;
/** One shared device across every generated module in this page. */
const SHARED = Symbol.for("bend2rattle.gpu.v1");
const SCOPES = ["validation", "out-of-memory", "internal"];

/** What went wrong, for the caller to fall back on. `reason` is a short sentence. */
export class GpuUnavailable extends Error {
  constructor(reason, code = 0) {
    super(reason);
    this.name = "GpuUnavailable";
    /** The error of the kernel, if it was one. */
    this.code = code;
  }
}

const asUnavailable = (cause, prefix) => cause instanceof GpuUnavailable ? cause
  : cause?.name === "GpuUnavailable" ? new GpuUnavailable(cause.message, cause.code)
  : new GpuUnavailable(`${prefix}: ${cause?.message ?? cause}`);

function abortReason(signal) {
  if (signal.reason !== undefined) return signal.reason;
  const err = new Error("the GPU call was cancelled");
  err.name = "AbortError";
  return err;
}

/**
 * Track active (awake, non-frozen) elapsed time using periodic ticks, calling `onTimeout` once
 * `ms` of active time passes. Sleep or tab-freeze clock jumps count as at most one tick and mark
 * `jumped` so callers do not mistake them for slow GPU compute.
 */
function heartbeat(ms, onTimeout) {
  const tickMs = Math.max(20, Math.min(250, Math.floor(ms / 4)));
  const doc = globalThis.document;
  let lastMono = performance.now();
  let lastWall = Date.now();
  let activeMs = 0;
  let jumped = Boolean(doc?.hidden);
  let timer;
  const onVis = () => {
    jumped = true;
    lastMono = performance.now();
    lastWall = Date.now();
  };
  doc?.addEventListener?.("visibilitychange", onVis);
  const tick = () => {
    const nowMono = performance.now();
    const nowWall = Date.now();
    const dMono = Math.max(0, nowMono - lastMono);
    const dWall = Math.max(0, nowWall - lastWall);
    lastMono = nowMono;
    lastWall = nowWall;
    const hidden = Boolean(doc?.hidden);
    const slept = dWall > tickMs * 4 + 1000 || dMono > tickMs * 4 + 1000;
    if (slept || hidden) jumped = true;
    activeMs += slept || hidden ? Math.min(dMono, tickMs) : Math.min(dMono, tickMs * 4);
    if (activeMs >= ms) {
      onTimeout();
      return;
    }
    timer = setTimeout(tick, tickMs);
  };
  timer = setTimeout(tick, tickMs);
  return {
    get jumped() { return jumped; },
    stop() {
      clearTimeout(timer);
      doc?.removeEventListener?.("visibilitychange", onVis);
    },
  };
}

/** Wait for `work()` while the device stays alive and answers within `watchMs` of active time. */
async function watch(home, watchMs, work) {
  if (home.lost) throw new GpuUnavailable(home.lost);
  const t0 = performance.now();
  const beat = heartbeat(watchMs, () => home.drop("the GPU did not answer in time"));
  const pending = Promise.resolve().then(work);
  pending.catch(() => {});
  try {
    const value = await Promise.race([pending, home.gone]);
    return { value, dt: Math.max(0, performance.now() - t0), jumped: beat.jumped };
  } finally {
    beat.stop();
  }
}

function connect(adapterOptions) {
  const opening = (async () => {
    if (!globalThis.navigator?.gpu) throw new GpuUnavailable("this browser has no WebGPU");
    let device;
    let gaveUp = false;
    let rejectOpen;
    const timedOut = new Promise((_, reject) => { rejectOpen = reject; });
    const beat = heartbeat(CONNECT_TIMEOUT_MS, () => {
      gaveUp = true;
      rejectOpen(new GpuUnavailable("WebGPU did not answer in time"));
    });
    try {
      const acquire = (async () => {
        // Right after its start, Chrome on Linux can say that there is no adapter, and find it when asked again.
        const adapter = await navigator.gpu.requestAdapter(adapterOptions) ?? await navigator.gpu.requestAdapter(adapterOptions);
        if (!adapter) throw new GpuUnavailable("WebGPU has no adapter here");
        // Room for the largest queue and heap that the adapter allows.
        const { maxBufferSize, maxStorageBufferBindingSize } = adapter.limits;
        const opened = await adapter.requestDevice({ requiredLimits: { maxBufferSize, maxStorageBufferBindingSize } });
        if (gaveUp) { try { opened.destroy(); } catch {} }
        return opened;
      })();
      acquire.catch(() => {});
      device = await Promise.race([acquire, timedOut]);
    } catch (cause) {
      throw asUnavailable(cause, "WebGPU gave no device");
    } finally {
      beat.stop();
    }
    const home = { device, users: 0, lost: null, tail: Promise.resolve(), pipelines: new Map(), buffers: new Map(), seen: new Map() };
    home.forget = (why) => {
      home.lost ??= why;
      if (globalThis[SHARED] === opening) globalThis[SHARED] = undefined;
    };
    let rejectGone;
    const dropped = new Promise((_, reject) => { rejectGone = reject; });
    home.drop = (why) => {
      home.forget(why);
      rejectGone(new GpuUnavailable(home.lost));
      try { device.destroy(); } catch {}
    };
    const lost = device.lost.then((info) => {
      home.forget(`the GPU device was lost: ${info.message || info.reason}`);
      throw new GpuUnavailable(home.lost);
    });
    home.gone = Promise.race([lost, dropped]);
    home.gone.catch(() => {});
    return home;
  })();
  opening.catch(() => { if (globalThis[SHARED] === opening) globalThis[SHARED] = undefined; });
  return opening;
}

/**
 * One device for the page: every open one shares it, each with its own caps, and
 * `adapterOptions` count only when the device is made. Throws GpuUnavailable without
 * WebGPU or an adapter.
 */
export async function openGpu(options = {}) {
  const { target = 16384, taskCap, nodeCap, stepCap = 0xffffffff, slice, dispatchMs = DEFAULT_DISPATCH_MS, maxBuffer = DEFAULT_MAX_BUFFER, adapterOptions } = options;
  let home;
  try {
    home = await (globalThis[SHARED] ??= connect(adapterOptions));
  } catch (cause) {
    throw asUnavailable(cause, "WebGPU gave no device");
  }
  home.users++;
  let open = true;
  return {
    device: home.device,
    /** Whether the device is gone. A new openGpu makes another. */
    get lost() { return home.lost !== null; },
    /**
     * `args`: a Uint32Array in the flat layout. `heap`: the items that the arrays of
     * `args` point into. `heapCap`: the words that the heap may grow to. Without it, and
     * without `taskCap` and `nodeCap`, a run that needs more starts again with more, up to
     * `limit` bytes per buffer (clamped to the adapter). Runs wait for each other: they share the buffers.
     */
    run(kernel, args, heap = new Uint32Array(0), heapCap = undefined, limit = maxBuffer, signal = undefined) {
      if (signal?.aborted) return Promise.reject(abortReason(signal));
      const turn = home.tail.then(async () => {
        if (signal?.aborted) throw abortReason(signal);
        if (!open) throw new GpuUnavailable("this GPU was closed");
        if (home.lost) throw new GpuUnavailable(home.lost);
        const work = grow(home, { target, stepCap, slice, dispatchMs, maxBuffer: limit, signal }, { taskCap, nodeCap, heapCap }, kernel, args, heap);
        // A lost device may leave a promise of WebGPU unsettled for good.
        work.catch(() => {});
        try {
          return await Promise.race([work, home.gone]);
        } catch (cause) {
          if (signal?.aborted && cause === abortReason(signal)) throw cause;
          // A buffer that the device could not make would fail every run after this one.
          if (!cause?.code) {
            for (const buffer of home.buffers.values()) buffer.destroy();
            home.buffers.clear();
            home.seen.clear();
          }
          throw asUnavailable(cause, "the GPU failed");
        }
      });
      home.tail = turn.catch(() => {});
      if (!signal) return turn;
      return new Promise((resolve, reject) => {
        const onAbort = () => reject(abortReason(signal));
        if (signal.aborted) return onAbort();
        signal.addEventListener("abort", onAbort, { once: true });
        turn.then(
          (value) => { signal.removeEventListener("abort", onAbort); resolve(value); },
          (error) => { signal.removeEventListener("abort", onAbort); reject(error); },
        );
      });
    },
    /** The device ends with its last user. */
    close() {
      if (!open) return;
      open = false;
      if (--home.users > 0) return;
      for (const buffer of home.buffers.values()) buffer.destroy();
      home.buffers.clear();
      home.drop("this GPU was closed");
    },
  };
}

/** Do `work`, and refuse if the device reports an error that no promise carries: what was read may then be stale. */
async function checked(home, watchMs, work) {
  const { device } = home;
  for (const kind of SCOPES) device.pushErrorScope(kind);
  try {
    return await work();
  } finally {
    if (!home.lost) {
      const { value } = await watch(home, watchMs, () => Promise.all(SCOPES.map(() => device.popErrorScope())));
      const error = value.find(Boolean);
      if (error) throw new GpuUnavailable(`the GPU refused the run: ${error.message}`);
    }
  }
}

/** Compile a kernel once. Its layout is explicit, and the same for both entry points. */
function pipelines(home, kernel) {
  const key = `${kernel.layout.heap}\n${kernel.wgsl}`;
  let made = home.pipelines.get(key);
  if (!made) home.pipelines.set(key, made = compile(home, kernel));
  return made;
}

async function compile(home, kernel) {
  const { device } = home;
  const kinds = ["uniform", "storage", "read-only-storage", "storage", "read-only-storage", "storage", "storage", "storage", "storage"];
  const shape = device.createBindGroupLayout({
    entries: kinds.slice(0, kernel.layout.heap ? 9 : 7).map((type, binding) => ({ binding, visibility: GPUShaderStage.COMPUTE, buffer: { type } })),
  });
  // This scope takes the error that getCompilationInfo tells in full.
  device.pushErrorScope("validation");
  const module = device.createShaderModule({ code: kernel.wgsl });
  const { value: [info] } = await watch(home, COMPILE_TIMEOUT_MS, () => Promise.all([module.getCompilationInfo(), device.popErrorScope()]));
  const error = info.messages.find((message) => message.type === "error");
  if (error) throw new GpuUnavailable(`${kernel.fn} does not compile for the GPU: ${error.message} (line ${error.lineNum})`);
  const layout = device.createPipelineLayout({ bindGroupLayouts: [shape] });
  const entry = (entryPoint) => device.createComputePipelineAsync({ layout, compute: { module, entryPoint } });
  try {
    const { value: [step, reset] } = await watch(home, COMPILE_TIMEOUT_MS, () => Promise.all([entry("step"), entry("reset")]));
    return { shape, step, reset };
  } catch (cause) {
    throw cause instanceof GpuUnavailable ? cause : new GpuUnavailable(`${kernel.fn} does not fit the GPU: ${cause.message}`);
  }
}

async function read(home, watchMs, { buffer }, words) {
  if (words === 0) return { value: new Uint32Array(0), dt: 0, jumped: false };
  return watch(home, watchMs, async () => {
    await buffer.mapAsync(GPUMapMode.READ, 0, 4 * words);
    if (home.lost) return new Uint32Array(0);
    const copy = new Uint32Array(buffer.getMappedRange(0, 4 * words).slice(0));
    buffer.unmap();
    return copy;
  });
}

/** Run the kernel. Each time that it runs out of a room that the caller did not limit, start again with more. */
async function grow(home, { target, stepCap, slice, dispatchMs, maxBuffer, signal }, given, kernel, args, heap) {
  const { limits } = home.device;
  const adapterWords = Math.floor(Math.min(limits.maxBufferSize, limits.maxStorageBufferBindingSize) / 4);
  const ceilingWords = Math.min(adapterWords, Math.max(0, Math.floor((maxBuffer ?? DEFAULT_MAX_BUFFER) / 4)));
  const { task, node } = kernel.layout;
  const words = { taskCap: Math.max(task, 1), nodeCap: Math.max(node, 1), heapCap: 1 };
  const max = {
    taskCap: Math.min(Math.floor(ceilingWords / words.taskCap), 64 * limits.maxComputeWorkgroupsPerDimension),
    nodeCap: Math.floor(ceilingWords / words.nodeCap),
    heapCap: Math.min(ceilingWords, 0x7fffffff),
  };
  const key = `${kernel.layout.heap}\n${kernel.wgsl}`;
  let seen = home.seen.get(key);
  if (!seen) home.seen.set(key, seen = {});
  const base = {
    taskCap: Math.max(8 * target, seen.taskCap ?? 0),
    nodeCap: Math.max(8 * target, seen.nodeCap ?? 0),
    heapCap: Math.max(4 * heap.length, 1 << 16, seen.heapCap ?? 0),
  };
  const caps = {};
  for (const cap of Object.keys(base)) caps[cap] = given[cap] ?? Math.min(base[cap], max[cap]);
  for (;;) {
    if (signal?.aborted) throw abortReason(signal);
    try {
      const answer = await once(home, { target, stepCap, slice, dispatchMs, signal, ...caps }, seen, kernel, args, heap);
      for (const cap of Object.keys(caps)) {
        if (given[cap] === undefined) seen[cap] = Math.max(seen[cap] ?? 0, caps[cap]);
      }
      return answer;
    } catch (cause) {
      const cap = ROOM[cause?.code];
      if (!cap || given[cap] !== undefined || caps[cap] >= max[cap]) throw cause;
      caps[cap] = Math.min(max[cap], Math.max(caps[cap] * 8, 1));
    }
  }
}

/** One run, alone on the device. */
function once(home, caps, seen, kernel, args, heap) {
  const { device } = home;
  const { layout, fn } = kernel;
  const dispatchMs = Math.max(1, caps.dispatchMs ?? DEFAULT_DISPATCH_MS);
  const baseWatchMs = Math.max(200, 20 * dispatchMs);
  return checked(home, baseWatchMs, async () => {
    if (args.length !== layout.args) throw new GpuUnavailable(`${fn} takes ${layout.args} words of arguments, not ${args.length}`);
    const { shape, step, reset } = await pipelines(home, kernel);
    if (caps.signal?.aborted) throw abortReason(caps.signal);
    const { limits, queue } = device;
    const most = Math.floor(Math.min(limits.maxBufferSize, limits.maxStorageBufferBindingSize) / 4);
    // One dispatch has at most 64 lanes for each of its workgroups.
    const taskCap = Math.min(caps.taskCap, Math.floor(most / layout.task), 64 * limits.maxComputeWorkgroupsPerDimension);
    const nodeCap = Math.min(caps.nodeCap, Math.floor(most / Math.max(layout.node, 1)));
    const heapCap = layout.heap ? Math.min(caps.heapCap, most, 0x7fffffff) : 0;
    const needShadow = layout.shadow ?? layout.heap;
    const shadowWords = needShadow ? heapCap : 1;
    if (layout.heap && heap.length > heapCap) throw new GpuUnavailable(`${fn}: ${ERRORS[5]}`);

    const U = GPUBufferUsage;
    const drop = (name) => {
      const old = home.buffers.get(name);
      if (old) {
        old.destroy();
        home.buffers.delete(name);
      }
    };
    const needSize = (words) => 4 * Math.max(words, 1);
    const taskWords = Math.max(taskCap, 1) * layout.task;
    const nodeWords = Math.max(nodeCap * layout.node, layout.answer);
    // Free unneeded or oversized buffers before allocating new ones so peak VRAM stays bounded.
    if (!layout.heap) {
      drop("heap");
      drop("shadow");
    }
    for (const [name, words] of [
      ["tasks0", taskWords], ["tasks1", taskWords], ["nodes", nodeWords],
      ...(layout.heap ? [["heap", heapCap], ["shadow", shadowWords]] : []),
    ]) {
      const old = home.buffers.get(name);
      const size = needSize(words);
      if (old && (old.size < size || old.size > Math.max(size * 2, KEEP_BUFFER))) drop(name);
    }
    const room = (name, words, usage) => {
      const size = needSize(words);
      let buffer = home.buffers.get(name);
      if (!buffer || buffer.size < size) {
        buffer?.destroy();
        home.buffers.set(name, buffer = device.createBuffer({ size, usage }));
      }
      // Bound and cleared by this size, whatever a larger run left behind it.
      return { buffer, size };
    };
    const params = room("P", 12, U.UNIFORM | U.COPY_DST);
    const ctl = room("ctl", CTL_WORDS, U.STORAGE | U.COPY_SRC | U.COPY_DST);
    const tasks = [0, 1].map((i) => room(`tasks${i}`, taskWords, U.STORAGE | U.COPY_DST));
    const counts = [0, 1].map((i) => room(`counts${i}`, 4, U.STORAGE | U.INDIRECT | U.COPY_SRC | U.COPY_DST));
    const nodes = room("nodes", nodeWords, U.STORAGE | U.COPY_SRC | U.COPY_DST);
    const items = layout.heap ? room("heap", heapCap, U.STORAGE | U.COPY_SRC | U.COPY_DST) : null;
    const shadow = layout.heap ? room("shadow", shadowWords, U.STORAGE | U.COPY_DST) : null;
    const status = room("status", CTL + MAX_CHUNK, U.MAP_READ | U.COPY_DST);
    const bound = ({ buffer, size }, binding) => ({ binding, resource: { buffer, size } });
    // The second group reads what the first wrote, and the other way round.
    const groups = [0, 1].map((i) => device.createBindGroup({
      layout: shape,
      entries: (layout.heap
        ? [params, ctl, tasks[i], tasks[1 - i], counts[i], counts[1 - i], nodes, items, shadow]
        : [params, ctl, tasks[i], tasks[1 - i], counts[i], counts[1 - i], nodes]).map(bound),
    }));

    // No error, not done, node 0 is the root's, the heap holds the items given, and the root task has id 0.
    const start = new Uint32Array(CTL_WORDS);
    start.set([0, 0, 1, layout.heap ? heap.length : 0, 1]);
    const fixedSlice = caps.slice !== undefined;
    const aimMs = dispatchMs * 0.75;
    const prior = !fixedSlice && seen.dispatchMs === dispatchMs ? seen : undefined;
    let curSlice = fixedSlice ? caps.slice : (prior?.slice ?? INITIAL_WORK);
    let curWork = fixedSlice ? 0 : (prior?.work ?? INITIAL_WORK);
    // The last four words stay 0: a kernel with F32 tests fma with them, and no compiler can know that they are 0.
    const paramsData = new Uint32Array([caps.target, taskCap, nodeCap, heapCap, caps.stepCap, curSlice, 0, curWork, 0, 0, 0, 0]);
    queue.writeBuffer(params.buffer, 0, paramsData);
    queue.writeBuffer(ctl.buffer, 0, start);
    queue.writeBuffer(tasks[0].buffer, 0, new Uint32Array([0, 0, 0, 0, 0, 1, ...args]));
    queue.writeBuffer(counts[0].buffer, 0, new Uint32Array([1, 1, 1, 1]));
    let encoder = device.createCommandEncoder();
    encoder.clearBuffer(nodes.buffer, 0, nodes.size);
    if (layout.heap) {
      if (heap.length > 0) queue.writeBuffer(items.buffer, 0, heap);
      if (items.size > 4 * heap.length) encoder.clearBuffer(items.buffer, 4 * heap.length, items.size - 4 * heap.length);
      if (needShadow) encoder.clearBuffer(shadow.buffer, 0, shadow.size);
    }

    let dispatches = 0;
    let used = 0;
    let stopYield = 0;
    let floorMs = 0;
    let prevSlow = null;
    let lastMs = 0;
    let estMs = 0;
    let peakTasks = 0;
    for (let chunk = 4, pair = 0; ; ) {
      if (caps.signal?.aborted) throw abortReason(caps.signal);
      const pair0 = pair;
      // Derived from dispatchMs and observed slowness: a machine that is merely slow gets headroom.
      const watchMs = Math.max(baseWatchMs, Math.round(8 * Math.max(lastMs, estMs)));
      const { value: words, dt, jumped } = await checked(home, watchMs, () => {
        for (let i = 0; i < chunk; i++, pair ^= 1) {
          const pass = encoder.beginComputePass();
          pass.setBindGroup(0, groups[pair]);
          pass.setPipeline(reset);
          pass.dispatchWorkgroups(1);
          pass.setPipeline(step);
          pass.dispatchWorkgroupsIndirect(counts[pair].buffer, 0);
          pass.end();
          // The tasks that this dispatch had: with none it did nothing, and so will all after it.
          encoder.copyBufferToBuffer(counts[pair].buffer, 12, status.buffer, 4 * (CTL + i), 4);
        }
        encoder.copyBufferToBuffer(ctl.buffer, 0, status.buffer, 0, 4 * CTL);
        queue.submit([encoder.finish()]);
        encoder = device.createCommandEncoder();
        return read(home, watchMs, status, CTL + chunk);
      });
      if (caps.signal?.aborted) throw abortReason(caps.signal);
      const skipped = words[6];
      const executed = chunk - skipped;
      const ran = words.subarray(CTL, CTL + executed).filter((count) => count > 0).length;
      dispatches += ran;
      pair = (pair0 + executed) & 1;
      if (words[0] !== 0) {
        throw new GpuUnavailable(`${fn}: ${ERRORS[words[0]] ?? `the kernel reported the unknown error ${words[0]}`}`, words[0]);
      }
      if (words[1] !== 0) {
        used = words[3];
        break;
      }
      if (ran < executed) throw new GpuUnavailable(`${fn}: the kernel ran out of tasks without an answer`);
      if (!jumped) lastMs = dt;
      if (words[5] !== stopYield) {
        stopYield = words[5];
        paramsData[6] = stopYield;
        if (!fixedSlice && !jumped) {
          const lastTasks = (words[10] ? words[12] : words[CTL + executed - 1]) || 1;
          const scale = Math.max(1, (lastTasks + 15) >>> 4);
          const usedLimit = Math.min(curSlice, curWork > 0 ? Math.max(1, Math.floor(curWork / scale)) : curSlice);
          if (dt < floorMs) floorMs = dt * 0.5;
          // If shrinking the slice barely changed dt, separate fixed round-trip latency from GPU compute time.
          if (prevSlow && usedLimit < prevSlow.limit * 0.7 && dt > prevSlow.dt * 0.75) {
            const est = (prevSlow.limit * dt - usedLimit * prevSlow.dt) / (prevSlow.limit - usedLimit);
            floorMs = Math.max(floorMs, Math.min(dt * 0.95, Math.max(0, est)));
          }
          const computeDt = Math.max(1, dt - floorMs);
          const ideal = usedLimit * (aimMs / computeDt);
          prevSlow = computeDt > aimMs ? { limit: usedLimit, dt } : null;
          curSlice = computeDt <= aimMs
            ? Math.min(MAX_SLICE, Math.max(MIN_SLICE, Math.round(Math.min(ideal, usedLimit * 4))))
            : Math.min(MAX_SLICE, Math.max(MIN_SLICE, Math.round(ideal)));
          curWork = Math.min(MAX_SLICE, Math.max(MIN_SLICE, curSlice * scale));
          estMs = floorMs + (curSlice / usedLimit) * computeDt;
          paramsData[5] = curSlice;
          paramsData[7] = curWork;
          // Only remember the budget calibrated at peak lane count so sparse tail stragglers do not inflate the next run,
          // and remember at most half the target time from a short dispatch so a harder next run stays under dispatchMs.
          if (lastTasks >= peakTasks) {
            peakTasks = lastTasks;
            const seenSlice = computeDt < aimMs * 0.5
              ? Math.min(curSlice, Math.max(usedLimit, Math.round(usedLimit * (aimMs * 0.5 / computeDt))))
              : curSlice;
            seen.dispatchMs = dispatchMs;
            seen.slice = seenSlice;
            seen.work = Math.min(MAX_SLICE, Math.max(MIN_SLICE, seenSlice * scale));
          }
        }
        queue.writeBuffer(params.buffer, 20, paramsData.subarray(5, 8));
        if (skipped > 0) queue.writeBuffer(ctl.buffer, 24, ZERO1);
        chunk = 1;
      } else if (!jumped) {
        if (dt > aimMs) chunk = Math.max(1, Math.floor(chunk * (aimMs / dt)));
        else if (dt < aimMs / 2) chunk = Math.min(chunk === 1 && dt < aimMs / 8 ? 4 : 2 * chunk, MAX_CHUNK);
        estMs = (dt / Math.max(1, ran)) * chunk;
      }
    }

    if (used > heapCap) throw new GpuUnavailable(`${fn}: ${ERRORS[5]}`, 5);
    const heapOut = layout.heap && (layout.heapOut ?? true) ? used : 0;
    const resultWords = layout.answer + heapOut;
    const result = room("result", resultWords, U.MAP_READ | U.COPY_DST);
    if (layout.answer > 0) encoder.copyBufferToBuffer(nodes.buffer, 0, result.buffer, 0, 4 * layout.answer);
    if (heapOut > 0) encoder.copyBufferToBuffer(items.buffer, 0, result.buffer, 4 * layout.answer, 4 * heapOut);
    queue.submit([encoder.finish()]);
    let out;
    try {
      ({ value: out } = await read(home, Math.max(baseWatchMs, Math.round(8 * lastMs)), result, resultWords));
    } finally {
      if (result.size > KEEP_RESULT) drop("result");
    }
    // A kernel without a heap has left the items as they were.
    return { answer: out.slice(0, layout.answer), heap: layout.heap ? out.slice(layout.answer) : heap, dispatches };
  });
}
