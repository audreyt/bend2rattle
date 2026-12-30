// not Bend: worker lifetime, transfer and error plumbing around the emitted kernels. cpu-policy.js, from Bend, decides the split.
// Optional entry point. Importing index.js never loads or starts a worker.
// Importing this file starts none either, and leaves index.js for the first call that needs it.
import { views } from "./batch.js";

import policy from "./cpu-policy.js";
import { calls } from "./fork.js";

export const forks = Object.freeze(plans.map(p => p.name));

const copies = columns => columns.map(column => column.slice());

// Node 22.3+ and 20.16+ can load worker_threads synchronously, without
// putting a Node-only static import in the browser's module graph.
function threads() {
  const p = globalThis.process;
  if (typeof Worker === "function" || p?.release?.name !== "node" || p.versions?.bun) return;
  return p.getBuiltinModule?.("node:worker_threads");
}

function spawn() {
  const url = new URL("./worker.js", import.meta.url);
  if (typeof Worker === "function") return new Worker(url.href, { type: "module" });
  const NodeWorker = threads()?.Worker;
  if (!NodeWorker) throw new Error("No module worker available");
  const worker = new NodeWorker(url);
  let active = true;
  const port = {
    terminate() { active = false; void worker.terminate(); },
    postMessage(data, transfer) { worker.postMessage(data, transfer); },
  };
  worker.on("message", data => port.onmessage({ data }));
  worker.on("messageerror", () => port.onmessageerror());
  worker.on("error", error => port.onerror(error));
  worker.on("exit", code => {
    if (active) port.onerror(new Error(`Wasm worker exited (${code})`));
  });
  return port;
}

function checkSize(size) {
  if (!Number.isSafeInteger(size) || size < 1 || size > 256) throw new RangeError("Expected 1 to 256 workers");
}

/** Every batch goes to workers: one for each row, up to `size`. */
export function createPool(size) {
  checkSize(size);
  return start(size, policy.default_grain(false), false);
}

/** A batch goes to workers only if there are rows and cores enough for two. Otherwise it runs here. */
export function createAutoPool({ maxWorkers, minRows = policy.default_grain(true) } = {}) {
  if (maxWorkers !== undefined) checkSize(maxWorkers);
  // No batch has more rows than Wasm memory has bytes.
  if (!Number.isSafeInteger(minRows) || minRows < 1 || minRows > 0x7fffffff) throw new RangeError("Expected 1 to 2147483647 rows per worker");
  const reported = globalThis.navigator?.hardwareConcurrency;
  // Where the number of cores is a secret, only the caller can ask for more than one.
  const cores = Number.isSafeInteger(reported) && reported > 0 && reported < 2 ** 48 ? reported : maxWorkers ?? 1;
  return start(typeof Worker === "function" || threads()?.Worker ? policy.auto_workers(cores, maxWorkers ?? 256, 256, 1) : 1, minRows, true);
}

function start(capacity, minRows, auto) {
  const pool = [];
  let stopped;
  let next = 0;
  function close(reason = new Error("Wasm pool closed")) {
    if (stopped) return;
    stopped = reason;
    for (const lane of pool) {
      if (!lane) continue;
      lane.worker.terminate();
      lane.reject?.(reason);
    }
  }
  /** Start these workers before any of them gets a message, so that a failure here leaves nothing half done. */
  function open(indices) {
    const fresh = [];
    try {
      for (const index of indices) {
        if (pool[index]) continue;
        const worker = spawn();
        worker.onerror = event => close(new Error(event.message || "Wasm worker failed"));
        worker.onmessageerror = () => close(new Error("Unreadable Wasm result"));
        pool[index] = { worker, tail: Promise.resolve() };
        fresh.push(index);
      }
      return true;
    } catch (error) {
      if (!auto) {
        close(error);
        throw error;
      }
      // This page may not start workers. Batches already sent to one still finish there.
      for (const i of fresh) {
        pool[i].worker.terminate();
        delete pool[i];
      }
      capacity = 1;
      return false;
    }
  }
  function dispatch(index, name, columns) {
    const lane = pool[index];
    const task = lane.tail.then(() => new Promise((resolve, reject) => {
      if (stopped) return reject(stopped);
      lane.reject = reject;
      lane.worker.onmessage = ({ data: { result, error } }) => {
        lane.reject = undefined;
        if (!error) return resolve(result);
        const Failure = error.name === "TypeError" ? TypeError : error.name === "RangeError" ? RangeError : Error;
        reject(new Failure(error.message));
      };
      lane.worker.postMessage({ name, columns }, columns.map(column => column.buffer));
    }));
    // The caller receives the rejection. A trapped batch does not poison
    // later submissions; the batch ABI resets its instance after a trap.
    lane.tail = task.then(() => undefined, () => undefined);
    return task;
  }
  /** Run these calls on this thread. The caller may change its columns while index.js loads. */
  async function here(calls) {
    const own = calls.map(({ name, sources }) => ({ name, columns: copies(sources) }));
    const { batch } = await import("./index.js");
    if (stopped) throw stopped;
    return own.map(({ name, columns }) => batch[name](...columns));
  }
  const batch = Object.create(null);
  for (const signature of signatures) {
    const { name } = signature;
    batch[name] = async (...columns) => {
      if (stopped) throw stopped;
      const { rows, Output, sources } = views(signature, columns);
      const count = policy.lanes(rows, capacity, minRows);
      const indices = Array.from({ length: count }, (_, i) => i);
      if (auto && (count === 1 || !open(indices))) return (await here([{ name, sources }]))[0];
      if (!auto) open(indices);
      const results = await Promise.allSettled(indices.map(i => {
        const lo = policy.cut(rows, count, i);
        const hi = policy.cut(rows, count, i + 1);
        return dispatch(i, name, sources.map(column => column.slice(lo, hi)));
      }));
      // One batch checks its columns before its first row runs. So a wrong value
      // comes before a trap, on any number of cores.
      const wrong = auto && results.find(part => part.reason instanceof TypeError);
      if (wrong) throw wrong.reason;
      const output = new Output(rows);
      let offset = 0;
      for (const part of results) {
        if (part.status === "rejected") throw part.reason;
        if (!(part.value instanceof Output)) throw new TypeError("Unexpected Wasm result column");
        output.set(part.value, offset);
        offset += part.value.length;
      }
      if (offset !== rows) throw new RangeError("Missing Wasm rows");
      return output;
    };
  }
  /** Internal: calls of one row each, in turn over the workers. The answers keep the order of the tasks. */
  async function _fork(tasks) {
    if (stopped) throw stopped;
    const calls = tasks.map(({ name, columns }) => {
      const signature = signatures.find(known => known.name === name);
      if (!signature) throw new TypeError(`There is no batch.${String(name)}`);
      const { rows, sources, Output } = views(signature, columns);
      if (rows !== 1) throw new RangeError(`A forked batch.${name} expects 1 row`);
      return { name, sources, Output };
    });
    if (!calls.length) return [];
    const lanes = policy.lanes(calls.length, capacity, 1);
    if (lanes === 1) return here(calls);
    const indices = calls.map((_, i) => (next + (i % lanes)) % capacity);
    if (!open(indices)) return here(calls);
    next = (next + calls.length) % capacity;
    const results = await Promise.allSettled(calls.map(({ name, sources }, i) => dispatch(indices[i], name, copies(sources))));
    return results.map((part, i) => {
      if (part.status === "rejected") throw part.reason;
      if (!(part.value instanceof calls[i].Output) || part.value.length !== 1) throw new TypeError("Unexpected Wasm result column");
      return part.value;
    });
  }
  const call = calls(signatures, plans, _fork, () => { if (stopped) throw stopped; });
  return { batch: Object.freeze(batch), call, close: () => close() };
}
