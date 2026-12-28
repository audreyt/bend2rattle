// Optional entry point. Importing index.js never loads or starts a worker.
import { views } from "./batch.js";

export function createPool(size) {
  if (!Number.isSafeInteger(size) || size < 1 || size > 256) throw new RangeError("Expected 1 to 256 workers");
  const lanes = [];
  let stopped;
  function close(reason = new Error("Wasm pool closed")) {
    if (stopped) return;
    stopped = reason;
    for (const lane of lanes) {
      lane.worker.terminate();
      lane.reject?.(reason);
    }
  }
  function dispatch(index, name, columns) {
    if (!lanes[index]) {
      let worker;
      try {
        worker = new Worker(new URL("./worker.js", import.meta.url).href, { type: "module" });
      } catch (error) {
        close(error);
        throw error;
      }
      worker.onerror = event => close(new Error(event.message || "Wasm worker failed"));
      worker.onmessageerror = () => close(new Error("Unreadable Wasm result"));
      lanes[index] = { worker, tail: Promise.resolve() };
    }
    const lane = lanes[index];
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
  const batch = Object.create(null);
  for (const signature of signatures) {
    const { name } = signature;
    batch[name] = async (...columns) => {
      if (stopped) throw stopped;
      const { rows, Output, sources } = views(signature, columns);
      const count = Math.min(rows, size);
      const jobs = [];
      for (let i = 0; i < count; i++) {
        const lo = Math.floor(i * rows / count);
        const hi = Math.floor((i + 1) * rows / count);
        jobs.push(dispatch(i, name, sources.map(column => column.slice(lo, hi))));
      }
      const results = await Promise.allSettled(jobs);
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
  return { batch: Object.freeze(batch), close };
}
