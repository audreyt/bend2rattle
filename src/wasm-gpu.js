// Answer the calls that Bend marks with `!` from a GPU. Written by bend2rattle; do not edit.
//
// WebAssembly cannot wait for a GPU. So a call that has no answer yet throws, and
// when the answer is there, the function runs again from the start with it. Bend's
// functions are pure, so every run asks the same questions in the same order.
import { GpuUnavailable, openGpu } from "./gpu-host.js";

/** Thrown through WebAssembly, to stop at a question. */
class Asked extends Error {
  constructor(kernel, args, heap) {
    super("waiting for the GPU");
    Object.assign(this, { kernel, args, heap });
  }
}

let opened;
/** The GPU of this page. After a failure or a lost device, the next call opens it again. */
async function shared() {
  if (opened && (await opened.catch(() => undefined))?.lost !== false) opened = undefined;
  return opened ??= openGpu();
}

function checkAbort(signal) {
  if (!signal?.aborted) return;
  if (signal.reason !== undefined) throw signal.reason;
  const err = new Error("the GPU call was cancelled");
  err.name = "AbortError";
  throw err;
}

/**
 * Run `attempt(host)` until it needs nothing more from the GPU.
 *
 * @param kernels for each number that WebAssembly uses, `{fn, wgsl, layout, approximate}` or `{fn, reason}`
 * @param options `approximate` lets kernels with F32 run, whose last digits can differ from those here.
 *   `signal` cancels pending GPU work and rejects instead of falling back to WebAssembly.
 *   `report` is told where each `!` ran: `{call, where: "gpu" | "wasm", reason, dispatches}`.
 */
export async function withGpu(attempt, kernels, { approximate = false, maxBuffer = undefined, signal = undefined, report = () => {} } = {}) {
  // An answer of null means that the call runs in WebAssembly.
  const answers = [];
  for (;;) {
    checkAbort(signal);
    let current = -1;
    const here = (kernel, reason) => {
      answers[current] = null;
      report({ call: kernels[kernel].fn, where: "wasm", reason });
    };
    try {
      return attempt({
        wants(kernel) {
          current++;
          if (current < answers.length) return answers[current] === null ? 0 : 1;
          const { reason, approximate: floats } = kernels[kernel];
          if (reason === undefined && (approximate || !floats)) return 1;
          here(kernel, reason ?? "it computes with F32, and the caller did not allow approximate answers");
          return 0;
        },
        unfit: (kernel) => here(kernel, "an argument contains a host function or an array with unequal halves, or does not fit in the GPU heap"),
        bang(kernel, args, heap, reply) {
          if (current < answers.length) return reply(answers[current]);
          throw new Asked(kernel, args, heap);
        },
      });
    } catch (error) {
      if (!(error instanceof Asked)) throw error;
      const { fn } = kernels[error.kernel];
      try {
        checkAbort(signal);
        const gpu = await shared();
        checkAbort(signal);
        const { answer, heap, dispatches } = await gpu.run(kernels[error.kernel], error.args, error.heap, undefined, maxBuffer, signal);
        const words = new Uint32Array(answer.length + heap.length);
        words.set(answer);
        words.set(heap, answer.length);
        answers.push(words);
        report({ call: fn, where: "gpu", dispatches });
      } catch (failure) {
        if (!(failure instanceof GpuUnavailable)) throw failure;
        answers.push(null);
        report({ call: fn, where: "wasm", reason: failure.message });
      }
    }
  }
}
