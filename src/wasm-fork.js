// not Bend: adapt b2r's checked fork descriptors to Web Worker transfers.
import { scalarInput } from "./host.js";

// A worker only runs the original Wasm function. It cannot open a subpool.
// Pool calls not in the plan keep the normal scalar ABI on this thread.
export function calls(signatures, plans, run, checkOpen) {
  const byName = new Map(signatures.map(s => [s.name, s]));
  const split = new Map(plans.map(p => [p.name, p]));
  const call = Object.create(null);
  for (const { name, params } of signatures) {
    const plan = split.get(name);
    call[name] = async (...args) => {
      checkOpen();
      if (args.length !== params.length) throw new TypeError(`${name} expects ${params.length} arguments`);
      if (!plan) {
        const { default: local } = await import("./index.js");
        checkOpen();
        return local[name](...args);
      }
      // Use the very same validation and U32 wrapping as scalar Wasm. Each
      // transferred buffer must be distinct, even for repeated arguments.
      const words = params.map((type, i) => scalarInput(type, args[i]));
      const tasks = plan.branches.map(branch => ({
        name: branch.name,
        columns: branch.args.map(i => params[i] === "Bool" ? Uint8Array.of(words[i]) : Uint32Array.of(words[i])),
      }));
      const parts = await run(tasks);
      const values = parts.map((col, i) => byName.get(tasks[i].name).answer === "Bool" ? col[0] === 1 : col[0]);
      const { default: local } = await import("./index.js");
      checkOpen();
      const slots = [...args, ...values];
      return local[plan.join.name](...plan.join.args.map(i => slots[i]));
    };
  }
  return Object.freeze(call);
}
