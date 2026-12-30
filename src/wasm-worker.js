// not Bend: bridge Web Worker and Node message ports to an emitted Wasm batch.
// Register synchronously: Bun may deliver the first columns while index.js
// is still awaiting WebAssembly.compile(). Each worker owns its Wasm instance.
const entry = import("./index.js");
const port = globalThis.self ?? process.getBuiltinModule("node:worker_threads").parentPort;

async function run({ name, columns }) {
  try {
    const { batch } = await entry;
    const result = batch[name](...columns);
    port.postMessage({ result }, [result.buffer]);
  } catch (error) {
    port.postMessage({ error: { name: error.name, message: error.message } });
  }
}

if (globalThis.self) port.onmessage = ({ data }) => run(data);
else port.on("message", run);
