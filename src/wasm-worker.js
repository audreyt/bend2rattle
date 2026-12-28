// Each module worker owns its Wasm instance and scratch space.
// Register synchronously: Bun may deliver the first columns while index.js
// is still awaiting WebAssembly.compile().
const entry = import("./index.js");

self.onmessage = async ({ data: { name, columns } }) => {
  try {
    const { batch } = await entry;
    const result = batch[name](...columns);
    self.postMessage({ result }, [result.buffer]);
  } catch (error) {
    self.postMessage({ error: { name: error.name, message: error.message } });
  }
};
