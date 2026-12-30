// not Bend: pass requested execution backends to the staged comparison harness.
import { join, resolve } from "node:path";
import { defaultLock, loadVerifiedBendBundle, sha256Hex } from "./loader.ts";
import type { Receipt } from "./receipt.ts";
import { compareTargets } from "./verify_compare.ts";
import { checkGraph, snapshot, type GraphInput } from "./verify_graph.ts";
import { captureFile } from "./verify_report_inputs.ts";

type Emit = (kernel: string, out: string) => Promise<{
  readonly bendInputs: GraphInput["bendInputs"];
  readonly wasmSha256?: string;
  readonly check: () => Promise<Pick<Receipt, "wasm"> & { readonly files: Readonly<Record<string, string>> }>;
}>;

// Use the same immutable harness bytes for the original and every mutant.
// Its private crate is execution evidence, never the crate sent to AnTT.
export function comparisonHarness(path: string, input: GraphInput, emit: Emit, python = false) {
  const graph = snapshot(input);
  const source = captureFile(path, "bend-source");
  const probe = { path: resolve(path), bytes: source.bytes };
  function assertUnchanged() {
    graph.assertUnchanged();
    source.assertUnchanged();
  }
  async function run(directory: string, casesFile: string, changed = graph.kernel) {
    assertUnchanged();
    const staged = graph.stage(join(directory, "input"), changed, probe);
    const kernel = staged.probe;
    if (!kernel) throw new TypeError("Missing comparison harness.");
    const bundle = await loadVerifiedBendBundle({ kernelPath: kernel, compilerLockPath: defaultLock, localInputs: staged.allowed });
    const crate = join(directory, "crate");
    const fresh = await emit(kernel, crate);
    checkGraph(bundle.inputHashes, fresh.bendInputs);
    const results = await compareTargets({ kernel, crate, casesFile, python, probe: { bundle, directory } });
    const { files, wasm } = await fresh.check();
    if (wasm.binary === "not-requested" || !fresh.wasmSha256) throw new TypeError("Missing comparison harness binary.");
    assertUnchanged();
    return {
      results,
      evidence: { path, sha256: source.sha256, kernelSha256: sha256Hex(changed),
        bendInputs: fresh.bendInputs, files, wasmSha256: fresh.wasmSha256 },
      wasm: { sha256: fresh.wasmSha256, exported: wasm.exported, leftOut: wasm.leftOut, gpuExecution: wasm.gpuExecution },
    };
  }
  return { run, assertUnchanged };
}

export type Harness = ReturnType<typeof comparisonHarness>;
