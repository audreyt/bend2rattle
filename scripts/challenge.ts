import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { runBend2Rattle } from "../src/cli.ts";
import { lowerFir } from "../src/fir.ts";
import { extractIrModule } from "../src/ir.ts";
import { loadVerifiedBendBundle } from "../src/loader.ts";

const out = process.argv[2];
if (!out) throw new TypeError("usage: bun scripts/challenge.ts NEW_DIRECTORY");
mkdirSync(out);
const compilerLock = "bend-compiler.lock.json";
const kernel = "examples/brackets/kernel.bend";
const laws = "examples/brackets/LAWS.bend";
const proof = "examples/brackets/PROOF.bend";
const ir = extractIrModule(await loadVerifiedBendBundle({
  compilerLockPath: compilerLock, kernelPath: kernel, lawsPath: laws, proofPath: proof,
}));
writeFileSync(join(out, "kernel.fir"), lowerFir(ir, false));
writeFileSync(join(out, "specs.fir"), lowerFir(ir, true));
await runBend2Rattle({
  compilerLock, kernel, laws, proof, wire: "examples/brackets/wire.rt",
  crateName: "brackets", out: join(out, "reference"), allowUnprovedLaws: false,
  validateScalars: true, check: false,
});
