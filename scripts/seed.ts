import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { runBend2Rattle } from "../src/cli.ts";
import { dispatch, lowerFir } from "../src/fir.ts";
import { extractIrModule } from "../src/ir.ts";
import { loadVerifiedBendBundle, sha256Hex } from "../src/loader.ts";

const dir = process.argv[2];
if (!dir) throw new TypeError("usage: bun scripts/seed.ts NEW_DIRECTORY");
mkdirSync(dir);
const compilerLock = "bend-compiler.lock.json";
const kernel = "boot/backend.bend";
const laws = "boot/LAWS.bend";
const proof = "boot/PROOF.bend";
const bundle = await loadVerifiedBendBundle({ compilerLockPath: compilerLock, kernelPath: kernel });
const ir = extractIrModule(bundle);
const tags = ir.adtByName.get("Form")?.ctors.map(c => c.shortName) ?? [];
const wire = join(dir, "wire.rt");
writeFileSync(wire, readFileSync("boot/wire.rt", "utf8").replace("        // FIR_DISPATCH", dispatch(tags)));
for (const [name, spec] of [["kernel", false], ["specs", true]] as const) {
  writeFileSync(join(dir, `${name}.fir`), lowerFir(ir, spec));
}
for (const checked of [true, false]) {
  const args = {
    compilerLock, kernel, wire, crateName: "backend", allowUnprovedLaws: false,
    out: join(dir, checked ? "contracts" : "stage0"),
    ...(checked ? { laws, proof } : {}),
  };
  const summary = await runBend2Rattle({ ...args, check: false });
  await runBend2Rattle({ ...args, check: true });
  if (checked && summary.lawCount !== 4) throw new RangeError("expected four discharged contracts");
}
if (sha256Hex(readFileSync(kernel)) !== bundle.inputHashes["backend.bend"]) {
  throw new RangeError("source changed during bootstrap");
}
console.log(`BEND_CHECKED defs=${ir.defs.length} forms=${tags.length} laws=4`);
