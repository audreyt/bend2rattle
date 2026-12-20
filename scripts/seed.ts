import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { runBend2Rattle } from "../src/cli.ts";
import { dispatch, lowerFir } from "../src/fir.ts";
import { extractIrModule } from "../src/ir.ts";
import { loadVerifiedBendBundle, sha256Hex } from "../src/loader.ts";
import { validateScalars } from "../src/validate.ts";

const dir = process.argv[2];
if (!dir) throw new TypeError("usage: bun scripts/seed.ts NEW_DIRECTORY");
mkdirSync(dir);
const compilerLock = "bend-compiler.lock.json";
const kernel = "boot/backend.bend";
const laws = "boot/LAWS.bend";
const proof = "boot/PROOF.bend";
const bundle = await loadVerifiedBendBundle({
  compilerLockPath: compilerLock, kernelPath: kernel, lawsPath: laws, proofPath: proof,
});
const ir = extractIrModule(bundle);
if (!ir.specialized.includes("backend.translate")) throw new TypeError("expected polymorphic backend");
const digest = bundle.inputHashes["backend.bend"];
if (!digest) throw new TypeError("missing backend digest");
const certificate = await validateScalars(ir, { kernel, digest }, { compilerLockPath: compilerLock });
if (certificate.checked.length !== ir.defs.length) throw new RangeError("incomplete backend coverage");
mkdirSync(join(dir, "validation"));
for (const file of certificate.files) writeFileSync(join(dir, file.relPath), file.content);
console.log(`VALIDATED backend=${certificate.checked.length} ${certificate.checked.join(",")}`);
const tags = ir.adtByName.get("Form")?.ctors.map(c => c.shortName) ?? [];
const wire = join(dir, "wire.rt");
writeFileSync(wire, readFileSync("boot/wire.rt", "utf8").replace("        // FIR_DISPATCH", dispatch(tags)));
for (const [name, spec] of [["kernel", false], ["specs", true]] as const) {
  writeFileSync(join(dir, `${name}.fir`), lowerFir(ir, spec));
}
const args = {
  compilerLock, kernel, laws, proof, wire, crateName: "backend", allowUnprovedLaws: false,
  out: join(dir, "stage0"),
};
const summary = await runBend2Rattle({ ...args, check: false });
await runBend2Rattle({ ...args, check: true });
if (summary.lawCount !== 8 || ir.laws.length !== summary.lawCount) {
  throw new RangeError("expected eight discharged contracts");
}
for (const [file, digest] of Object.entries(bundle.inputHashes)) {
  if (sha256Hex(readFileSync(join("boot", file))) !== digest) {
    throw new RangeError(`input changed during bootstrap: ${file}`);
  }
}
console.log(`BEND_CHECKED defs=${ir.defs.length} forms=${tags.length} laws=${summary.lawCount}`);
