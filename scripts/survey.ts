#!/usr/bin/env bun
// Write one Rattle library per accepted probe under OUT, for a proof survey:
//   bun scripts/survey.ts OUT [NAME...]
// Then build them all with Bazel's --keep_going and count what proves. Delete
// the old outputs first: Bazel keeps those of a target that no longer builds.
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { emitRattleCrate } from "../src/emit_rattle.ts";
import { extractIrModule } from "../src/ir.ts";
import { loadVerifiedBendBundle } from "../src/loader.ts";
import { allProbes, fixedOrder, lock, programProbes, writeProbe } from "./coverage-probes.ts";

const [out, ...only] = process.argv.slice(2);
if (!out) throw new TypeError("usage: bun scripts/survey.ts OUT [NAME...]");
const scratch = mkdtempSync(join(tmpdir(), "b2r-survey-"));
const index: [string, string][] = [];
try {
  // Keep the crate names of earlier surveys stable.
  const probes = [...await allProbes(), ...programProbes];
  for (const probe of probes.sort((a, b) => Number(fixedOrder.has(a.name)) - Number(fixedOrder.has(b.name)))) {
    const { name, source } = probe;
    if (source === null || (only.length > 0 && !only.includes(name))) continue;
    const kernelPath = join(scratch, "probe.bend");
    writeProbe(kernelPath, probe);
    const crateName = `p${index.length}`;
    let files;
    try {
      const bundle = await loadVerifiedBendBundle({ compilerLockPath: lock, kernelPath, structural: true });
      files = emitRattleCrate(bundle, extractIrModule(bundle, { structural: true }), { crateName }).files;
    } catch {
      continue; // Refused: coverage.ts reports these.
    }
    for (const file of files) {
      const path = join(out, crateName, file.relPath);
      mkdirSync(dirname(path), { recursive: true });
      writeFileSync(path, file.content);
    }
    index.push([crateName, name]);
  }
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
writeFileSync(join(out, "index.json"), JSON.stringify(Object.fromEntries(index), null, 1) + "\n");
console.log(`SURVEY crates=${index.length}`);
