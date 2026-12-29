// not Bend: b2r CLI fixture and on-disk mutations of the generated AnTT.
import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";

const root = resolve(import.meta.dir, "../..");
const engine = await compiler();
const probes = readFileSync(join(root, "scripts/coverage-probes.ts"), "utf8");
const source = /"recursive map with callback": `([^`]+)`/.exec(probes)?.[1];
if (!source) throw new Error("missing recursive map with callback fixture");

test("recursive callback map preserves the handle, tail, order and multiplicity under pending frames", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-callback-map-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const out = join(dir, "crate");
    writeFileSync(kernel, `import Base\n\n${source}\n`);
    const cli = Bun.spawnSync([process.execPath, "src/cli.ts", "--structural", "--read-back", "--require-core",
      "--kernel", kernel, "--crate-name", "callback_map", "--out", out],
      { cwd: root, env: process.env, stdin: "ignore", stderr: "pipe", stdout: "pipe", timeout: 20_000 });
    expect(cli.exitCode, cli.stderr.toString()).toBe(0);
    const report = await roundtrip(engine, kernel, out);
    expect(report.checkedBy).toEqual({ each: "core", probe: "core", each_into_ListNat: "core" });
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.confirmed).toBe(5);
    expect(report.equations).toBe(report.confirmed);

    const path = join(out, "specs/Lib.antt");
    const text = readFileSync(path, "utf8");
    // The reader can prove probe(f,xs) == probe(f,xs); the actual edge must
    // make progress into each. No amount of testing finite results suffices.
    const loop = text.replace(/^probe f xs = \(each /m, "probe f xs = (probe ");
    expect(loop).not.toBe(text);
    writeFileSync(path, loop);
    const stuck = await checkEffectsCore(engine, kernel, out);
    expect(stuck.errors.map(e => e.reason).join("\n")).toContain("map_edge_enter");

    const frame = "FramesListNatInListNat";
    for (const [label, edge, from, to] of [
      ["change the saved handle", "first", "AfterNatInListNat0 (f) (b2r_local1)", "AfterNatInListNat0 ((FnNatToNatHandle (0))) (b2r_local1)"],
      ["lose the stacked tail", "next", "AfterNatInListNat1 (f) (b2r_stack) (b2r_local1)", "AfterNatInListNat1 (f) (b2r_stack) (NilNat)"],
      ["duplicate a reply", "pop", "ConNat (b2r_reply2) (b2r_answer)", "ConNat (b2r_reply2) ((ConNat (b2r_reply2) (b2r_answer)))"],
      // Swap the first two replies without changing the number of frames.
      ["reverse the first pair", "push", `${frame}1 (b2r_stack) (b2r_answer)`,
        `elim (b2r_stack) [ ${frame}0 first ↦ (${frame}1 ((${frame}0 (b2r_answer))) (first)) | ${frame}1 prior prev ↦ (${frame}1 (b2r_stack) (b2r_answer)) ]`],
    ] as const) {
      const changed = text.replace(from, to);
      expect(changed, label).not.toBe(text);
      writeFileSync(path, changed);
      const refused = await checkEffectsCore(engine, kernel, out);
      expect(refused.fallback, label).toEqual([]);
      expect(refused.checked, label).toEqual([]);
      // Discovery can already reject the unfolded source equation. A file
      // parse failure or unrelated rejection does not count.
      const fn = edge === "first" ? "each" : "each_into_ListNat";
      expect(refused.errors.some(e => e.name === fn || e.reason.includes(`map_edge_${edge}`)), label).toBe(true);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 30_000);
