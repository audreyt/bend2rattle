// not Bend: b2r's own CLI fixture and on-disk translation mutations.
import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler } from "../book.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { roundtrip } from "../roundtrip.ts";

const root = resolve(import.meta.dir, "../..");
const engine = await compiler();

// Use the existing literal as data without loading the translator or changing BEND_LIB.
const probes = readFileSync(join(root, "scripts/coverage-probes.ts"), "utf8");
const source = /"double a callback": `([^`]+)`/.exec(probes)?.[1];
if (!source) throw new Error("missing double a callback fixture");

// For every callback f, p and x: go(suc p, f, x) = go(p, t => f(f(t)), x).
// Both dispatchers must preserve this equation under any pending stack.
test("double a callback: proves both dispatchers and rejects a lost frame or changed worker input", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-callback-frames-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const out = join(dir, "crate");
    writeFileSync(kernel, `import Base\n\n${source}\n`);
    const cli = Bun.spawnSync([process.execPath, "src/cli.ts", "--structural", "--read-back", "--require-core",
      "--kernel", kernel, "--crate-name", "callback_frames", "--out", out],
      { cwd: root, env: process.env, stdin: "ignore", stderr: "pipe", stdout: "pipe", timeout: 20_000 });
    expect(cli.exitCode, cli.stderr.toString()).toBe(0);
    const report = await roundtrip(engine, kernel, out);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.checkedBy).toEqual({ go: "core", probe: "core" });
    expect(report.equations).toBe(3);
    expect(report.equations).toBe(report.confirmed);

    const path = join(out, "specs/Lib.antt");
    const text = readFileSync(path, "utf8");
    // Keep the recursive descent and the existing stack, but forget to push
    // the second application. Only a nested double reaches this worker arm.
    const lost = text.replace(
      /^(apply_FnNatToNat_into_Nat \(FnNatToNat\d+ (\w+)\) (\w+) (\w+) = ).*$/m,
      "$1(apply_FnNatToNat_into_Nat ($2) ($3) ($4))",
    );
    expect(lost).not.toBe(text);
    writeFileSync(path, lost);
    const push = await checkEffectsCore(engine, kernel, out);
    expect(push.errors.map(e => e.reason).join("\n")).toContain("cb_edge_push");

    for (const [label, from, to] of [
      ["emit the first reply instead of running the pending frame",
        /\(resume_FramesNatInNat \(\w+\) \((\w+)\)\)/, "(EmitNat ($1))"],
      ["send zero to the host only in the stacked dispatcher",
        /^(apply_FnNatToNat_into_Nat [^=\n]+ = .*?CallFnNatToNatNat .*?)\(b2r_arg0\)/m, "$1(0)"],
    ] as const) {
      const changed = text.replace(from, to);
      expect(changed, label).not.toBe(text);
      writeFileSync(path, changed);
      const refused = await checkEffectsCore(engine, kernel, out);
      expect(refused.fallback, label).toEqual([]);
      expect(refused.errors, label).not.toEqual([]);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 30_000);
