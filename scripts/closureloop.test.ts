// not Bend: b2r's CLI regression harness drives the independent Bend checker.
import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

test("Continue resumes a local closure on every saved argument, not just zero", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-closureloop-"));
  const lib = process.env.BEND_LIB;
  try {
    const { programProbes, writeProbe } = await import("./coverage-probes.ts");
    const kernel = join(dir, "kernel.bend");
    const crate = join(dir, "crate");
    writeProbe(kernel, programProbes.find(p => p.name === "closure calls loop")!);
    const run = (...args: string[]) => Bun.spawnSync(
      ["bun", ...args, "--kernel", kernel, "--out", crate],
      { cwd: join(import.meta.dir, ".."), stdout: "pipe", stderr: "pipe" },
    );
    const good = run("src/cli.ts", "--structural", "--read-back", "--require-core", "--crate-name", "closureloop");
    expect(good.exitCode, good.stderr.toString()).toBe(0);
    expect(good.stdout.toString()).toContain("core=2 reader=0 outside=0 unread=0");
    const proof = readFileSync(join(crate, "roundtrip/Back.bend"), "utf8");
    for (const name of ["loop", "probe", "apply_FnNatToNat", "resume_AfterFnNatToNatInNat"]) {
      expect(proof).toContain(`law mean_${name}:`);
    }

    const path = join(crate, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    // The source calls f only at 0. A reader unfolding just that call could
    // miss a resume that ignores the saved argument. Check all x in Bend.
    const lostArg = original.replace(/apply_FnNatToNat \(b2r_answer\) \(\w+\)/, "apply_FnNatToNat (b2r_answer) (0)");
    const wrongIdentity = original.replace("EmitNat (b2r_arg0)", "EmitNat (1)");
    const wrongReentry = original.replace("loop (b2r_arg0)", "loop (0)");
    for (const [changed, refusal] of [
      [lostArg, "effects-core"],
      [wrongIdentity, "probe"],
      [wrongReentry, "loop"],
    ] as const) {
      expect(changed).not.toBe(original);
      writeFileSync(path, changed);
      const bad = run("checker/roundtrip.ts");
      expect(bad.exitCode).toBe(1);
      expect(bad.stderr.toString()).toContain(`UNREAD ${refusal}:`);
      expect(bad.stdout.toString()).not.toContain("CHECKED loop: core");
    }
  } finally {
    if (lib === undefined) delete process.env.BEND_LIB;
    else process.env.BEND_LIB = lib;
    rmSync(dir, { recursive: true, force: true });
  }
}, 30_000);
