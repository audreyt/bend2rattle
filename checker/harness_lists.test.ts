// not Bend: b2r's CLI and independent read-back test driver; Bend checks the equations.
import { expect, test } from "bun:test";
import { mkdtempDisposableSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler } from "./book.ts";
import { roundtrip } from "./roundtrip.ts";

test("the core reads a Base helper at an imported row type and rejects a discarded accumulator", async () => {
  using dir = mkdtempDisposableSync(join(tmpdir(), "harness-lists-"));
  const probe = join(import.meta.dir, "../examples/harness_lists/probe.bend");
  const out = join(dir.path, "crate");
  const result = Bun.spawnSync([process.execPath, join(import.meta.dir, "../src/cli.ts"),
    "--structural", "--read-back", "--require-core", "--crate-name", "gap", "--kernel", probe, "--out", out],
    { env: process.env, stdout: "pipe", stderr: "pipe", timeout: 25_000 });
  expect(result.exitCode, result.stderr.toString()).toBe(0);

  // Keep the very same specialization, types and manifest. Only its answer changes.
  const path = join(out, "specs/Lib.antt");
  const spec = readFileSync(path, "utf8");
  const base = "List_reverse_go_kernel_Row Nilkernel_Row acc = ";
  expect(spec).toContain(base + "acc");
  writeFileSync(path, spec.replace(base + "acc", base + "Nilkernel_Row"));
  const bad = await roundtrip(await compiler(), probe, out);
  expect(bad.unread).toContainEqual({
    name: "List_reverse_go_kernel_Row",
    reason: expect.stringContaining("Bend rejected back_List_reverse_go_kernel_Row_1"),
  });
});
