import { expect, test } from "bun:test";
import { mkdtempDisposableSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

test("a wrong late definition and a forward reference are refused by split and legacy read-back", () => {
  using dir = mkdtempDisposableSync(join(tmpdir(), "b2r-book-"));
  const kernel = join(dir.path, "kernel.bend");
  const proof = join(dir.path, "Back.bend");
  writeFileSync(kernel, "import Base\n\ndef value() -> Nat:\n  1n\n");
  const source = Array.from({ length: 2800 }, (_, i) => `def p${i}() -> Nat:\n  1n\n`);
  const code = `import {compiler,Source} from "./book.ts";
    const [kernel, proof] = process.argv.slice(1);
    await new Source(await compiler(), kernel).checkFile(proof);`;
  for (const [index, body] of [[-1, ""], [1927, "True{}"], [2421, "p2760()"], [2799, "False{}"]] as const) {
    const rows = index < 0 ? source : source.with(index, `def p${index}() -> Nat:\n  ${body}\n`);
    writeFileSync(proof, `import Base\n\n${rows.join("\n")}`);
    for (const checker of ["legacy", "parallel"]) {
      const proc = Bun.spawnSync([process.execPath, "-e", code, kernel, proof], {
        cwd: import.meta.dir, env: { ...process.env, B2R_CHECKER: checker, B2R_WORKERS: "3",
          B2R_TRACE_CHECK: "1", BUN_JSC_maxPerThreadStackUsage: "3145728" },
        stdin: "ignore", stderr: "pipe", stdout: "pipe", timeout: 30_000,
      });
      const message = proc.stderr.toString();
      expect(proc.exitCode, message).toBe(index < 0 ? 0 : 1);
      if (index >= 0) expect(message).toContain(`p${index}`);
      else if (checker === "parallel") expect(message).toContain("3 lanes checked");
    }
  }
}, 120_000);
