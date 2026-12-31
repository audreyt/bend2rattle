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

// Pocket Polis, core/text: the candidate proof fails early, and a lane that did not see the failure
// went on to a later definition, which no serial check ever reaches. It took more than 14 GB.
test("one lane's failure stops the lanes that would check what a serial run never reaches", () => {
  using dir = mkdtempDisposableSync(join(tmpdir(), "b2r-book-stop-"));
  const kernel = join(dir.path, "kernel.bend");
  const proof = join(dir.path, "Back.bend");
  writeFileSync(kernel, "import Base\n\ndef value() -> Nat:\n  1n\n");
  const slow = "def slow(+n: Nat) -> Bool:\n  match n:\n    case 0n:\n      True{}\n    case 1n+p:\n      Bool.and(slow(p), slow(p))\n";
  const rows = Array.from({ length: 2800 }, (_, i) =>
    i === 1927 ? "def p1927() -> Nat:\n  True{}\n"
    // Far apart, so that each lane has some of them.
    : i > 2100 && i % 25 === 0 ? `def p${i}() -> {slow(60n) == True{} : Bool}:\n  {==}\n`
    : `def p${i}() -> Nat:\n  1n\n`);
  writeFileSync(proof, `import Base\n\n${slow}\n${rows.join("\n")}`);
  const code = `import {compiler,Source} from "./book.ts";
    const [kernel, proof] = process.argv.slice(1);
    await new Source(await compiler(), kernel).checkFile(proof);`;
  const proc = Bun.spawnSync([process.execPath, "-e", code, kernel, proof], {
    cwd: import.meta.dir, env: { ...process.env, B2R_WORKERS: "3", B2R_TRACE_CHECK: "1", BUN_JSC_maxPerThreadStackUsage: "3145728" },
    stdin: "ignore", stderr: "pipe", stdout: "pipe", timeout: 60_000,
  });
  const message = proc.stderr.toString();
  expect(proc.exitCode, message || "stopped by the time limit").toBe(1);
  expect(message).toContain("3 lanes replay");
  expect(message).toContain("p1927");
}, 70_000);
