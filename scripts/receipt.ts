#!/usr/bin/env bun
import { join } from "node:path";

if (import.meta.main) {
  // Deepen before spawning so the 20-second limit applies to the checker itself.
  (await import("../checker/stack.ts")).deepen(import.meta.path);
  const args = process.argv.slice(2);
  try {
    const run = Bun.spawnSync([process.execPath, join(import.meta.dir, "../src/cli.ts"), "receipt", ...args], {
      env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 20_000,
    });
    if (run.success) process.stdout.write(run.stdout);
    else {
      if (!run.stderr.length) throw new Error("The CLI did not finish successfully (20 second limit).");
      process.stderr.write(run.stderr);
      process.exitCode = 1;
    }
  } catch (error) {
    const reason = error instanceof Error ? error.message : String(error);
    console.error(args.includes("--json") ? JSON.stringify({ status: "refused", reason }) : `Receipt refused: ${reason}`);
    process.exitCode = 1;
  }
}
