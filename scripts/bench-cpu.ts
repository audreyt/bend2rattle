#!/usr/bin/env bun
// not Bend: drive the two emitted host interfaces and read OS counters. Run in
// an otherwise idle cgroup v2 for process-tree CPU and anonymous memory samples.
import { mkdtempDisposableSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { pythonCommand } from "../src/python.ts";

function sample(file: string, key: string) {
  try {
    const row = readFileSync(`/sys/fs/cgroup/${file}`, "utf8").split("\n").find(s => s.startsWith(`${key} `));
    return row === undefined ? null : Number(row.split(" ")[1]);
  } catch { return null; }
}

async function measure(mode: string, path: string, label: string, rows: number, steps: number, checked: () => Promise<void>) {
  const first = performance.now();
  await checked();
  const first_ms = performance.now() - first;
  const cpu = sample("cpu.stat", "usage_usec");
  const start = performance.now();
  const trials = 3;
  for (let i = 0; i < trials; i++) await checked();
  const wall_s = (performance.now() - start) / 1000;
  const end = sample("cpu.stat", "usage_usec");
  const cpu_s = cpu === null || end === null ? null : (end - cpu) / 1e6;
  console.log(JSON.stringify({ host: "wasm", version: Bun.version, mode, path, label, rows, steps, first_ms,
    trials, rows_s: rows * trials / wall_s, wall_s, cpu_s, anon_bytes: sample("memory.stat", "anon") }));
}

async function wasm(dir: string, mode: string) {
  const { default: k, batch } = await import(pathToFileURL(join(dir, "index.js")).href);
  const { createPool, createAutoPool, forks } = await import(pathToFileURL(join(dir, "pool.js")).href);
  if (!forks.includes("both")) throw new Error("missing fork");
  const n = 8192, steps = 16384, depth = 67108864;
  const columns = [new Uint32Array(n).fill(steps), Uint32Array.from({ length: n }, (_, i) => i + 1)];
  const args = [depth, 7, 3];
  const rows: Uint32Array = batch.work(...columns);
  const both: number = k.both(...args);
  const pool = mode === "local" ? null : mode === "auto" ? createAutoPool() : createPool(Number(mode));
  try {
    await measure(mode, "batch", "work", n, steps, async () => {
      const actual = await (pool?.batch ?? batch).work(...columns);
      if (!(actual instanceof Uint32Array) || actual.length !== n || !rows.every((v, i) => v === actual[i])) {
        throw new Error("incorrect batch result");
      }
    });
    await measure(mode, "call", "both", 1, depth, async () => {
      if (await (pool?.call ?? k).both(...args) !== both) throw new Error("incorrect fork result");
    });
  } finally { pool?.close(); }
}

function run(...cmd: string[]) {
  const p = Bun.spawnSync(cmd, { stdout: cmd[1] === "src/cli.ts" ? "ignore" : "inherit", stderr: "inherit", timeout: 120_000 });
  if (!p.success) throw new Error(`failed: ${cmd.join(" ")}`);
}

if (process.argv[2] === "--wasm-child") {
  await wasm(process.argv[3]!, process.argv[4]!);
} else {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-bench-cpu-"));
  const out = join(work.path, "out");
  run(process.execPath, "src/cli.ts", "--structural", "--python", "--wasm", "--kernel", "examples/cpu/kernel.bend", "--out", out);
  // Fresh interpreter per mode. The first batch includes worker startup;
  // `call` reuses that pool. Check every timed answer against the local ABI.
  for (const mode of ["local", "1", "2", "4", "8", "auto"]) {
    run(pythonCommand(), "-ISB", "scripts/bench-cpu.py", join(out, "python/kernel.py"), mode);
    run(process.execPath, import.meta.path, "--wasm-child", join(out, "wasm"), mode);
  }
}
