import { spawn, spawnSync } from "node:child_process";
import { homedir } from "node:os";
import { join, resolve } from "node:path";

export const budgets = { translate: 20_000, readback: 30_000, source: 20_000, antt: 45_000 } as const;
export const limits = { rssMiB: 1024, rssSampleMs: 200, outputBytes: 256 * 1024, anttMiB: 512 } as const;
export const cacheHome = resolve(process.env.XDG_CACHE_HOME || join(homedir(), ".cache"));

/** An explicit environment: no launch hooks, proxy, named-package resolver, or alternate prover executable. */
function environment(work: string): NodeJS.ProcessEnv {
  return {
    PATH: "/usr/bin:/bin", LC_ALL: "C", TERM: "dumb", HOME: work, TMPDIR: work, XDG_CACHE_HOME: cacheHome,
    BEND_LIB: join(work, "lib"), BEND_HUB: "disabled:", BEND_NO_TELEMETRY: "1",
    BUN_RUNTIME_TRANSPILER_CACHE_PATH: process.env.BUN_RUNTIME_TRANSPILER_CACHE_PATH ?? join(work, "bun-cache"),
    NODE_COMPILE_CACHE: process.env.NODE_COMPILE_CACHE ?? join(work, "node-cache"),
    RAYON_NUM_THREADS: "1", BUN_CONFIG_MAX_HTTP_REQUESTS: "1",
  };
}

type Stop = "timeout" | "memory-limit" | "output-limit" | "monitor-error" | "interrupted";
export interface Invocation {
  readonly argv: readonly string[];
  readonly budgetMs: number;
  readonly elapsedMs: number;
  readonly peakSampledKiB: number;
  readonly exit: number | null;
  readonly signal: string | null;
  readonly stopped: Stop | null;
  readonly stdout: string;
  readonly stderr: string;
}

/** One foreground stage, its own POSIX process group (including checker respawns and AnTT). */
export async function invoke(work: string, argv: readonly string[], budgetMs: number): Promise<Invocation> {
  if (process.platform !== "darwin" && process.platform !== "linux") throw new Error("Process group guard requires macOS or Linux");
  const start = performance.now();
  const child = spawn(process.execPath, ["--no-env-file", ...argv], {
    cwd: work, env: environment(work), detached: true, stdio: ["ignore", "pipe", "pipe"],
  });
  const pid = child.pid;
  let stopped: Stop | null = null, peakSampledKiB = 0, bytes = 0;
  const stop = (why: Stop) => {
    if (stopped || !pid) return;
    stopped = why;
    try { process.kill(-pid, "SIGKILL"); }
    catch (e) { if (!(e instanceof Error && "code" in e && e.code === "ESRCH")) throw e; }
  };
  const stdout: Buffer[] = [], stderr: Buffer[] = [];
  const collect = (dest: Buffer[], chunk: Buffer) => {
    const keep = Math.min(chunk.length, limits.outputBytes - bytes);
    if (keep) dest.push(chunk.subarray(0, keep));
    bytes += keep;
    if (keep < chunk.length) stop("output-limit");
  };
  child.stdout.on("data", (b: Buffer) => collect(stdout, b));
  child.stderr.on("data", (b: Buffer) => collect(stderr, b));
  const deadline = setTimeout(() => stop("timeout"), budgetMs);
  const memory = setInterval(() => {
    if (!pid || stopped) return;
    // Only two numeric columns; don't inspect unrelated commands, arguments or environments.
    const ps = spawnSync("/bin/ps", ["-A", "-o", "pgid=,rss="], { encoding: "utf8", timeout: 1500, maxBuffer: 2 ** 20 });
    if (ps.status !== 0 || !ps.stdout.trim()) return stop("monitor-error");
    let kib = 0;
    for (const line of ps.stdout.trim().split("\n")) {
      const [group, rss] = line.trim().split(/\s+/);
      if (Number(group) === pid) kib += Number(rss);
    }
    peakSampledKiB = Math.max(peakSampledKiB, kib);
    if (kib > limits.rssMiB * 1024) stop("memory-limit");
  }, limits.rssSampleMs);
  const interrupt = () => stop("interrupted");
  process.once("SIGINT", interrupt);
  process.once("SIGTERM", interrupt);
  try {
    const end = await new Promise<{ exit: number | null; signal: string | null }>((ok, fail) => {
      child.once("error", fail);
      child.once("close", (exit, signal) => ok({ exit, signal }));
    });
    if (stopped === "interrupted") throw new Error("Survey interrupted");
    return { argv: [process.execPath, "--no-env-file", ...argv], budgetMs, ...end, stopped,
      elapsedMs: Math.round(performance.now() - start), peakSampledKiB,
      stdout: Buffer.concat(stdout).toString(), stderr: Buffer.concat(stderr).toString() };
  } finally {
    clearInterval(memory);
    clearTimeout(deadline);
    process.off("SIGINT", interrupt);
    process.off("SIGTERM", interrupt);
  }
}
