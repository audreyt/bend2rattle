import { existsSync, readFileSync, realpathSync } from "node:fs";
import { basename, dirname, join, resolve, sep } from "node:path";
import { ordered, slot } from "./parallel.ts";
import { parseArgs } from "./receipt_args.ts";

// Canonicalize even a not-yet-created output below a symlinked ancestor.
function canonical(path: string): string {
  let dir = resolve(path);
  const rest = [];
  while (!existsSync(dir)) {
    rest.unshift(basename(dir));
    const parent = dirname(dir);
    if (dir === parent) throw new TypeError(`Unreachable path: ${path}`);
    dir = parent;
  }
  const full = join(realpathSync(dir), ...rest);
  return process.platform === "linux" ? full : full.toLowerCase();
}

function nested(parent: string, path: string) {
  return parent === path || path.startsWith(parent.endsWith(sep) ? parent : parent + sep);
}

/** A batch is a list of independent translation argv arrays, not shell text.
 * Validate the entire plan before the first writer starts. */
export async function batch(path: string) {
  const plan: unknown = JSON.parse(readFileSync(path, "utf8"));
  if (!Array.isArray(plan) || !plan.length) throw new TypeError("Expected a nonempty translation list.");
  const outputs: string[] = [];
  const inputs = [canonical(path)];
  const jobs = plan.map((args: unknown) => {
    if (!Array.isArray(args) || !args.every(a => typeof a === "string")) {
      throw new TypeError("Each translation must be a list of CLI arguments.");
    }
    const job = parseArgs(args, "translate");
    const dir = canonical(job.out);
    if (outputs.some(previous => nested(previous, dir) || nested(dir, previous))) {
      throw new TypeError(`Overlapping batch outputs: ${job.out}`);
    }
    outputs.push(dir);
    for (const file of [job.kernel, job.laws, job.proof, job.wire, job.compilerLock]) {
      if (file) inputs.push(canonical(file));
    }
    return args;
  });
  if (outputs.some(dir => inputs.some(file => nested(dir, file)))) {
    throw new TypeError("An input overlaps a batch output.");
  }
  const messages = await ordered(jobs, (args, index) => slot(async signal => {
    await using child = Bun.spawn([process.execPath, join(import.meta.dir, "cli.ts"), ...args], {
      signal, stdin: "ignore", stdout: "pipe", stderr: "pipe", env: { ...process.env, B2R_WORKERS: "1" },
    });
    const [code, stdout, stderr] = await Promise.all([
      child.exited, new Response(child.stdout).text(), new Response(child.stderr).text(),
    ]);
    if (code || child.signalCode) throw new TypeError(`Translation ${index + 1}: ${stderr.trim() || child.signalCode || code}`);
    return { stdout, stderr };
  }));
  for (const message of messages) {
    process.stdout.write(message.stdout);
    process.stderr.write(message.stderr);
  }
}
