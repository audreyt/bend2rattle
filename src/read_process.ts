import { join } from "node:path";
import type { Report } from "../checker/roundtrip.ts";
import type { CliArgs } from "./receipt_args.ts";
import { slot } from "./parallel.ts";

/** The child inherits the deep CLI stack and ulimit, not another pool. */
export function readProcess(dir: string, args: CliArgs, proved: boolean): Promise<Report> {
  return slot(async signal => {
    const script = join(import.meta.dir, "../checker/read_job.ts");
    const rejectUnsafe = Boolean(args.verifySource || args.requireCore || (args.readBack && args.laws));
    await using p = Bun.spawn([process.execPath, script, args.kernel, dir, args.laws ?? "", proved ? "yes" : "no", rejectUnsafe ? "yes" : "no"], {
      env: { ...process.env, B2R_WORKERS: "1" }, signal, stdin: "ignore", stdout: "pipe", stderr: "pipe",
    });
    const [code, out, err] = await Promise.all([p.exited, new Response(p.stdout).text(), new Response(p.stderr).text()]);
    if (code || p.signalCode) throw new TypeError(err.trim() || `Read-back process stopped (${p.signalCode ?? code}).`);
    if (err) process.stderr.write(err);
    // This private pipe has exactly one writer. requireReadBack still gates
    // the returned report, just as for the in-process path.
    return JSON.parse(out);
  });
}
