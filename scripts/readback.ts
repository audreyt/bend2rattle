#!/usr/bin/env bun
// The producer stops at the filesystem. The checker gets a kernel path and
// a crate path, just as it does when invoked separately.
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { compiler } from "../checker/book.ts";
import { message } from "../checker/catalog.ts";
import { roundtrip, type Report } from "../checker/roundtrip.ts";
import { deepen } from "../checker/stack.ts";
import { emitRattleCrate } from "../src/emit_rattle.ts";
import { extractIrModule } from "../src/ir.ts";
import { loadVerifiedBendBundle } from "../src/loader.ts";
import { allProbes, lock, programProbes, writeProbe } from "./coverage-probes.ts";
import { change, pickChanges, possibleChanges } from "./spec-changes.ts";

deepen(import.meta.path);
const sample = ["recursive datatype", "List.take", "Map.get.skip", "IO.print", "left then right", "stored addition", "a type chosen by a value", "case and dots", "shared text values", "one word literal",
  "Nat.sub", "Bool.pick", "Nat.cmp", "IO.now", "IO.try", "rewrite in a program", "captured callback", "a list of hidden values"];
const flags = process.argv.slice(2);
function option(flag: string) {
  const i = flags.indexOf(flag);
  if (i < 0) return;
  const value = flags[i + 1];
  if (!value || value.startsWith("--")) throw new TypeError(`missing value for ${flag}`);
  flags.splice(i, 2);
  return value;
}
function pathOption(flag: string) {
  const path = option(flag);
  return path === undefined ? undefined : resolve(path);
}
const official = pathOption("--official");
const verdict = pathOption("--verdict");
const changes = Number(option("--changes") ?? 0);
if (!Number.isInteger(changes) || changes < 0 || (changes && !official)) throw new TypeError("--changes needs a whole number, and --official");
const seed = option("--seed") ?? "1";
const timeoutArg = option("--timeout");
const timeoutSec = timeoutArg ? Number(timeoutArg) : official ? 20 : 60;
if (!Number.isFinite(timeoutSec) || timeoutSec <= 0) throw new TypeError(`invalid --timeout ${timeoutArg}`);
const small = flags.includes("--sample");
const mutate = flags.includes("--mutate");
if (official ? flags.length !== 0 : flags.some((f) => !["--sample", "--mutate"].includes(f))) {
  throw new TypeError("usage: bun scripts/readback.ts [--sample] [--mutate] [--timeout SEC] | --official LIST.json [--changes N] [--seed TEXT] [--verdict BEND_DIR] [--timeout SEC]");
}
const dir = mkdtempSync(join(tmpdir(), "b2r-rt-"));
console.log(`Artifacts: ${dir}`);
const start = performance.now();
const engine = await compiler();
const jobs: { name: string; kernel: string; out: string }[] = [];
if (official) {
  const list: unknown = JSON.parse(readFileSync(official, "utf8"));
  if (!Array.isArray(list)) throw new TypeError("expected an array of paths");
  for (const path of list) {
    if (typeof path !== "string" || !path.endsWith(".bend")) throw new TypeError("expected a Bend file");
    jobs.push({ name: path, kernel: resolve(path), out: join(dir, `p${jobs.length}`) });
  }
} else {
  for (const item of [...await allProbes(), ...programProbes]) {
    if (item.source === null || (small && !sample.includes(item.name))) continue;
    const out = join(dir, `p${jobs.length}`);
    mkdirSync(out);
    const kernel = join(out, "probe.bend");
    writeProbe(kernel, item);
    jobs.push({ name: item.name, kernel, out });
  }
}

// Do not let an expensive conversion in one untrusted example stop the survey.
async function isolated(kernel: string, out: string): Promise<Report> {
  const child = Bun.spawn([process.execPath, join(import.meta.dir, "../checker/roundtrip.ts"), "--kernel", kernel, "--out", out], {
    env: { ...process.env, B2R_TRACE_CHECK: "1" }, stdout: "pipe", stderr: "pipe", timeout: Math.round(timeoutSec * 1000),
  });
  const [stdout, stderr, code] = await Promise.all([new Response(child.stdout).text(), new Response(child.stderr).text(), child.exited]);
  const totals = /^ROUNDTRIP functions=(\d+) equations=(\d+) confirmed=(\d+)(?: core=\d+ reader=\d+)?(?: laws=\d+(?: core_laws=\d+ reader_laws=\d+)?)? outside=(\d+) unread=(\d+)$/m.exec(stdout);
  const unread = [...stderr.matchAll(/^UNREAD (.*?): (.*)$/gm)].map(([, name, reason]) => ({ name: name!, reason: reason! }));
  const outside = [...stderr.matchAll(/^OUTSIDE (.*?): (.*)$/gm)].map(([, name, reason]) => ({ name: name!, reason: reason! }));
  const expanded = [...stderr.matchAll(/^EXPANDED (.*?): (.*)$/gm)].map(([, name, reason]) => ({ name: name!, reason: reason! }));
  const checkedBy: Record<string, "core" | "reader"> = {};
  const fallback: { name: string; reason: string }[] = [];
  for (const [, name, by, why] of stdout.matchAll(/^CHECKED (?!laws:|law )(.*?): (core|reader)(?: \((.*)\))?$/gm)) {
    checkedBy[name!] = by as "core" | "reader";
    if (by === "reader" && why) fallback.push({ name: name!, reason: why });
  }
  if (child.signalCode === "SIGTERM") {
    const last = [...stderr.matchAll(/^CHECKING (.*)$/gm)].at(-1)?.[1] ?? "source and spec loading";
    throw new Error(`checker timed out after ${timeoutSec} seconds: ${last}`);
  }
  if (!totals || outside.length !== Number(totals[4]) || unread.length !== Number(totals[5]) || code !== (unread.length ? 1 : 0)) {
    throw new Error(`checker ${child.signalCode ?? code}: ${stderr.slice(0, 160)}`);
  }
  return {
    functions: Number(totals[1]),
    equations: Number(totals[2]),
    confirmed: Number(totals[3]),
    outside,
    unread,
    expanded,
    ...(Object.keys(checkedBy).length ? { checkedBy } : {}),
    ...(fallback.length ? { fallback } : {}),
  };
}

// The full distribution is supplied by the caller. Never find executables
// relative to an untrusted source file, or accept the checker-only message.
async function recheck(full: string, path: string) {
  const child = Bun.spawn([process.execPath, join(full, "bend2/main.ts"), path, "--verdict"], {
    cwd: join(import.meta.dir, ".."), env: { ...process.env, BEND_NO_TELEMETRY: "1" }, stdout: "pipe", stderr: "pipe", timeout: 60_000,
  });
  const [out, err, code] = await Promise.all([new Response(child.stdout).text(), new Response(child.stderr).text(), child.exited]);
  if (code === 0 && out.trim() === "ALL PROOFS CHECK") return { status: "passed" };
  const reason = [err, out].join("\n").trim();
  const promises = ["@unsafe", "foreign effects"].filter((p) => reason.includes(`defs that depend on ${p}:`));
  const status = promises.length ? promises.join(" and ") : reason.includes("out of scope") ? "out of scope"
    : reason.includes("out of fuel") ? "out of fuel" : child.signalCode ? child.signalCode
    : reason.includes("BendTT infrastructure") ? "infrastructure" : "kernel rejected";
  return { status, reason: reason.slice(0, 1500) };
}

interface Result {
  name: string;
  back: string;
  checkMs?: number;
  verdict?: Awaited<ReturnType<typeof recheck>>;
  report?: Report;
  failed?: string;
  mutation?: { kind: string; rejected: boolean; omissionRejected?: boolean };
  changes?: { fn: string; kind: string; shown: string; verdict: "refused" | "accepted" | "too slow" }[];
}
const results: Result[] = [];
const passed = (r: Result) => r.report && !r.failed && !r.report.unread.length && !r.report.outside.length &&
  r.report.equations > 0 && r.report.equations === r.report.confirmed;
// Rattle or a reader has to judge what gets through: a change can leave the meaning as it was.
async function challengeWithChanges(kernel: string, out: string) {
  const spec = readFileSync(join(out, "specs/Lib.antt"), "utf8");
  const tried: NonNullable<Result["changes"]> = [];
  for (const c of pickChanges(`q${out.slice(join(dir, "p").length)}s${seed}`, possibleChanges(spec), changes)) {
    const copy = `${out}-changed`;
    cpSync(out, copy, { recursive: true });
    const changed = change(spec, c);
    writeFileSync(join(copy, "specs/Lib.antt"), changed.spec);
    let verdict: (typeof tried)[number]["verdict"];
    try {
      const report = await isolated(kernel, copy);
      verdict = report.unread.length || report.outside.length ? "refused" : "accepted";
    } catch (e) { verdict = message(e).includes("timed out") ? "too slow" : "refused"; }
    tried.push({ fn: c.fn, kind: c.kind, shown: changed.shown, verdict });
    rmSync(copy, { recursive: true, force: true });
  }
  return tried;
}
async function run({ name, kernel, out }: typeof jobs[number]) {
  const r: Result = { name, back: join(out, "roundtrip/Back.bend") };
  results.push(r);
  try {
    const bundle = await loadVerifiedBendBundle({ compilerLockPath: lock, kernelPath: kernel, structural: true });
    const ir = extractIrModule(bundle, { structural: true });
    const { files } = emitRattleCrate(bundle, ir, { crateName: "roundtrip" });
    for (const f of files) {
      const path = join(out, f.relPath);
      mkdirSync(dirname(path), { recursive: true });
      writeFileSync(path, f.content);
    }
  } catch (e) {
    r.failed = `generation: ${message(e)}`;
    return;
  }
  const before = performance.now();
  const useIsolated = Boolean(official || !small);
  try {
    r.report = useIsolated ? await isolated(kernel, out) : await roundtrip(engine, kernel, out);
    if (mutate) {
      const { challenge } = await import("./readback-mutation.ts");
      r.mutation = await challenge(engine, kernel, out, r.report.unread.length, useIsolated ? isolated : undefined);
    }
    if (changes && passed(r)) r.changes = await challengeWithChanges(kernel, out);
  } catch (e) { r.failed = `check: ${message(e)}`; }
  finally { r.checkMs = Math.round(performance.now() - before); }
}
const queue = [...jobs];
await Promise.all(Array.from({ length: official || !small ? 8 : 1 }, async () => {
  for (let job = queue.shift(); job; job = queue.shift()) await run(job);
}));
const outside = (r: Result) => r.report && !r.failed && !r.report.unread.length && r.report.outside.length > 0;
const excluded = results.filter(outside).length;
const checked = performance.now();
console.log(`CHECKED inputs=${results.length} seconds=${((checked - start) / 1000).toFixed(1)}`);
if (verdict) {
  const files = results.filter(passed);
  await Promise.all(Array.from({ length: 6 }, async () => {
    for (let r = files.shift(); r; r = files.shift()) r.verdict = await recheck(verdict, r.back);
  }));
  const groups = Map.groupBy(results.filter((r) => r.verdict), (r) => r.verdict?.status);
  for (const [reason, rows] of groups) console.log(`VERDICT ${reason}: ${rows.length}`);
}
writeFileSync(join(dir, "report.json"), JSON.stringify(results, null, 2) + "\n");
const coreFull = (r: Result) => {
  if (!passed(r)) return false;
  const entries = Object.entries(r.report?.checkedBy ?? {});
  return entries.length > 0 && entries.every(([, by]) => by === "core");
};
for (const r of results) {
  const error = r.report?.unread[0];
  for (const p of r.report?.outside ?? []) console.log(`OUTSIDE ${r.name}: ${p.name}: ${p.reason}`);
  if (!passed(r) && !outside(r)) console.log(`UNREAD ${r.name}: ${(r.failed ?? `${error?.name}: ${error?.reason}`).replace(/\s+/g, " ").slice(0, 210)}`);
  if (passed(r)) {
    const entries = Object.entries(r.report?.checkedBy ?? {});
    const fns = entries.map(([fn, by]) => `${fn}=${by}`).join(", ");
    if (coreFull(r)) {
      console.log(`CORE ${r.name}: ${fns}`);
    } else {
      const reasons = [...new Set((r.report?.fallback ?? []).map((p) => p.reason))].join("; ");
      console.log(`FALLBACK ${r.name}: ${fns}${reasons ? ` — ${reasons}` : ""}`);
    }
  }
  if (passed(r) && r.mutation && !r.mutation.rejected) console.log(`ACCEPTED MUTATION ${r.name}: ${r.mutation.kind}`);
}
const count = results.filter(passed).length;
const coreCount = results.filter(coreFull).length;
const fnCounts = (kind: "core" | "reader") =>
  results.reduce((n, r) => n + Object.values(r.report?.checkedBy ?? {}).filter((b) => b === kind).length, 0);
const verified = results.filter((r) => r.verdict?.status === "passed").length;
const failed = results.filter((r) => r.failed?.startsWith("generation:")).length;
const cases = results.length - failed;
const rejected = results.filter((r) => r.mutation?.rejected && passed(r)).length;
const coreRejected = results.filter((r) => r.mutation?.rejected && coreFull(r)).length;
const accepted = results.filter((r) => r.mutation && !r.mutation.rejected && passed(r)).length;
if (mutate && accepted) {
  const extra = results.filter((r) => passed(r) && r.mutation?.omissionRejected !== undefined);
  console.log(`OMISSION changed=${extra.length} rejected=${extra.filter((r) => r.mutation?.omissionRejected).length}`);
}
if (mutate) console.log(`MUTATION changed=${results.filter((r) => r.mutation).length} rejected=${rejected} core_rejected=${coreRejected} accepted=${accepted} inconclusive=${cases - accepted - rejected}`);
if (changes) {
  const tried = results.flatMap((r) => (r.changes ?? []).map((c) => ({ name: r.name, ...c })));
  for (const c of tried) if (c.verdict === "accepted") console.log(`ACCEPTED CHANGE ${c.name}: ${c.fn}: ${c.kind}: ${c.shown}`);
  const by = (verdict: string) => tried.filter((c) => c.verdict === verdict).length;
  console.log(`CHANGES made=${tried.length} refused=${by("refused")} accepted=${by("accepted")} too_slow=${by("too slow")}`);
}
const total = (key: "equations" | "confirmed") => results.reduce((n, r) => n + (r.report?.[key] ?? 0), 0);
console.log(`ROUNDTRIP inputs=${jobs.length} generated=${cases} confirmed=${count} core_confirmed=${coreCount} reader_confirmed=${count - coreCount} core_functions=${fnCounts("core")} reader_functions=${fnCounts("reader")} verdict=${verdict ? verified : "off"} outside=${excluded} unread=${cases - count - excluded} generation_failed=${failed} equations=${total("equations")} confirmed_equations=${total("confirmed")} checker_seconds=${((checked - start) / 1000).toFixed(1)} seconds=${((performance.now() - start) / 1000).toFixed(1)}`);
if (count + excluded !== cases || !cases || results.some((r) => r.failed && (!r.failed.startsWith("generation:") || r.name !== "hole")) || (verdict && verified !== count) || (mutate && rejected !== count) || ((small || official) && failed) || (small && count !== sample.length)) process.exitCode = 1;
