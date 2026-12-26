import { lstatSync, readFileSync, readdirSync, realpathSync } from "node:fs";
import { join, relative } from "node:path";
import { sha256Hex } from "../src/loader.ts";
import { isManifest, isRecord } from "../src/prove_input.ts";
import type { Entry, Group } from "./bendhub-corpus.ts";
import type { PackageInfo } from "./bendhub-origin.ts";
import type { Invocation } from "./bendhub-process.ts";

export interface Verdict {
  readonly status: "pass" | "fail" | "not-run" | "empty" | "reader" | "unattributed" | "timeout" |
    "memory-limit" | "output-limit" | "monitor-error" | "interrupted";
  readonly reason?: string;
}
export const pass: Verdict = { status: "pass" };
export const fail = (reason: string): Verdict => ({ status: "fail", reason });
export const skipped = (reason: string): Verdict => ({ status: "not-run", reason });

export function failure(run: Invocation): Verdict | undefined {
  if (run.stopped) return { status: run.stopped };
  if (run.exit !== 0 || run.signal) {
    const first = run.stderr.trim().split("\n")[0], where = /^Location: .+$/m.exec(run.stderr)?.[0];
    return fail(first ? [first, where].filter(Boolean).join(" ").slice(0, 300) : `exit ${run.exit}, signal ${run.signal}`);
  }
}

function sameNames(expected: readonly string[], actual: readonly unknown[]): boolean {
  const names = new Set(actual);
  return expected.length === actual.length && new Set(expected).size === expected.length &&
    names.size === expected.length && expected.every(n => names.has(n));
}

export function sourceVerdict(report: unknown, entry: Entry, lock: string): Verdict {
  if (!entry.declared.length) return skipped("no declared source laws");
  if (!isRecord(report) || report.lock !== lock || report.fileProof !== Boolean(entry.proof) ||
      !Array.isArray(report.laws) || !sameNames(entry.declared, report.laws)) return fail("source law inventory or proof mismatch");
  return pass;
}

export function emission(dir: string, lock: string, readback = false) {
  const root = realpathSync(dir), manifestPath = "bend2rattle.manifest.json";
  let bytes = 0;
  const file = (name: string) => {
    const path = join(root, name);
    if (realpathSync(path) !== path) throw new Error("Link in emitted crate");
    const stat = lstatSync(path);
    bytes += stat.size;
    if (!stat.isFile() || bytes > 32 * 1024 * 1024) throw new Error("Invalid or oversized emitted crate");
    return readFileSync(path);
  };
  const raw = file(manifestPath);
  const m: unknown = JSON.parse(raw.toString());
  if (!isManifest(m) || !m.laws || !m.inputs) throw new Error("Invalid emitted law/input inventory");
  const { laws, inputs } = m;
  if (!isRecord(m) || !isRecord(m.compiler) || m.compiler.lock_sha256 !== lock ||
      !Array.isArray(m.runtime_defs) || !isRecord(m.generated_files)) throw new Error("Invalid emission or compiler lock");
  const hashes: Record<string, string> = {}, receipts: Record<string, string> = {};
  // Enumerate the real output; never use a candidate manifest path to select a file to read.
  const names = readdirSync(root, { recursive: true, withFileTypes: true }).filter(e => !e.isDirectory())
    .map(e => relative(root, join(e.parentPath, e.name))).filter(n => n !== manifestPath).sort();
  if (names.length > 256 || names.length !== Object.keys(m.generated_files).length) throw new Error("Wrong generated file inventory");
  for (const name of names) {
    const digest = sha256Hex(file(name));
    if (m.generated_files[name] !== digest) throw new Error(`Wrong generated digest: ${name}`);
    (name.startsWith("roundtrip/") ? receipts : hashes)[name] = digest;
  }
  if (!["BUILD.bazel", "src/kernel.rt", "specs/Lib.antt", "proofs/Lib.antt"].every(n => Object.hasOwn(hashes, n)) ||
      (readback ? !Object.hasOwn(receipts, "roundtrip/Back.bend") : Object.keys(receipts).length !== 0)) {
    throw new Error("Missing target or unexpected read-back inventory");
  }
  // The only allowed difference is the addition of independently hashed read-back outputs to generated_files.
  const targetManifestSha256 = sha256Hex(JSON.stringify({ ...m, generated_files: hashes }));
  return { functions: m.runtime_defs.length, laws: laws.map(l => l.name), inputs, hashes,
    manifestSha256: sha256Hex(raw), targetManifestSha256, receipts };
}

export function readbackVerdict(stdout: string, laws: number): { all: Verdict; core: Verdict; counts: Record<string, number> } {
  const counts: Record<string, number> = {};
  const bad = (s: string) => ({ all: fail(s), core: skipped("read-back not confirmed"), counts });
  const lines = stdout.split("\n").filter(l => l.startsWith("ROUNDTRIP "));
  if (lines.length !== 1 || !lines[0]) return bad("missing or ambiguous ROUNDTRIP");
  for (const field of lines[0].slice("ROUNDTRIP ".length).trim().split(/\s+/)) {
    const m = /^([a-z_]+)=(\d+)$/.exec(field);
    if (!m?.[1] || !m[2] || Object.hasOwn(counts, m[1]) || !Number.isSafeInteger(Number(m[2]))) return bad("invalid ROUNDTRIP field");
    counts[m[1]] = Number(m[2]);
  }
  const { functions, equations, confirmed, outside, unread, core, reader, core_laws, reader_laws } = counts;
  if (!functions || !equations || confirmed !== equations || outside !== 0 || unread !== 0 ||
      (counts.laws ?? 0) !== laws) return bad("incomplete function/equation/law coverage");
  const attributed = core !== undefined && reader !== undefined && core + reader === functions &&
    (laws === 0 ? !(core_laws || reader_laws) :
      core_laws !== undefined && reader_laws !== undefined && core_laws + reader_laws === laws);
  return { all: pass, core: !attributed ? { status: "unattributed" } : reader || reader_laws ? { status: "reader" } : pass, counts };
}

export function anttVerdict(r: unknown, expected: readonly string[]): Verdict {
  if (!expected.length) return skipped("no emitted laws");
  if (!isRecord(r) || !isRecord(r.spec) || r.spec.ok !== true || !isRecord(r.source) ||
      r.source.checkedSpec !== true || r.source.checkedLaws !== true || !isRecord(r.trust) ||
      r.trust.cacheUsed !== false || r.trust.holes !== 0 || !Array.isArray(r.trust.axioms) || r.trust.axioms.length ||
      !Array.isArray(r.trust.nativeExtensions) || !sameNames(["nat"], r.trust.nativeExtensions) ||
      !Array.isArray(r.laws)) return fail("no clean AnTT result checked against both source files");
  const proved = r.laws.flatMap((l: unknown) => isRecord(l) && l.status === "proved" ? [l.name] : []);
  return r.exitCode === 0 && r.laws.length === expected.length && sameNames(expected, proved) ? pass : fail("not all emitted laws proved");
}

export const stages = ["translate", "readback", "core", "source", "antt", "rattle"] as const;
export type Stage = typeof stages[number];
export interface Row {
  readonly group: Group;
  readonly id: string;
  readonly kernel?: string;
  readonly laws?: string;
  readonly proof?: string;
  readonly declaredLaws: number | null;
  readonly package?: PackageInfo;
  readonly emitted?: ReturnType<typeof emission>;
  readonly roundtrip?: Record<string, number>;
  readonly readbackFiles?: Readonly<Record<string, string>>;
  readonly readbackManifestSha256?: string;
  readonly stages: Record<Stage, Verdict>;
}

export function summarize(rows: readonly Row[]) {
  const groups = [...new Set(rows.map(r => r.group))];
  return Object.fromEntries(groups.map(group => {
    const selected = rows.filter(r => r.group === group);
    const metrics = Object.fromEntries(stages.map(stage => {
      const statuses: Record<string, number> = {};
      for (const row of selected) {
        const status = row.stages[stage].status;
        statuses[status] = (statuses[status] ?? 0) + 1;
      }
      return [stage, { total: selected.length, attempted: selected.length - (statuses["not-run"] ?? 0),
        passed: statuses.pass ?? 0, statuses }];
    }));
    const sum = (f: (r: Row) => number) => selected.reduce((n, r) => n + f(r), 0);
    const inputs: Record<string, number> = {};
    for (const r of selected) if (r.package) {
      const status = r.package.input.status;
      inputs[status] = (inputs[status] ?? 0) + 1;
    }
    return [group, { rows: selected.length, stages: metrics,
      ...(group === "hub-package" && { inputs, unknownSourceInventories: sum(r => r.declaredLaws === null ? 1 : 0) }),
      sourceLaws: { declared: sum(r => r.declaredLaws ?? 0), proved: sum(r => r.stages.source.status === "pass" ? r.declaredLaws ?? 0 : 0) },
      anttLaws: { declaredWithLawsFile: sum(r => r.laws ? r.declaredLaws ?? 0 : 0),
        emittedWithLawsFile: sum(r => r.laws ? r.emitted?.laws.length ?? 0 : 0),
        provedInPassingRows: sum(r => r.stages.antt.status === "pass" ? r.emitted?.laws.length ?? 0 : 0) } }];
  }));
}
