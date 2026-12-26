// Data-only mode: no source interpretation, compiler, subprocess, alias lookup or network.
import { createHash } from "node:crypto";
import { appendFileSync, lstatSync, mkdirSync, readdirSync, realpathSync, writeFileSync } from "node:fs";
import { basename, dirname, join, resolve, sep } from "node:path";
import { hashId, InputIssue, manifestFiles, packageLimits, readCohort, readData } from "./bendhub-origin.ts";

const auditLimits = { fileBytes: 16 * 1024 * 1024, totalBytes: 1024 ** 3, records: 262_144 } as const;
const sha256 = (bytes: Uint8Array) => createHash("sha256").update(bytes).digest("hex");
type Status = "verified" | "missing" | "mismatch" | "unsafe" | "limit" | "integrity" | "entry";
interface Receipt { status: Status; observedSha256: string | null; bytes: number | null; reason?: string }
interface Count { declared: number; statuses: Partial<Record<Status, number>> }
const count = (): Count => ({ declared: 0, statuses: {} });
function add(c: Count, s: Status) { c.declared++; c.statuses[s] = (c.statuses[s] ?? 0) + 1; }

/** Require the exact spelling from the official manifest, including on a case-insensitive filesystem. */
class StagedBytes {
  private readonly entries = new Map<string, Set<string>>();
  constructor(private readonly root: string) {}
  get(id: string, name: string, limit: number): Buffer {
    const parts = name.split("/");
    if (!hashId.test(id) || name.length > 256 || parts.length > 16 ||
        parts.some(p => !/^[A-Za-z0-9_.-]+$/.test(p) || p === "." || p === "..")) {
      throw new InputIssue("unsafe", "not a safe data path");
    }
    let path = this.root;
    for (const part of [id, ...parts]) {
      const dir = lstatSync(path, { throwIfNoEntry: false });
      if (!dir) throw new InputIssue("missing", "directory not staged");
      if (!dir.isDirectory()) throw new InputIssue("unsafe", "not a real directory");
      let names = this.entries.get(path);
      if (!names) { names = new Set(readdirSync(path)); this.entries.set(path, names); }
      if (!names.has(part)) throw new InputIssue("missing", "exact published path not staged");
      path = join(path, part);
    }
    return readData(path, limit);
  }
}

function refused(e: unknown): Receipt {
  if (!(e instanceof InputIssue)) throw e;
  return { status: e.kind, observedSha256: null, bytes: null, reason: e.message };
}

export function auditHashes(options: { cohort: string; store: string; out: string; allow?: string }): boolean {
  const cohort = readCohort(options.cohort);
  if (!lstatSync(options.store).isDirectory()) throw new Error("Hash store must be a real directory");
  const store = realpathSync(options.store), source = new StagedBytes(store);
  const out = join(realpathSync(dirname(resolve(options.out))), basename(resolve(options.out)));
  if (out === store || out.startsWith(store + sep)) throw new Error("Keep the ledger outside the store");
  const ids = new Map(cohort.origins.map(o => [o.hash, o]));
  const staged = new Set(readdirSync(store));
  const allow = options.allow ? readData(options.allow, 1024 * 1024) : null;
  let extras: string[] = [];
  if (allow) {
    const list: unknown = JSON.parse(allow.toString("utf8"));
    if (!Array.isArray(list) || list.length > 16384 || !list.every((v: unknown) => typeof v === "string" && hashId.test(v))) {
      throw new Error("Expected a bounded array of official dependency hashes");
    }
    extras = [...new Set<string>(list)].filter(h => !ids.has(h) && staged.has(h)).sort();
  }
  mkdirSync(out, { mode: 0o700 });
  const line = (file: string, data: unknown) => appendFileSync(join(out, file), JSON.stringify(data) + "\n");
  const manifests = count(), files = count(), bendFiles = count();
  const originCounts = { registryLaws: 0, blankEntry: 0, nestedEntry: 0, exactRootLaws: 0, caseInsensitiveRootLaws: 0, anyDepthExactLaws: 0 };
  let readBytes = 0;
  for (const hash of [...ids.keys(), ...extras]) {
    const origin = ids.get(hash), kind = origin ? "origin" : "staged-dependency";
    if (origin) {
      originCounts.registryLaws += Number(origin.laws > 0);
      originCounts.blankEntry += Number(!origin.entry);
      originCounts.nestedEntry += Number(origin.entry.includes("/"));
    }
    let table: ReadonlyMap<string, string> | undefined, observedManifest: string | null = null, m: Receipt;
    try {
      const raw = source.get(hash, ".manifest", packageLimits.manifestBytes);
      observedManifest = sha256(raw);
      const matches = observedManifest.startsWith(hash.slice(2)) && (!origin?.manifestSha256 || observedManifest === origin.manifestSha256);
      m = { status: matches ? "verified" : "mismatch", observedSha256: observedManifest, bytes: raw.length };
      if (matches) table = manifestFiles(raw);
    } catch (e) {
      m = { ...refused(e), observedSha256: observedManifest };
    }
    add(manifests, m.status);
    line("objects.jsonl", { hash, kind, expectedId: hash, expectedSha256: origin?.manifestSha256 ?? null, ...m, declaredFiles: table?.size ?? null });
    if (!table) continue;
    if (origin) {
      originCounts.exactRootLaws += Number(table.has("LAWS.bend"));
      originCounts.caseInsensitiveRootLaws += Number([...table.keys()].some(n => n.toLowerCase() === "laws.bend"));
      originCounts.anyDepthExactLaws += Number([...table.keys()].some(n => n.split("/").at(-1) === "LAWS.bend"));
    }
    for (const [path, expectedSha256] of table) {
      if (files.declared >= auditLimits.records) throw new Error("File audit exceeds record limit");
      let r: Receipt;
      try {
        const raw = source.get(hash, path, Math.min(auditLimits.fileBytes, auditLimits.totalBytes - readBytes));
        readBytes += raw.length;
        const observedSha256 = sha256(raw);
        r = { status: expectedSha256 === observedSha256 ? "verified" : "mismatch", observedSha256, bytes: raw.length };
      } catch (e) { r = refused(e); }
      add(files, r.status);
      if (path.endsWith(".bend")) add(bendFiles, r.status);
      line("files.jsonl", { hash, kind, path, expectedSha256, ...r });
    }
  }
  const summary = { format: "b2r-bendhub-file-hashes-v1", corpusSha256: cohort.sha256, allowSha256: allow ? sha256(allow) : null,
    origins: ids.size, additionalStagedDependencies: extras.length, originCounts, manifests, files, bendFiles, readBytes, auditLimits };
  writeFileSync(join(out, "summary.json"), JSON.stringify(summary, null, 2) + "\n", { flag: "wx" });
  console.log(`HASHES manifests=${manifests.statuses.verified ?? 0}/${manifests.declared} files=${files.statuses.verified ?? 0}/${files.declared} bend=${bendFiles.statuses.verified ?? 0}/${bendFiles.declared}`);
  return manifests.statuses.verified === manifests.declared && (files.statuses.verified ?? 0) === files.declared;
}
