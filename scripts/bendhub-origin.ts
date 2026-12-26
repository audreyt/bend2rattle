import { closeSync, constants, fstatSync, lstatSync, openSync, readSync } from "node:fs";
import { sha256Hex } from "../src/loader.ts";
import { isRecord } from "../src/prove_input.ts";

export const hashId = /^0x[0-9a-f]{32}$/;
export const digest = /^[0-9a-f]{64}$/;
export const versioned = /^[a-z][a-z0-9-]{0,63}@(?:0|[1-9]\d*)(?:\.(?:0|[1-9]\d*)){3}$/;
export const packageLimits = { rows: 4096, files: 150, dependencyPackages: 32, manifestBytes: 64 * 1024,
  fileBytes: 1024 * 1024, rowBytes: 16 * 1024 * 1024 } as const;

export type InputKind = "missing" | "integrity" | "unsafe" | "limit" | "entry";
export class InputIssue extends Error {
  constructor(readonly kind: InputKind, detail: string) { super(detail); }
}
export interface Origin {
  readonly hash: string;
  readonly name: string | null;
  readonly version: string | null;
  readonly entry: string;
  readonly laws: number;
  readonly ts: number;
  readonly kernel?: string;
  readonly lawsPath?: string | null;
  readonly proofPath?: string | null;
  readonly manifestSha256?: string;
}
export interface PackageInfo {
  readonly origin: Origin;
  readonly manifests: Readonly<Record<string, string>>;
  readonly input: { readonly status: "ready" | InputKind; readonly reason?: string };
  readonly kernelRule?: string;
  readonly lawRule?: string;
  readonly proofRule?: string;
  readonly sourceIssue?: string;
}

export function safePath(name: string): boolean {
  const parts = name.split("/");
  return name.length <= 256 && parts.length <= 16 && parts.every(p => /^[A-Za-z0-9_][\w.-]*$/.test(p) &&
    !["__proto__", "constructor", "prototype"].includes(p));
}

/** Decode the contents as data only. Callers check the manifest pin before using these records. */
export function manifestFiles(raw: Buffer): Map<string, string> {
  let text: string;
  try { text = new TextDecoder("utf-8", { fatal: true }).decode(raw); }
  catch (e) { if (e instanceof TypeError) throw new InputIssue("integrity", "non-UTF-8 manifest"); throw e; }
  const lines = text.split("\n");
  if (lines.pop() !== "") throw new InputIssue("integrity", "malformed manifest terminator");
  const files = new Map<string, string>();
  for (const line of lines) {
    const fields = /^([a-f0-9]{64}) ([^\r\n]+)$/.exec(line);
    const sha = fields?.[1], path = fields?.[2];
    if (!sha || !path || files.has(path)) throw new InputIssue("integrity", "ill-formed or duplicate manifest record");
    files.set(path, sha);
  }
  return files;
}

/** A bounded, no-follow read; a short/missing/changed input is never passed to the compiler. */
export function readData(path: string, max: number): Buffer {
  try {
    if (!lstatSync(path).isFile()) throw new InputIssue("unsafe", "input is not a regular file");
    const fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
    try {
      const st = fstatSync(fd);
      if (!st.isFile()) throw new InputIssue("unsafe", "input is not a regular file");
      if (st.size > max) throw new InputIssue("limit", `file exceeds ${max} bytes`);
      const bytes = Buffer.alloc(st.size + 1);
      // A growing file cannot make the parent allocate past the specified cap.
      let n = 0;
      for (; n < bytes.length;) {
        const count = readSync(fd, bytes, n, bytes.length - n, null);
        if (!count) break;
        n += count;
      }
      if (n !== st.size) throw new InputIssue("integrity", "input size changed during read");
      return bytes.subarray(0, n);
    } finally { closeSync(fd); }
  } catch (e) {
    if (e instanceof Error && "code" in e && (e.code === "ENOENT" || e.code === "ENOTDIR")) throw new InputIssue("missing", "file not staged");
    throw e;
  }
}

function parseOrigin(raw: unknown): Origin {
  if (!isRecord(raw)) throw new Error("Invalid package origin");
  const { hash, name, version, entry, laws, ts, kernel, lawsPath, proofPath, manifestSha256 } = raw;
  if (typeof hash !== "string" || !hashId.test(hash) || typeof entry !== "string" || entry.length > 256 ||
      !(typeof name === "string" && typeof version === "string" && versioned.test(`${name}@${version}`) || name === null && version === null) ||
      typeof laws !== "number" || !Number.isSafeInteger(laws) || laws < 0 || typeof ts !== "number" || !Number.isSafeInteger(ts) || ts < 0 ||
      !(kernel === undefined || typeof kernel === "string" && kernel.length <= 256) ||
      !(lawsPath === undefined || lawsPath === null || typeof lawsPath === "string" && lawsPath.length <= 256) ||
      !(proofPath === undefined || proofPath === null || typeof proofPath === "string" && proofPath.length <= 256) ||
      !(manifestSha256 === undefined || typeof manifestSha256 === "string" && digest.test(manifestSha256) && manifestSha256.startsWith(hash.slice(2)))) {
    throw new Error("Invalid public origin fields");
  }
  return { hash, name, version, entry, laws, ts, kernel, lawsPath, proofPath, manifestSha256 };
}

export function readCohort(path: string, aliasPath?: string) {
  const bytes = readData(path, 4 * 1024 * 1024);
  const raw: unknown = JSON.parse(bytes.toString("utf8"));
  if (!Array.isArray(raw) || !raw.length || raw.length > packageLimits.rows) throw new Error("Expected a nonempty, bounded package-origin array");
  const origins = raw.map(parseOrigin);
  const ids = new Set<string>(), aliases = new Map<string, string>();
  const alias = (key: string, hash: unknown) => {
    if (!versioned.test(key) || typeof hash !== "string" || !hashId.test(hash) || aliases.has(key) && aliases.get(key) !== hash) {
      throw new Error(`Invalid or conflicting frozen package alias: ${key}`);
    }
    aliases.set(key, hash);
  };
  for (const o of origins) {
    if (ids.has(o.hash)) throw new Error(`Duplicate package origin: ${o.hash}`);
    ids.add(o.hash);
    if (o.name) alias(`${o.name}@${o.version}`, o.hash);
  }
  const extra = aliasPath ? readData(aliasPath, 1024 * 1024) : null;
  if (extra) {
    const value: unknown = JSON.parse(extra.toString("utf8"));
    if (!isRecord(value)) throw new Error("Expected a map of versioned names to Hub hashes");
    for (const [name, id] of Object.entries(value)) alias(name, id);
  }
  return { origins, aliases, sha256: sha256Hex(bytes), aliasSha256: extra ? sha256Hex(extra) : null };
}
