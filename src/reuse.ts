// not Bend: fingerprint comparison executables for the existing b2r evidence cache.
import { pythonCommand } from "./python.ts";
import { existsSync, lstatSync, mkdirSync, readFileSync, readdirSync, renameSync, writeFileSync } from "node:fs";
import { dirname, join, relative, resolve } from "node:path";
import { ANTT_LOCK_PATH, resolveAnTT } from "./antt_lock.ts";
import { defaultLock, loadVerifiedBendBundle, sha256Hex } from "./loader.ts";
import type { VerifyOptions } from "./verify_args.ts";
import { loadClients } from "./verify_clients.ts";
import type { AssuranceV1 } from "./verify_report.ts";
import { integrityFailure } from "./verify_report_refusal.ts";

const root = dirname(defaultLock);
const digest = (path: string) => sha256Hex(readFileSync(path));
const hash = (value: unknown) => sha256Hex(JSON.stringify(value));

function tree(directory: string) {
  const names: string[] = [];
  for (const entry of readdirSync(directory, { withFileTypes: true, recursive: true })) {
    if (entry.isDirectory()) continue;
    const path = join(entry.parentPath, entry.name);
    if (!entry.isFile()) throw new TypeError(`Receipt cache requires regular files: ${path}`);
    names.push(relative(directory, path));
  }
  return hash(names.sort().map(name => [name, digest(join(directory, name))]));
}

function executable(command: string) {
  const path = Bun.which(command);
  if (!path) throw new TypeError(`Cannot fingerprint comparison tool ${command}`);
  return [path, digest(path)];
}

/** Re-resolve imports and pins from source, never from a candidate receipt.
 * --receipt and the scheduling budget do not affect the evidence. */
export async function fingerprint(options: VerifyOptions) {
  const { kernel, laws, clients, mutations, casesFile, harness, requireCore, crateName } = options;
  const antt = resolveAnTT();
  if (!antt) throw new TypeError("Pinned AnTT is not installed. Run `b2r setup --antt` first.");
  const { inputHashes, lockSha256 } = await loadVerifiedBendBundle({
    kernelPath: kernel, lawsPath: laws, structural: true, allowUnprovedLaws: true, compilerLockPath: defaultLock,
  });
  const proof = join(dirname(kernel), "PROOF.bend");
  const clientPlan = clients ? loadClients(clients) : undefined;
  const key = hash({
    version: 1, cwd: process.cwd(), kernel, laws, clients, mutations, casesFile, harness, requireCore, crateName,
    checker: process.env.B2R_CHECKER ?? "parallel", inputHashes,
    proof: existsSync(proof) ? digest(proof) : null,
    clientsHash: clients && [digest(join(clients, "clients.json")), clientPlan?.modules],
    plan: mutations && digest(join(mutations, "mutations.json")),
    probe: harness && digest(harness),
    cases: casesFile && digest(casesFile),
    python: options.python ? executable(pythonCommand()) : undefined,
    tools: casesFile && [executable(process.env.RUSTC ?? "rustc"), executable(process.env.CC ?? "cc")],
    bun: digest(process.execPath), platform: [process.platform, process.arch],
    b2r: [tree(join(root, "src")), tree(join(root, "checker")), digest(join(root, "package.json"))],
    locks: [lockSha256, digest(ANTT_LOCK_PATH), ...readdirSync(root).filter(name =>
      /^(?:bun\.lockb?|.*\.lock\.json|Cargo\.lock|package-lock\.json)$/.test(name)).sort().map(name => [name, digest(join(root, name))])],
    antt: [digest(antt.antt), tree(join(antt.anttHome, "lib")),
      tree(join(antt.rattle, "logic/semantics/integers/src")), tree(join(antt.rattle, "logic/semantics/ieee/src")),
      tree(join(antt.rattle, "library/core/specs"))],
  });
  clientPlan?.assertUnchanged();
  return key;
}

function privatePath(path: string, directory: boolean) {
  const st = lstatSync(path);
  if (!(directory ? st.isDirectory() : st.isFile() && st.nlink === 1) ||
      (process.getuid && (st.uid !== process.getuid() || (st.mode & 0o077)))) {
    throw new TypeError(`Expected a private, owner-only receipt cache: ${path}`);
  }
}

interface Entry {
  readonly key: string;
  readonly verifiedAt: string;
  readonly report: AssuranceV1;
}

// Like the executable itself this directory must be trusted by the operator.
// The digest protects against corruption, not a malicious owner rewriting both.
export async function withReuse(options: VerifyOptions, fresh: () => Promise<AssuranceV1>): Promise<AssuranceV1> {
  if (!options.reuse || options.release || process.env.B2R_RELEASE ||
      process.env.GITHUB_REF?.startsWith("refs/tags/") || process.env.GITHUB_EVENT_NAME === "release" ||
      /release/i.test(process.env.GITHUB_WORKFLOW ?? "")) return fresh();
  const dir = resolve(options.reuse);
  mkdirSync(dir, { recursive: true, mode: 0o700 });
  privatePath(dir, true);
  const key = await fingerprint(options);
  const path = join(dir, `${key}.json`);
  async function stable() {
    if (await fingerprint(options) !== key) {
      throw integrityFailure("bend-graph", "Receipt inputs changed during verification.");
    }
  }
  if (lstatSync(path, { throwIfNoEntry: false })) {
    privatePath(path, false);
    const { entry, checksum }: { entry: Entry; checksum: string } = JSON.parse(readFileSync(path, "utf8"));
    if (entry?.key !== key || hash(entry) !== checksum || entry.report.format !== "b2r-assurance-v1" ||
        entry.report.status !== "passed" || entry.report.reuse || !Number.isFinite(Date.parse(entry.verifiedAt))) {
      throw new TypeError("Damaged verification cache entry; refusing reuse.");
    }
    await stable();
    return { ...entry.report, reuse: { reused: true, verifiedAt: entry.verifiedAt, key } };
  }
  const report = await fresh();
  await stable();
  const entry: Entry = { key, verifiedAt: new Date().toISOString(), report };
  const temp = `${path}.${process.pid}.tmp`;
  writeFileSync(temp, JSON.stringify({ entry, checksum: hash(entry) }), { flag: "wx", mode: 0o600 });
  renameSync(temp, path);
  return report;
}
