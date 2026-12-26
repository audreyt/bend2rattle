import { isUtf8 } from "node:buffer";
import { lstatSync, readdirSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { sha256Hex } from "./loader.ts";
import type { proveCrate, TheoremOutcome } from "./prove.ts";
import { isRecord } from "./prove_input.ts";
import { planJson } from "./verify_json.ts";

type Result = Awaited<ReturnType<typeof proveCrate>>;
type ClientModule = { readonly file: string; readonly theorems: readonly string[] };
const manifest = "clients.json";

function declaration(name: unknown): name is string {
  return typeof name === "string" && name.length > 0 && name !== "(file)" && name !== "." && name !== ".." &&
    !/[\s\p{Cc}\p{Cs}\\/:]/u.test(name);
}

function inventory(modules: readonly ClientModule[]) {
  return new Map(modules.map(({ file, theorems }) => [file, new Set(theorems)]));
}

function parseClients(text: string) {
  const data = planJson(text, manifest);
  if (!isRecord(data) || data.format !== "b2r-clients-v1" ||
      Object.keys(data).length !== (data.bindings === undefined ? 2 : 3) ||
      !Array.isArray(data.modules) || !data.modules.length) {
    throw new TypeError("Expected clients.json with format b2r-clients-v1 and a nonempty modules array.");
  }
  const files = new Set<string>();
  const modules = data.modules.map((entry: unknown) => {
    if (!isRecord(entry) || Object.keys(entry).length !== 2 || !Array.isArray(entry.theorems)) {
      throw new TypeError("Each clients.json module needs only file and theorems.");
    }
    const { file } = entry;
    // Only accept names that proveCrate can stage unchanged, including on case-insensitive filesystems.
    if (typeof file !== "string" || !/^[A-Za-z][A-Za-z0-9_]*\.antt$/.test(file) ||
        /^(lib|con|prn|aux|nul|com[1-9]|lpt[1-9])\./i.test(file)) {
      throw new TypeError(`Unsafe clients.json file: ${JSON.stringify(file)}`);
    }
    if (files.has(file.toLowerCase())) throw new TypeError(`Duplicate clients.json file or case collision: ${file}`);
    files.add(file.toLowerCase());
    const theorems: unknown[] = entry.theorems;
    if (!theorems.length || !theorems.every(declaration) || new Set(theorems).size !== theorems.length) {
      throw new TypeError(`Invalid, empty or duplicate clients.json declarations for ${file}.`);
    }
    return { file, theorems: Object.freeze(theorems) };
  });

  if (data.bindings !== undefined && (!Array.isArray(data.bindings) || !data.bindings.length)) {
    throw new TypeError("clients.json bindings must be omitted or a nonempty array.");
  }
  const listed = inventory(modules);
  const laws = new Set<string>();
  const bindings = data.bindings?.map((entry: unknown) => {
    if (!isRecord(entry) || Object.keys(entry).length !== 3) {
      throw new TypeError("Each clients.json binding needs only file, theorem and law.");
    }
    const { file, theorem, law } = entry;
    if (typeof file !== "string" || !declaration(theorem) || !listed.get(file)?.has(theorem) || !declaration(law)) {
      throw new TypeError(`Invalid clients.json binding: expected a listed file and theorem and a law name, got ${JSON.stringify(entry)}.`);
    }
    if (laws.has(law)) throw new TypeError(`Duplicate clients.json binding for law ${law}.`);
    laws.add(law);
    return Object.freeze({ file, theorem, law });
  });

  return { modules, bindings: bindings && Object.freeze(bindings) };
}

function snapshot(dir: string) {
  const root = lstatSync(dir, { bigint: true });
  if (!root.isDirectory()) throw new TypeError(`Expected a client directory, not a link or file: ${dir}`);
  const entries = new Set(readdirSync(dir));
  // Include identity and change time so that a replace-and-restore can also be detected.
  const versions = [`${root.dev}:${root.ino}:${root.ctimeNs}`];
  function input(file: string) {
    if (!entries.delete(file)) throw new TypeError(`Missing client file: ${file}`);
    const path = join(dir, file);
    const stat = lstatSync(path, { bigint: true });
    if (!stat.isFile() || stat.nlink !== 1n) throw new TypeError(`Expected a regular client file without links: ${file}`);
    const bytes = readFileSync(path);
    if (!isUtf8(bytes)) throw new TypeError(`Invalid UTF-8 in ${file}`);
    const sha256 = sha256Hex(bytes);
    versions.push(`${stat.dev}:${stat.ino}:${stat.ctimeNs}:${stat.mtimeNs}:${sha256}`);
    return { bytes, sha256 };
  }
  const plan = parseClients(input(manifest).bytes.toString("utf8"));
  const modules = plan.modules.map(({ file, theorems }) => Object.freeze({ file, sha256: input(file).sha256, theorems }));
  if (entries.size) throw new TypeError(`Unexpected client files: ${[...entries].join(", ")}`);
  return { modules: Object.freeze(modules), bindings: plan.bindings, version: versions.join("|") };
}

/** Pass paths to proveCrate as explicit proofs, outside the crate's auto-discovered theorems/. */
export function loadClients(dir: string) {
  if (!dir.trim()) throw new TypeError("Expected a client directory.");
  const root = resolve(dir);
  const { modules, bindings, version } = snapshot(root);
  const paths = Object.freeze(modules.map(({ file }) => join(root, file)));
  return Object.freeze({
    paths, modules, bindings,
    assertUnchanged() {
      if (snapshot(root).version !== version) throw new TypeError("Client inputs changed during verification.");
    },
  });
}

/** A semantic mutant may fail the overall check. Never substitute a file error or a namesake. */
export function clientOutcome(result: Result, file: string, declName: string): TheoremOutcome {
  const matches = result.theorems.filter(row => row.file === file && row.declName === declName);
  const [outcome] = matches;
  if (!declName || !outcome || matches.length !== 1) {
    throw new TypeError(`Expected one client outcome for ${file}:${declName}, got ${matches.length}.`);
  }
  return outcome;
}

/** Attest only a complete, fresh bijection between the client plan and the prover's declarations. */
export function auditClients(clients: ReturnType<typeof loadClients>, result: Result) {
  clients.assertUnchanged();
  const { spec, trust } = result;
  if (trust.cacheUsed !== false || trust.axioms.length !== 0 || trust.holes !== 0) {
    throw new TypeError(`Tainted AnTT check: cache=${trust.cacheUsed}, axioms=${trust.axioms.length}, holes=${trust.holes}.`);
  }
  if (spec.ok !== true || spec.verdict !== "accepted") {
    throw new TypeError(`Rejected AnTT specification: ${spec.error ?? spec.verdict}`);
  }
  const failedLaw = result.laws.find(law => law.status !== "proved");
  if (failedLaw) throw new TypeError(`AnTT law ${failedLaw.name} was ${failedLaw.status}.`);
  if (result.exitCode !== 0) throw new TypeError(result.message ?? `AnTT client check failed (exit ${result.exitCode}).`);
  const pending = inventory(clients.modules);
  for (const { file, declName, status } of result.theorems) {
    if (!pending.get(file)?.delete(declName)) {
      throw new TypeError(`Unexpected or duplicate client declaration: ${file}:${declName}`);
    }
    if (status !== "proved") throw new TypeError(`Client declaration ${file}:${declName} was ${status}.`);
  }
  for (const [file, missing] of pending) {
    if (missing.size) throw new TypeError(`Missing client declarations in ${file}: ${[...missing].join(", ")}`);
  }
  return clients.modules;
}
