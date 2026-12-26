import { execFileSync } from "node:child_process";
import {
  closeSync, constants, fstatSync, lstatSync, mkdirSync, openSync, readdirSync, readFileSync, writeFileSync,
} from "node:fs";
import { dirname, join, resolve } from "node:path";
import manifest from "../docs/bendhub-corpus.json" with { type: "json" };
import { sha256Hex } from "../src/loader.ts";
import type { PackageInfo } from "./bendhub-origin.ts";

export const repo = resolve(import.meta.dir, "..");
export const corpusPath = join(repo, "docs/bendhub-corpus.json");
const fileLimit = 256 * 1024;
const bendName = /^[A-Za-z_][\w-]*\.bend$/;
const hubId = /^0x[0-9a-f]{32}$/;

export type Group = "hub-module" | "hub-law-pair" | "control" | "hub-package";
export interface Entry {
  readonly group: Group;
  readonly id: string;
  readonly kernel: string;
  readonly laws?: string;
  readonly proof?: string;
  readonly declared: readonly string[];
  readonly package?: PackageInfo;
}
interface PackagePin {
  readonly id: string;
  readonly manifestSha256: string;
  readonly files: Readonly<Partial<Record<string, string>>>;
}

function directory(path: string): void {
  if (!lstatSync(path).isDirectory()) throw new Error(`Not a regular directory: ${path}`);
}

function pinnedFile(path: string, digest: string): Buffer {
  // Refuse links and special files before reading (a FIFO must not block the survey).
  if (!lstatSync(path).isFile()) throw new Error(`Not a regular file: ${path}`);
  const fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const stat = fstatSync(fd);
    if (!stat.isFile() || stat.size > fileLimit) throw new Error(`File type or size refused: ${path}`);
    const bytes = readFileSync(fd);
    if (bytes.length !== stat.size || sha256Hex(bytes) !== digest) throw new Error(`SHA-256 mismatch: ${path}`);
    return bytes;
  } finally { closeSync(fd); }
}

export function loadPackage(store: string, pin: PackagePin): Map<string, Buffer> {
  const names = Object.keys(pin.files).sort();
  if (!hubId.test(pin.id) || names.length > 64 || names.some(n => !bendName.test(n) && n !== "LICENSE" && n !== "README.md")) {
    throw new Error("Only flat, source-only Bend packages are eligible");
  }
  const text = names.map(n => `${pin.files[n]} ${n}\n`).join("");
  if (sha256Hex(text) !== pin.manifestSha256 || !pin.manifestSha256.startsWith(pin.id.slice(2))) {
    throw new Error(`Hub manifest hash mismatch: ${pin.id}`);
  }
  const dir = join(store, pin.id);
  directory(dir);
  if (JSON.stringify(readdirSync(dir).sort()) !== JSON.stringify(names)) throw new Error(`Unexpected file inventory: ${pin.id}`);
  return new Map(names.map(n => [n, pinnedFile(join(dir, n), pin.files[n] ?? "")]));
}

/** Closed input grammar for this corpus, intentionally narrower than Bend's grammar. */
export function inspectSource(text: string, path: string, packageImports = false) {
  const imports: string[] = [], declared: string[] = [];
  if (text.includes("\0")) throw new Error(`NUL in ${path}`);
  // Keep newlines. A literal "#" must not conceal a later token on the same line.
  const code = text.replace(/"(?:\\[\s\S]|[^"\\])*"|'(?:\\[\s\S]|[^'\\])*'|#[^\n]*/g,
    s => s.startsWith("#") ? "" : s.replace(/[^\n]/g, "~"));
  if (/@\s*unsafe\b|\bdef\s+[\w.]+\s*\?/.test(code)) {
    throw new Error(`Refused annotation or foreign body in ${path}`);
  }
  let header = true;
  for (const raw of code.split("\n")) {
    const line = raw.trim();
    if (!line) continue;
    if (/\bimport\b/.test(line)) {
      if (header && /^import\s+Base$/.test(line)) continue;
      const spec = /^import\s+(\S+\.bend)\s+as\s+[A-Za-z_]\w*$/.exec(line)?.[1];
      if (!header || !spec || !packageImports && !/^(?:\.\/|0x[0-9a-f]{32}\/)[A-Za-z_][\w-]*\.bend$/.test(spec)) {
        throw new Error(`Refused import in ${path}`);
      }
      imports.push(spec);
    } else {
      header = false;
      const law = /^law\s+([\w.]+)\s*:/.exec(line)?.[1];
      if (law) declared.push(law);
    }
  }
  return { imports, declared };
}

function copy(work: string, path: string, bytes: Buffer) {
  const file = join(work, path);
  mkdirSync(dirname(file), { recursive: true });
  writeFileSync(file, bytes, { flag: "wx" });
}

/** Copy only verified bytes to a new private workspace. The compiler never sees the host package store. */
export function prepareCorpus(store: string, work: string): Entry[] {
  directory(store);
  const sources = new Map<string, ReturnType<typeof inspectSource>>();
  for (const pin of manifest.packages) {
    for (const [name, bytes] of loadPackage(store, pin)) {
      const key = `${pin.id}/${name}`;
      copy(work, `lib/${key}`, bytes); // packageFile verifies the *whole* official manifest, including LICENSE/README
      if (!bendName.test(name)) continue;
      sources.set(key, inspectSource(bytes.toString("utf8"), key));
      copy(work, `inputs/${key}`, bytes);
    }
  }
  // Every imported package must be pinned; every pinned package must be reachable from the root.
  const reached = new Set([manifest.root]);
  for (const id of reached) {
    for (const [key, source] of sources) {
      if (!key.startsWith(id + "/")) continue;
      for (const spec of source.imports) {
        const target = spec.startsWith("./") ? `${id}/${spec.slice(2)}` : spec;
        if (!sources.has(target)) throw new Error(`Unpinned import: ${key} -> ${spec}`);
        reached.add(target.split("/")[0] ?? "");
      }
    }
  }
  if (manifest.packages.some(p => !reached.has(p.id))) throw new Error("Package outside the public root's import closure");

  const entries: Entry[] = [];
  for (const [key, source] of sources) {
    entries.push({ group: "hub-module", id: key, kernel: `inputs/${key}`, declared: source.declared });
    const [only] = source.imports;
    if (source.declared.length && source.imports.length === 1 && only?.startsWith("./")) {
      // A second, separately counted question: does this original law file work with its sole imported kernel?
      entries.push({ group: "hub-law-pair", id: key, kernel: `inputs/${dirname(key)}/${only.slice(2)}`,
        laws: `inputs/${key}`, declared: source.declared });
    }
  }
  for (const control of manifest.controls) {
    if (!/^examples\/[\w-]+$/.test(control.dir)) throw new Error("Invalid control directory");
    const files: Readonly<Partial<Record<string, string>>> = control.files;
    const role = (name: string) => `inputs/${control.dir}/${name}`;
    let declared: string[] = [];
    for (const [name, digest] of Object.entries(files)) {
      if (!bendName.test(name) || !digest) throw new Error("Invalid control source pin");
      // A candidate may change its examples. Read the original public blob, never a candidate replacement.
      const blob = `${manifest.controlRevision}:${control.dir}/${name}`;
      const bytes = execFileSync("git", ["-C", repo, "cat-file", "blob", blob], {
        maxBuffer: fileLimit, timeout: 3000, env: { ...process.env, GIT_NO_LAZY_FETCH: "1", GIT_TERMINAL_PROMPT: "0" },
      });
      if (sha256Hex(bytes) !== digest) throw new Error(`SHA-256 mismatch: ${blob}`);
      const source = inspectSource(bytes.toString("utf8"), name);
      if (source.imports.some(s => !s.startsWith("./") || !Object.hasOwn(files, s.slice(2)))) {
        throw new Error(`Unpinned control import: ${name}`);
      }
      if (name === (control.laws ?? control.kernel)) declared = source.declared;
      copy(work, role(name), bytes);
    }
    for (const name of [control.kernel, control.laws, control.proof]) {
      if (name !== null && !Object.hasOwn(files, name)) throw new Error(`Unpinned control role: ${name}`);
    }
    entries.push({ group: "control", id: control.dir, kernel: role(control.kernel), declared,
      ...(control.laws && { laws: role(control.laws) }), ...(control.proof && { proof: role(control.proof) }) });
  }
  return entries;
}
