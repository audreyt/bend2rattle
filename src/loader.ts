import { createHash } from "node:crypto";
import {
  existsSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { homedir, tmpdir } from "node:os";
import { basename, dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

export interface CompilerLock {
  version: string;
  revision: string;
  url: string;
  archive_sha256: string;
  archive_root: string;
  files: Record<string, string>;
}

export type Quant = { $: "None" } | { $: "Lone" } | { $: "Many" };

export type LTerm =
  | { $: "Var"; k: string; i: number }
  | { $: "Ref"; k: string; b?: boolean }
  | { $: "Sub"; i: number; v: unknown; f: LTerm }
  | { $: "Let"; k: string[]; i: number[]; q: Quant[]; v: LTerm[]; f: LTerm }
  | { $: "Typ"; g: LTerm }
  | { $: "Qnt" }
  | { $: "Qua"; q: Quant }
  | { $: "Min"; a: LTerm; b: LTerm }
  | { $: "All"; q: Quant; k: string; i: number; A: LTerm; B: LTerm }
  | { $: "Lam"; k: string; i: number; f: LTerm; q?: Quant }
  | { $: "App"; f: LTerm; x: LTerm }
  | { $: "ADT"; k: string; x: LTerm[]; r: string[] }
  | { $: "Ctr"; k: string; x: LTerm[] }
  | { $: "Mat"; k: string; h: LTerm; m: LTerm }
  | { $: "Efq" }
  | { $: "Eql"; a: LTerm; b: LTerm; T: LTerm }
  | { $: "Rfl" }
  | { $: "Rwt"; e: LTerm; p: LTerm; f: LTerm }
  | { $: "Hol"; k: string }
  | { $: "Ann"; x: LTerm; T: LTerm };

export interface BendCtr {
  k: string;
  n: number;
  T: unknown;
}

export interface BendADT {
  $: "ADT";
  n: number;
  g: number;
  T: unknown;
  c: BendCtr[];
}

export interface BendDef {
  $: "Def";
  n: number;
  T: unknown;
  v: unknown | null;
  e?: LTerm;
  b?: boolean;
  u?: boolean;
  i?: string[];
}

export type BendTLD = BendADT | BendDef;

export interface BendBook {
  tlds: Record<string, BendTLD>;
  ctrs: Record<string, BendCtr>;
  order: string[];
  hols: number;
  open: number;
  tmps: Record<string, unknown>;
}

export interface BendModule {
  book_nil(): BendBook;
  book_load(
    book: BendBook,
    file: string,
    namespace: string,
    seen: Map<string, string | null>,
  ): Promise<void>;
  book_valid(book: BendBook, done?: number): void;
  term_lower(term: unknown, dep?: number): LTerm;
  term_show(term: LTerm): string;
  err_show(error: unknown): string;
}

export interface LoadOptions {
  compilerLockPath: string;
  compilerCacheDir?: string;
  kernelPath: string;
  lawsPath?: string;
  proofPath?: string;
  allowUnprovedLaws?: boolean;
  /** Accept `@unsafe` definitions, for a mode that shows again that each function ends. */
  allowUnsafe?: boolean;
}

export interface LoadedBendBundle {
  lock: CompilerLock;
  lockSha256: string;
  compilerDir: string;
  bend: BendModule;
  book: BendBook;
  baseNames: Set<string>;
  /** Bend definitions of functions that Base declares and the runtime computes, with their helpers. */
  implemented: ReadonlyMap<string, BendDef>;
  kernelNamespace: string;
  lawsNamespace: string | null;
  inputHashes: Record<string, string>;
  proofVerified: boolean;
}

export function sha256Hex(bytes: string | Uint8Array): string {
  return createHash("sha256").update(bytes).digest("hex");
}

export function validateLock(lock: CompilerLock): void {
  if (
    !/^\d+\.\d+\.\d+$/.test(lock.version) ||
    !/^[a-f0-9]{40}$/.test(lock.revision) ||
    !/^[a-f0-9]{64}$/.test(lock.archive_sha256) ||
    lock.archive_root !== `bend-${lock.revision}` ||
    lock.url !== `https://codeload.github.com/bendlang/bend/tar.gz/${lock.revision}`
  ) {
    throw new Error("Invalid Bend compiler lock metadata");
  }
  for (const [file, hash] of Object.entries(lock.files)) {
    if (
      isAbsolute(file) ||
      file.split("/").some((part) => !part || part === "." || part === "..") ||
      !/^[a-zA-Z0-9_./-]+$/.test(file) ||
      !/^[a-f0-9]{64}$/.test(hash)
    ) {
      throw new Error(`Invalid compiler lock file entry: ${file}`);
    }
  }
  for (const required of ["LICENSE", "bend2/bend.ts", "bend2/base.bend"]) {
    if (!Object.hasOwn(lock.files, required)) {
      throw new Error(`Compiler lock omits required file: ${required}`);
    }
  }
}

export function resolveCompilerCache(lockPath: string, overrideDir?: string): {
  lock: CompilerLock;
  lockSha256: string;
  compilerDir: string;
} {
  const lockBytes = readFileSync(lockPath);
  const lockSha256 = sha256Hex(lockBytes);
  const lock = JSON.parse(lockBytes.toString("utf8")) as CompilerLock;
  validateLock(lock);
  const compilerDir = overrideDir
    ? resolve(overrideDir)
    : resolve(
        process.env.XDG_CACHE_HOME || join(homedir(), ".cache"),
        "bend2rattle",
        lockSha256,
      );
  verifyCompilerTree(compilerDir, lock);
  return { lock, lockSha256, compilerDir };
}

export function verifyCompilerTree(compilerDir: string, lock: CompilerLock): void {
  for (const [file, hash] of Object.entries(lock.files)) {
    const full = join(compilerDir, file);
    if (!existsSync(full)) {
      throw new Error(`Pinned Bend compiler file missing: ${file} (in ${compilerDir})`);
    }
    const stat = lstatSync(full);
    if (!stat.isFile() || stat.isSymbolicLink() || sha256Hex(readFileSync(full)) !== hash) {
      throw new Error(`Pinned Bend compiler checksum mismatch: ${file}`);
    }
  }
}

function commonAncestralDir(paths: string[]): string {
  const resolved = paths.map((p) => dirname(resolve(p)).split(sep));
  const first = resolved[0]!;
  let commonLen = first.length;
  for (const parts of resolved.slice(1)) {
    let i = 0;
    while (i < commonLen && i < parts.length && first[i] === parts[i]) i++;
    commonLen = i;
  }
  return first.slice(0, commonLen).join(sep) || sep;
}

function assertLocalImportsOnly(
  fileLabel: string,
  source: string,
  fileInScratch: string,
  allowedInScratch: Set<string>,
): void {
  for (const line of source.split("\n")) {
    if (!/^\s*import\b/.test(line)) continue;
    if (/^import Base\s*(?:#.*)?$/.test(line)) continue;
    const local = /^import (\.{1,2}\/\S+\.bend) as [A-Za-z_]\w*\s*(?:#.*)?$/.exec(line);
    if (!local) {
      throw new Error(`Disallowed nonlocal/hub/foreign Bend import in ${fileLabel}: ${line.trim()}`);
    }
    const target = resolve(dirname(fileInScratch), local[1]!);
    if (!allowedInScratch.has(target)) {
      throw new Error(
        `Bend import escapes declared input set in ${fileLabel}: ${line.trim()}`,
      );
    }
  }
}

function stripBendExt(relPath: string): string {
  return relPath.replace(/\.bend$/, "").split(sep).join("/");
}

export async function loadVerifiedBendBundle(opts: LoadOptions): Promise<LoadedBendBundle> {
  const { lock, lockSha256, compilerDir } = resolveCompilerCache(
    opts.compilerLockPath,
    opts.compilerCacheDir,
  );

  const absKernel = resolve(opts.kernelPath);
  const absLaws = opts.lawsPath ? resolve(opts.lawsPath) : null;
  const absProof = opts.proofPath ? resolve(opts.proofPath) : null;
  if (absProof && !absLaws) {
    throw new Error("--proof requires --laws");
  }

  const inputPaths = [absKernel, ...(absLaws ? [absLaws] : []), ...(absProof ? [absProof] : [])];
  if (new Set(inputPaths).size !== inputPaths.length) {
    throw new TypeError("Kernel, laws, and proof must be distinct files");
  }
  const baseRoot = commonAncestralDir(inputPaths);
  const rawInputs = new Map<string, { rel: string; bytes: Buffer }>();
  const inputHashes: Record<string, string> = {};
  for (const absPath of inputPaths) {
    const bytes = readFileSync(absPath);
    const rel = relative(baseRoot, absPath) || basename(absPath);
    rawInputs.set(absPath, { rel, bytes });
    inputHashes[rel.split(sep).join("/")] = sha256Hex(bytes);
  }

  const scratch = mkdtempSync(join(tmpdir(), "bend2rattle-load-"));
  try {
    const allowedInScratch = new Set<string>();
    for (const { rel } of rawInputs.values()) {
      allowedInScratch.add(resolve(scratch, rel));
    }
    for (const { rel, bytes } of rawInputs.values()) {
      const dst = resolve(scratch, rel);
      assertLocalImportsOnly(rel, bytes.toString("utf8"), dst, allowedInScratch);
      mkdirSync(dirname(dst), { recursive: true });
      writeFileSync(dst, bytes);
    }

    const bend = (await import(pathToFileURL(join(compilerDir, "bend2/bend.ts")).href)) as BendModule;
    const baseBendPath = realpathSync(join(compilerDir, "bend2/base.bend"));

    const baseBook = bend.book_nil();
    const baseSeen = new Map<string, string | null>();
    await bend.book_load(baseBook, baseBendPath, "", baseSeen);
    const baseNames = new Set(Object.keys(baseBook.tlds));
    const checked = baseBook.order.length;
    await bend.book_load(baseBook, realpathSync(join(import.meta.dir, "float-text.bend")), "", baseSeen);
    bend.book_valid(baseBook, checked);
    const implemented = new Map<string, BendDef>();
    for (const [name, tld] of Object.entries(baseBook.tlds)) {
      if (!baseNames.has(name) && tld.$ === "Def") implemented.set(name, tld);
    }

    const entryAbs = absProof ?? absLaws ?? absKernel;
    const entryRel = rawInputs.get(entryAbs)!.rel;
    const entryScratch = resolve(scratch, entryRel);

    const book = bend.book_nil();
    const seen = new Map<string, string | null>();
    try {
      await bend.book_load(book, entryScratch, "", seen);
      bend.book_valid(book);
    } catch (error) {
      throw new Error(`Bend checker rejected input:\n${bend.err_show(error)}`, { cause: error });
    }

    const allowedReal = new Set<string>([
      baseBendPath,
      ...[...allowedInScratch].map((p) => realpathSync(p)),
    ]);
    for (const loadedPath of seen.keys()) {
      if (!allowedReal.has(loadedPath)) {
        throw new Error(`Unexpected file in Bend import graph: ${loadedPath}`);
      }
    }
    for (const declared of allowedInScratch) {
      if (!seen.has(realpathSync(declared))) {
        throw new TypeError(`Missing declared Bend input in import graph: ${relative(scratch, declared)}`);
      }
    }

    if (book.hols !== 0) {
      throw new Error(`Bend input contains unresolved holes: holes=${book.hols}`);
    }
    const proofVerified = Boolean(absProof);
    if (proofVerified && book.open !== 0) {
      throw new Error(`Bend proof incomplete: open=${book.open}`);
    }
    if (!proofVerified && !opts.allowUnprovedLaws && book.open !== 0) {
      throw new Error(
        `Bend input contains ${book.open} open laws without --proof (pass --allow-unproved-laws to translate unproved law headers only)`,
      );
    }
    for (const [name, tld] of Object.entries(book.tlds)) {
      if (implemented.has(name)) throw new Error(`name is reserved: ${name}`);
      if (tld.$ === "Def" && ((tld.u && !opts.allowUnsafe) || (!tld.b && tld.i !== undefined))) {
        throw new Error(`Disallowed @unsafe or foreign Bend definition: ${name}`);
      }
    }

    for (const name of ["show", "read"]) implemented.set(`F32.${name}`, implemented.get(`F32.text.${name}`)!);

    const entryDir = dirname(entryScratch);
    const computeNs = (absTarget: string): string => {
      if (absTarget === entryAbs) return "";
      const targetScratch = resolve(scratch, rawInputs.get(absTarget)!.rel);
      const relFromEntry = relative(entryDir, targetScratch);
      return stripBendExt(relFromEntry);
    };

    return {
      lock,
      lockSha256,
      compilerDir,
      bend,
      book,
      baseNames,
      implemented,
      kernelNamespace: computeNs(absKernel),
      lawsNamespace: absLaws ? computeNs(absLaws) : null,
      inputHashes,
      proofVerified,
    };
  } finally {
    if (!scratch.startsWith(resolve(tmpdir()) + sep)) {
      throw new Error("Refusing to clean unsafe scratch directory");
    }
    rmSync(scratch, { recursive: true, force: true });
  }
}
