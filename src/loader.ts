import { createHash } from "node:crypto";
import {
  existsSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  realpathSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { homedir, tmpdir } from "node:os";
import { basename, dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
import { bendURL } from "../checker/bend-paths.ts";
import { bits32 } from "./words.ts";
import { LITERAL_PART } from "./string-literals.ts";
import { runtimeName } from "./names.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";
import { checkBaseUnsafe, isNatTableAllowed, NAT_TABLE_MAX, refuseBaseUnsafeReason, type CheckContext } from "../checker/policy/base_unsafe_policy.ts";

export interface CompilerLock {
  version: string;
  revision: string;
  url: string;
  archive_sha256: string;
  archive_root: string;
  files: Record<string, string>;
}

export type Quant = { $: "None" } | { $: "Lone" } | { $: "Many" };

export type ListLiteral = { $: "Values"; element: "U32" | "Nat" | "F32" | "Char"; values: number[] };

export type LTerm =
  | { $: "Var"; k: string; i: number }
  /** `b` when the source calls it as `f!(..)`. */
  | { $: "Ref"; k: string; b?: boolean }
  | { $: "Sub"; i: number; v: unknown; f: LTerm }
  /** `p` for a source `a b = f(x) g(y)`; `e` for an eager binding from an expanded call. */
  | { $: "Let"; k: string[]; i: number[]; q: Quant[]; v: LTerm[]; f: LTerm; p?: boolean; e?: boolean }
  | { $: "Typ"; g: LTerm }
  | { $: "Qnt" }
  | { $: "Qua"; q: Quant }
  | { $: "Min"; a: LTerm; b: LTerm }
  | { $: "All"; q: Quant; k: string; i: number; A: LTerm; B: LTerm }
  | { $: "Lam"; k: string; i: number; f: LTerm; q?: Quant }
  | { $: "App"; f: LTerm; x: LTerm }
  | { $: "ADT"; k: string; x: LTerm[]; r: string[] }
  | { $: "Ctr"; k: string; x: LTerm[] }
  | { $: "Text"; value: string }
  | ListLiteral
  | { $: "Mat"; k: string; h: LTerm; m: LTerm }
  /** Literal cases after specialization. Only the chosen body runs. */
  | { $: "Switch"; rows: { test: LTerm; body: LTerm }[]; fallback: LTerm }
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
  /** How many template parameters it has. Its instances have none. */
  x: number;
  T: unknown;
  v: unknown | null;
  /** The body as it was checked. */
  e?: LTerm;
  b?: boolean;
  u?: boolean;
  i?: string[];
  /** Declared with the word law. */
  l?: boolean;
}

export type BendTLD = BendADT | BendDef;

export interface BendBook {
  tlds: Record<string, BendTLD>;
  ctrs: Record<string, BendCtr>;
  order: string[];
  /** Holes, and laws without a definition too. */
  hols: number;
  /** For each template, the instance that each list of closed arguments made. */
  tmps: Record<string, Map<string, string>>;
}

export interface BendModule {
  /** Types from the checker, read only when the syntax leaves a choice. */
  readonly notes: WeakMap<LTerm, () => LTerm>;
  book_nil(): BendBook;
  book_load(
    book: BendBook,
    file: string,
    namespace: string,
    seen: Map<string, string | null>,
  ): Promise<void>;
  book_valid(book: BendBook, done?: number): void;
  /** Give the names that the terms of this book mention another spelling. */
  book_rename(book: BendBook, rename: (name: string) => string): void;
  /** The same book, with a namespace for every name that has none. */
  book_within(book: BendBook, ns: string): BendBook;
  term_lower(term: unknown, dep?: number): LTerm;
  term_show(term: LTerm): string;
  err_show(error: unknown): string;
}

/** Every definition and datatype that a term mentions. */
function mentioned(term: LTerm): string[] {
  const terms = new Set<object>([term]);
  for (const t of terms) for (const x of Object.values(t)) if (typeof x === "object" && x !== null) terms.add(x);
  return [...terms].flatMap((t) => "$" in t && (t.$ === "Ref" || t.$ === "ADT") && "k" in t && typeof t.k === "string" ? [t.k] : []);
}

/** A number or a text that Bend keeps in one node. An F32 is its bits. */
type Literal = { $: "Lit"; k: "Nat" | "U32" | "F32"; v: number } | { $: "Lit"; k: "String"; v: string };

const ctr = (k: string, ...x: LTerm[]): LTerm => ({ $: "Ctr", k, x });

// What Bend's lit_step gives in the end, except that a long Nat stays a U32.
function writeOut({ k, v }: Literal): LTerm {
  if (k === "String") return [...v].reduceRight<LTerm>((t, c) => ctr("SCon", ctr("Chr", bits32("U32", c.codePointAt(0)!)), t), ctr("SNil"));
  if (k !== "Nat") return bits32(k, v);
  if (v > 256) return { $: "App", f: { $: "Ref", k: "U32.to_nat" }, x: bits32("U32", v) };
  return Array.from({ length: v }).reduce<LTerm>((n) => ctr("Succ", n), ctr("Zero"));
}

/** What the names in a term mean depends on the book that it comes from. */
interface Origin {
  readonly templates: Map<string, { readonly parameters: number; readonly instances: ReadonlyMap<string, string> }>;
  rename: (name: string) => string;
}
/** The terms whose `k` is the name of a definition, a type or a constructor. */
const GLOBAL: ReadonlySet<string> = new Set(["Ref", "ADT", "Ctr", "Mat"]);

/**
 * Bend's checker, but a term has no source positions and no Lit nodes, a call
 * of a template names the instance, and a body comes as it was checked.
 */
export async function importBend(compilerDir: string, structural = false): Promise<BendModule> {
  const bend = (await import(bendURL(join(compilerDir, "bend2/bend.ts")))) as BendModule;
  const checked = new WeakMap<object, LTerm>();
  const notes = new WeakMap<LTerm, () => LTerm>();
  const books = new WeakMap<object, Origin>();
  const origins = new WeakMap<object, Origin>();
  const unknown: Origin = { templates: new Map(), rename: (name) => name };
  // The checker notes the type of each part. Unlike a type that the source
  // gives, it is still a closure, to be read under the binders around it.
  const isNoted = (t: LTerm): t is Extract<LTerm, { $: "Ann" }> => t.$ === "Ann" && t.T.$ === "Var" && t.T.i < 0;
  // Unlike text, a list arrives as a chain even when every item is a
  // literal. Keep long, closed lists flat before descending into the tail.
  const list = (start: LTerm): ListLiteral | undefined => {
    const strip = (t: LTerm): LTerm | Literal => isNoted(t) ? t.x : t;
    let node: LTerm | Literal = start;
    let element: ListLiteral["element"] | undefined;
    const values: number[] = [];
    while (node.$ === "Ctr" && node.k === "Con") {
      const [head, tail] = node.x;
      if (!head || !tail) return;
      const item = strip(head);
      const char = item.$ === "Ctr" && item.k === "Chr" && item.x[0];
      const lit = char ? strip(char) : item;
      if (lit.$ !== "Lit" || lit.k === "String" || (char && lit.k !== "U32")) return;
      const kind = char ? "Char" : lit.k;
      element ??= kind;
      if (element !== kind) return;
      values.push(lit.v);
      node = strip(tail);
    }
    if (element && values.length > LITERAL_PART && node.$ === "Ctr" && node.k === "Nil") return { $: "Values", element, values };
  };
  const plain = (term: unknown, scope: number, origin: Origin): unknown => {
    if (Array.isArray(term)) return term.map((t) => plain(t, scope, origin));
    if (typeof term !== "object" || term === null) return term;
    const t = term as LTerm | Literal;
    if (structural && t.$ === "Ctr" && t.k === "Con" && origin.rename("Con") === "Con") {
      const flat = list(t);
      if (flat) return flat;
    }
    if (structural && t.$ === "Lit" && t.k === "String" && origin.rename("SCon") === "SCon") {
      return { $: "Text", value: t.v };
    }
    if (t.$ === "Lit") return plain(writeOut(t), scope, origin);
    // Without Base, a number can arrive as thousands of nested Succ. Do not recurse.
    if (t.$ === "Ctr" && t.x.length === 1) {
      const chain = [{ k: t.k, T: undefined as LTerm | undefined }];
      let rest = t.x[0]!;
      for (;;) {
        const node = isNoted(rest) ? rest.x : rest;
        if (node.$ !== "Ctr" || node.x.length !== 1) break;
        chain.push({ k: node.k, T: isNoted(rest) ? rest.T : undefined });
        rest = node.x[0]!;
      }
      return chain.reduceRight((inner, { k, T }) => {
        const value = ctr(origin.rename(k), inner);
        if (T) notes.set(value, () => plain(bend.term_lower(T, scope), scope, origin) as LTerm);
        return value;
      }, plain(rest, scope, origin) as LTerm);
    }
    const matHead = isNoted(t) ? t.x : t;
    if (matHead.$ === "Mat" && (matHead.k === "Succ" || matHead.k === "Zero")) {
      const chain: { k: string; side: "h" | "m"; other: LTerm; T: LTerm | undefined }[] = [];
      let cur: LTerm = t;
      let succDepth = 0;
      for (;;) {
        const T = isNoted(cur) ? cur.T : undefined;
        const m: LTerm = isNoted(cur) ? cur.x : cur;
        if (m.$ !== "Mat" || (m.k !== "Succ" && m.k !== "Zero")) break;
        if (m.k === "Succ") {
          succDepth++;
          if (origin.rename("Succ") === "Succ" && !isNatTableAllowed(succDepth + 1)) {
            throw new Bend2RattleUnsupportedError("Nat match", `natural table too deep (limit ${NAT_TABLE_MAX})`);
          }
          chain.push({ k: m.k, side: "h", other: m.m, T });
          cur = m.h;
        } else {
          const nextM = isNoted(m.m) ? m.m.x : m.m;
          if (nextM.$ !== "Mat" || (nextM.k !== "Succ" && nextM.k !== "Zero")) break;
          chain.push({ k: m.k, side: "m", other: m.h, T });
          cur = m.m;
        }
      }
      if (chain.length > 0) {
        return chain.reduceRight((inner, { k, side, other, T }) => {
          const otherPlain = plain(other, scope, origin) as LTerm;
          const value: LTerm = side === "h"
            ? { $: "Mat", k: origin.rename(k), h: inner, m: otherPlain }
            : { $: "Mat", k: origin.rename(k), h: otherPlain, m: inner };
          if (T) notes.set(value, () => plain(bend.term_lower(T, scope), scope, origin) as LTerm);
          return value;
        }, plain(cur, scope, origin) as LTerm);
      }
    }
    if (isNoted(t)) {
      const value = plain(t.x, scope, origin) as LTerm;
      if (value.$ === "Ctr" || value.$ === "Mat" || value.$ === "Efq") {
        notes.set(value, () => plain(bend.term_lower(t.T, scope), scope, origin) as LTerm);
      }
      return value;
    }
    if (t.$ === "App") {
      const args: LTerm[] = [];
      let head: LTerm = t;
      for (; head.$ === "App"; head = head.f) args.unshift(head.x);
      const ref = head.$ === "Ref" ? head : undefined;
      const template = ref && origin.templates.get(ref.k);
      const instance = template?.instances.get(args.slice(0, template.parameters).map((x) => closedKey(x, scope)).join("\n"));
      if (template && instance) {
        return args.slice(template.parameters).reduce<LTerm>((f, x) => ({ $: "App", f, x: plain(x, scope, origin) as LTerm }),
          { $: "Ref", k: origin.rename(instance), ...(ref?.b && { b: true }) });
      }
    }
    const inner = scope + (t.$ === "Lam" || t.$ === "All" ? 1 : t.$ === "Let" ? t.k.length : 0);
    const fields = Object.entries(t).filter(([k]) => k !== "s").map(([k, v]) =>
      [k, t.$ === "Let" && k === "v" ? t.v.map((x) => named(x, scope, origin))
        : k === "k" && GLOBAL.has(t.$) ? origin.rename(v as string)
        : k === "r" ? (v as string[]).map(origin.rename)
        : plain(v, k === "f" || k === "B" ? inner : scope, origin)]);
    // Here a let with two names is still the source's. Later the translator makes such lets too.
    if (t.$ === "Let" && t.k.length > 1) fields.push(["p", true]);
    return Object.fromEntries(fields);
  };
  // How Bend writes a closed argument down, for which no binder counts.
  const closedKey = (term: LTerm, scope: number): string => JSON.stringify(term, (k, v: unknown) =>
    k === "s" ? undefined : k !== "i" ? v : Array.isArray(v) ? v.map((i) => i - scope) : (v as number) - scope);
  // A let does not say the type of its value. Keep the note if the value does not either.
  const named = (x: LTerm, scope: number, origin: Origin): unknown => {
    const value = plain(x, scope, origin) as LTerm;
    if (!isNoted(x)) return value;
    // A call may turn into a match when a helper is expanded.
    if (value.$ === "App") notes.set(value, () => plain(bend.term_lower(x.T, scope), scope, origin) as LTerm);
    if (value.$ !== "Ctr" && value.$ !== "Lam" && value.$ !== "Mat") return value;
    const T = plain(bend.term_lower(x.T, scope), scope, origin) as LTerm;
    return value.$ === "Ctr" && (T.$ !== "ADT" || T.x.length === 0) ? value : { $: "Ann", x: value, T };
  };
  return {
    ...bend,
    notes,
    book_valid(book, done) {
      bend.book_valid(book, done);
      const origin: Origin = { templates: new Map(), rename: (name) => name };
      books.set(book, origin);
      for (const [name, instances] of Object.entries(book.tmps)) origin.templates.set(name, { parameters: (book.tlds[name] as BendDef).x, instances });
      for (const tld of Object.values(book.tlds)) {
        for (const term of tld.$ === "Def" ? [tld.T, tld.v] : [tld.T, ...tld.c.map((c) => c.T)]) if (term) origins.set(term, origin);
        // A template is checked on placeholders, without the lambdas for
        // its parameters. Only its instances have a closed checked body.
        if (tld.$ === "Def" && !tld.x && tld.v && tld.e) checked.set(tld.v, tld.e);
      }
    },
    book_rename(book, rename) {
      books.get(book)!.rename = rename;
    },
    book_within(book, ns) {
      const within = (name: string) => (name.includes(":") ? name : `${ns}:${name}`);
      books.get(book)!.rename = within;
      const table = <T>(entries: Record<string, T>, change = (x: T) => x) => Object.fromEntries(Object.entries(entries).map(([k, v]) => [within(k), change(v)]));
      const ctr = (c: BendCtr) => ({ ...c, k: within(c.k) });
      return {
        ...book, order: book.order.map(within), ctrs: table(book.ctrs, ctr),
        tmps: table(book.tmps, (instances) => new Map([...instances].map(([k, name]) => [k, within(name)]))),
        tlds: table(book.tlds, (tld) => (tld.$ === "ADT" ? { ...tld, c: tld.c.map(ctr) } : tld)),
      };
    },
    term_lower: (term, scope = 0) => plain((scope === 0 ? checked.get(term as object) : undefined) ?? bend.term_lower(term, scope), scope, origins.get(term as object) ?? unknown) as LTerm,
  };
}

export interface LoadOptions {
  compilerLockPath: string;
  compilerCacheDir?: string;
  kernelPath: string;
  lawsPath?: string;
  proofPath?: string;
  allowUnprovedLaws?: boolean;
  /**
   * For a mode that shows again that each function ends, and that translates
   * what a program imports: accept `@unsafe`, other files and foreign effects.
   */
  structural?: boolean;
  /** Refuse `@unsafe` definitions and `law` declarations outside `--laws`. */
  rejectUnsafe?: boolean;
  /** A private, prevalidated graph for the restricted comparison driver. */
  localInputs?: ReadonlySet<string>;
}

export interface LoadedBendBundle {
  lock: CompilerLock;
  lockSha256: string;
  compilerDir: string;
  bend: BendModule;
  book: BendBook;
  baseNames: Set<string>;
  /** What Base and imported modules define, and LAWS.bend besides its laws. It is translated where the kernel or a law uses it. */
  libraryNames: ReadonlySet<string>;
  /** Bend definitions of functions that Base declares and the runtime computes, with their helpers. */
  implemented: ReadonlyMap<string, BendDef>;
  kernelNamespace: string;
  lawsNamespace: string | null;
  /** Non-Base `@unsafe` definitions outside `--proof`. */
  unsafeDefs: readonly string[];
  /** Non-Base `law` declarations outside `--laws` and `--proof`. */
  outsideLaws: readonly string[];
  inputHashes: Record<string, string>;
  proofVerified: boolean;
  /** Whether Bend has a proof of every law, in PROOF.bend or in LAWS.bend itself. */
  lawsProved: boolean;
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

export const defaultLock = join(import.meta.dir, "../bend-compiler.lock.json");

/** Where the compiler of a lock belongs. It may not be there yet. */
export function compilerCache(lockPath: string, overrideDir?: string): {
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
  return { lock, lockSha256, compilerDir };
}

export function resolveCompilerCache(lockPath: string, overrideDir?: string): ReturnType<typeof compilerCache> {
  const cache = compilerCache(lockPath, overrideDir);
  if (!overrideDir && !existsSync(cache.compilerDir)) {
    throw new Error(`The Bend ${cache.lock.version} compiler is not installed. Run \`b2r setup\`, or \`bun run setup\` in a checkout`);
  }
  verifyCompilerTree(cache.compilerDir, cache.lock);
  return cache;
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

export function commonAncestralDir(paths: string[]): string {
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

export function assertLocalImportsOnly(
  fileLabel: string,
  source: string,
  fileInScratch: string,
  allowedInScratch: ReadonlySet<string>,
): void {
  for (const line of source.split("\n")) {
    if (!/^\s*import\b/.test(line)) continue;
    if (/^import Base\s*(?:#.*)?$/.test(line)) continue;
    const local = /^import (\.{1,2}\/\S+\.bend) as [A-Za-z_]\w*\s*(?:#.*)?$/.exec(line);
    if (!local) {
      throw new Error(`Disallowed nonlocal/hub/foreign Bend import in ${fileLabel}: ${line.trim()}. Pass --structural to translate multi-file or package imports.`);
    }
    const target = resolve(dirname(fileInScratch), local[1]!);
    if (!allowedInScratch.has(target)) {
      throw new Error(
        `Bend import escapes declared input set in ${fileLabel}: ${line.trim()}. Pass --structural to follow local imports automatically.`,
      );
    }
  }
}

/** The paths that the lines at the top of a module import, as Bend reads them. */
export function importedPaths(source: string): string[] {
  const paths: string[] = [];
  for (const line of source.split("\n").map((l) => l.trim())) {
    if (line === "" || line.startsWith("#")) continue;
    const path = /^import\s+(\S+)/.exec(line)?.[1];
    if (!path) break;
    if (path !== "Base") paths.push(path);
  }
  return paths;
}

/**
 * The file that an import of a published package means, or nothing if it is an
 * import of a local file. The name of a package is a digest of its files. Bend
 * checks it when it downloads one, but not again later, and nothing here downloads.
 */
function packageFile(path: string): string | undefined {
  const [, name, file] = /^(0x[0-9a-f]+|[^/]*@[^/]*)\/(.+)$/.exec(path) ?? [];
  if (!name || !file) return;
  const store = resolve(process.env.BEND_LIB ?? join(homedir(), ".bend", "lib"));
  const alias = join(store, "names", name);
  const hash = name.startsWith("0x") ? name : existsSync(alias) ? readFileSync(alias, "utf8").trim() : "";
  const dir = join(store, hash);
  if (!/^0x[0-9a-f]{32,64}$/.test(hash) || !existsSync(dir)) {
    throw new Error(`Package ${name} is not in ${store}. Check the program with Bend once to download it.`);
  }
  const files = readdirSync(dir, { recursive: true, withFileTypes: true })
    .filter((entry) => !entry.isDirectory()).map((entry) => relative(dir, join(entry.parentPath, entry.name)).split(sep).join("/")).sort();
  const digest = sha256Hex(files.map((f) => `${sha256Hex(readFileSync(join(dir, f)))} ${f}\n`).join(""));
  if (!digest.startsWith(hash.slice(2))) throw new Error(`Package ${name} in ${store} is not what was published`);
  return join(dir, file);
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
    throw new Error("--proof requires --laws FILE.bend. Pass --laws LAWS.bend alongside --proof.");
  }

  const inputPaths = [absKernel, ...(absLaws ? [absLaws] : []), ...(absProof ? [absProof] : [])];
  if (new Set(inputPaths).size !== inputPaths.length) {
    throw new TypeError("Kernel, laws, and proof must be distinct files. Pass separate .bend files for each.");
  }
  // The inputs, and in structural mode every module that they lead to.
  const modules = new Map<string, Buffer>();
  const packaged = new Map<string, string>();
  const queue = [...inputPaths];
  for (const file of queue) {
    if (modules.has(file)) continue;
    if (!existsSync(file)) {
      throw new Error(`Input file not found (ENOENT): ${file}. Check the path passed to --kernel/--laws/--proof or your import statement.`);
    }
    const bytes = readFileSync(file);
    modules.set(file, bytes);
    if (opts.localInputs) {
      assertLocalImportsOnly(file, bytes.toString("utf8"), file, opts.localInputs);
      for (const path of importedPaths(bytes.toString("utf8"))) {
        const target = resolve(dirname(file), path);
        if (!opts.localInputs.has(target)) throw new TypeError(`Undeclared comparison input: ${path}`);
        queue.push(target);
      }
      continue;
    }
    if (!opts.structural) continue;
    for (const path of importedPaths(bytes.toString("utf8"))) {
      const target = packageFile(path) ?? resolve(dirname(file), path);
      if (target !== resolve(dirname(file), path) || packaged.has(file)) packaged.set(target, path);
      queue.push(target);
    }
  }
  const local = [...modules.keys()].filter((file) => !packaged.has(file));
  const baseRoot = commonAncestralDir(local);
  const rawInputs = new Map<string, { rel: string; bytes: Buffer }>();
  const inputHashes: Record<string, string> = {};
  for (const [absPath, bytes] of modules) {
    const rel = packaged.get(absPath) ?? (relative(baseRoot, absPath) || basename(absPath));
    if (!packaged.has(absPath)) rawInputs.set(absPath, { rel, bytes });
    inputHashes[rel.split(sep).join("/")] = sha256Hex(bytes);
  }

  // Bend names a module by its real path.
  const temporary = realpathSync(tmpdir());
  const scratch = mkdtempSync(join(temporary, "bend2rattle-load-"));
  try {
    const allowedInScratch = new Set<string>();
    for (const { rel } of rawInputs.values()) {
      allowedInScratch.add(resolve(scratch, rel));
    }
    for (const { rel, bytes } of rawInputs.values()) {
      const dst = resolve(scratch, rel);
      if (!opts.structural) assertLocalImportsOnly(rel, bytes.toString("utf8"), dst, allowedInScratch);
      mkdirSync(dirname(dst), { recursive: true });
      writeFileSync(dst, bytes);
    }

    const bend = await importBend(compilerDir, opts.structural);
    const baseBendPath = realpathSync(join(compilerDir, "bend2/base.bend"));

    const baseBook = bend.book_nil();
    const baseSeen = new Map<string, string | null>();
    await bend.book_load(baseBook, baseBendPath, "", baseSeen);
    const baseNames = new Set(Object.keys(baseBook.tlds));
    const checked = baseBook.order.length;
    await bend.book_load(baseBook, realpathSync(join(import.meta.dir, "runtime.bend")), "", baseSeen);
    bend.book_valid(baseBook, checked);
    const implemented = new Map<string, BendDef>();
    // A kernel can define a function with the name of one of these helpers.
    const helpers = new Set(Object.keys(baseBook.tlds).filter((k) => !baseNames.has(k) && !k.startsWith("Runtime.")));
    const apart = (name: string) => (helpers.has(name) ? runtimeName(name) : name);
    bend.book_rename(baseBook, apart);
    for (const [name, tld] of Object.entries(baseBook.tlds)) {
      if (!baseNames.has(name) && tld.$ === "Def") implemented.set(apart(name).replace(/^Runtime\./, ""), tld);
    }

    const entryAbs = absProof ?? absLaws ?? absKernel;
    const entryRel = rawInputs.get(entryAbs)!.rel;
    const entryScratch = resolve(scratch, entryRel);

    let book = bend.book_nil();
    const seen = new Map<string, string | null>();
    try {
      await bend.book_load(book, entryScratch, "", seen);
      bend.book_valid(book);
    } catch (error) {
      const why = error instanceof Error ? error.message : bend.err_show(error);
      const kernelText = modules.get(absKernel)?.toString("utf8") ?? "";
      const needsBase =
        !/^\s*import\s+Base\b/m.test(kernelText) &&
        /observed\s*:\s*(?:Nat|Bool|String|List|Maybe|U32|F32|Char|Unit|Pair|Array|IO|Either|Empty|Word)\b/.test(why);
      const hint = needsBase ? '\nHint: add "import Base" at the top of your .bend file to use standard types and functions.' : "";
      throw new Error(`Bend checker rejected input:\n${why}${hint}`, { cause: error });
    }

    const allowedReal = new Set<string>([
      baseBendPath,
      ...[...allowedInScratch, ...packaged.keys()].map((p) => realpathSync(p)),
    ]);
    for (const loadedPath of seen.keys()) {
      if (!allowedReal.has(loadedPath)) {
        throw new Error(`Unexpected file in Bend import graph: ${loadedPath}`);
      }
    }
    for (const declared of allowedInScratch) {
      if (!seen.has(realpathSync(declared))) {
        const rel = relative(scratch, declared);
        throw new TypeError(
          `Missing declared Bend input in import graph: ${rel}. Make sure your --laws (and --proof) file imports ${rel} (for example: import ./${basename(rel)} as K).`,
        );
      }
    }

    // A module that does not import Base can have a Nat of its own, or a Nat.add
    // that does not add. Everything after this goes by names, so give such a
    // module a namespace, and put Base beside it.
    const own = seen.has(baseBendPath) ? "" : stripBendExt(basename(entryRel));
    if (own) {
      const base = bend.book_nil();
      await bend.book_load(base, baseBendPath, "", new Map());
      bend.book_valid(base);
      const module = bend.book_within(book, own);
      book = {
        hols: module.hols, order: [...base.order, ...module.order], tlds: { ...base.tlds, ...module.tlds },
        ctrs: { ...base.ctrs, ...module.ctrs }, tmps: { ...base.tmps, ...module.tmps },
      };
    }

    const open = Object.values(book.tlds).filter((t) => t.$ === "Def" && !t.b && t.v === null && t.i === undefined).length;
    if (book.hols > open) {
      throw new Error(`Bend input contains unresolved holes: holes=${book.hols - open}. Fill in every ?hole before translating.`);
    }
    const proofVerified = Boolean(absProof);
    if (proofVerified && open !== 0) {
      throw new Error(`Bend proof incomplete: open=${open}. Finish the remaining proof definitions in --proof or pass --allow-unproved-laws.`);
    }
    if (!proofVerified && !opts.allowUnprovedLaws && open !== 0) {
      const nextStep = absLaws
        ? "Pass --proof PROOF.bend to check proofs in Bend, or pass --allow-unproved-laws to let Rattle try to prove them."
        : "Put laws in a separate file passed to --laws LAWS.bend with --proof PROOF.bend or --allow-unproved-laws.";
      throw new Error(`Bend input contains ${open} open laws without --proof. ${nextStep}`);
    }
    for (const [name, tld] of Object.entries(book.tlds)) {
      if (tld.$ === "Def" && !baseNames.has(name) && !opts.structural && (tld.u || tld.i !== undefined)) {
        throw new Error(`Disallowed @unsafe or foreign Bend definition: ${name}. Remove @unsafe/foreign or pass --structural.`);
      }
    }

    const inputs = new Set(inputPaths.map((p) => realpathSync(resolve(scratch, rawInputs.get(p)!.rel))));
    const imported = new Set([...seen].filter(([file]) => file !== baseBendPath && !inputs.has(file)).map(([, ns]) => ns));
    const entryDir = dirname(entryScratch);
    const computeNs = (absTarget: string): string => {
      if (absTarget === entryAbs) return own;
      const targetScratch = resolve(scratch, rawInputs.get(absTarget)!.rel);
      const relFromEntry = relative(entryDir, targetScratch);
      return stripBendExt(relFromEntry);
    };
    const lawsNamespace = absLaws ? computeNs(absLaws) : null;
    const proofNamespace = absProof ? computeNs(absProof) : null;
    const states = (type: LTerm): boolean => (type.$ === "All" ? states(type.B) : type.$ === "Eql");
    const isLaw = (tld: BendTLD) => tld.$ === "Def" && (tld.l === true || states(bend.term_lower(tld.T)));
    // As in Bend's own verdict, a proof that relies on @unsafe does not count, because it may never end.
    const moduleOf = (name: string) => name.slice(0, Math.max(0, name.lastIndexOf(":")));
    const outsideOpenDefs: string[] = [];
    const unsafeDefs: string[] = [];
    const outsideLaws: string[] = [];
    for (const [name, tld] of Object.entries(book.tlds)) {
      if (tld.$ !== "Def" || baseNames.has(name)) continue;
      const mod = moduleOf(name);
      if (!tld.b && tld.v === null && tld.i === undefined) {
        const allowedOpen = lawsNamespace !== null && mod === lawsNamespace && tld.l === true;
        if (!allowedOpen) outsideOpenDefs.push(name);
      }
      if (tld.u && mod !== proofNamespace) unsafeDefs.push(name);
      if (tld.l === true && mod !== lawsNamespace && mod !== proofNamespace) outsideLaws.push(name);
    }
    if (outsideOpenDefs.length > 0) {
      throw new Error(
        `Unexpected open Bend definition(s) outside --laws: ${outsideOpenDefs.join(", ")}. Complete definitions in --kernel and imported modules, or place open laws in --laws FILE.bend.`,
      );
    }
    if (opts.rejectUnsafe) {
      if (unsafeDefs.length > 0) {
        throw new Error(
          `Disallowed @unsafe Bend definition(s): ${unsafeDefs.join(", ")}. Remove @unsafe definitions from verified Bend inputs.`,
        );
      }
      if (outsideLaws.length > 0) {
        throw new Error(
          `Disallowed law declaration(s) outside --laws: ${outsideLaws.join(", ")}. Move law declarations into --laws FILE.bend so they are verified.`,
        );
      }
    }
    const baseCtx: CheckContext = opts.rejectUnsafe || opts.lawsPath
      ? { $: "VerifiedOrLaws" }
      : opts.structural
        ? { $: "StructuralNoLaws" }
        : { $: "NonStructural" };
    const usedDefs = new Set<string>();
    for (const [name, tld] of Object.entries(book.tlds)) {
      if (baseNames.has(name)) continue;
      const terms = tld.$ === "Def" ? [tld.T, tld.v] : tld.c.map((c) => c.T);
      for (const term of terms) {
        if (term) for (const k of mentioned(bend.term_lower(term))) usedDefs.add(k);
      }
    }
    for (const name of usedDefs) {
      const tld = book.tlds[name];
      if (!tld) continue;
      if (baseNames.has(name) && tld.$ === "Def" && tld.u) {
        const decision = checkBaseUnsafe(name, true, baseCtx);
        const refusal = refuseBaseUnsafeReason(name, decision, Boolean(opts.lawsPath));
        if (refusal) throw new Bend2RattleUnsupportedError(refusal.subject, refusal.reason);
        continue;
      }
      const terms = tld.$ === "Def" ? [tld.T, tld.v] : tld.c.map((c) => c.T);
      for (const term of terms) {
        if (term) for (const k of mentioned(bend.term_lower(term))) usedDefs.add(k);
      }
    }
    const relied = new Set(Object.keys(book.tlds).filter((name) => !baseNames.has(name) && moduleOf(name) === lawsNamespace && isLaw(book.tlds[name]!)));
    for (const name of relied) {
      const tld = book.tlds[name];
      const terms = tld?.$ === "Def" ? [tld.T, tld.v] : tld?.c.map((c) => c.T) ?? [];
      for (const term of terms) if (term) for (const k of mentioned(bend.term_lower(term))) relied.add(k);
    }
    const unsafe = [...relied].filter((name) => { const tld = book.tlds[name]; return tld?.$ === "Def" && tld.u; });
    if (open === 0 && unsafe.length > 0 && !opts.allowUnprovedLaws) {
      throw new Error(`Bend proof relies on @unsafe: ${unsafe.join(", ")}. Remove @unsafe from the proof, or pass --allow-unproved-laws to translate unproved law headers only.`);
    }
    const libraryNames = new Set(Object.entries(book.tlds).filter(([name, tld]) => {
      const module = moduleOf(name);
      return baseNames.has(name) || imported.has(module) || (module === lawsNamespace && !isLaw(tld));
    }).map(([name]) => name));

    return {
      lock,
      lockSha256,
      compilerDir,
      bend,
      book,
      baseNames,
      libraryNames,
      implemented,
      kernelNamespace: computeNs(absKernel),
      lawsNamespace,
      unsafeDefs,
      outsideLaws,
      inputHashes,
      proofVerified: proofVerified && unsafe.length === 0,
      lawsProved: open === 0 && unsafe.length === 0,
    };
  } finally {
    if (!scratch.startsWith(temporary + sep)) {
      throw new Error("Refusing to clean unsafe scratch directory");
    }
    rmSync(scratch, { recursive: true, force: true });
  }
}
