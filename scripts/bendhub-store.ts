import { lstatSync, mkdirSync, realpathSync, writeFileSync } from "node:fs";
import { dirname, join, posix } from "node:path";
import { sha256Hex } from "../src/loader.ts";
import { inspectSource } from "./bendhub-corpus.ts";
import { digest, hashId, InputIssue, packageLimits, readData, safePath, versioned } from "./bendhub-origin.ts";

interface Module { readonly hash: string; readonly path: string }
type Import = Module & { readonly external?: true; readonly alias?: string };
export interface InputStore { readonly store: string; readonly work: string; readonly aliases: ReadonlyMap<string, string> }

function dir(path: string) {
  const st = lstatSync(path, { throwIfNoEntry: false });
  if (!st) throw new InputIssue("missing", "directory not staged");
  if (!st.isDirectory()) throw new InputIssue("unsafe", "not a real directory");
}

/** One bounded package job. Host store is read-only, never the compiler's BEND_LIB. */
export class HubStore {
  readonly manifests: Record<string, string> = {};
  private readonly inventories = new Map<string, Map<string, string>>();
  private readonly bytes = new Map<string, Buffer>();
  private readonly sources = new Map<string, ReturnType<typeof inspectSource>>();
  private readonly materialized = new Set<string>();
  private readonly libraries = new Set<string>();
  private readonly base: string;
  private total = 0;
  constructor(private readonly context: InputStore) {
    dir(context.store);
    this.base = realpathSync(context.store);
  }

  private disk(hash: string, name: string, limit: number) {
    try {
      let parent = join(this.base, hash);
      dir(parent);
      for (const part of name.split("/").slice(0, -1)) { parent = join(parent, part); dir(parent); }
      return readData(join(this.base, hash, name), limit);
    } catch (e) {
      if (e instanceof InputIssue) throw new InputIssue(e.kind, `${hash}/${name}: ${e.message}`);
      throw e;
    }
  }

  inventory(hash: string): ReadonlyMap<string, string> {
    const cached = this.inventories.get(hash);
    if (cached) return cached;
    if (!hashId.test(hash)) throw new InputIssue("unsafe", "invalid Hub object ID");
    if (this.inventories.size >= packageLimits.dependencyPackages) throw new InputIssue("limit", "too many package manifests");
    const raw = this.disk(hash, ".manifest", packageLimits.manifestBytes);
    const sum = sha256Hex(raw);
    if (!sum.startsWith(hash.slice(2))) throw new InputIssue("integrity", `wrong official manifest bytes: ${hash}`);
    this.manifests[hash] = sum;
    const files = new Map<string, string>();
    const lines = raw.toString("utf8").split("\n");
    if (lines.pop() !== "") throw new InputIssue("integrity", `${hash}: malformed manifest terminator`);
    for (const line of lines) {
      const match = /^([a-f0-9]{64}) ([^\r\n]+)$/.exec(line);
      const [sha, name] = match?.slice(1) ?? [];
      if (!sha || !name || !safePath(name) || files.has(name)) throw new InputIssue("unsafe", `${hash}: unsafe or duplicate manifest path`);
      if (/\.(c|cc|cpp|cxx|js|mjs|cjs|node|wasm|so|dylib|dll)$/i.test(name)) throw new InputIssue("unsafe", `${hash}: native or script package`);
      files.set(name, sha);
    }
    if (files.size > packageLimits.files) throw new InputIssue("limit", `${hash}: more than ${packageLimits.files} manifest files`);
    this.inventories.set(hash, files);
    return files;
  }

  private get(m: Module): Buffer {
    const key = `${m.hash}/${m.path}`, known = this.bytes.get(key);
    if (known) return known;
    const pin = this.inventory(m.hash).get(m.path);
    if (!pin || !digest.test(pin)) throw new InputIssue("missing", `${key} absent from official manifest`);
    const bytes = this.disk(m.hash, m.path, Math.min(packageLimits.fileBytes, packageLimits.rowBytes - this.total));
    if (sha256Hex(bytes) !== pin) throw new InputIssue("integrity", `wrong file SHA-256: ${key}`);
    this.total += bytes.length;
    this.bytes.set(key, bytes);
    return bytes;
  }

  source(m: Module) {
    const key = `${m.hash}/${m.path}`;
    const prev = this.sources.get(key);
    if (prev) return prev;
    if (!m.path.endsWith(".bend") || !safePath(m.path)) throw new InputIssue("entry", `not a safe Bend path: ${m.path}`);
    if (this.sources.size >= packageLimits.files) throw new InputIssue("limit", "too many reachable modules");
    const bytes = this.get(m);
    try {
      const source = inspectSource(new TextDecoder("utf-8", { fatal: true }).decode(bytes), m.path, true);
      this.sources.set(key, source);
      return source;
    } catch (e) {
      if (!(e instanceof Error)) throw e;
      throw new InputIssue("unsafe", `${key}: ${e.message}`);
    }
  }

  imports(m: Module): Import[] {
    return this.source(m).imports.map(spec => {
      const slash = spec.indexOf("/"), first = slash < 0 ? "" : spec.slice(0, slash);
      if (hashId.test(first) || versioned.test(first)) {
        const hash = hashId.test(first) ? first : this.context.aliases.get(first);
        if (!hash) throw new InputIssue("missing", `no frozen alias for ${first}`);
        const path = spec.slice(slash + 1);
        if (!safePath(path)) throw new InputIssue("unsafe", `invalid package import: ${spec}`);
        return { hash, path, external: true, ...(first !== hash && { alias: first }) };
      }
      if (!/^(?:\.{1,2}\/)*(?:[A-Za-z_][\w-]*\/)*[A-Za-z_][\w-]*\.bend$/.test(spec)) throw new InputIssue("unsafe", `invalid local import: ${spec}`);
      const path = posix.join(posix.dirname(m.path), spec);
      if (!safePath(path)) throw new InputIssue("unsafe", `import escapes its package: ${m.path} -> ${spec}`);
      return { hash: m.hash, path };
    });
  }

  private copy(path: string, bytes: Buffer | string) {
    if (this.materialized.has(path)) return;
    const file = join(this.context.work, path);
    mkdirSync(dirname(file), { recursive: true });
    writeFileSync(file, bytes, { flag: "wx" });
    this.materialized.add(path);
  }

  private library(m: Import) {
    if (!this.libraries.has(m.hash)) {
      for (const path of this.inventory(m.hash).keys()) {
        if (!/\.bend$|(?:^|\/)(?:LICENSE|COPYING|NOTICE)(?:\.[\w-]+)?$|\.(?:md|txt)$/i.test(path)) {
          throw new InputIssue("unsafe", `${m.hash}: non-source/non-document in dependency`);
        }
        this.copy(`lib/${m.hash}/${path}`, this.get({ hash: m.hash, path }));
      }
      this.libraries.add(m.hash);
    }
    if (m.alias) this.copy(`lib/names/${m.alias}`, m.hash + "\n");
  }

  /** Visit exactly the import graph. Only verified sources may enter the trusted CLI's private workspace. */
  graph(root: Module) {
    const seen = new Set<string>(), queue: Module[] = [root];
    while (queue.length) {
      const m = queue.pop();
      if (!m) break;
      const key = `${m.hash}/${m.path}`;
      if (seen.has(key)) continue;
      seen.add(key);
      const imports = this.imports(m);
      this.copy(`inputs/${key}`, this.get(m));
      for (const i of imports) {
        if (i.external) this.library(i);
        queue.push(i);
      }
    }
    return seen;
  }
}
