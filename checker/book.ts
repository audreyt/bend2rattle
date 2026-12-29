import { existsSync, realpathSync, writeFileSync } from "node:fs";
import { homedir } from "node:os";
import { dirname, join, relative, resolve, sep } from "node:path";
import { bendURL } from "./bend-paths.ts";
import { cacheKey, file, pins, sha256 } from "./pins.ts";
import { reject } from "./source.ts";
import { checkSegments, validateBookOpaque } from "./segments.ts";

// The pinned checker's public book, not the translator's lowered terms.
export type Term =
  | { $: "All"; k: string; q: { $: string }; A: Term; B: Term }
  | { $: "App"; f: Term; x: Term }
  | { $: "Ref"; k: string }
  | { $: "Var"; k: string; i: number }
  | { $: "Lam"; k: string; f: Term }
  | { $: "Let"; k: string[]; v: Term[]; f: Term }
  | { $: "Ctr" | "ADT"; k: string; x: Term[] }
  | { $: "Typ"; g: Term }
  | { $: "Min"; a: Term; b: Term }
  | { $: "Mat"; h: Term; m: Term }
  | { $: "Eql"; a: Term; b: Term; T: Term }
  | { $: "Ann"; x: Term; T: Term }
  | { $: "Rwt"; e: Term; p: Term; f: Term }
  | { $: "Qnt" | "Qua" | "Lit" | "Rfl" | "Efq" };
export type Decl = { $: "Def"; T: unknown; v: unknown; n: number; x: number; i?: string[]; e?: unknown; u?: boolean; l?: boolean }
  | { $: "ADT"; T: unknown; n: number; c: { k: string; n: number; T: unknown }[] };
export interface Book {
  tlds: Record<string, Decl>;
  ctrs: Record<string, unknown>;
  order: string[];
  tmps: Record<string, Map<string, string>>;
  hols: number;
}
type Head = { $: "All"; k: string; A: unknown; B: (v: Term & { i: number }) => Head } | { $: "Eql"; a: unknown };
export interface Compiler {
  term_wnf(book: Book, term: unknown): unknown;
  term_force(term: unknown): unknown;
  term_compare(mode: "EQ" | "LE", book: Book, a: unknown, b: unknown, depth?: number): boolean;
  book_nil(): Book;
  book_load(book: Book, path: string, ns: string, seen: Map<string, string | null>, at?: undefined, root?: string): Promise<number>;
  book_valid(book: Book, done?: number): void;
  parse_book(book: Book, dir: string, text: string, ns: string, aliases: Record<string, string>): void;
  term_lower(t: unknown, depth?: number): Term;
  term_show(t: Term, top?: number, bound?: string[], file?: { ns: string; al: Record<string, string> }): string;
  term_key(t: Term): string;
  err_show(e: unknown): string;
}

/** Bend ran out of stack. It has not said that anything is wrong. */
export const TOO_LARGE = "a value here is too large for Bend to compare";

function fork(book: Book): Book {
  return { ...book, order: [...book.order], ctrs: { ...book.ctrs }, tlds: { ...book.tlds },
    tmps: Object.fromEntries(Object.entries(book.tmps).map(([k, v]) => [k, new Map(v)])) };
}

export async function compiler(signal?: AbortSignal) {
  const home = process.env.XDG_CACHE_HOME || join(homedir(), ".cache");
  const dir = realpathSync(join(home, "bend2rattle", cacheKey, "bend2"));
  for (const [key, digest] of Object.entries(pins)) {
    if (sha256(file(join(dir, key))) !== digest) reject(`Bend pin mismatch: ${key}`);
  }
  const bend: Compiler = await import(bendURL(join(dir, "bend.ts")));
  const base = bend.book_nil();
  const seen = new Map<string, string | null>();
  await bend.book_load(base, join(dir, "base.bend"), "", seen);
  bend.book_valid(base);
  return { bend, base, seen, signal };
}
export type Engine = Awaited<ReturnType<typeof compiler>>;

// book_load would download a missing package. Inspect the import graph first.
// Foreign bodies are declarations, never scripts to run.
type Imports = Map<string, Map<string, string>>;
function offline(path: string, seen: Imports): boolean {
  if (seen.has(path)) return false;
  let base = false;
  const imports = new Map<string, string>();
  seen.set(path, imports);
  const store = resolve(process.env.BEND_LIB ?? join(homedir(), ".bend/lib"));
  for (const line of file(path).toString().split("\n").map((s) => s.trim())) {
    if (!line || line.startsWith("#")) continue;
    if (/^import\s+Base\s*(?:#.*)?$/.test(line)) { base = true; continue; }
    const match = /^import\s+(\S+)\s+as\s+\w+\s*(?:#.*)?$/.exec(line);
    if (!match) {
      if (/^import\b/.test(line)) reject("unsupported import");
      break;
    }
    const spec = match[1]!;
    const pkg = /^(0x[0-9a-f]+|[^/]*@[^/]*)\/(.+)$/.exec(spec);
    let next = resolve(dirname(path), spec);
    if (pkg) {
      const id = pkg[1]!;
      const hash = id.startsWith("0x") ? id : file(join(store, "names", id)).toString().trim();
      if (!/^0x[0-9a-f]{32,64}$/.test(hash)) reject("unknown package digest");
      next = join(store, hash, pkg[2]!);
    }
    if (!existsSync(next)) reject(`missing local import ${spec}`);
    const real = realpathSync(next);
    imports.set(spec, real);
    if (offline(real, seen)) base = true;
  }
  return base;
}

/** The functions and types of LAWS.bend. A law without its proof would leave a file unfinished. */
function besideLaws(path: string): string {
  const text = file(path).toString();
  const laws = new Set([...text.matchAll(/^law\s+([^\s:]+)/gm)].map((m) => m[1]!));
  let skip = false;
  return text.split("\n").filter((line) => {
    if (line.startsWith("#")) return false;
    if (/^\S/.test(line)) skip = laws.has(/^(?:law|def)\s+([^\s:(]+)/.exec(line)?.[1] ?? "");
    return !skip;
  }).join("\n");
}

export type Param = { name: string; type: string; erased: boolean; proof: boolean };
export type Signature = { params: Param[]; result: string; proposition?: boolean };
export function subst(text: string, bindings: ReadonlyMap<string, string>): string {
  return text.replace(/[\w.]+/g, (word) => bindings.get(word) ?? word);
}

export class Source {
  readonly aliases: Record<string, string> = { K: "K" };
  readonly imports: string[] = [];
  private readonly graph: Imports = new Map();
  private readonly copied = new Map<string, string>();
  private readonly base: Book;
  readonly book: Book;
  readonly bend: Compiler;
  readonly kernel: string;
  private readonly laws: string | undefined;
  private lawImports: Record<string, string> = {};
  get kernelAlias() {
    return Object.keys(this.lawImports).find((name) => this.lawImports[name] === "K");
  }
  lawImport(alias: string): string | undefined {
    return Object.hasOwn(this.lawImports, alias) ? this.lawImports[alias] : undefined;
  }
  private closed: Book | undefined;
  constructor(readonly engine: Engine, kernel: string, laws?: string) {
    this.bend = engine.bend;
    this.kernel = realpathSync(kernel);
    this.laws = laws && realpathSync(laws);
    const inputs = this.laws ? [this.kernel, this.laws] : [this.kernel];
    this.base = inputs.map((path) => offline(path, this.graph)).includes(true) ? engine.base : this.bend.book_nil();
    if (this.base === engine.base) this.imports.push("import Base");
    this.book = fork(this.base);
  }

  async load(back: string) {
    const seen = new Map(this.engine.seen);
    try {
      // The translator names other modules by the way from the laws.
      await this.bend.book_load(this.book, this.kernel, "K", seen, undefined, dirname(this.laws ?? this.kernel));
      if (this.laws) await this.loadBeside(this.laws, "L", dirname(this.laws), seen);
      this.bend.book_valid(this.book, this.base.order.length);
    } catch (e) { reject(this.explain(e)); }
    // The proof of a law can be missing, or in another file.
    const open = Object.entries(this.book.tlds).filter(([k, d]) => k.startsWith("L:") && d.$ === "Def" && d.l && !d.v).length;
    if (this.book.hols !== open) reject("unfinished Bend source");
    const folder = realpathSync(dirname(back));
    const files = new Map<string, string>();
    for (const [path, ns] of seen) {
      if (!ns) continue;
      // Name a module as the translator does in the names of its types.
      const plain = ns.replace(/^(?:\.\.\/)+|^0x[0-9a-f]+\//, "").replace(/\W/g, "_");
      const alias = ns === "K" || ns === "L" ? ns : /^[A-Za-z]/.test(plain) && !(plain in this.aliases) && !["K", "L", "Back", "Original", "Laws"].includes(plain) ? plain : `Lib${Object.keys(this.aliases).length}`;
      this.aliases[alias] = ns;
      if (path === this.laws && !/^(?!import\b)\S/m.test(besideLaws(path))) continue;
      const name = alias === "K" ? "Original.bend" : alias === "L" ? "Laws.bend" : `${alias}.bend`;
      files.set(path, name);
      this.imports.push(`import ./${name} as ${alias}`);
    }
    // Keep the proof portable even when the checkout path isn't a Bend name.
    for (const [path, name] of files) {
      const dest = join(folder, name);
      if (this.graph.has(dest)) reject("proof output would overwrite an input");
      const imports = this.graph.get(path);
      const text = (path === this.laws ? besideLaws(path) : file(path).toString()).replace(/^([ \t]*import[ \t]+)(\S+)(?=[ \t]+as\b)/gm, (_, prefix, spec) => {
        const target = files.get(imports?.get(spec) ?? "") ?? reject(`unresolved import ${spec}`);
        return `${prefix}./${target}`;
      });
      writeFileSync(dest, text);
      this.copied.set(realpathSync(dest), sha256(text));
    }
  }

  // Bend names a module by the way to it, so an import of the kernel would not
  // lead to K. Resolve the imports of LAWS.bend here instead, and those of a
  // module that only LAWS.bend leads to.
  private async loadBeside(path: string, ns: string, root: string, seen: Map<string, string | null>) {
    const text = file(path).toString().replace(/\r\n/g, "\n");
    const packages = process.env.BEND_LIB ?? join(homedir(), ".bend/lib");
    const store = existsSync(packages) ? realpathSync(packages) : packages;
    const aliases: Record<string, string> = {};
    for (const raw of text.split("\n")) {
      const line = raw.trim();
      if (!/^import\b/.test(line)) continue;
      if (/^import\s+Base\s*(?:#.*)?$/.test(line)) continue;
      const m = /^import\s+(\S+)\s+as\s+(\w+)\s*(?:#.*)?$/.exec(line) ?? reject(`unsupported import: ${line}`);
      const [, spec, alias] = m;
      const target = this.graph.get(path)?.get(spec!) ?? reject(`unresolved import ${spec}`);
      if (!seen.has(target)) await this.loadBeside(target, relative(target.startsWith(store + sep) ? store : root, target).split(sep).join("/").replace(/\.bend$/, ""), root, seen);
      aliases[alias!] = seen.get(target)!;
    }
    if (path === this.laws) this.lawImports = { ...aliases };
    this.bend.parse_book(this.book, dirname(path) + sep, text.replace(/^[ \t]*import\b.*$/gm, ""), ns, aliases);
    seen.set(path, ns);
  }

  explain(e: unknown) {
    // Bend compares with a call for each step, and it ran out of stack.
    if (e instanceof RangeError) return TOO_LARGE;
    return e instanceof Error ? e.message : this.bend.err_show(e);
  }

  show(t: Term, bound: string[] = []) {
    return this.bend.term_show(t, -1, [...bound], { ns: "", al: this.aliases });
  }

  argument(t: Term) {
    const depth = (t.$ === "All" || t.$ === "Lam") && "i" in t && typeof t.i === "number" ? t.i : 0;
    return this.show(t, Array(depth).fill(""));
  }

  name(key: string): string {
    return this.show({ $: "Ref", k: key });
  }

  /** Whether a HOAS type in this book only states a proposition (no runtime data). */
  proposition(T: unknown, depth = 0): boolean {
    return this.propContent(T, depth) === "proof";
  }

  private propContent(raw: unknown, depth: number): "proof" | "data" | "nothing" {
    const t = this.bend.term_wnf(this.book, raw);
    if (!t || typeof t !== "object" || !("$" in t)) reject("invalid Bend type");
    if (t.$ === "Eql") return "proof";
    if (t.$ === "All" && "B" in t && typeof t.B === "function") {
      const body: unknown = this.bend.term_wnf(this.book, t.B({ $: "Var", k: "k" in t ? t.k : "_", i: depth }));
      if (body && typeof body === "object" && "$" in body && body.$ === "ADT" && "k" in body && body.k === "Empty") return "proof";
      return this.propContent(body, depth + 1);
    }
    if (t.$ === "ADT" && "k" in t) {
      if (t.k === "Unit" || t.k === "Empty") return "nothing";
      if (t.k !== "Sigma" && t.k !== "Either") return "data";
      if (!("x" in t) || !Array.isArray(t.x)) reject("invalid Bend type arguments");
      const found = new Set(t.x.slice(-2).map((p: unknown) => {
        const w = this.bend.term_wnf(this.book, p);
        if (w && typeof w === "object" && "$" in w && w.$ === "Lam" && "f" in w && typeof w.f === "function") {
          return this.propContent(w.f({ $: "Var", k: "k" in w ? w.k : "_", i: depth }), depth + 1);
        }
        return this.propContent(w, depth);
      }));
      return found.has("data") ? "data" : found.has("proof") ? "proof" : "nothing";
    }
    return "data";
  }

  signature(T: unknown): Signature {
    const params: Param[] = [];
    const bound: string[] = [];
    let t = this.bend.term_lower(T);
    let h = T;
    while (t.$ === "All") {
      const type = this.show(t.A, bound);
      params.push({ name: t.k, type, erased: t.q.$ === "None", proof: t.A.$ === "Eql" });
      const head = this.bend.term_wnf(this.book, h);
      if (!head || typeof head !== "object" || !("B" in head) || typeof head.B !== "function") reject("invalid Bend binder");
      h = head.B({ $: "Var", k: t.k, i: bound.length });
      bound.push(t.k);
      t = t.B;
    }
    return { params, result: this.show(t, bound), ...(this.proposition(h, bound.length) ? { proposition: true } : {}) };
  }

  // Reduce a type family on the chosen index. This only suggests the
  // representation: the final law keeps the original dependent type.
  normalize(type: string, bound: string[]): string {
    const b = fork(this.book);
    const intro = bound.map((v) => `  for ${v}: Nat\n`).join("");
    const law = `law back_type:\n${intro}  for back_value: ${type}\n  {back_value == back_value : ${type}}\n`;
    this.bend.parse_book(b, "", law, "", this.aliases);
    let tel = b.tlds.back_type!.T as Head;
    for (const [i, k] of bound.entries()) {
      if (tel.$ !== "All") reject("invalid telescope");
      tel = tel.B({ $: "Var", k, i });
    }
    if (tel.$ !== "All") reject("missing type");
    return this.show(this.bend.term_lower(this.bend.term_wnf(b, tel.A), bound.length), bound);
  }

  left(law: string, opaque?: string) {
    const b = fork(this.book);
    this.bend.parse_book(b, "", law, "", this.aliases);
    const d = b.tlds[b.order.at(-1)!]!;
    let t = d.T as Head;
    const bound: string[] = [];
    while (t.$ === "All") {
      const i = bound.length;
      bound.push(t.k);
      t = t.B({ $: "Var", k: t.k, i });
    }
    const book = opaque ? fork(this.book) : this.book;
    if (opaque) delete book.tlds[opaque];
    return { term: this.bend.term_wnf(book, t.a), bound };
  }

  continuation(law: string, name: string) {
    const { term, bound } = this.left(law);
    if (!term || typeof term !== "object" || !("x" in term) || !("$" in term) || term.$ !== "App") return;
    const k = this.bend.term_force(term.x);
    if (!k || typeof k !== "object" || !("$" in k) || k.$ !== "Lam" || !("f" in k) || typeof k.f !== "function") return;
    const value = k.f({ $: "Var", k: name, i: bound.length });
    return this.show(this.bend.term_lower(value, bound.length + 1), [...bound, name]);
  }

  // Try each argument. Both the link and every branch still need proofs.
  stuck(law: string) {
    const { term, bound } = this.left(law);
    let head = this.bend.term_lower(term, bound.length);
    const xs: string[] = [];
    while (head.$ === "App") {
      xs.unshift(this.show(head.x, bound));
      head = head.f;
    }
    if (head.$ !== "Ref" || !xs.length) return [];
    const callee = this.name(head.k);
    return xs.map((_, i) => (x: string) => `${callee}(${xs.with(i, x).join(", ")})`).reverse();
  }

  /** What a law says about these variables, as Bend reads it. Nothing in it is checked yet. */
  states(text: string, variables: readonly object[]): unknown {
    const b = fork(this.book);
    this.bend.parse_book(b, "", text, "", this.aliases);
    return variables.reduce<unknown>((T, v) => (this.bend.term_force(T) as { B: (v: object) => unknown }).B(v), b.tlds[b.order.at(-1)!]!.T);
  }

  /**
   * Whether two propositions are the same without computing any call. Bend takes `f(1) == 2`
   * for `f(3) == 2` if both hold by computing, but they say different things. Only a
   * function without a definition of its own in the specs is opened.
   */
  agree(said: unknown, written: unknown, depth: number, inlined: { has(key: string): boolean }): boolean {
    this.closed ??= { ...this.book, tlds: Object.assign(Object.create(null), this.book.tlds, Object.fromEntries(
      Object.entries(this.book.tlds).flatMap(([key, d]) => d.$ !== "Def" || !d.v || inlined.has(key) || this.givesType(d) ? [] : [[key, { ...d, v: null }]]))) };
    return this.bend.term_compare("EQ", this.closed, said, written, depth);
  }

  // Such as Or, which stands for a type.
  private givesType(d: Extract<Decl, { $: "Def" }>): boolean {
    let t = this.bend.term_lower(d.T);
    while (t.$ === "All") t = t.B;
    return t.$ === "Typ";
  }

  // Isolate failed readings. An unsuccessful check can leave a half-filled
  // declaration (or a new template instance) in the book it was given.
  tryLaw(text: string, check?: (T: unknown) => string | undefined, opaque = false): string | undefined {
    const selfFn = opaque ? /^law\s+back_(.+?)_\d+/m.exec(text)?.[1] : undefined;
    const run = (hideOthers: boolean) => {
      const b = fork(this.book);
      if (hideOthers && selfFn) {
        for (const [k, d] of Object.entries(b.tlds)) {
          if (k.startsWith("K:") && k !== `K:${selfFn}` && d.$ === "Def" && d.v !== null && !this.givesType(d)) {
            b.tlds[k] = { ...d, v: null };
          }
        }
      }
      const done = b.order.length;
      this.bend.parse_book(b, "", text, "", this.aliases);
      this.bend.book_valid(b, done);
      if (b.hols !== this.book.hols || b.order.length !== done + 2) return "incomplete law";
      return check?.(b.tlds[b.order.at(-1)!]!.T);
    };
    if (selfFn) {
      try {
        const res = run(true);
        if (res === undefined) return undefined;
      } catch (e) {
        if (e instanceof RangeError) reject(this.explain(e));
      }
    }
    try {
      return run(false);
    } catch (e) {
      // Bend stopped in the middle of something. Do not try another reading after that.
      if (e instanceof RangeError) reject(this.explain(e));
      return this.explain(e);
    }
  }

  /**
   * A program without Base can use a name of Base for something else. Its copy
   * beside a proof that imports Base would then not load.
   */
  nameOfBase(): string | undefined {
    if (this.base === this.engine.base) return;
    const { tlds, ctrs } = this.engine.base;
    return [...Object.keys(this.book.tlds), ...Object.keys(this.book.ctrs)].map((k) => k.replace(/^.*:/, "")).find((k) => k in tlds || k in ctrs);
  }

  async checkFile(path: string): Promise<Book> {
    const { seen } = this.engine;
    const base = /^import Base(?:\s*#.*)?\r?$/m.test(file(path).toString()) ? this.engine.base : this.base;
    const b = fork(base);
    const loaded = new Map(seen);
    try {
      await this.bend.book_load(b, path, "", loaded);
      if (base !== this.engine.base || !await checkSegments(this.engine, b, path, loaded)) {
        validateBookOpaque(this.bend, b, base.order.length, base.tlds);
      }
    } catch (e) { reject(this.explain(e)); }
    if (b.hols) reject("unfinished proof file");
    const allowedNs = new Set<string>();
    for (const [loadedPath, ns] of loaded) {
      if (!ns) continue;
      const digest = this.copied.get(realpathSync(loadedPath));
      if (digest) {
        if (sha256(file(loadedPath)) !== digest) reject(`changed source copy in proof file: ${ns}`);
        allowedNs.add(ns);
      } else if (!this.copied.size) {
        // A standalone replay has no record of rewritten import paths.
        const original = ns === "Original" ? file(this.kernel).toString() : ns === "Laws" && this.laws ? besideLaws(this.laws) : undefined;
        if (original !== undefined && original === file(loadedPath).toString()) allowedNs.add(ns);
      }
    }
    for (const [k, d] of Object.entries(b.tlds)) {
      if (d.$ !== "Def" || k in base.tlds) continue;
      const ns = k.includes(":") ? k.slice(0, k.indexOf(":")) : "";
      if (ns && allowedNs.has(ns)) continue;
      if (d.u || d.i !== undefined || d.v === null) reject(`unsafe definition in proof file: ${k}`);
    }
    return b;
  }
}
