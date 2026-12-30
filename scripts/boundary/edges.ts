// not Bend: reads the files of the checkout and lists their module edges; boundary.bend decides on each.
import { readFileSync } from "node:fs";
import { join, posix } from "node:path";
import boundary from "./boundary.mjs";

export interface Edge { readonly file: string; readonly line: number; readonly target: string }

const zone = (path: string): string => boundary.zone(path).$;

type Kind = "word" | "text" | "mark";
/** `open`: a template that goes on after `text` with a value. */
interface Token { readonly kind: Kind; readonly text: string; readonly line: number; readonly open?: true }

const BEFORE_REGEX = new Set(["return", "typeof", "case", "in", "of", "delete", "void", "throw", "new", "else", "do", "await", "yield"]);

/** The tokens of a file, and of each `${}` in it as a list of its own. Comments and regular expressions are left out. */
function tokenize(file: string, source: string): Token[][] {
  const lists: Token[][] = [];
  let at = 0, line = 1;
  const fail = (what: string): never => { throw new Error(`${file}:${line}: cannot read ${what}`); };
  const quoted = (quote: string): string => {
    let raw = "";
    for (at++; source[at] !== quote; at++) {
      if (at >= source.length || source[at] === "\n" && quote !== "`") fail("a string");
      if (quote === "`" && source.startsWith("${", at)) return raw;
      if (source[at] === "\n") line++;
      if (source[at] === "\\") {
        const code = /^\\(?:u\{([\da-fA-F]+)\}|u([\da-fA-F]{4})|x([\da-fA-F]{2}))/.exec(source.slice(at, at + 12));
        if (code) { raw += String.fromCodePoint(parseInt((code[1] ?? code[2] ?? code[3])!, 16)); at += code[0].length - 1; continue; }
        if (source[++at] === "\n") { line++; continue; }
      }
      raw += source[at];
    }
    at++;
    return raw;
  };
  const list = (nested: boolean): void => {
    const tokens: Token[] = [];
    lists.push(tokens);
    for (let depth = 0; at < source.length;) {
      const c = source[at]!, last = tokens.at(-1);
      if (c === "\n") { line++; at++; continue; }
      if (/\s/.test(c)) { at++; continue; }
      if (source.startsWith("//", at) || at === 0 && source.startsWith("#!")) {
        const end = source.indexOf("\n", at);
        at = end < 0 ? source.length : end;
        continue;
      }
      if (source.startsWith("/*", at)) {
        const end = source.indexOf("*/", at + 2);
        if (end < 0) fail("a comment");
        line += source.slice(at, end).split("\n").length - 1;
        at = end + 2;
        continue;
      }
      if (c === '"' || c === "'") { const start = line; tokens.push({ kind: "text", text: quoted(c), line: start }); continue; }
      if (c === "`") {
        const start = line, text = quoted(c), open = source.startsWith("${", at);
        tokens.push({ kind: "text", text, line: start, ...(open && { open }) });
        while (source.startsWith("${", at)) {
          at += 2;
          list(true);
          at--; // `quoted` steps over the brace that ended the value
          quoted("`");
        }
        continue;
      }
      if (c === "/" && (!last || last.kind === "mark" && !/[)\]}]/.test(last.text) || last.kind === "word" && BEFORE_REGEX.has(last.text))) {
        for (let inClass = false; source[++at] !== "/" || inClass;) {
          if (at >= source.length || source[at] === "\n") fail("a regular expression");
          if (source[at] === "\\") at++;
          else if (source[at] === "[") inClass = true;
          else if (source[at] === "]") inClass = false;
        }
        at++;
        continue; // its flags are read as a word, which no edge begins with
      }
      const word = /^[\p{ID_Continue}$#@]+/u.exec(source.slice(at, at + 200));
      if (word) { tokens.push({ kind: "word", text: word[0], line }); at += word[0].length; continue; }
      if (c === "{") depth++;
      if (c === "}" && depth-- === 0) {
        if (!nested) fail("a closing brace");
        at++;
        return;
      }
      tokens.push({ kind: "mark", text: c, line });
      at++;
    }
    if (nested) fail("a template");
  };
  list(false);
  return lists;
}

const JOINS = new Set(["join", "resolve"]);
const SAME = new Set(["fileURLToPath", "pathToFileURL", "realpathSync", "String"]);
const LOADS = new Set(["import", "require", "createRequire"]);

/** `*` stands for what is only known at run time. After it, a step upwards could end anywhere. */
function below(base: string, part: string): string {
  if (base.includes("*")) return part.includes("..") ? "*" : base;
  return posix.join(base, part);
}

function moduleEdges(file: string, source: string, tops: ReadonlySet<string>): Edge[] {
  const lists = tokenize(file, source), edges: Edge[] = [], modules = new Set<string>();
  const here = posix.dirname(file);
  /** Paths that a name of this file may hold. Scopes are not told apart, so a name can have several. */
  const names = new Map<string, Set<string>>();
  const literal = (t: Token) => t.open ? `${t.text}*` : t.text;
  const add = (line: number, target: string) => { edges.push({ file, line, target }); };
  const load = (t: Token) => {
    if (!t.open) modules.add(t.text);
    add(t.line, /^\.\.?(?:\/|$)/.test(t.text) ? below(here, literal(t)) : literal(t));
  };

  for (const tokens of lists) {
    const is = (i: number, text: string) => tokens[i]?.kind !== "text" && tokens[i]?.text === text;
    const words = (i: number, ...texts: string[]) => texts.every((text, k) => is(i + k, text));
    const close = (i: number): number => {
      for (let depth = 0; i < tokens.length; i++) {
        if (tokens[i]!.kind !== "mark") continue;
        if (/[([{]/.test(tokens[i]!.text)) depth++;
        else if (/[)\]}]/.test(tokens[i]!.text) && --depth < 0) return i;
        else if (depth === 0 && tokens[i]!.text === ",") return i;
      }
      return i;
    };
    /** The repository paths of the expression at `i`, if it starts from where this module is. */
    const path = (i: number): { readonly to: readonly string[]; readonly end: number } | undefined => {
      if (words(i, "import", ".", "meta", ".")) {
        const field = tokens[i + 4]?.text ?? "";
        if (["dir", "dirname"].includes(field)) return { to: [here], end: i + 5 };
        return ["path", "filename", "url"].includes(field) ? { to: [file], end: i + 5 } : undefined;
      }
      const name = tokens[i];
      if (name?.kind !== "word") return;
      if (name.text === "__dirname" || name.text === "__filename") return { to: [name.text === "__dirname" ? here : file], end: i + 1 };
      if (words(i, "new", "URL", "(") && tokens[i + 3]?.kind === "text" && is(i + 4, ",")) {
        const base = path(i + 5);
        return base && { to: base.to.map((b) => below(posix.dirname(b), literal(tokens[i + 3]!))), end: close(i + 5) + 1 };
      }
      if (!is(i + 1, "(")) {
        const held = names.get(name.text);
        return held && !is(i - 1, ".") && !is(i + 1, ":") ? { to: [...held], end: i + 1 } : undefined;
      }
      const up = name.text === "dirname";
      if (!up && !JOINS.has(name.text) && !SAME.has(name.text)) return;
      const base = path(i + 2);
      if (!base) return;
      let to = base.to.map((b) => up ? posix.dirname(b) : b), end = close(i + 2);
      while (is(end, ",") && !is(end + 1, ")")) {
        const part = tokens[end + 1]!, next = close(end + 1);
        const text = part.kind === "text" && next === end + 2 ? literal(part) : "*";
        if (JOINS.has(name.text)) to = to.map((b) => below(b, text));
        end = next;
      }
      return { to, end: is(end, ",") ? end + 2 : end + 1 };
    };

    // A constant may stand below its use, or hold another one.
    for (let size = -1; size !== names.size;) {
      size = names.size;
      tokens.forEach((t, i) => {
        if (t.kind !== "word" || !["const", "let", "var"].includes(t.text) || tokens[i + 1]?.kind !== "word") return;
        let value = i + 2;
        while (value < tokens.length && !is(value, "=") && !is(value, ";")) value++;
        const held = is(value, "=") ? path(value + 1) : undefined;
        if (held) names.set(tokens[i + 1]!.text, new Set([...names.get(tokens[i + 1]!.text) ?? [], ...held.to]));
      });
    }
    for (let i = 0; i < tokens.length; i++) {
      const t = tokens[i]!, next = tokens[i + 1];
      if (t.kind === "text") {
        // A path that is put together elsewhere still names the directory it enters.
        const loose = /^\.\.\//.test(t.text) ? below(here, literal(t)) : zone(t.text) === "Core" ? literal(t) : undefined;
        if (loose && tops.has(loose.split("/")[0]!)) add(t.line, loose);
        continue;
      }
      if (["from", "import"].includes(t.text) && next?.kind === "text" && !is(i - 1, ".")) { load(next); i++; continue; }
      const member = is(i - 1, ".") && !words(i - 4, "import", ".", "meta");
      const asks = words(i, "require", ".", "resolve", "(") ? i + 3 : words(i, "import", ".", "meta", ".") && ["resolve", "require"].includes(tokens[i + 4]?.text ?? "") ? i + 5
        : LOADS.has(t.text) && !member ? i + 1 : 0;
      if (asks && is(asks, "(")) {
        const what = tokens[asks + 1];
        if (what?.kind === "text" && close(asks + 1) === asks + 2) { load(what); i = asks + 1; }
        else if (is(asks + 1, "bendURL")) add(t.line, "bend:compiler");
        else if (!path(asks + 1)) add(t.line, "*");
        continue;
      }
      const found = path(i);
      if (!found) continue;
      // Glued to more text, by + or inside a template, it can end anywhere. Alone it is
      // this file or its directory, or a name that was listed where it got its value.
      if (is(found.end, "+") || tokens !== lists[0] && i === 0 && found.end === tokens.length) add(t.line, "*");
      else if (is(i + 1, "(") || is(i, "new")) for (const to of found.to) add(t.line, to);
      i = found.end - 1;
    }
  }
  // Bun's own parser has to agree that no module was missed.
  const loader = /\.[cm]?ts$/.test(file) ? "ts" : "js";
  for (const { path } of new Bun.Transpiler({ loader }).scanImports(source.replace(/^#!.*/, ""))) {
    if (!modules.has(path)) throw new Error(`${file}: Bun finds an import of ${JSON.stringify(path)} that this reader missed`);
  }
  return edges;
}

function bendEdges(file: string, source: string): Edge[] {
  return source.split("\n").flatMap((text, i) => {
    const to = /^\s*import\s+(\.\S+)/.exec(text)?.[1];
    return to ? [{ file, line: i + 1, target: posix.join(posix.dirname(file), to) }] : [];
  });
}

const SKIP = /(?:^|\/)(?:node_modules|out|build|stage\d)\//;

export function repositoryEdges(root: string): { readonly files: readonly string[]; readonly edges: readonly Edge[] } {
  const files = [...new Bun.Glob("**/*.{ts,mts,cts,tsx,js,mjs,cjs,jsx,bend}").scanSync(root)]
    .map((f) => f.replaceAll("\\", "/")).filter((f) => !SKIP.test(f)).sort();
  if (!files.length) throw new Error(`No source files under ${root}`);
  const tops = new Set(files.map((f) => f.split("/")[0]!));
  const edges = files.flatMap((f) => {
    const source = readFileSync(join(root, f), "utf8");
    return f.endsWith(".bend") ? bendEdges(f, source) : moduleEdges(f, source, tops);
  });
  if (!edges.length) throw new Error(`No module edges under ${root}`);
  return { files, edges };
}

/** One line for each file without a zone and each edge that the kernel refuses. */
export function violations(root: string): string[] {
  const { files, edges } = repositoryEdges(root);
  return [
    ...files.filter((f) => zone(f) === "Unknown").map((f) => `${f}: no zone for this file`),
    ...new Set(edges.filter((e) => !boundary.edge(e.file, e.target))
      .map((e) => `${e.file}:${e.line} -> ${e.target} (${zone(e.file)} -> ${zone(e.target)})`)),
  ];
}
