#!/usr/bin/env bun
/**
 * Counts what a user trusts for a crate that is `core`: the files below, with all that they import.
 *   bun scripts/trusted-lines.ts           print each file with its lines
 *   bun scripts/trusted-lines.ts --check   fail if a document states another number
 *   bun scripts/trusted-lines.ts --write   put the numbers into the documents
 */
import { readdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, relative, resolve } from "node:path";

const REPO = resolve(import.meta.dir, "..");
const SPECS = ["syntax", "meaning", "bin_spec", "ranges", "guards", "contracts", "f32"].map((f) => `checker/core/${f}.bend`);
const BEND = [...SPECS, "checker/core/laws_core.bend"];
const TYPESCRIPT = ["checker/crate.ts", "checker/book.ts"];

const read = (path: string) => readFileSync(join(REPO, path), "utf8");
/** Bend proves the laws of this file, so only what they say has to be trusted, and not bin.bend. */
const STATED = "checker/core/bin_spec.bend";
const withoutProofs = (text: string) => text.replace(/^def \w+\([^\n]*\):\n(?: {2}.*\n)+/gm, "");
const lines = (path: string) => (path === STATED ? withoutProofs(read(path)) : read(path)).split("\n").length - 1;
const sum = (paths: string[]) => paths.reduce((n, p) => n + lines(p), 0);
const show = (n: number) => n.toLocaleString("en-US");

function withImports(roots: string[]): string[] {
  const seen = new Set(roots);
  for (const path of seen) {
    if (path === STATED) continue;
    const imports = path.endsWith(".ts") ? /\bfrom "(\.[^"]+)"/g : /^import (\.\S+)/gm;
    for (const [, to] of read(path).replace(/^import type .*$/gm, "").matchAll(imports)) seen.add(relative(REPO, resolve(REPO, dirname(path), to!)));
  }
  return [...seen];
}

const bend = withImports(BEND);
const typescript = withImports(TYPESCRIPT);
/** The Lean audit and the Windows path helper have no part in read-back. */
const flat = readdirSync(join(REPO, "checker")).filter((f) => f.endsWith(".ts") && !f.endsWith(".test.ts") && f !== "lean_audit.ts" && f !== "bend-paths.ts").map((f) => `checker/${f}`);
const inCore = (name: string) => lines(`checker/core/${name}`);

/** Each number that a document states: where it is, and what it has to be. The last group is the number. */
type Rule = [RegExp, (...names: string[]) => number];
const documents: Record<string, Rule[]> = {
  "docs/roundtrip.md": [
    [/\| `(checker\/[\w/]+\.(?:ts|bend))` \| ([\d,]+) \|/g, lines],
    [/`(\w+\.(?:ts|bend))`\s\(([\d,]+) lines\)/g, inCore],
    [/\*\*Spec core subtotal\*\* \| \*\*([\d,]+)\*\*/g, () => sum(SPECS)],
    [/\*\*Total trusted Bend core\*\* \| \*\*([\d,]+)\*\*/g, () => sum(bend)],
    [/trust the ([\d,]+)-line Bend core/g, () => sum(bend)],
    [/the ([\d,]+) non-test files\s+in `checker/g, () => flat.length],
    [/in `checker\/\*\.ts` have ([\d,]+) lines in all/g, () => sum(flat)],
    [/that is ([\d,]+) files with [\d,]+ lines/g, () => typescript.length],
    [/that is [\d,]+ files with ([\d,]+) lines/g, () => sum(typescript)],
    [/\(([\d,]+) lines with their imports\)/g, () => sum(typescript)],
  ],
  "README.md": [
    [/you trust the \*\*([\d,]+)-line Bend core\*\*/g, () => sum(bend)],
    [/([\d,]+) lines of TypeScript with all that they import/g, () => sum(typescript)],
  ],
};

const mode = process.argv[2];
const wrong: string[] = [];
for (const [path, rules] of Object.entries(documents)) {
  let text = read(path);
  for (const [pattern, value] of rules) {
    let found = 0;
    text = text.replace(pattern, (all: string, ...rest: unknown[]) => {
      found++;
      const groups = rest.slice(0, rest.findIndex((x) => typeof x === "number")) as string[];
      const stated = groups.pop()!;
      const right = show(value(...groups));
      if (stated === right) return all;
      wrong.push(`${path}: "${all.replace(/\s+/g, " ")}" has to say ${right}`);
      return all.slice(0, all.lastIndexOf(stated)) + right + all.slice(all.lastIndexOf(stated) + stated.length);
    });
    if (!found) wrong.push(`${path}: nothing matches ${pattern}`);
  }
  if (mode === "--write") writeFileSync(join(REPO, path), text);
}

if (mode === undefined) {
  for (const [kind, files] of [["Bend", bend], ["TypeScript", typescript]] as const) {
    for (const f of files) console.log(`${show(lines(f)).padStart(6)}  ${f}`);
    console.log(`${show(sum(files)).padStart(6)}  ${kind}, ${files.length} files\n`);
  }
  console.log(`${show(sum([...bend, ...typescript])).padStart(6)}  in all, and the table that each proof file has`);
} else if (mode === "--check" || mode === "--write") {
  for (const w of wrong) console.error(mode === "--write" ? `changed: ${w}` : w);
  console.log(`TRUSTED_LINES bend=${sum(bend)} typescript=${sum(typescript)} files=${bend.length + typescript.length} wrong=${wrong.length}`);
  if (wrong.length && mode === "--check") process.exit(1);
} else {
  console.error("usage: bun scripts/trusted-lines.ts [--check|--write]");
  process.exit(2);
}
