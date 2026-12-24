#!/usr/bin/env bun
/**
 * Counts what a user trusts for a crate that is `core`: the files below, with all that they import.
 *   bun scripts/trusted-lines.ts           print each file with its lines
 *   bun scripts/trusted-lines.ts --check   fail if a document states another number
 *   bun scripts/trusted-lines.ts --write   put the numbers into the documents
 */
import { readFileSync, writeFileSync } from "node:fs";
import { dirname, join, relative, resolve } from "node:path";

const REPO = resolve(import.meta.dir, "..");
const SPECS = ["syntax", "meaning", "bin", "ranges", "f32"].map((f) => `checker/core/${f}.bend`);
const BEND = [...SPECS, "checker/core/laws_core.bend"];
const TYPESCRIPT = ["checker/contracts.ts", "checker/guards.ts", "checker/book.ts"];
// checkLawAgainstBook in checker/core/laws.ts compares the types in a law with the original module.
const FOR_LAWS = [...TYPESCRIPT, "checker/catalog.ts"];

const read = (path: string) => readFileSync(join(REPO, path), "utf8");
const lines = (path: string) => read(path).split("\n").length - 1;
const sum = (paths: string[]) => paths.reduce((n, p) => n + lines(p), 0);
const show = (n: number) => n.toLocaleString("en-US");

function withImports(roots: string[]): string[] {
  const seen = new Set(roots);
  for (const path of seen) {
    const imports = path.endsWith(".ts") ? /\bfrom "(\.[^"]+)"/g : /^import (\.\S+)/gm;
    for (const [, to] of read(path).matchAll(imports)) seen.add(relative(REPO, resolve(REPO, dirname(path), to!)));
  }
  return [...seen];
}

const bend = withImports(BEND);
const typescript = withImports(TYPESCRIPT);
const forLaws = withImports(FOR_LAWS).filter((f) => !typescript.includes(f));
const lawCheck = /^function checkLawAgainstBook\([\s\S]*?^\}\n/m.exec(read("checker/core/laws.ts"))![0].split("\n").length - 1;
const lawLines = sum(forLaws) + lawCheck;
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
    [/that is ([\d,]+) files with [\d,]+ lines/g, () => typescript.length],
    [/that is [\d,]+ files with ([\d,]+) lines/g, () => sum(typescript)],
    [/\(([\d,]+) lines with their imports\)/g, () => sum(typescript)],
    [/For laws, add ([\d,]+) lines/g, () => lawLines],
  ],
  "README.md": [
    [/`(?:checker\/core\/)?(\w+\.bend)`\s([\d,]+)\s+lines/g, inCore],
    [/you trust the \*\*([\d,]+)-line Bend core\*\*/g, () => sum(bend)],
    [/— ([\d,]+) lines for specs —/g, () => sum(SPECS)],
    [/([\d,]+) lines of TypeScript with all that they import/g, () => sum(typescript)],
    [/and ([\d,]+) more for laws/g, () => lawLines],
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
  for (const f of forLaws) console.log(`${show(lines(f)).padStart(6)}  ${f}`);
  console.log(`${show(lawCheck).padStart(6)}  checkLawAgainstBook in checker/core/laws.ts`);
  console.log(`${show(lawLines).padStart(6)}  more TypeScript, only for laws\n`);
  console.log(`${show(sum([...bend, ...typescript]) + lawLines).padStart(6)}  in all, and the table that each proof file has`);
} else if (mode === "--check" || mode === "--write") {
  for (const w of wrong) console.error(mode === "--write" ? `changed: ${w}` : w);
  console.log(`TRUSTED_LINES bend=${sum(bend)} typescript=${sum(typescript)} for_laws=${lawLines} files=${bend.length + typescript.length} wrong=${wrong.length}`);
  if (wrong.length && mode === "--check") process.exit(1);
} else {
  console.error("usage: bun scripts/trusted-lines.ts [--check|--write]");
  process.exit(2);
}
