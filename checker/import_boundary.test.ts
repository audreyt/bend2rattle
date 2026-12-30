// not Bend: hands the real module edges to the Bend-proved scripts/boundary/boundary.bend and plants wrong ones.
import { expect, onTestFinished, test } from "bun:test";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { repositoryEdges, violations } from "../scripts/boundary/edges.ts";

const REPO = resolve(import.meta.dir, "..");

function tree(files: Record<string, string>): string {
  const root = mkdtempSync(join(tmpdir(), "b2r-boundary-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  for (const [path, text] of Object.entries(files)) {
    mkdirSync(dirname(join(root, path)), { recursive: true });
    writeFileSync(join(root, path), text);
  }
  return root;
}

test("no module of this repository crosses the import boundary", () => {
  expect(violations(REPO)).toEqual([]);
  const { files, edges } = repositoryEdges(REPO);
  // The reader has to see the known ways in, or an empty answer would pass.
  for (const [file, target] of [
    ["checker/roundtrip.ts", "checker/core/spec.ts"],
    ["checker/roundtrip.ts", "checker/policy/base_unsafe_policy.ts"],
    ["checker/law_limits.ts", "checker/core"],
    ["scripts/trusted-lines.ts", "checker/core/*"],
    ["src/cli.ts", "checker/book.ts"],
    ["src/read_process.ts", "checker/read_job.ts"],
    ["src/receipt_readback.ts", "checker/roundtrip.ts"],
    ["src/loader.ts", "bend:compiler"],
    ["checker/core/word_lemmas.bend", "checker/core/bin_lemmas.bend"],
  ] as const) {
    expect(files).toContain(file);
    expect(edges.some((e) => e.file === file && e.target === target), `${file} -> ${target}`).toBe(true);
  }
});

test.each([
  ["static", "\nimport { a } from '../src/a.ts';", "src/a.ts"],
  ["side effect", '\nimport "../src/a.ts";', "src/a.ts"],
  ["export", '\nexport * from "../src/a.ts";', "src/a.ts"],
  ["type-only", '\nimport type { A } from "../src/a.ts";', "src/a.ts"],
  ["type in place", '\ntype A = import("../src/a.ts").A;', "src/a.ts"],
  ["dynamic", '\nconst a = await import("../src/a.ts");', "src/a.ts"],
  ["inside a template", '\nconst a = `${(await import("../src/a.ts")).a}`;', "src/a.ts"],
  ["escaped", '\nimport "../\\x73rc/a.ts";', "src/a.ts"],
  ["require", '\nconst a = require("../src/a.ts");', "src/a.ts"],
  ["new URL", '\nconst a = new URL("../src/a.ts", import.meta.url);', "src/a.ts"],
  ["join", '\nconst a = join(import.meta.dir, "..", "src", name);', "src/*"],
  ["constant", '\nconst a = () => join(HERE, "../scripts/a.ts"); const HERE = import.meta.dir;', "scripts/a.ts"],
  ["__dirname", '\nconst a = join(__dirname, "../src/a.ts");', "src/a.ts"],
  ["glued", '\nconst a = import.meta.dir + "/../src/a.ts";', "*"],
  ["glued template", "\nconst a = `${import.meta.dir}/../src/a.ts`;", "*"],
  ["core", '\nimport "./core/spec.ts";', "checker/core/spec.ts"],
  ["package", '\nimport "left-pad";', "left-pad"],
  ["computed", "\nconst a = await import(name);", "*"],
])("a planted %s edge is named with file, line and target", (_, text, target) => {
  const found = violations(tree({ "checker/a.ts": text, "src/a.ts": 'import "node:fs";', "scripts/a.ts": "" }));
  expect(found).toHaveLength(1);
  expect(found[0]).toStartWith(`checker/a.ts:2 -> ${target} (`);
});

test("planted edges that are allowed pass, and so do words that only look like one", () => {
  expect(violations(tree({
    "checker/a.ts": `import type { B } from "./b.ts"; // import "../src/a.ts"
/* import "../src/a.ts" */ const text = 'import x from "../src/a.ts"', rx = /from "..\\/src/;
const c = await import(bendURL(join(dir, "bend.ts")));`,
    "checker/roundtrip.ts": 'import "./core/spec.ts";',
    "checker/a.test.ts": 'import "../src/a.ts"; import "../scripts/a.ts"; import "./core/spec.ts"; await import(name);',
    "src/a.ts": 'import "../checker/a.ts"; new URL("../package.json", import.meta.url);',
    "scripts/a.ts": 'import "../src/a.ts"; import "../checker/a.ts"; await import(name);',
  }))).toEqual([]);
});

test("a tree without files, a file without a zone and an unreadable file all fail", () => {
  expect(() => violations(tree({ "README.md": "" }))).toThrow("No source files");
  expect(() => violations(tree({ "src/a.ts": "" }))).toThrow("No module edges");
  expect(violations(tree({ "extra/a.ts": 'import "node:fs";' }))).toEqual([
    "extra/a.ts: no zone for this file", "extra/a.ts:1 -> node:fs (Unknown -> Runtime)",
  ]);
  expect(() => violations(tree({ "src/a.ts": 'import "node:fs";\nconst a = "open' }))).toThrow("src/a.ts:2: cannot read a string");
});
