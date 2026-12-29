// not Bend: the Bun harness drives strict read-back and changes only the generated evidence or target.
import { expect, test } from "bun:test";
import { mkdtempDisposableSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkLawsCore } from "./laws.ts";

test("escaped text binds the source spelling and the target sequence of code points", async () => {
  using scratch = mkdtempDisposableSync(join(tmpdir(), "laws-text-"));
  const kernel = join(scratch.path, "kernel.bend");
  const laws = join(scratch.path, "LAWS.bend");
  const crate = join(scratch.path, "crate");
  // Keep Unicode as text. In a raw template Bun can spell 頁 as \u9801,
  // which is neither the printed Bend token nor a valid Bend escape.
  const tabRow = '"頁\\n🦀\\t尾"';
  const spaceRow = '"頁\\n🦀 尾"';
  writeFileSync(laws, `import Base
import ./kernel.bend as K

law exact_row:
  {K.matches_row(${tabRow}) == True{} : Bool}
def exact_row(): {==}

law different_row:
  {K.matches_row(${spaceRow}) == False{} : Bool}
def different_row(): {==}
`);
  writeFileSync(kernel, String.raw`import Base

def matches_row(s: String) -> Bool:
  String.eq(s, "\u{9801}\n\u{1f980}\t\u{5C3E}")
`);
  const result = Bun.spawnSync([
    process.execPath, resolve(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--laws-module", "--read-back", "--require-core", "--crate-name", "gap",
    "--kernel", kernel, "--laws", laws, "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  expect(result.stdout.toString()).toContain("CHECKED laws: core=2 reader=0");

  const engine = await compiler();
  const dir = join(crate, "roundtrip");
  const proof = readFileSync(join(dir, "LawsCore.bend"), "utf8");
  // The tree still prints the original source, but its proposed value has a space.
  const spelling = JSON.stringify(tabRow);
  const forged = proof.replace(
    `BQuoted{${spelling}, ${tabRow}}`,
    `BQuoted{${spelling}, ${spaceRow}}`,
  );
  expect(forged).not.toBe(proof);
  const path = join(dir, "Forged.bend");
  writeFileSync(path, forged);
  await expect(new Source(engine, kernel, laws).checkFile(path)).rejects.toThrow(/Location:\s+reads_bend_exact_row\b/);

  // Both literals are real imported Text constants. Use the second argument
  // in the first claim without changing the expected Bool or either definition.
  const target = join(crate, "src/laws.rt");
  const text = readFileSync(target, "utf8");
  const tab = /matches_row (lit_\w+) ≡ true/.exec(text)?.[1];
  const space = /matches_row (lit_\w+) ≡ false/.exec(text)?.[1];
  if (!tab || !space || tab === space) throw new Error(`expected distinct row literals in ${text}`);
  const changed = text.replace(`matches_row ${tab} ≡ true`, `matches_row ${space} ≡ true`);
  expect(changed).not.toBe(text);
  writeFileSync(target, changed);
  const report = await checkLawsCore(engine, kernel, laws, crate);
  expect(report.fallback).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.checked).toEqual(["different_row"]);
  expect(report.errors).toEqual([{
    name: "exact_row", reason: expect.stringMatching(/Location:\s+(from|to)_rattle_exact_row\b/),
  }]);
}, 30_000);
