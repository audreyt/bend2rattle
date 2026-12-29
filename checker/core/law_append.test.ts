// not Bend: b2r's Bun harness runs the CLI and submits changed contracts to Bend.
import { afterAll, beforeAll, expect, test } from "bun:test";
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkLawsCore } from "./laws.ts";

const engine = await compiler();
const dir = mkdtempSync(join(tmpdir(), "append-laws-"));
const kernel = join(dir, "kernel.bend");
const laws = join(dir, "LAWS.bend");
const proof = join(dir, "PROOF.bend");
const crate = join(dir, "crate");
afterAll(() => rmSync(dir, { recursive: true, force: true }));

beforeAll(async () => {
  writeFileSync(kernel, `import Base

def first(s: String) -> Bool:
  String.starts_with(s, "a")
`);
  writeFileSync(laws, `import Base
import ./kernel.bend as K

law it_begins:
  for +rest: String
  {K.first("a" ++ rest) == True{} : Bool}

law chain:
  for +x: String
  for +y: String
  {K.first("a" ++ x ++ y) == K.first(( "a" ++ x )  ++ y) : Bool}
`);
  writeFileSync(proof, `import Base
import ./LAWS.bend as L

def L.it_begins(rest): {==}
def L.chain(x, y): {==}
`);
  const proc = Bun.spawn([process.execPath, resolve(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--laws-module", "--read-back", "--require-core", "--crate-name", "gap",
    "--kernel", kernel, "--laws", laws, "--proof", proof, "--out", crate],
    { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  const [exit, out, err] = await Promise.all([proc.exited, new Response(proc.stdout).text(), new Response(proc.stderr).text()]);
  expect(exit, err).toBe(0);
  expect(out).toContain("CHECKED laws: core=2 reader=0");
}, 30_000);

// This tree prints exactly the same bytes. Only the Bend grammar can tell
// that the left subtree would have needed parentheses.
test("Bend refuses an unparenthesized left-associated ++ tree", async () => {
  const work = join(crate, "roundtrip");
  const text = readFileSync(join(work, "LawsCore.bend"), "utf8");
  const forged = text.replace(
    'BAppend{BStr{"a"}, Sp{1n}, Sp{1n}, BAppend{BVar{"x"}, Sp{1n}, Sp{1n}, BVar{"y"}}}',
    'BAppend{BAppend{BStr{"a"}, Sp{1n}, Sp{1n}, BVar{"x"}}, Sp{1n}, Sp{1n}, BVar{"y"}}',
  );
  expect(forged).not.toEqual(text);
  const path = join(work, "Forged.bend");
  writeFileSync(path, forged);
  await expect(new Source(engine, kernel, laws).checkFile(path)).rejects.toThrow(/Location:\s+reads_bend_chain\b/);
});

// first ignores the suffix. Even a change that computes the same Bool
// must fail over abstract operations, not be retried by the reader.
for (const [label, name, from, to] of [
  ["different left literal", "it_begins", "SCon 97 SNil", "SCon 98 SNil"],
  ["reversed operands", "it_begins", "String_append (SCon 97 SNil) rest", "String_append rest (SCon 97 SNil)"],
  ["dropped append", "it_begins", "String_append (SCon 97 SNil) rest", "SCon 97 SNil"],
  ["other suffix", "chain", "String_append x y", "String_append x x"],
  ["reassociated chain", "chain", "String_append (SCon 97 SNil) (String_append x y)", "String_append (String_append (SCon 97 SNil) x) y"],
] as const) {
  test(`Bend refuses ++ with ${label} in the target`, async () => {
    const copy = mkdtempSync(join(dir, "changed-"));
    cpSync(crate, copy, { recursive: true });
    const path = join(copy, "src/laws.rt");
    const honest = readFileSync(path, "utf8");
    expect(honest).toContain(from);
    writeFileSync(path, honest.replace(from, to));
    const bad = await checkLawsCore(engine, kernel, laws, copy);
    expect(bad.fallback).toEqual([]);
    expect(bad.checked).toEqual([name === "chain" ? "it_begins" : "chain"]);
    expect(bad.errors).toEqual([{ name, reason: expect.stringMatching(new RegExp(`Location:\\s+(from|to)_rattle_${name}\\b`)) }]);
  });
}
