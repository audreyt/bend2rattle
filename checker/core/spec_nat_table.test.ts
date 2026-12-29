// not Bend: b2r's CLI and independent read-back regression harness.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";

// Law: run(lookup, n) returns the source row for each hit and n itself
// for every n = 130 + tail. Cross both cuts, including the two-row suffix.
const table = (rows: number) => `import Base

def lookup(n: Nat) -> Nat:
  match n:
${Array.from({ length: rows }, (_, i) => `    case ${i}n: ${1000 + i}n`).join("\n")}
    case rest: rest
`;
const source = table(130);

function emit(candidate: string, flags: readonly string[]) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-nat-table-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "kernel.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, candidate);
  const result = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural", ...flags,
    "--kernel", kernel, "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 25_000 });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  return { dir, kernel, crate, stdout: result.stdout.toString() };
}

test("strict core covers both Nat table continuations and the open default", () => {
  const { stdout } = emit(source, ["--read-back", "--require-core"]);
  expect(stdout).toContain("ROUNDTRIP functions=1 equations=131 confirmed=131 core=1 reader=0 outside=0 unread=0");
}, 30_000);

test("Bend rejects a forged private suffix even with every reader equation intact", async () => {
  // 101 rows is the first split. Leave the original source and d_* trees alone.
  const { kernel, crate } = emit(table(101), ["--read-back", "--require-core"]);
  const file = join(crate, "roundtrip/Back.bend");
  const proof = readFileSync(file, "utf8");
  const altered = proof.replace("Nat.is_eq(x, 64n), 1064n,", "Nat.is_eq(x, 64n), 1063n,");
  expect(altered).not.toBe(proof);
  const forged = join(crate, "roundtrip/Forged.bend");
  writeFileSync(forged, altered);
  await expect(new Source(await compiler(), kernel).checkFile(forged)).rejects.toThrow(/mean_lit_/);
}, 30_000);

for (const [label, from, to, row] of [
  ["previous segment's last value at the second cut", "128n: 1128n", "128n: 1127n", 129],
  ["constant default that agrees only on the first miss", "case rest: rest", "case rest: 130n", 131],
] as const) {
  test(`read-back rejects a segmented Nat table with ${label}`, async () => {
    const changed = source.replace(from, to);
    expect(changed).not.toBe(source);
    const { dir, crate } = emit(changed, []);
    const original = join(dir, "original.bend");
    writeFileSync(original, source);
    const report = await roundtrip(await compiler(), original, crate);
    expect(report.unread).toContainEqual({
      name: "lookup", reason: expect.stringContaining(`Bend rejected literal case ${row}:`),
    });
    expect(report.confirmed).toBe(0);
  }, 30_000);
}
