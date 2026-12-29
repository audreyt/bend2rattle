// not Bend: b2r's integration harness generates a crate and replays it against the original book.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";

const source = `import Base

def Tree(d: Nat) -> Data:
  match d:
    case 0n:
      Nat
    case 1n+p:
      Sigma<&2, &2, Tree(p), _ => Tree(p)>
def gen(d: Nat, +i: Nat) -> Tree(d):
  match d:
    case 0n:
      i
    case 1n++p:
      (gen(p, 1n+Nat.double(i)), gen(p, Nat.double(i)))
def count(d: Nat, +i: Nat, t: Tree(d)) -> Nat:
  match d:
    case 0n:
      Bool.pick(Nat, Cmp.is_eq(Nat.cmp(t, i)), 1n, 0n)
    case 1n++p:
      (x, y) = t
      Nat.add(count(p, i, x), count(p, i, y))
def probe(+n: Nat, i: Nat) -> Nat:
  count(3n, i, gen(3n, n))
`;

function translate(candidate: string, strict: boolean) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-binary-tree-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "kernel.bend");
  const input = join(dir, "candidate.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, source);
  writeFileSync(input, candidate);
  const result = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    ...(strict ? ["--read-back", "--require-core"] : []), "--kernel", input, "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  return { kernel, crate, stdout: result.stdout.toString() };
}

test("p688 proves the open producer and consumer as well as the depth-three client", () => {
  const { stdout } = translate(source, true);
  expect(stdout).toContain("ROUNDTRIP functions=4 equations=8 confirmed=8 core=4 reader=0 outside=0 unread=0");
});

for (const [name, from, to] of [
  // Reordering preserves the client's count. The ordered result of gen must still be checked.
  ["gen", "gen(p, 1n+Nat.double(i)), gen(p, Nat.double(i))", "gen(p, Nat.double(i)), gen(p, 1n+Nat.double(i))"],
  ["count", "(x, y) = t\n      Nat.add(count(p, i, x), count(p, i, y))",
    "match t:\n        case Tuple{+x, _}: Nat.add(count(p, i, x), count(p, i, x))"],
] as const) {
  test(`p688 rejects a translated ${name} that loses the two distinct child positions`, async () => {
    const candidate = source.replace(from, to);
    expect(candidate).not.toBe(source);
    const { kernel, crate } = translate(candidate, false);
    const report = await roundtrip(await compiler(), kernel, crate);
    expect(report.unread).toContainEqual({ name, reason: expect.stringMatching(new RegExp(`Bend rejected back_${name}_`)) });
    expect(report.confirmed).toBe(0);
  });
}

test("p688 checks the target count equation even for a leaf at positive depth", async () => {
  const { kernel, crate } = translate(source, false);
  const path = join(crate, "specs/Lib.antt");
  const original = readFileSync(path, "utf8");
  const changed = original.replace(/^(count \(suc \w+\) \w+ \(TreeNat \w+\) = )0$/m, "$1(1)");
  expect(changed).not.toBe(original);
  writeFileSync(path, changed);
  const report = await roundtrip(await compiler(), kernel, crate);
  expect(report.unread).toContainEqual({ name: "core", reason: expect.stringMatching(/total_count/) });
  expect(report.confirmed).toBe(0);
});

const leftGuard = "count_fits (b2r_local1) (i) (b2r_local2)";
const rightGuard = "count_fits (b2r_local1) (i) (b2r_local3)";
for (const [missing, from, to] of [
  ["right", rightGuard, leftGuard],
  ["left", leftGuard, rightGuard],
] as const) {
  test(`p688 rejects skipping the ${missing} child guard while still counting both children`, async () => {
    const { kernel, crate } = translate(source, false);
    const path = join(crate, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    const changed = original.replace(from, to);
    expect(changed).not.toBe(original);
    writeFileSync(path, changed);
    const report = await roundtrip(await compiler(), kernel, crate);
    expect(report.unread).toContainEqual({ name: "core", reason: expect.stringMatching(/tree_guard_count_fits/) });
    expect(report.confirmed).toBe(0);
  });
}
