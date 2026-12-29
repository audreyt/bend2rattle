// not Bend: b2r's own CLI and independent proof replay harness.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";

// The same More field carries either the next link or the Nat itself.
// For every t, size(More{t}) = 1 + size(t); for every n, value(More{n}) = n.
const source = `import Base

type Chain<-b: Bool> is Data:
  End{}
  More{next: Cell(b)}
def Cell(b: Bool) -> Data:
  match b:
    case False{}:
      Nat
    case True{}:
      Chain<True{}>
def size(c: Chain<True{}>) -> Nat:
  match c:
    case End{}:
      0n
    case More{next}:
      1n+size(next)
def value(c: Chain<False{}>) -> Nat:
  match c:
    case End{}:
      0n
    case More{x}:
      x
def probe(n: Nat) -> Nat:
  Nat.max(size(More{More{End{}}}), value(More{n}))
`;

function translate(candidate: string, strict: boolean) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-cycle-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "kernel.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, candidate);
  const result = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    ...(strict ? ["--read-back", "--require-core"] : []), "--kernel", kernel, "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  return { kernel, crate, stdout: result.stdout.toString() };
}

test("one recursive field, both closed indices: core proves both consumers and their caller", () => {
  const { stdout } = translate(source, true);
  expect(stdout).toContain("ROUNDTRIP functions=3 equations=5 confirmed=5 core=3 reader=0 outside=0 unread=0");
});

test("changing names and reversing the order of the two consumers keeps both readings", () => {
  const i = source.indexOf("def size"), j = source.indexOf("def value"), k = source.indexOf("def probe");
  const swapped = source.slice(0, i) + source.slice(j, k) + source.slice(i, j) + source.slice(k);
  const { stdout } = translate(swapped.replaceAll("Chain", "Spine").replaceAll("Cell", "Payload"), true);
  expect(stdout).toContain("core=3 reader=0 outside=0 unread=0");
});

for (const [from, to] of [
  ["1n+size(next)", "2n+size(next)"],
  ["case More{x}:\n      x", "case More{x}:\n      0n"],
  ["value(More{n})", "value(End{})"],
] as const) {
  test(`reject a complete changed translation: ${to}`, async () => {
    const changed = source.replace(from, to);
    expect(changed).not.toBe(source);
    const { kernel, crate } = translate(changed, false);
    writeFileSync(kernel, source);
    const report = await roundtrip(await compiler(), kernel, crate);
    expect(report.unread.length).toBeGreaterThan(0);
    expect(report.confirmed).toBe(0);
  });
}

test("a changed out-of-image placeholder must not satisfy the full mirror equation", async () => {
  const { kernel, crate } = translate(source, false);
  const path = join(crate, "specs/Lib.antt");
  const spec = readFileSync(path, "utf8");
  const changed = spec.replace(/^(size .*CellNat.*? = .*?)\b0\b/m, "$1(2)");
  expect(changed).not.toBe(spec);
  writeFileSync(path, changed);
  const report = await roundtrip(await compiler(), kernel, crate);
  expect(report.unread.length).toBeGreaterThan(0);
  expect(report.confirmed).toBe(0);
});
