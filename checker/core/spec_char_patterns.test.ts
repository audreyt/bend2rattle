// not Bend: b2r CLI integration test; Bend checks the generated laws.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const squash = `import Base

def squash(s: String, seen: String, spaced: Bool) -> String:
  match s spaced:
    case SNil{} _:
      seen
    case SCon{' ', t} False{}:
      squash(t, SCon{' ', seen}, True{})
    case SCon{' ', t} True{}:
      squash(t, seen, True{})
    case SCon{h, t} _:
      squash(t, SCon{h, seen}, False{})
`;

function run(script: string, args: readonly string[]) {
  return Bun.spawnSync([process.execPath, join(import.meta.dir, "../..", script), ...args], {
    env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 25_000,
  });
}

function emit(source: string, flags: readonly string[]) {
  const dir = mkdtempSync(join(tmpdir(), "patterns-char-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "kernel.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, source);
  const result = run("src/cli.ts", ["--structural", ...flags, "--kernel", kernel, "--out", crate]);
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  return { dir, crate, stdout: result.stdout.toString() };
}

test("one character and two states retain all 67 core equations in a bounded proof", () => {
  const { crate, stdout } = emit(squash, ["--read-back", "--require-core"]);
  expect(stdout).toContain("ROUNDTRIP functions=1 equations=67 confirmed=67 core=1 reader=0 outside=0 unread=0");
  // Standalone proof, including the fixed checker. Replaying the whole
  // conditional and recursive call for each differing bit cost 563 kB.
  expect(readFileSync(join(crate, "roundtrip/Back.bend")).length).toBeLessThan(350_000);
}, 30_000);

for (const [branch, from, to] of [
  ["repeated space", "squash(t, seen, True{})", "squash(t, SCon{' ', seen}, True{})"],
  ["non-space", "SCon{h, seen}, False{}", "SCon{h, seen}, True{}"],
] as const) {
  test(`read-back rejects a changed ${branch} branch in a well-formed crate`, () => {
    const { dir, crate } = emit(squash.replace(from, to), []);
    const kernel = join(dir, "original.bend");
    writeFileSync(kernel, squash);
    const result = run("checker/roundtrip.ts", ["--kernel", kernel, "--out", crate]);
    expect(result.exitCode).toBe(1);
    expect(result.stderr.toString()).toMatch(/UNREAD squash: Bend rejected literal case/);
    expect(result.stdout.toString()).toContain("confirmed=0");
  }, 30_000);
}
