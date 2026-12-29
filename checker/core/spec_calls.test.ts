// not Bend: b2r's Bun harness translates real kernels and supplies mutations to the Bend checker.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkSpecCore } from "./spec.ts";

const engine = await compiler();
const head = `import Base

def probe(m: Nat, n: Nat) -> Nat:
  match m n:
    case 0n x:
      x
`;

const rebuilt = head + `    case 1n 0n:
      probe(0n, 2n)
    case 1n 1n+q:
      probe(1n, q)
    case 2n+p x:
      probe(1n+p, x)
`;
const prefix = head + `    case 1n+p 0n:
      probe(p, 1n)
    case 1n+p 1n+q:
      a = {1n+p : Nat}
      probe(a, q)
`;

function emit(source: string, flags: readonly string[] = []) {
  const dir = mkdtempSync(join(tmpdir(), "predecessor-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "kernel.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, source);
  const result = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural", ...flags,
    "--crate-name", "gap", "--kernel", kernel, "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 20_000 });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  return { dir, kernel, crate, stdout: result.stdout.toString() };
}

for (const [name, source, equations, reset, wrong] of [
  ["rebuilt predecessor", rebuilt, 4, "probe(0n, 2n)", "probe(0n, 3n)"],
  ["let-bound prefix", prefix, 3, "probe(p, 1n)", "probe(p, 2n)"],
] as const) {
  test(`strict read-back proves every equation of ${name}`, () => {
    const { stdout } = emit(source, ["--read-back", "--require-core"]);
    expect(stdout).toContain(`ROUNDTRIP functions=1 equations=${equations} confirmed=${equations} core=1 reader=0 outside=0 unread=0`);
  });

  test(`${name} rejects a consistent translation of the wrong reset`, async () => {
    const { dir, crate } = emit(source.replace(reset, wrong));
    const original = join(dir, "original.bend");
    writeFileSync(original, source);
    const report = await roundtrip(engine, original, crate);
    expect(report.unread).toContainEqual({ name: "probe", reason: expect.stringMatching(/Bend rejected back_probe_/) });
    expect(report.confirmed).toBe(0);
  });
}

for (const [name, source, from, to] of [
  ["skipped predecessor", rebuilt, "(probe-calls ((suc b2r_local2)) (n))", "(probe-calls (b2r_local2) (n))"],
  ["lost invocation", prefix, "((1) + (0))", "((0) + (0))"],
  ["wrong let operand", prefix, "((b2r_local0) + (1))", "((b2r_local1) + (1))"],
] as const) {
  test(`Bend rejects a count-only mutation: ${name}`, async () => {
    const { kernel, crate } = emit(source);
    const path = join(crate, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    const changed = spec.split("\n").map(line =>
      line.startsWith("probe-calls ") ? line.replace(from, to) : line).join("\n");
    expect(changed).not.toBe(spec);
    writeFileSync(path, changed);
    const result = await checkSpecCore(engine, kernel, crate);
    expect(result.errors).toContainEqual({ name: "core", reason: expect.stringMatching(/count_probe/) });
    expect(result.checked).toEqual([]);
  });
}

test("a matching helper cannot justify a dead sum different from the live successor", async () => {
  const { kernel, crate } = emit(prefix);
  const path = join(crate, "specs/Lib.antt");
  const spec = readFileSync(path, "utf8");
  const changed = spec.replaceAll("let b2r_local2 : ℕ = ((b2r_local0) + (1))", "let b2r_local2 : ℕ = ((b2r_local0) + (2))");
  expect(changed).not.toBe(spec);
  writeFileSync(path, changed);
  const result = await checkSpecCore(engine, kernel, crate);
  expect(result.errors).toContainEqual({ name: "core", reason: expect.stringMatching(/count_probe/) });
});
