// not Bend: b2r's Bun harness translates real kernels and supplies mutations to the Bend checker.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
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

const routed = `import Base

def route(-i: Nat, -ok: {Nat.is_lt(i, 2n) == True{} : Bool}, b: Bool, x: Bool, y: Bool) -> Bool:
  Bool.pick(Bool, b, x, y)
def probe(+b: Bool, +x: Bool, +y: Bool) -> Bool & Bool:
  (route(Zero{}, {==}, b, x, y), route(Succ{Zero{}}, {==}, b, y, x))
`;

test("two indices share a checked table, not the order of the live arguments", async () => {
  const { kernel, crate, stdout } = emit(routed, ["--read-back", "--require-core"]);
  expect(stdout).toContain("ROUNDTRIP functions=2 equations=2 confirmed=2 core=2 reader=0 outside=0 unread=0");
  const work = join(crate, "roundtrip");
  const proof = readFileSync(join(work, "Back.bend"), "utf8");
  expect(proof).toContain("law call_index_route:\n  for -e0: Nat\n  for -e1: {Nat.is_lt(e0, 2n) == True{} : Bool}");
  // Neither the reader's hints nor the AnTT equations change in these replays.
  const copy = join(work, "Forged.bend");
  for (const [from, to, failed] of [
    ["index_witness_route(), a0, a1, a2", "index_witness_route(), a0, a2, a1", /Location:\s+call_index_route\b/],
    [/(law index_witness_route:\n  \{)Nat\.is_lt\([01]n, 2n\)/, "$1Nat.is_lt(2n, 2n)", /Location:\s+index_witness_route\b/],
  ] as const) {
    const forged = proof.replace(from, to);
    expect(forged).not.toBe(proof);
    writeFileSync(copy, forged);
    await expect(new Source(engine, kernel).checkFile(copy)).rejects.toThrow(failed);
  }
});

test("repeating the first route in the second field fails the original probe equation", async () => {
  const wrong = routed.replace("b, y, x))", "b, x, y))");
  expect(wrong).not.toBe(routed);
  const { dir, crate } = emit(wrong);
  const original = join(dir, "original.bend");
  writeFileSync(original, routed);
  const report = await roundtrip(engine, original, crate);
  expect(report.outside).toEqual([]);
  expect(report.confirmed).toBe(0);
  expect(report.unread).toEqual([{ name: "probe", reason: expect.stringContaining("Bend rejected back_probe_1:") }]);
});
