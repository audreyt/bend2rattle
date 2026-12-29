// not Bend: b2r's Bun harness drives the strict CLI and mutates the target and proof separately.
import { expect, test } from "bun:test";
import { existsSync, mkdtempDisposableSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkLawsCore } from "./laws.ts";

const kernelText = `import Base

def dot(rest: String) -> String:
  SCon{Chr{46}, rest}

def keep(c: Char) -> Char:
  c

def line() -> Char:
  Chr{10}
`;

const claims = String.raw`import Base
import ./kernel.bend as K

law period:
  for rest: String
  {K.dot(rest) == SCon{'.', rest} : String}
def period(rest): {==}

law astral:
  {K.keep('🦀') == '\u{1F980}' : Char}
def astral(): {==}

law newline:
  {K.line() == '\n' : Char}
def newline(): {==}
`;

function emit(dir: string, text: string) {
  const kernel = join(dir, "kernel.bend"), laws = join(dir, "LAWS.bend"), crate = join(dir, "crate");
  writeFileSync(kernel, kernelText);
  writeFileSync(laws, text);
  const result = Bun.spawnSync([
    process.execPath, resolve(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--read-back", "--require-core", "--crate-name", "gap",
    "--kernel", kernel, "--laws-module", "--laws", laws, "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  return { kernel, laws, crate, result };
}

test("strict character laws bind the exact source escape and target code point, even for another true equation", async () => {
  using scratch = mkdtempDisposableSync(join(tmpdir(), "chars-honest-"));
  const { kernel, laws, crate, result } = emit(scratch.path, claims);
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  expect(result.stdout.toString()).toContain("CHECKED laws: core=3 reader=0");

  const engine = await compiler();
  const dir = join(crate, "roundtrip");
  const proof = readFileSync(join(dir, "LawsCore.bend"), "utf8");
  // Keep the spelling unchanged but give the tree a tab for a newline.
  const forged = proof.replace(String.raw`BChar{"\\n", '\n'}`, String.raw`BChar{"\\n", '\t'}`);
  expect(forged).not.toBe(proof);
  const path = join(dir, "Forged.bend");
  writeFileSync(path, forged);
  await expect(new Source(engine, kernel, laws).checkFile(path)).rejects.toThrow(/reads_bend_newline/);

  const target = join(crate, "src/laws.rt");
  const original = readFileSync(target, "utf8");
  for (const [name, from, to] of [
    ["period", "SCon 46 rest", "SCon 47 rest"],
    ["astral", "keep 129408 ≡ 129408", "keep 129409 ≡ 129409"],
    ["newline", "line ≡ 10", "line ≡ 9"],
  ] as const) {
    const changed = original.replace(from, to);
    expect(changed, name).not.toBe(original);
    writeFileSync(target, changed);
    const report = await checkLawsCore(engine, kernel, laws, crate);
    expect(report.fallback).toEqual([]);
    expect(report.errors).toEqual([
      { name, reason: expect.stringMatching(new RegExp(`Location:\\s+(from|to)_rattle_${name}\\b`)) },
    ]);
    expect(report.checked).not.toContain(name);
  }
});

for (const [name, honest, falseValue] of [
  ["astral", String.raw`'\u{1F980}'`, String.raw`'\u{1F981}'`],
  ["newline", String.raw`'\n'`, String.raw`'\t'`],
] as const) {
  test(`strict CLI rejects a false ${name} source proof before emitting`, () => {
    using scratch = mkdtempDisposableSync(join(tmpdir(), "chars-false-"));
    const { crate, result } = emit(scratch.path, claims.replace(honest, falseValue));
    expect(result.exitCode).toBe(1);
    expect(result.stderr.toString()).toMatch(new RegExp(`Bend checker rejected input:[\\s\\S]*${name}`));
    expect(existsSync(crate)).toBe(false);
  });
}
