// not Bend: b2r's TypeScript harness generates a crate and replays its Bend meaning proof against changed targets.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { collectDefs, emitWholeFileProofs, parseSpecFile } from "./spec_common.ts";

const engine = await compiler();
const family = `import Base

def T(b: Bool) -> Data:
  match b:
    case True{}:
      Nat
    case False{}:
      Bool
`;

function translated(text: string) {
  const root = mkdtempSync(join(tmpdir(), "b2r-dependent-callback-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const crate = join(root, "crate");
  writeFileSync(kernel, text);
  const made = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    "--kernel", kernel, "--crate-name", "dependent_callback", "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { kernel, crate };
}

// For every f and b the actual request and resume must yield enc_T(b, K.probe(f, b)).
test("dependent callback preserves the requested index and the entire reply", async () => {
  const { kernel, crate } = translated(family + `def probe(f: @b: Bool -> T(b), b: Bool) -> T(b):
  f(b)
`);
  const report = await roundtrip(engine, kernel, crate);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.fallback ?? []).toEqual([]);
  expect(report.checkedBy).toEqual({ probe: "core" });
  expect(report.equations).toBe(1);
  expect(report.confirmed).toBe(report.equations);

  const dir = join(crate, "roundtrip");
  const proof = readFileSync(join(dir, "Back.bend"), "utf8");
  expect(proof).toContain("law mean_probe:");
  expect(proof).toContain("law sig_match_resume_AfterTInT:");
  expect(proof).toContain("law def_eqs_resume_AfterTInT:");
  const replay = async (changed: string) => {
    expect(changed).not.toBe(proof);
    const file = join(dir, "Wrong.bend");
    writeFileSync(file, changed);
    await expect(new Source(engine, kernel).checkFile(file)).rejects.toThrow(/mean_probe/);
  };
  // Keep the decoder well typed but consistently use the wrong index at False.
  await replay(proof.replace("enc_T(a0, cb(a0))", "enc_T(True{}, cb(True{}))"));

  const path = join(crate, "specs/Lib.antt");
  const spec = readFileSync(path, "utf8");
  const refs = new Set(collectDefs(parseSpecFile(spec)).map((d) => d.name)
    .filter((name) => proof.includes(`def d_${name}()`)));
  const syntax = (text: string) => emitWholeFileProofs(parseSpecFile(text), text, refs).join("\n");
  const original = syntax(spec);
  expect(proof).toContain(original);
  for (const changed of [
    spec.replace(/(Call\w+ \(\w+\) )\(\w+\)/, "$1(false)"),
    spec.replace(/EmitT \(\w+\)/, "EmitT ((TNat (0)))"),
  ]) {
    expect(changed).not.toBe(spec);
    writeFileSync(path, changed);
    const bad = await checkEffectsCore(engine, kernel, crate);
    expect(bad.errors.length).toBeGreaterThan(0);
    expect(bad.checked).toEqual([]);
    // Discovery can reject early. Independently rerender the on-disk equations
    // and file text together, leaving the decoder and source theorem unchanged.
    await replay(proof.replace(original, () => syntax(readFileSync(path, "utf8"))));
  }
}, 30_000);

test("the callback binder can differ from the result index with the family reversed", async () => {
  const { kernel, crate } = translated(`import Base

def Payload(key: Bool) -> Data:
  match key:
    case True{}: Bool
    case False{}: Nat
def relay(g: @i: Bool -> Payload(i), flag: Bool) -> Payload(flag):
  g(flag)
`);
  const core = await checkEffectsCore(engine, kernel, crate);
  expect(core.errors).toEqual([]);
  expect(core.fallback).toEqual([]);
  expect(core.outside).toEqual([]);
  expect(core.wholeFileChecked).toBe(true);
  expect(core.checked).toEqual(expect.arrayContaining(["relay", "resume_AfterPayloadInPayload"]));
});

test("an index from the second callback argument still needs the reader", async () => {
  const { kernel, crate } = translated(family + `def probe(g: Bool -> @i: Bool -> T(i), other: Bool, flag: Bool) -> T(flag):
  g(other, flag)
`);
  const core = await checkEffectsCore(engine, kernel, crate);
  expect(core.errors).toEqual([]);
  expect(core.outside).toEqual([]);
  expect(core.checked).toEqual([]);
  expect(core.fallback).toContainEqual({ name: "probe", reason: "dependent return type (K.T(flag)) in probe" });
});
