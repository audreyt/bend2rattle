// not Bend: b2r's own test driver emits and mutates AnTT; Bend checks mean_probe.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { collectDefs, parseSpecFile } from "./spec_common.ts";

const engine = await compiler();
const kernel = `import Base

def pick(b: Bool, s: String) -> IO(String):
  match b:
    case True{}:
      IO.pure(String, s)
    case False{}:
      do IO<String>:
        u : Unit <- IO.print(s)
        IO.pure(String, "printed")
def probe(+a: Bool, b: Bool, +s: String) -> IO(String):
  do IO<String>:
    x : String <- pick(a, s)
    y : String <- pick(b, x)
    z : String <- pick(Bool.not(a), y)
    IO.pure(String, String.append(s, z))
`;

function fixture(source = kernel) {
  const root = mkdtempSync(join(tmpdir(), "b2r-text-joins-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const path = join(root, "kernel.bend");
  const dir = join(root, "crate");
  writeFileSync(path, source);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--kernel", path, "--crate-name", "text_joins", "--out", dir],
  { stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { path, dir };
}

// For all a,b,s, decoding run(probe,a,b,s) equals K.probe(a,b,s) with
// v => Emit{Some{v}}. This includes the print trace, not just the final text.
test("branches without a request: immediate and resumed joins have a whole-file core proof", async () => {
  const { path, dir } = fixture();
  const report = await roundtrip(engine, path, dir);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.fallback ?? []).toEqual([]);
  expect(report.checkedBy).toEqual({ pick: "core", String_append: "core", probe: "core" });
  expect(report.confirmed).toBe(report.equations);
  const proof = await new Source(engine, path).checkFile(join(dir, "roundtrip/Back.bend"));
  for (const law of ["mean_probe", "mean_pick", "mean_String_append", "def_eqs_probe_then",
    "def_eqs_probe_then_2", "def_eqs_resume_AfterUnitInText"]) {
    expect(proof.tlds[law]?.$).toBe("Def");
  }
  // Replay the same target proof against a different source. This must fail
  // even without running the reader or regenerating the proof hints.
  const different = kernel.replace("Bool.not(a)", "a");
  expect(different).not.toBe(kernel);
  writeFileSync(join(dir, "roundtrip/Original.bend"), different);
  await expect(new Source(engine, path).checkFile(join(dir, "roundtrip/Back.bend"))).rejects.toThrow(/mean_probe/);
}, 30_000);

test("a third independent flag stays outside the bounded text join proof", async () => {
  const { path, dir } = fixture(kernel.replace("+a: Bool, b: Bool", "a: Bool, b: Bool, c: Bool")
    .replace("Bool.not(a)", "c"));
  const result = await checkEffectsCore(engine, path, dir, { deferWholeFile: true });
  expect(result.errors).toEqual([]);
  expect(result.checked).toEqual([]);
  expect(result.fallback).toContainEqual({ name: "probe", reason: "branching .then IO continuation" });
}, 30_000);

test("branches without a request: reject a lost negation or reversed append in a shared continuation", async () => {
  const { path, dir } = fixture();
  const spec = join(dir, "specs/Lib.antt");
  const text = readFileSync(spec, "utf8");
  const joins = collectDefs(parseSpecFile(text)).filter(d => d.name.startsWith("probe_then"));
  for (const [pattern, replacement] of [
    [/\(not \((\w+)\)\)/, "$1"],
    [/String_append \((\w+)\) \((\w+)\)/, "String_append ($2) ($1)"],
  ] as const) {
    const rhs = joins.flatMap(d => d.eqs).find(eq => pattern.test(eq.rawR))?.rawR ?? "";
    const changed = text.replace(rhs, rhs.replace(pattern, replacement));
    expect(changed, pattern.source).not.toBe(text);
    writeFileSync(spec, changed);
    const bad = await roundtrip(engine, path, dir);
    expect(bad.outside).toEqual([]);
    expect(bad.unread.some(p => p.name === "probe" || p.reason.includes("mean_probe")), pattern.source).toBe(true);
  }
}, 30_000);
