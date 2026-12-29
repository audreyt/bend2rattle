// not Bend: b2r's own test harness emits a crate and mutates its AnTT input.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { collectDatas, parseSpecFile } from "./spec_common.ts";

const engine = await compiler();

// Three checks put two Bool-first helpers on the cycle, enough to
// distinguish the real resume target from another well-typed one.
const kernel = `import Base

def visit(b: Bool) -> IO(Bool):
  match b:
    case True{}: IO.pure(Bool, True{})
    case False{}:
      do IO<Bool>:
        IO.print("x")
        IO.pure(Bool, False{})

def walk(n: Nat, +b: Bool) -> IO(Nat):
  match n:
    case 0n: IO.pure(Nat, 0n)
    case 1n+p:
      do IO<Nat>:
        _ : Bool <- visit(b)
        _ : Bool <- visit(b)
        _ : Bool <- visit(b)
        walk(p, b)
`;

function emit(source: string) {
  const root = mkdtempSync(join(tmpdir(), "b2r-io-join-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const path = join(root, "kernel.bend");
  const dir = join(root, "crate");
  writeFileSync(path, source);
  const made = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    "--kernel", path, "--crate-name", "io_join", "--out", dir,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { path, dir, spec: join(dir, "specs/Lib.antt") };
}

test("the recursive IO join preserves the flag and predecessor for every resume", async () => {
  const { path, dir, spec } = emit(kernel);
  const honest = await roundtrip(engine, path, dir);
  expect(honest.unread).toEqual([]);
  expect(honest.outside).toEqual([]);
  expect(honest.fallback ?? []).toEqual([]);
  expect(honest.checkedBy).toEqual({ visit: "core", walk: "core" });
  expect(honest.equations).toBe(5);
  expect(honest.confirmed).toBe(honest.equations);

  const original = readFileSync(spec, "utf8");
  // Only the silent branch takes Continue. Even there the resume must
  // forward *any* flag, not reconstruct the flag seen at this call site.
  // Skipping straight to the next helper is also silent for True, but
  // would lose one print for False. The resume law must catch both.
  const resume = /(walk_then(?:_\d+)?) \(b2r_answer\)/;
  const target = resume.exec(original)?.[1];
  expect(target).toBeDefined();
  const other = target === "walk_then" ? "walk_then_2" : "walk_then";
  expect(original).toContain(`pub ${other} : Bool → ℕ → StepNat`);
  for (const [label, replacement] of [
    ["constant flag", "$1 (true)"],
    ["wrong join", `${other} (b2r_answer)`],
  ] as const) {
    const changed = original.replace(resume, replacement);
    expect(changed, label).not.toBe(original);
    writeFileSync(spec, changed);
    const bad = await checkEffectsCore(engine, path, dir);
    expect(bad.checked, label).toEqual([]);
    expect(bad.errors.some(e => e.reason.includes("join_resume_")), label).toBe(true);
  }

  // These change reachable behavior before the resume or on the other arm.
  for (const [label, from, to] of [
    ["silent to printing", "ContinueBoolInNat (true)", "ContinueBoolInNat (false)"],
    ["lost predecessor", /(AfterBoolInNat\d+ )\(\w+\)/, "$1(0)"],
    ["changed print", /(^walk_then\w* .*?SCon )\(120\)/m, "$1(121)"],
  ] as const) {
    const changed = original.replace(from, to);
    expect(changed, label).not.toBe(original);
    writeFileSync(spec, changed);
    const wrong = await checkEffectsCore(engine, path, dir);
    expect(wrong.checked, label).toEqual([]);
    expect(wrong.errors.length, label).toBeGreaterThan(0);
  }
}, 30_000);

test("ordinary branching IO helpers still fall back without a recursive join", async () => {
  const { path, dir } = emit(kernel.replace("walk(p, b)", "IO.pure(Nat, p)"));
  const result = await checkEffectsCore(engine, path, dir);
  expect(result.errors).toEqual([]);
  expect(result.checked).toEqual([]);
  expect(result.fallback.some(f => f.reason === "branching .then IO continuation")).toBe(true);
});

test("inline IO resumes preserve a whole Nat result and a low U32 delay", async () => {
  const { path, dir, spec } = emit(`import Base

def hold(n: Nat, ms: U32) -> IO(Nat):
  do IO<Nat>:
    IO.print("hold")
    IO.sleep(ms)
    IO.pure(Nat, n)
`);
  const workDir = join(dir, "proof");
  const result = await checkEffectsCore(engine, path, dir, { workDir });
  expect(result.errors).toEqual([]);
  expect(result.fallback).toEqual([]);
  expect(result.checked).toContain("hold");
  const tags = collectDatas(parseSpecFile(readFileSync(spec, "utf8"))).find(d => d.name === "AfterUnitInNat")?.ctors;
  const single = tags?.find(t => t.fields.length === 1);
  const pair = tags?.find(t => t.fields.length === 2);
  if (!single || !pair || !result.proofFile) throw new Error("missing inline resume proof or captures");
  const asked = join(workDir, "Asked.bend");
  writeFileSync(asked, readFileSync(result.proofFile, "utf8") + `
def captured_result() -> {rg_fields("${single.name}") == [Whole{}] : List<&2, Rg>}:
  {==}

def captured_result_and_delay() -> {rg_fields("${pair.name}") == [Whole{}, Low{}] : List<&2, Rg>}:
  {==}
`);
  await new Source(engine, path).checkFile(asked);

  const rust = join(dir, "src/kernel.rt");
  const original = readFileSync(rust, "utf8");
  for (const fields of ["u32, u32", "u64, u64"]) {
    const changed = original.replace(`${pair.name}(u64, u32)`, `${pair.name}(${fields})`);
    expect(changed, fields).not.toBe(original);
    writeFileSync(rust, changed);
    const bad = await checkEffectsCore(engine, path, dir);
    expect(bad.checked, fields).toEqual([]);
    expect(bad.fallback, fields).toEqual([]);
    expect(bad.errors[0]?.reason, fields).toContain("file_ranges_ok");
  }
}, 30_000);
