// not Bend: b2r integration harness emits a real crate and replays target and proof mutations in Bend.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { emitWholeFileProofs, parseExprTree, parseSpecFile, renderTree } from "./spec_common.ts";

const engine = await compiler();
const prefix = `import Base

def inspect(answer: Result<&1, &1, U32 & String, File>) -> IO(Nat):
  match answer:
    case Done{file}:
      do IO<Nat>:
        u : Unit <- File.close(file)
        IO.pure(Nat, 1n)
    case Fail{err}:
      (code, message) = err
      do IO<Nat>:
        u : Unit <- IO.print(message)
        IO.pure(Nat, 0n)
def score(+path: String) -> IO(Nat):
  do IO<Nat>:
    answer : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    a : Nat <- inspect(answer)
    answer : Result<&1, &1, U32 & String, File> <- File.open(path, "w")
    b : Nat <- inspect(answer)
`;
const three = prefix + `    answer : Result<&1, &1, U32 & String, File> <- File.open(path, "a")
    c : Nat <- inspect(answer)
    IO.pure(Nat, (a + b * 2n + c * 4n : Nat))
`;

function fixture(text: string) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-file-rows-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "kernel.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, text);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--kernel", kernel, "--crate-name", "file_rows", "--out", crate],
  { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { kernel, crate, workDir: join(dir, "work") };
}

const resume = "resume_AfterResultPairU32TextFileInNat";
async function honest() {
  const { kernel, crate, workDir } = fixture(three);
  const result = await checkEffectsCore(engine, kernel, crate, { workDir });
  expect(result.errors).toEqual([]);
  expect(result.fallback).toEqual([]);
  expect(result.outside).toEqual([]);
  expect(result.wholeFileChecked).toBe(true);
  expect(result.equations).toBe(30);
  expect(result.checked).toEqual(expect.arrayContaining([
    "inspect", "score", "score_then", "score_then_2", resume, "resume_AfterUnitInNat",
  ]));
  const proof = readFileSync(join(workDir, "EffectsCore.bend"), "utf8");
  const replay = async (text: string) => {
    const path = join(workDir, "Replay.bend");
    writeFileSync(path, text);
    await new Source(engine, kernel).checkFile(path);
  };
  return { kernel, crate, proof, replay };
}

test("file checks keep the mode, weighted results, error print and actual file", async () => {
  const { kernel, crate, proof, replay } = await honest();
  for (const name of ["mean_score", "mean_inspect", "file_handle_opaque"]) expect(proof).toContain(`law ${name}:`);
  expect(proof.match(new RegExp(`^law mean_${resume}_`, "gm"))).toHaveLength(3);
  const path = join(crate, "specs/Lib.antt");
  const spec = readFileSync(path, "utf8");
  for (const [label, changed, location] of [
    ["truncate instead of append", spec.replace("SCon (97)", "SCon (119)"), /back_score_/],
    ["wrong second weight", spec.replaceAll(") * (2)", ") * (3)"), /back_score_/],
    ["empty error", spec.replace(/\bIOPrintNat \(\w+\)/, "IOPrintNat (SNil)"), /back_inspect_/],
    ["close resumes as failure", spec.replace("(AfterUnitInNat6 (", "(AfterUnitInNat7 ("), /back_score_/],
    // Only the guard asks about a product by 3. The corresponding arm still multiplies by 2.
    ["unrelated guard product", spec.replace(/^(resume_AfterUnitInNat_fits .*?\* )\(2\)/m, "$1(3)"), /file_guards_ok/],
  ] as const) {
    expect(changed, label).not.toBe(spec);
    writeFileSync(path, changed);
    const bad = await checkEffectsCore(engine, kernel, crate);
    expect(bad.checked, label).toEqual([]);
    expect(bad.errors.map(e => e.reason).join("\n"), label).toMatch(location);
  }

  // A guessed index can agree with the mirror and still not be the reply.
  // Replay the changed file's own AST *and* text even if the reader stops first.
  const forged = spec.replace(/\bFileCloseNat \(\w+\)/, "FileCloseNat ((FileHandle (0)))");
  expect(forged).not.toBe(spec);
  writeFileSync(path, forged);
  const bad = await checkEffectsCore(engine, kernel, crate);
  expect(bad.errors.length).toBeGreaterThan(0);
  expect(bad.checked).toEqual([]);
  const refs = new Set([...proof.matchAll(/^def d_(\w+)\(\) -> List<&2, Eq>:/gm)].map(m => m[1]!));
  const syntax = (text: string) => emitWholeFileProofs(parseSpecFile(text), text, refs).join("\n");
  const changed = proof.replace(syntax(spec), () => syntax(readFileSync(path, "utf8")));
  expect(changed).not.toBe(proof);
  await expect(replay(changed)).rejects.toThrow(/file_handle_opaque/);
}, 30_000);

// Ask the generated table, not the handler (which only returns 0 or 1).
function rangeLaw(name: string, term: string, fits: boolean) {
  return `\ndef ${name}() -> {Maybe.is_some(&2, Rg, rg_term(${renderTree(parseExprTree(term))}, [], [])) == ${fits ? "True" : "False"}{} : Bool}:\n  {==}\n`;
}

test("file continuations prove the reply bridge, saved scores and their widths independently", async () => {
  const { proof, replay } = await honest();
  await replay(proof +
    rangeLaw("score_range", "(AfterResultPairU32TextFileInNat1 (SNil) (4294967296))", true) +
    rangeLaw("max_error_code", "(TupleU32Text (4294967295) (SNil))", true) +
    rangeLaw("error_range", "(TupleU32Text (4294967296) (SNil))", false));
  const narrow = proof.replaceAll("Rgs{[Free{}, Whole{}], [Free{}, Whole{}], Free{}}",
    "Rgs{[Free{}, Low{}], [Free{}, Low{}], Free{}}");
  const both = narrow.replaceAll("Rgs{[Free{}, Whole{}], [], Free{}}", "Rgs{[Free{}, Low{}], [], Free{}}");
  expect(both).not.toBe(narrow);
  const atResume = /mean_resume_AfterResultPairU32TextFileInNat_/;
  for (const [label, changed, location] of [
    ["message", proof.replace("enc_PairU32Text(Tuple{code, msg})", 'enc_PairU32Text(Tuple{code, ""})'), atResume],
    ["slot", proof.replace("M_FileHandle{0n}}}, Some{f}", "M_FileHandle{1n}}}, Some{f}"), atResume],
    ["weight", proof.replaceAll("Nat.mul(score1, 2n)", "Nat.mul(score1, 3n)"), atResume],
    ["narrow receiver", narrow, /file_ranges_ok/],
    ["narrow sender too", both, /kernel_fits/],
  ] as const) {
    expect(changed, label).not.toBe(proof);
    await expect(replay(changed), label).rejects.toThrow(location);
  }
}, 30_000);

test("two opens use a different order and weight with no reader fallback", async () => {
  const { kernel, crate } = fixture(prefix + "    IO.pure(Nat, (b + a * 7n : Nat))\n");
  const report = await roundtrip(engine, kernel, crate);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.fallback ?? []).toEqual([]);
  expect(report.checkedBy).toEqual({ inspect: "core", score: "core" });
  expect(report.confirmed).toBe(report.equations);
}, 30_000);
