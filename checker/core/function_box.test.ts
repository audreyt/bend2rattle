// not Bend: b2r's own TypeScript harness for translating and mutating a crate.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkEffectsCore } from "./effects_core.ts";

const successor = `
law boxed_successor:
  for +n: Nat
  {run(d_probe(), "probe", [Ok{Num{}, n}]) == Ok{Num{}, 1n+n} : Val}
def boxed_successor(n):
  mean_probe(n)
`;

const boxedIdentity = `
law boxed_identity:
  for +n: Nat
  {run(d_unchanged(), "unchanged", [Ok{Num{}, n}]) == Ok{Num{}, n} : Val}
def boxed_identity(n):
  mean_unchanged(n)
`;

const input = `import Base

type Ty is Type:
  Ty{A: Type}
def get(t: Ty) -> Type:
  Ty{A} = t
  A
type Hold<t: Ty> is Type:
  Hold{v: get(t)}
def make() -> Hold<Ty{Nat -> Nat}>:
  Hold{x => 1n+x}
def call(a: Hold<Ty{Nat}>, b: Hold<Ty{Nat -> Nat}>) -> Nat:
  Hold{x} = a
  Hold{f} = b
  f(x)
def probe(n: Nat) -> Nat:
  call(Hold{n}, make())
`;

function translate(source: string) {
  const root = mkdtempSync(join(tmpdir(), "b2r-funbox-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const crate = join(root, "crate");
  const workDir = join(root, "proof");
  writeFileSync(kernel, source);
  const made = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    "--kernel", kernel, "--crate-name", "funbox", "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { kernel, crate, workDir, path: join(crate, "specs/Lib.antt") };
}

const engine = await compiler();

test("a function in a type box: prove successor through both specializations and the guarded dispatch", async () => {
  const { kernel, crate, workDir, path } = translate(input);
  const honest = await checkEffectsCore(engine, kernel, crate, { workDir });
  expect(honest.errors).toEqual([]);
  expect(honest.fallback).toEqual([]);
  expect(honest.outside).toEqual([]);
  expect(honest.wholeFileChecked).toBe(true);
  expect(honest.checked).toEqual(expect.arrayContaining([
    "make", "call", "probe", "apply_FnNatToNat", "apply_FnNatToNat_fits", "call_fits", "probe_fits",
  ]));
  if (!honest.proofFile) throw new Error("missing successor proof");
  const proof = readFileSync(honest.proofFile, "utf8");
  const law = join(workDir, "Successor.bend");
  writeFileSync(law, proof + successor);
  await new Source(engine, kernel).checkFile(law);

  // Change only the evaluator's entry. Neither the printed tree nor the
  // source equation reader can see this; the table-to-run law must see it.
  const forged = proof.replace(/(def f_make\([^\n]+\n  match xs:\n    case Nil\{\}: )Ok\{[^\n]+/, "$1Bad{}");
  expect(forged).not.toBe(proof);
  const forgedPath = join(workDir, "Forged.bend");
  writeFileSync(forgedPath, forged);
  await expect(new Source(engine, kernel).checkFile(forgedPath)).rejects.toThrow(/table_make/);

  const spec = readFileSync(path, "utf8");
  for (const [label, changed, reason] of [
    ["change both the callback and its bound", spec.replaceAll("+ (1)", "+ (2)"), /back_make/],
    ["pass zero instead of the argument", spec.replace(/(probe n = .+?)\(n\)/, "$1(0)"), /back_probe/],
    ["guard the wrong box", spec.replace(/(probe_fits n = .+?)\(n\)/, "$1(0)"), /file_guards_ok/],
  ] as const) {
    expect(changed, label).not.toBe(spec);
    writeFileSync(path, changed);
    const bad = await checkEffectsCore(engine, kernel, crate);
    expect(bad.checked, label).toEqual([]);
    expect(bad.fallback, label).toEqual([]);
    expect(bad.errors.map(e => e.reason).join("\n"), label).toMatch(reason);
  }
}, 30_000);

test("two local closures in the same box cannot exchange tags", async () => {
  const { kernel, crate, workDir, path } = translate(input + `
def keep() -> Hold<Ty{Nat -> Nat}>:
  Hold{x => x}
def unchanged(n: Nat) -> Nat:
  call(Hold{n}, keep())
`);
  const honest = await checkEffectsCore(engine, kernel, crate, { workDir });
  expect(honest.errors).toEqual([]);
  expect(honest.fallback).toEqual([]);
  expect(honest.outside).toEqual([]);
  expect(honest.wholeFileChecked).toBe(true);
  expect(honest.checked).toEqual(expect.arrayContaining(["make", "keep", "call", "probe", "unchanged", "apply_FnNatToNat"]));

  if (!honest.proofFile) throw new Error("missing two-tag proof");
  const proof = readFileSync(honest.proofFile, "utf8") + successor + boxedIdentity;
  const law = join(workDir, "Both.bend");
  writeFileSync(law, proof);
  await new Source(engine, kernel).checkFile(law);
  const forged = proof.replace("  mean_unchanged(n)", "  mean_probe(n)");
  if (forged === proof) throw new Error("missing identity witness");
  const forgedPath = join(workDir, "Forged.bend");
  writeFileSync(forgedPath, forged);
  await expect(new Source(engine, kernel).checkFile(forgedPath)).rejects.toThrow(/Location:\s+boxed_identity\b/);

  const spec = readFileSync(path, "utf8");
  const identity = /^keep = (.+)$/m.exec(spec)?.[1];
  if (!identity) throw new Error("missing identity box");
  const changed = spec.replace(/^make = .+$/m, `make = ${identity}`);
  expect(changed).not.toBe(spec);
  writeFileSync(path, changed);
  const bad = await checkEffectsCore(engine, kernel, crate);
  expect(bad.checked).toEqual([]);
  expect(bad.fallback).toEqual([]);
  expect(bad.errors.map(e => e.reason).join("\n")).toMatch(/back_make/);
}, 30_000);
