// not Bend: b2r's own TypeScript harness for translating and mutating a crate.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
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

test("a wrapped curried field preserves the stored Nat and the order of both arguments", async () => {
  const { kernel, crate, path } = translate(`import Base

type Wrap is Type:
  Hold{f: Nat -> Nat -> Nat}
def make(k: Nat) -> Wrap:
  Hold{x => y => Nat.sub(k, Nat.sub(x, y))}
def call(w: Wrap, a: Nat, b: Nat) -> Nat:
  match w:
    case Hold{f}:
      f(a, b)
def probe(k: Nat, a: Nat, b: Nat) -> Nat:
  call(make(k), a, b)
`);
  const good = await roundtrip(engine, kernel, crate);
  expect(good.unread).toEqual([]);
  expect(good.outside).toEqual([]);
  expect(good.equations).toBe(3);
  expect(good.confirmed).toBe(3);
  expect(good.checkedBy, JSON.stringify(good.fallback)).toEqual({ make: "core", call: "core", probe: "core" });

  const replay = join(crate, "roundtrip/Field.bend");
  const proof = readFileSync(join(crate, "roundtrip/Back.bend"), "utf8") + `
law field_probe:
  for +k: Nat
  for +a: Nat
  for +b: Nat
  {run(d_probe(), "probe", [Ok{Num{}, b}, Ok{Num{}, a}, Ok{Num{}, k}]) == Ok{Num{}, Nat.sub(k, Nat.sub(a, b))} : Val}
def field_probe(k, a, b):
  mean_probe(k, a, b)

law field_stored:
  for +k: Nat
  {run(d_make(), "make", [Ok{Num{}, k}]) == Ok{T_Wrap{}, M_Hold{M_FnNatNatToNat1{k}}} : Val}
def field_stored(k):
  projection_capture_make(k)
`;
  writeFileSync(replay, proof);
  const book = await new Source(engine, kernel).checkFile(replay);
  for (const fn of ["make", "apply_FnNatNatToNat", "call"]) {
    expect(book.tlds[`mean_${fn}`]?.$).toBe("Def");
    expect(book.tlds[`projection_call_${fn}`]?.$).toBe("Def");
  }

  // Only the nested dispatcher entry is wrong. The reader hints and
  // d_apply_* still describe the honest equation.
  const forged = proof.replace("dec_FnNatNatToNat(a0)(a1, a2)", "dec_FnNatNatToNat(a0)(a2, a1)");
  expect(forged).not.toBe(proof);
  writeFileSync(replay, forged);
  await expect(new Source(engine, kernel).checkFile(replay)).rejects.toThrow(/mean_call/);

  // Keep the original source fixed. Mutate only one target equation at a time.
  const spec = readFileSync(path, "utf8");
  for (const [reason, changed] of [
    [/back_call_1/, spec.replace(/^(call w a b = .+)\(a\) \(b\)/m, "$1(b) (a)")],
    [/back_make_1/, spec.replace("FnNatNatToNat1 (k)", "FnNatNatToNat1 (0)")],
  ] as const) {
    expect(changed).not.toBe(spec);
    writeFileSync(path, changed);
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.confirmed).toBe(0);
    expect(JSON.stringify(bad.unread)).toMatch(reason);
  }
}, 30_000);

// Unlike Hold above, these two inputs have the SAME target type. Neither
// the closed caller nor a source-typed equation can observe a wrong tag.
const indexed = `import Base

def Pick(b: Bool) -> Type:
  match b:
    case False{}: Nat
    case True{}: Nat -> Nat
type Box<-b: Bool> is Type:
  Put{x: Pick(b)}
def make() -> Box<True{}>:
  Put{x => 1n+x}
def call(a: Box<False{}>, b: Box<True{}>) -> Nat:
  Put{x} = a
  Put{f} = b
  f(x)
def probe(n: Nat) -> Nat:
  call(Put{n}, make())
`;

test("indexed cells: apply the second payload to the first and preserve the exact successor bound", async () => {
  const { kernel, crate, workDir, path } = translate(indexed);
  const honest = await checkEffectsCore(engine, kernel, crate, { workDir });
  expect(honest.errors).toEqual([]);
  expect(honest.fallback).toEqual([]);
  expect(honest.outside).toEqual([]);
  expect(honest.wholeFileChecked).toBe(true);
  expect(honest.checked.toSorted()).toEqual([
    "apply_FnNatToNat", "apply_FnNatToNat_fits", "call", "call_fits", "make", "probe", "probe_fits",
  ]);
  expect(honest.used).toContain("apply_FnNatToNat:FnNatToNat1");
  if (!honest.proofFile) throw new Error("missing indexed cell proof");
  const proof = readFileSync(honest.proofFile, "utf8");
  const replay = join(workDir, "Indexed.bend");
  writeFileSync(replay, proof + successor + `
law indexed_argument:
  for +n: Nat
  {run(d_call(), "call", [Ok{T_Box2{}, M_Put{M_PickFnNatToNat{M_FnNatToNat1{}}}}, Ok{T_Box2{}, M_Put{M_PickNat{n}}}]) == Ok{Num{}, 1n+n} : Val}
def indexed_argument(n):
  mean_call(n, M_FnNatToNat1{})
law indexed_overflow:
  for +n: Nat
  {run(d_probe_fits(), "probe_fits", [Ok{Num{}, n}]) == Ok{Boo{}, B.fits_u64(Nat.add(n, 1n))} : Val}
def indexed_overflow(n):
  indexed_entry_bound(n)
`);
  await new Source(engine, kernel).checkFile(replay);

  // The reader sees exactly the same source and target. Corrupt only
  // the evaluator's nested call, not the top-level run of d_call.
  const forged = proof.replace("K.call(K.Put{n}, K.Put{dec_FnNatToNat(f)})", "K.call(K.Put{0n}, K.Put{dec_FnNatToNat(f)})");
  expect(forged).not.toBe(proof);
  writeFileSync(replay, forged);
  await expect(new Source(engine, kernel).checkFile(replay)).rejects.toThrow(/Location:\s+table_call\b/);

  const spec = readFileSync(path, "utf8");
  for (const [label, changed, reason] of [
    ["Nat as function", spec.replace("PickNat b2r_unused ↦ false", "PickNat b2r_unused ↦ true"), /mean_call_fits/],
    ["function as Nat", spec.replace("PickFnNatToNat b2r_unused ↦ false", "PickFnNatToNat b2r_unused ↦ true"), /mean_call_fits/],
    ["guard zero", spec.replace(/^(call_fits a b = .*PickNat b2r_value1 ↦ )b2r_value1/m, "$1(0)"), /mean_call_fits/],
    ["unbounded dispatch", spec.replace(/^(apply_FnNatToNat_fits .* = ).+$/m, "$1true"), /indexed_dispatch_bound/],
    ["unbounded client", spec.replace(/^(probe_fits n = ).+$/m, "$1true"), /indexed_entry_bound/],
    ["different closure and bound", spec.replaceAll("+ (1)", "+ (2)"), /back_make/],
  ] as const) {
    expect(changed, label).not.toBe(spec);
    writeFileSync(path, changed);
    const bad = await checkEffectsCore(engine, kernel, crate);
    expect(bad.checked, label).toEqual([]);
    expect(bad.fallback, label).toEqual([]);
    expect(bad.errors.map(e => e.reason).join("\n"), label).toMatch(reason);
  }
}, 30_000);
