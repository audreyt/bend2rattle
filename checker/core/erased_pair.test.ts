// not Bend: b2r test IO translates the fixtures and replays the checked Bend file with changed AnTT equations.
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

def Pick(b: Bool) -> Data:
  match b:
    case False{}: Bool
    case True{}: Nat
`;

function translated(body: string) {
  const root = mkdtempSync(join(tmpdir(), "b2r-erased-pair-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const crate = join(root, "crate");
  writeFileSync(kernel, family + body);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    "--kernel", kernel, "--crate-name", "erased_pair", "--out", crate],
    { stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { kernel, crate, dir: join(crate, "roundtrip"), path: join(crate, "specs/Lib.antt") };
}

// Swap the two field bindings, not their names throughout the expression.
function swapped(spec: string, fn: string) {
  return spec.replace(new RegExp(`^(${fn} .*?TuplePickPick )(\\w+) (\\w+) ↦`, "m"), "$1$3 $2 ↦");
}

const doubled = `def dup(-b: Bool, +x: Pick(b)) -> Pick(b) & Pick(b):
  (x, x)
def total(p: Nat & Nat) -> Nat:
  (a, b) = p
  Nat.add(a, b)
def probe(n: Nat) -> Nat:
  total(dup(True{}, n))
`;

test("a duplicated value cannot hide a reversed projection before the sum", async () => {
  const { kernel, crate, dir, path } = translated(doubled);
  const report = await roundtrip(engine, kernel, crate);
  expect(report).toMatchObject({ confirmed: 3, equations: 3, unread: [], outside: [],
    checkedBy: { dup: "core", total_2: "core", probe: "reader" } });
  const proof = readFileSync(join(dir, "EffectsCore.bend"), "utf8");
  for (const name of ["mean_dup", "pair_call_dup", "pair_order_probe", "pair_value_probe",
    "pair_reject_probe_0", "pair_reject_probe_1", "mean_total_2", "mean_total_2_fits"]) {
    expect(proof).toContain(`law ${name}:`);
  }
  const spec = readFileSync(path, "utf8");
  const changed = swapped(spec, "probe");
  expect(changed).not.toBe(spec);
  writeFileSync(path, changed);
  const bad = await checkEffectsCore(engine, kernel, crate);
  expect(bad.checked).toEqual([]);
  expect(bad.errors).toContainEqual({ name: "effects-core", reason: expect.stringContaining("pair_order_probe") });
}, 30_000);

test("the pair under test and the overflow check must follow the actual projection", async () => {
  const { kernel, crate, path } = translated(doubled);
  const original = readFileSync(path, "utf8");
  const constant = original.replace(/^(probe_fits n = .*?elim )\(\(dup \(\(PickNat \(n\)\)\)\)\)/m,
    "$1((TuplePickPick (PickNat 0) (PickNat 0)))");
  expect(constant).not.toBe(original);
  // These two changes cancel in the sum, but send Bool into both projections.
  const wrongTag = constant.replaceAll("dup ((PickNat (n)))", "dup ((PickBool (true)))")
    .replaceAll("PickBool b2r_unused ↦ 0", "PickBool b2r_unused ↦ n");
  expect(wrongTag).not.toBe(constant);
  // The tag tests alone do not rule out n = 2^63.
  const unbounded = original.replace(/ && \(\(total_2_fits .+$/m, " && (true))");
  for (const [spec, law] of [
    [constant, "pair_input_probe_fits"],
    [wrongTag, "pair_input_probe"],
    [unbounded, "pair_guard_probe"],
  ] as const) {
    expect(spec).not.toBe(original);
    writeFileSync(path, spec);
    const report = await roundtrip(engine, kernel, crate);
    expect(report.confirmed).toBe(0);
    expect(report.unread).toHaveLength(1);
    expect(report.unread[0]?.name).toBe("effects-core");
    expect(report.unread[0]?.reason).toMatch(new RegExp(`Location: ${law}\\b`));
  }
}, 30_000);

test("independent ordered outputs at both erased Bool indices and rejection of either wrong tag", async () => {
  const { kernel, crate, dir, path } = translated(`def bundle(-b: Bool, x: Pick(b), y: Pick(b)) -> Pick(b) & Pick(b):
  (x, y)
def numbers(x: Nat, y: Nat) -> Nat & Nat:
  bundle(True{}, x, y)
def flags(x: Bool, y: Bool) -> Bool & Bool:
  bundle(False{}, x, y)
`);
  const report = await roundtrip(engine, kernel, crate);
  expect(report).toMatchObject({ confirmed: 3, equations: 3, unread: [], outside: [],
    checkedBy: { bundle: "core", numbers: "core", flags: "core" } });
  expect(report.fallback ?? []).toEqual([]);
  const proof = readFileSync(join(dir, "Back.bend"), "utf8");
  const spec = readFileSync(path, "utf8");
  const refs = new Set(collectDefs(parseSpecFile(spec)).map(d => d.name).filter(n => proof.includes(`def d_${n}()`)));
  const syntax = (text: string) => emitWholeFileProofs(parseSpecFile(text), text, refs).join("\n");
  const original = syntax(spec);
  expect(proof).toContain(original);
  // (2, 7) differs from (7, 2); (False, True) differs from (True, False).
  // The guard mutants leave all correctly indexed results unchanged.
  for (const [changed, law] of [
    [spec.replace(/^(bundle .*?TuplePickPick )\((\w+)\) \((\w+)\)/m, "$1($3) ($2)"), "mean_bundle"],
    [swapped(spec, "numbers"), "pair_order_numbers"],
    [swapped(spec, "flags"), "pair_order_flags"],
    [spec.replace(/^(numbers_fits .*?PickBool \w+ ↦ )false/m, "$1true"), "pair_reject_numbers_0"],
    [spec.replace(/^(flags_fits .*PickNat \w+ ↦ )false/m, "$1true"), "pair_reject_flags_1"],
  ] as const) {
    expect(changed, law).not.toBe(spec);
    writeFileSync(path, changed);
    const bad = await checkEffectsCore(engine, kernel, crate);
    expect(bad.errors.length, law).toBeGreaterThan(0);
    expect(bad.checked).toEqual([]);
    // A reading may already fail. Recheck the changed AST *and* printed
    // bytes against the original table and obligations, independently.
    const replay = join(dir, "Wrong.bend");
    writeFileSync(replay, proof.replace(original, () => syntax(changed)));
    await expect(new Source(engine, kernel).checkFile(replay)).rejects.toThrow(new RegExp(law));
  }
}, 30_000);
