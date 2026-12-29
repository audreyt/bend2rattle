// not Bend: b2r test IO emits a real crate, changes targets and replays the generated Bend proof.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";

const engine = await compiler();

function fixture(second = 2) {
  const root = mkdtempSync(join(tmpdir(), "b2r-decimal-loop-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const path = join(root, "probe.bend");
  const dir = join(root, "crate");
  writeFileSync(path, `import Base

def note(b: Bool, n: Nat) -> IO(Nat):
  match b:
    case True{}:
      do IO<Nat>:
        u : Unit <- IO.print("small")
        IO.pure(Nat, n)
    case False{}:
      IO.pure(Nat, 0n)
def probe(xs: List<&2, Nat>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.print("end")
    case +x <> rest:
      do IO<Unit>:
        +a : Nat <- note(Nat.is_lt(x, 3n), x)
        b : Nat <- note(Nat.is_lt(a, ${second}n), a)
        u : Unit <- IO.print(Nat.show(b))
        probe(rest)
`);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--kernel", path, "--crate-name", "roundtrip", "--out", dir],
  { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { path, dir };
}

test("p663 proves the last digit and the remaining list, including the recursive decimal step", async () => {
  const { path, dir } = fixture();
  const report = await roundtrip(engine, path, dir);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.fallback ?? []).toEqual([]);
  expect(report.checkedBy).toEqual({
    note: "core", Nat_show_put: "core", Nat_show_go: "core",
    Nat_show_fin: "core", Nat_show: "core", probe: "core",
  });
  expect([report.functions, report.equations, report.confirmed]).toEqual([6, 16, 16]);
  const back = join(dir, "roundtrip/Back.bend");
  const proof = readFileSync(back, "utf8");
  // Leave the reader hints, source and target unchanged. A constant digit
  // loses [1], and a constant tail loses the second number of [2, 1].
  for (const [from, to, law] of [
    ["enc_Text(Nat.show(a0))", "enc_Text(Nat.show(0n))", /mean_probe/],
    ["K.probe(a0)(Maybe<&1, Unit>", "K.probe(Nil{})(Maybe<&1, Unit>", /mean_probe/],
    // Only the mixed Num/Big arm sees put's modulus. The two digit
    // extractions modulo 10 use Num/Num and must not witness this test.
    ["B.bin_mod(B.nat_to_bin(a0), b1)", "B.bin_add(B.nat_to_bin(a0), b1)", /mean_Nat_show_put/],
    // Not observable on the loop's small b. go(2, 12, "") must still
    // carry the quotient 1 to the next call, not substitute 0.
    ["Nat.show.go(a0, a1, dec_Text(a2))", "Nat.show.go(a0, 0n, dec_Text(a2))", /decimal_tail/],
  ] as const) {
    const wrong = proof.replace(from, to);
    expect(wrong, from).not.toBe(proof);
    writeFileSync(back, wrong);
    await expect(new Source(engine, path).checkFile(back)).rejects.toThrow(law);
  }
}, 30_000);

test("neither print site may replace the result of the second note with its other branch", async () => {
  const { path, dir } = fixture();
  const file = join(dir, "specs/Lib.antt");
  const spec = readFileSync(file, "utf8");
  const saved = /AfterUnitInUnit2 \w+ (\w+) ↦ \(IOPrintUnit \(\(Nat_show \(\1\)/.exec(spec)?.[1];
  if (!saved) throw new Error("missing captured number");
  for (const [from, to] of [[saved, "0"], ["0", saved]] as const) {
    const changed = spec.replace(`Nat_show (${from})`, `Nat_show (${to})`);
    expect(changed).not.toBe(spec);
    writeFileSync(file, changed);
    const bad = await checkEffectsCore(engine, path, dir);
    expect(bad.fallback).toEqual([]);
    expect(bad.checked).toEqual([]);
    expect(bad.errors.map(e => e.reason).join("\n")).toMatch(/Bend rejected back_probe_|mean_probe/);
  }
}, 30_000);

test("a changed bound still proves the list equation but 9 stays outside the split budget", async () => {
  const inside = fixture(3);
  const result = await checkEffectsCore(engine, inside.path, inside.dir);
  expect(result.errors).toEqual([]);
  expect(result.checked).toContain("probe");
  const outside = fixture(9);
  const refused = await checkEffectsCore(engine, outside.path, outside.dir, { deferWholeFile: true });
  expect(refused.errors).toEqual([]);
  expect(refused.checked).toEqual([]);
  expect(refused.fallback).toContainEqual({ name: "probe", reason: "U32 wrap arithmetic (4294967296 in Nat_show_put)" });
}, 30_000);
