// not Bend: b2r's own test harness drives the translator and the independent Bend checker.
import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";

const kernel = `import Base

def Pick(b: Bool) -> Type:
  match b:
    case False{}: Nat
    case True{}: Nat -> Nat
type Chain<-b: Bool> is Type:
  End{}
  Next{item: Pick(b), tail: Chain<True{}>}
def run(c: Chain<False{}>) -> Nat:
  match c:
    case End{}: 0n
    case Next{x, End{}}: x
    case Next{x, Next{f, rest}}: f(x)
def probe(n: Nat) -> Nat:
  run(Next{n, Next{x => 1n+x, End{}}})
`;

// The consumer law is for every callback and suffix, not just the closed call in probe.
test("next link applies the callback to the preceding Nat, including host and local dispatch", async () => {
  const engine = await compiler();
  const root = mkdtempSync(join(tmpdir(), "b2r-next-link-"));
  try {
    const emit = (name: string, code: string) => {
      const path = join(root, `${name}.bend`);
      const crate = join(root, name);
      writeFileSync(path, code);
      const result = Bun.spawnSync(["bun", "src/cli.ts", "--structural", "--kernel", path,
        "--compiler-lock", "bend-compiler.lock.json", "--crate-name", "next_link", "--out", crate],
        { cwd: join(import.meta.dir, "../.."), stderr: "pipe", stdout: "pipe" });
      expect(result.exitCode, result.stderr.toString()).toBe(0);
      return { path, crate };
    };
    const { path, crate } = emit("original", kernel);
    const result = await roundtrip(engine, path, crate);
    expect(result.unread).toEqual([]);
    expect(result.outside).toEqual([]);
    expect(result.fallback ?? []).toEqual([]);
    expect(result.checkedBy).toEqual({ run: "core", probe: "core" });
    expect(result.confirmed).toBeGreaterThanOrEqual(4); // Three reachable prefixes and the caller.
    expect(result.confirmed).toBe(result.equations);
    const honest = await checkEffectsCore(engine, path, crate);
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.checked).toEqual(expect.arrayContaining([
      "run", "run_fits", "probe", "apply_FnNatToNat", "resume_AfterNatInNat",
    ]));

    // Use real translations with the same signatures. Each mutant agrees on
    // the empty chain. The singleton and suffix mutants also preserve probe.
    for (const [name, from, to] of [
      ["singleton", "Next{x, End{}}: x", "Next{x, End{}}: 0n"],
      ["argument", "f(x)", "f(0n)"],
      ["suffix", "Next{x, Next{f, rest}}: f(x)", `Next{x, Next{f, End{}}}: f(x)
    case Next{x, Next{f, Next{h, rest}}}: f(0n)`],
      ["closure", "1n+x", "2n+x"],
    ] as const) {
      const changed = kernel.replace(from, to);
      expect(changed).not.toBe(kernel);
      const bad = await checkEffectsCore(engine, path, emit(name, changed).crate);
      expect(bad.errors.length, name).toBeGreaterThan(0);
      expect(bad.checked).toEqual([]);
    }
    const spec = join(crate, "specs/Lib.antt");
    const text = readFileSync(spec, "utf8");
    // Valid inputs cannot detect the first mutation, which weakens the
    // guard. The next two exercise the host path, not taken by probe.
    for (const [name, changed] of [
      ["wrong second tag", text.replace(/(PickNat \w+ ↦ )false/, "$1true")],
      ["forced host slot", text.replace(/FnNatToNatHandle \([A-Za-z_]\w*\)/, "FnNatToNatHandle (0)")],
      ["ignored reply", text.replace("EmitNat (b2r_answer)", "EmitNat (0)")],
    ] as const) {
      expect(changed, name).not.toBe(text);
      writeFileSync(spec, changed);
      const bad = await checkEffectsCore(engine, path, crate);
      expect(bad.errors.length, name).toBeGreaterThan(0);
      expect(bad.checked).toEqual([]);
    }
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 30_000);
