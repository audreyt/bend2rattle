import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkSpecCore } from "./spec.ts";

const engine = await compiler();

async function fixture(body: string, check: (kernel: string, dir: string, spec: string) => Promise<void>) {
  const root = mkdtempSync(join(tmpdir(), "spec-component-"));
  try {
    const kernel = join(root, "kernel.bend");
    const dir = join(root, "crate");
    writeFileSync(kernel, `import Base\n\n${body}`);
    const made = Bun.spawnSync(["bun", join(import.meta.dir, "../../src/cli.ts"), "--structural", "--kernel", kernel,
      "--crate-name", "component", "--out", dir], { stderr: "pipe" });
    expect(made.exitCode, made.stderr.toString()).toBe(0);
    await check(kernel, dir, join(dir, "specs/Lib.antt"));
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

const mixed = `def least(a: F32, b: F32) -> F32:
  F32.min(a, b)

def choose(a: F32, b: F32) -> F32:
  least(b, a)

def bump(n: Nat) -> Nat:
  Nat.add(n, 1n)

def twice(n: Nat) -> Nat:
  bump(bump(n))
`;

test("a closed component has its own Bend meanings and does not absorb a bit operation or its callers", async () => {
  await fixture(mixed, async (kernel, dir) => {
    const report = await roundtrip(engine, kernel, dir);
    expect(report.unread, JSON.stringify(report.unread)).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.checkedBy).toEqual({ F32_min: "reader", least: "reader", choose: "reader", bump: "core", twice: "core" });
    const source = new Source(engine, kernel);
    const book = await source.checkFile(join(dir, "roundtrip/CoreSpec.bend"));
    expect(book.tlds.mean_bump?.$).toBe("Def");
    expect(book.tlds.mean_twice_fits?.$).toBe("Def");
    expect(book.tlds.mean_choose).toBeUndefined();
  });
}, 30_000);

test("a forged import, guard or equation on either side of a cut still refuses read-back", async () => {
  await fixture(mixed, async (kernel, dir, path) => {
    const spec = readFileSync(path, "utf8");
    for (const [from, to] of [
      ["Bool, List, None", "List, Bool, None"],
      ["bump n = ((n) + (1))", "bump n = ((n) + (2))"],
      ["choose a b = (least (b) (a))", "choose a b = (least (a) (b))"],
      [/bump_fits n = .*/, "bump_fits n = false"],
    ] as const) {
      const changed = spec.replace(from, to);
      expect(changed, String(from)).not.toBe(spec);
      writeFileSync(path, changed);
      const bad = await roundtrip(engine, kernel, dir);
      expect(bad.unread, String(from)).not.toEqual([]);
    }
  });
}, 60_000);

test("Bend rejects a dependency across the cut even with matching printed bytes", async () => {
  await fixture(mixed, async (kernel, dir, path) => {
    const workDir = join(dir, "proof");
    const good = await checkSpecCore(engine, kernel, dir, { workDir });
    expect(good.errors).toEqual([]);
    const line = readFileSync(path, "utf8").split("\n").find(s => s.startsWith("twice n = "));
    if (!line || !good.proofFile) throw new Error("missing equation or checked proof");
    const original = readFileSync(good.proofFile, "utf8");
    const forged = original.replace(/(def d_twice\(\).*?\n.*?)Nm\{"bump"\}/, '$1Nm{"least"}')
      .replaceAll(line, line.replace("bump", "least"));
    expect(forged).not.toBe(original);
    const copy = join(workDir, "Forged.bend");
    writeFileSync(copy, forged);
    await expect(new Source(engine, kernel).checkFile(copy)).rejects.toThrow(/segment_closed/);
  });
}, 30_000);

test("segmentation never removes the hard specification allocation limit", async () => {
  await fixture("def keep(n: Nat) -> Nat:\n  n\n", async (kernel, dir, path) => {
    writeFileSync(path, " ".repeat(5_000_001));
    const result = await checkSpecCore(engine, kernel, dir);
    expect(result.checked).toEqual([]);
    expect(result.errors).toEqual([{ name: "core", reason: "specification exceeds core limit" }]);
  });
});

test("an over-budget file gets no component credit even if its functions are small", async () => {
  await fixture(mixed, async (kernel, dir, path) => {
    writeFileSync(path, readFileSync(path, "utf8") + "\n".repeat(200_001));
    const result = await checkSpecCore(engine, kernel, dir);
    expect(result.checked).toEqual([]);
    expect(result.component).toBeUndefined();
    expect(result.wholeFileChecked).toBe(false);
    expect(result.fallback[0]?.reason).toBe("the specification is too large for the core");
  });
});

test("a binary condition does not turn two small Nat branches into a binary choice", async () => {
  await fixture(`def select(n: Nat, x: U32) -> Nat:
  Bool.pick(Nat, U32.is_lt(x, 55296), n, 3n)

def nested(b: Bool, c: Bool, x: U32) -> U32:
  Bool.pick(U32, b, Bool.pick(U32, c, 4, 10), x)
`, async (kernel, dir) => {
    const result = await checkSpecCore(engine, kernel, dir);
    expect(result.errors, JSON.stringify(result.errors)).toEqual([]);
    expect(result.checked.toSorted()).toEqual(["nested", "select"]);
    expect(result.fallback).toEqual([]);
  });
}, 30_000);
