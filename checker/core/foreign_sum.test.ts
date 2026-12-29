// not Bend: b2r's own TypeScript test harness drives translation and mutates its output.
import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { links } from "../contracts.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";

const engine = await compiler();
const repo = resolve(import.meta.dir, "../..");

// Same constructor stem, different declarations. The host is never run.
const program = `import Base

def meter.read() -> IO(U32):
  import "./left.c"
  import "./left.js"
def MeterRead() -> IO(U32):
  import "./right.c"
  import "./right.js"
def total() -> IO(U32):
  do IO<U32>:
    x : U32 <- meter.read()
    y : U32 <- MeterRead()
    IO.pure(U32, U32.add(x, y))
`;

async function translated(text: string, check: (kernel: string, out: string) => Promise<void>) {
  const root = mkdtempSync(join(tmpdir(), "b2r-foreign-sum-"));
  try {
    const kernel = join(root, "kernel.bend");
    const out = join(root, "crate");
    writeFileSync(kernel, text);
    const cli = Bun.spawnSync([process.execPath, "src/cli.ts", "--structural", "--kernel", kernel, "--out", out],
      { cwd: repo, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
    expect(cli.exitCode, cli.stderr.toString()).toBe(0);
    await check(kernel, out);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

test("the two foreign requests stay ordered and emit the wrapping sum of distinct replies", async () => {
  await translated(program, async (kernel, out) => {
    // `total` is reserved in the target. Check the binding, not just a similar name.
    const { rows } = links(readFileSync(join(out, "bend2rattle.manifest.json"), "utf8"),
      readFileSync(join(out, "src/kernel.rt"), "utf8"));
    expect(rows.find(r => r.bend_name === "total")).toEqual({
      bend_name: "total", rust_name: "total_2", antt_name: "total_2",
    });
    const workDir = join(out, "work");
    const core = await checkEffectsCore(engine, kernel, out, { workDir });
    expect(core.errors).toEqual([]);
    expect(core.fallback).toEqual([]);
    expect(core.outside).toEqual([]);
    expect(core.wholeFileChecked).toBe(true);
    expect(core.checked).toEqual(expect.arrayContaining(["total_2", "resume_AfterU32InU32"]));
    const report = await roundtrip(engine, kernel, out);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.checkedBy).toEqual({ total_2: "core" });
    expect([report.functions, report.equations, report.confirmed]).toEqual([1, 1, 1]);

    const proof = readFileSync(core.proofFile!, "utf8");
    expect(readFileSync(join(out, "roundtrip/Back.bend"), "utf8")).toBe(proof);
    for (const law of [
      "foreign_sum_source", "foreign_sum_start", "foreign_sum_save", "foreign_sum_emit",
      "mean_total_2", "mean_resume_AfterU32InU32_AfterU32InU321", "mean_resume_AfterU32InU32_AfterU32InU320",
    ]) {
      expect(proof).toContain(`law ${law}:`);
      expect(proof).toContain(`def ${law}(`);
    }

    // Change the AST AND both expected texts after discovery. Only the
    // arithmetic proof should object: the smaller modulus still fits U32.
    const forged = proof.replaceAll("4294967296", "2147483648");
    expect(forged).not.toBe(proof);
    const badProof = join(workDir, "BadSum.bend");
    writeFileSync(badProof, forged);
    await expect(new Source(engine, kernel).checkFile(badProof)).rejects.toThrow(/foreign_sum_emit/);

    const path = join(out, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    const call = /\bMeterReadU32\d*(?= \()/g; // Applications only, not the data declaration.
    const tags = [...new Set(spec.match(call))];
    expect(tags).toHaveLength(2);
    const swapped = spec.replace(call, tag => tag === tags[0] ? tags[1]! : tags[0]!);
    for (const [reason, changed, law] of [
      ["exchanged actions", swapped, "back_total_2_1"],
      ["lost first answer", spec.replace(/\(\w+\) \+ \((\w+)\)/, "($1) + ($1)"), "back_total_2_1_reply_reply"],
      ["product instead of sum", spec.replace(/ \+ (?=\(\w+\)\) % 4294967296)/, " * "), "back_total_2_1_reply_reply"],
    ] as const) {
      expect(changed, reason).not.toBe(spec);
      writeFileSync(path, changed);
      const bad = await checkEffectsCore(engine, kernel, out);
      expect(bad.errors.length, reason).toBeGreaterThan(0);
      expect(bad.errors.some(e => e.reason.includes(`Bend rejected ${law}:`)), reason).toBe(true);
      expect(bad.checked, reason).toEqual([]);
      const rejected = await roundtrip(engine, kernel, out);
      expect(rejected.unread.length, reason).toBeGreaterThan(0);
      expect(rejected.confirmed, reason).toBe(0);
      expect(rejected.checkedBy?.total_2, reason).toBeUndefined();
    }
  });
}, 30_000);

test("two foreign replies do not generally enable wrapping arithmetic", async () => {
  await translated(program.replace("U32.add", "U32.mul"), async (kernel, out) => {
    const result = await checkEffectsCore(engine, kernel, out, { deferWholeFile: true });
    expect(result.errors).toEqual([]);
    expect(result.checked).toEqual([]);
    expect(result.fallback.some(p => p.reason.includes("U32 wrap arithmetic"))).toBe(true);
  });
});
