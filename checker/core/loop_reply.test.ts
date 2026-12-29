// not Bend: b2r's integration harness translates a loop and challenges the checked spec and proof.
import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";

const program = `import Base

def count(value: Result<&1, &1, U32 & String, String>, n: Nat) -> Nat:
  match value:
    case Done{text}:
      1n+n
    case Fail{why}:
      n
def all(names: List<String>, +found: Nat) -> IO(Nat):
  match names:
    case Nil{}:
      IO.pure(Nat, found)
    case name <> rest:
      do IO<Nat>:
        value : Result<&1, &1, U32 & String, String> <- IO.get_env(name)
        all(rest, count(value, found))
def probe(names: List<String>) -> IO(Nat):
  all(names, 0n)
`;

test("a loop between requests preserves the captured tail, guarded update and entire reply", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-loop-reply-"));
  try {
    const engine = await compiler();
    const kernel = join(root, "kernel.bend");
    const crate = join(root, "crate");
    writeFileSync(kernel, program);
    const cli = Bun.spawnSync([process.execPath, "src/cli.ts", "--structural", "--kernel", kernel, "--out", crate],
      { cwd: join(import.meta.dir, "../.."), env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
    expect(cli.exitCode, cli.stderr.toString()).toBe(0);
    const report = await roundtrip(engine, kernel, crate);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.fallback ?? []).toEqual([]);
    expect(report.checkedBy).toEqual({ count: "core", all: "core", probe: "core" });
    expect([report.equations, report.confirmed]).toEqual([5, 5]);

    const work = join(crate, "roundtrip");
    const proof = readFileSync(join(work, "Back.bend"), "utf8");
    const law = "mean_resume_AfterResultPairU32TextTextInNat_AfterResultPairU32TextTextInNat0";
    expect(proof).toContain(`law ${law}:`);
    expect(proof).toContain("%dec_enc_ResultPairU32TextText(b2r_ans)");
    // Keep the reader's evidence intact but lose the tail in the deferred call.
    const forged = proof.replace("MkCall_all{a0, a1}", "MkCall_all{M_NilText{}, a1}");
    expect(forged).not.toBe(proof);
    const path = join(work, "LostTail.bend");
    writeFileSync(path, forged);
    await expect(new Source(engine, kernel).checkFile(path)).rejects.toThrow(new RegExp(law));

    const file = join(crate, "specs/Lib.antt");
    const spec = readFileSync(file, "utf8");
    for (const replacement of ["count (b2r_answer) (0)", "$1"]) {
      const changed = spec.replace(/count \(b2r_answer\) \((\w+)\)/, replacement);
      expect(changed).not.toBe(spec);
      writeFileSync(file, changed);
      const bad = await roundtrip(engine, kernel, crate);
      expect(bad.unread.some(p => p.name === "all" && p.reason.includes("Bend rejected back_all_"))).toBe(true);
      expect(bad.checkedBy?.all).toBeUndefined();
    }

    for (const [from, to, reason] of [
      [/count_fits \(b2r_answer\) \(\w+\)/, "true", /loop_resume_guard/],
      [/count_fits \(b2r_answer\) \(\w+\)/, "count_fits (b2r_answer) (0)", /loop_resume_guard/],
      [/ltb \(\(\(n\) \+ \(1\)\)\) \(18446744073709551616\)/, "true", /loop_update_guard/],
    ] as const) {
      const changed = spec.replace(from, to);
      expect(changed).not.toBe(spec);
      writeFileSync(file, changed);
      const bad = await checkEffectsCore(engine, kernel, crate);
      expect(bad.errors[0]?.reason).toMatch(reason);
      expect(bad.checked).toEqual([]);
    }
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 30_000);
