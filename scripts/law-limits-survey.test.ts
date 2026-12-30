import { describe, expect, test } from "bun:test";
import { existsSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT } from "./antt-lock.ts";
import { runLawLimitsSurvey } from "./law-limits-survey.ts";

describe("law-limits-survey", () => {
  test("measures examples, packages, and U32/Char/Word suite and emits Rattle crates", async () => {
    const out = mkdtempSync(join(tmpdir(), "b2r-survey-emit-"));
    try {
      const report = await runLawLimitsSurvey({ trials: 1, skipProbes: true, emitRattleDir: out });
      expect(report.examples.length).toBe(9);
      const exLaws = report.examples.reduce((n, r) => n + r.laws, 0);
      const exLim = report.examples.reduce((n, r) => n + r.needLimit, 0);
      expect(exLaws).toBe(163);
      expect(exLim).toBe(28);
      expect(report.packages.packages).toBe(1);

      const u32Laws = report.u32Suite.reduce((n, r) => n + r.laws, 0);
      const u32Lim = report.u32Suite.reduce((n, r) => n + r.needLimit, 0);
      expect(u32Laws).toBe(35);
      expect(u32Lim).toBe(35);

      if (resolveAnTT()) {
        const rows = [...report.examples, ...report.u32Suite];
        expect(rows.map((r) => [r.id, r.anttAccepted, r.anttRejected])).toEqual(rows.map((r) => [r.id, r.laws + r.helperLemmas, 0]));
      }

      const idx: unknown = JSON.parse(readFileSync(join(out, "index.json"), "utf8"));
      if (!idx || typeof idx !== "object" || !("crates" in idx) || !Array.isArray(idx.crates)) {
        throw new Error("Expected a list of crates in index.json");
      }
      expect(idx.crates).toContain("ex_press");
      expect(idx.crates).toContain("lim_u32_char");
      expect(idx.crates).toContain("lim_words");
      expect(idx.crates).toContain("lim_containers");
      for (const c of idx.crates) {
        if (typeof c !== "string") throw new Error("Expected a crate name in index.json");
        expect(existsSync(join(out, c, "BUILD.bazel"))).toBe(true);
        expect(existsSync(join(out, c, "src/laws.rt"))).toBe(true);
        expect(existsSync(join(out, c, "specs/Lib.antt"))).toBe(true);
        expect(existsSync(join(out, c, "proofs/Lib.antt"))).toBe(true);
      }
    } finally {
      rmSync(out, { recursive: true, force: true });
    }
  }, 120_000);
});
