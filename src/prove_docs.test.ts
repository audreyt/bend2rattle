import { describe, expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { ANTT_LOCK_PATH, readAnTTLock, resolveAnTT } from "./antt_lock.ts";
import { runBend2Rattle } from "./cli.ts";
import { proveCrate } from "./prove.ts";

const REPO = resolve(import.meta.dir, "..");
const DOC_PATH = join(REPO, "docs/prove.md");
const LOCK = join(REPO, "bend-compiler.lock.json");

function extractDocFile(doc: string, name: string): string {
  const re = new RegExp(`<!-- doc-file: ${name.replace(".", "\\.")} -->\\n\`\`\`[a-z]*\\n([\\s\\S]*?)\\n\`\`\``);
  const m = re.exec(doc);
  if (!m) throw new Error(`Missing doc-file block for ${name} in docs/prove.md`);
  return `${m[1]!}\n`;
}

describe("docs/prove.md walkthrough", () => {
  const hasAnTT = Boolean(resolveAnTT(ANTT_LOCK_PATH));

  test("CLI help and docs/prove.md report the Rust toolchain pinned in antt.lock.json", async () => {
    const { lock } = readAnTTLock(ANTT_LOCK_PATH);
    const doc = readFileSync(DOC_PATH, "utf8");
    const proc = Bun.spawn(["bun", "src/cli.ts", "--help"], {
      cwd: REPO,
      env: process.env,
      stdout: "pipe",
      stderr: "pipe",
    });
    const [stdout, code] = await Promise.all([new Response(proc.stdout).text(), proc.exited]);
    expect(code).toBe(0);
    expect(stdout).toContain(`Rust ${lock.rust_toolchain}`);
    expect(stdout).not.toContain("1.94.1");
    expect(doc).toContain(`\`${lock.rust_toolchain}\``);
    expect(doc).not.toContain("1.94.1");
  });

  // One walkthrough starts several independent AnTT processes, cold on macOS.
  test("runs the empty-directory walkthrough verbatim (laws, extra theorems, stale check, and refutation)", async () => {
    const doc = readFileSync(DOC_PATH, "utf8");
    const kernelSrc = extractDocFile(doc, "kernel.bend");
    const lawsSrc = extractDocFile(doc, "LAWS.bend");
    const theoremsSrc = extractDocFile(doc, "theorems.antt");
    if (!hasAnTT) return;

    const dir = mkdtempSync(join(tmpdir(), "b2r-doc-walk-"));
    try {
      const kernel = join(dir, "kernel.bend");
      const laws = join(dir, "LAWS.bend");
      const theorems = join(dir, "theorems.antt");
      const out = join(dir, "out");
      writeFileSync(kernel, kernelSrc);
      writeFileSync(laws, lawsSrc);
      writeFileSync(theorems, theoremsSrc);

      await runBend2Rattle({
        compilerLock: LOCK,
        kernel,
        laws,
        out,
        crateName: "wallet",
        allowUnprovedLaws: true,
        check: false,
        structural: true,
        lawsModule: true,
        readBack: true,
      });

      const ok = await proveCrate({ dir: out, kernel, laws, proofs: [theorems] });
      expect(ok.exitCode).toBe(0);
      expect(ok.laws.map((l) => [l.name, l.status])).toEqual([
        ["total_unchanged", "proved"],
        ["payer_never_gains", "proved"],
      ]);
      expect(ok.theorems.map((t) => [t.name, t.status])).toEqual([
        ["transfer_exists_safe", "proved"],
        ["run_transfers", "proved"],
        ["many_transfers_keep_total", "proved"],
      ]);

      // Break kernel.bend without re-translating -> stale refusal.
      writeFileSync(kernel, kernelSrc.replace("Nat.is_le(amount, payer)", "True{}"));
      const stale = await proveCrate({ dir: out, kernel, laws, proofs: [theorems] });
      expect(stale.exitCode).toBe(1);
      expect(stale.message).toContain("stale specification");
      expect(stale.source.checkedSpec).toBe(false);
      expect(stale.source.checkedLaws).toBe(false);

      // Re-translate broken kernel -> total_unchanged & transfer_exists_safe refuted, many_transfers_keep_total fails.
      await runBend2Rattle({
        compilerLock: LOCK,
        kernel,
        laws,
        out,
        crateName: "wallet",
        allowUnprovedLaws: true,
        check: false,
        structural: true,
        lawsModule: true,
      });
      const broken = await proveCrate({ dir: out, kernel, laws, proofs: [theorems] });
      expect(broken.exitCode).toBe(1);
      expect(broken.laws.find((l) => l.name === "total_unchanged")?.status).toBe("refuted");
      expect(broken.theorems.find((t) => t.name === "transfer_exists_safe")?.status).toBe("refuted");
      expect(broken.theorems.find((t) => t.name === "many_transfers_keep_total")?.status).not.toBe("proved");
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }, 30_000);
});
