import { describe, expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import {
  ANTT_LOCK_PATH,
  readAnTTLock,
  validateAnTTLock,
  verifyAnTTTree,
} from "../scripts/antt-lock.ts";

describe("AnTT lock verification", () => {
  test("pins rattle commit 3237c1496bb7566637d2bacf51c67d8c984d4e56 and validates cleanly", () => {
    const { lock, lockSha256 } = readAnTTLock(ANTT_LOCK_PATH);
    expect(lock.repository).toBe("https://github.com/anthropics/rattle");
    expect(lock.revision).toBe("3237c1496bb7566637d2bacf51c67d8c984d4e56");
    expect(lock.antt_dir).toBe("antt");
    expect(lock.rattle_dir).toBe("rattle");
    expect(lockSha256).toMatch(/^[a-f0-9]{64}$/);
    expect(Object.keys(lock.files).length).toBeGreaterThan(100);
  });

  test("rejects malformed repository, revision, paths, and missing required files", () => {
    const { lock } = readAnTTLock(ANTT_LOCK_PATH);
    expect(() => validateAnTTLock({ ...lock, repository: "https://example.com/rattle" })).toThrow();
    expect(() => validateAnTTLock({ ...lock, revision: "not-a-sha" })).toThrow();
    expect(() => validateAnTTLock({ ...lock, files: { ...lock.files, "antt/../escape": "a".repeat(64) } })).toThrow();
    const withoutCargo = { ...lock.files };
    delete withoutCargo["antt/Cargo.lock"];
    expect(() => validateAnTTLock({ ...lock, files: withoutCargo })).toThrow(/Cargo\.lock/);
  });

  test("verifyAnTTTree rejects checksum mismatches and disallowed symlinks", () => {
    const { lock } = readAnTTLock(ANTT_LOCK_PATH);
    const dir = mkdtempSync(join(tmpdir(), "b2r-antt-lock-test-"));
    try {
      const anttHome = join(dir, "antt");
      const rattle = join(dir, "rattle");
      const firstKey = Object.keys(lock.files)[0]!;
      const smallLock = { ...lock, files: { [firstKey]: lock.files[firstKey]! } };
      const target = join(anttHome, firstKey.slice("antt/".length));
      mkdirSync(dirname(target), { recursive: true });
      writeFileSync(target, "wrong content");
      expect(() => verifyAnTTTree(anttHome, rattle, smallLock, false)).toThrow(/checksum mismatch/);

      const linkTarget = join(dir, "real");
      writeFileSync(linkTarget, "wrong content");
      rmSync(target);
      symlinkSync(linkTarget, target);
      expect(() => verifyAnTTTree(anttHome, rattle, smallLock, false)).toThrow(/regular file/);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  test("scripts/antt-eval.ts --if-available skips cleanly when AnTT is absent", async () => {
    const emptyCache = mkdtempSync(join(tmpdir(), "b2r-empty-cache-"));
    try {
      const env: Record<string, string | undefined> = { ...process.env, XDG_CACHE_HOME: emptyCache };
      delete env.ANTT;
      delete env.ANTT_HOME;
      delete env.RATTLE;
      delete env.RATTLE_ROOT;
      const proc = Bun.spawn(["bun", "scripts/antt-eval.ts", "--if-available"], {
        cwd: join(import.meta.dir, ".."),
        env,
        stdout: "pipe",
        stderr: "pipe",
      });
      const [stdout, stderr, code] = await Promise.all([
        new Response(proc.stdout).text(),
        new Response(proc.stderr).text(),
        proc.exited,
      ]);
      expect(code).toBe(0);
      expect(stdout).toContain("ANTT_EVAL skipped:");
      expect(stderr).toBe("");
    } finally {
      rmSync(emptyCache, { recursive: true, force: true });
    }
  });
});
