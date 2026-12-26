import { describe, expect, test } from "bun:test";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import {
  ANTT_LOCK_PATH,
  parseNativeExtensions,
  readAnTTLock,
  resolveAnTT,
  setupAnTTDeps,
  validateAnTTLock,
  verifyAnTTTree,
} from "../scripts/antt-lock.ts";
import manifest from "../package.json" with { type: "json" };
import { linkFixture } from "./link-fixture.test.ts";
import { sha256Hex } from "./loader.ts";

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
      const matchingLock = { ...lock, files: { [firstKey]: sha256Hex("wrong content") } };
      expect(() => verifyAnTTTree(anttHome, rattle, matchingLock, false)).not.toThrow();
      expect(() => verifyAnTTTree(anttHome, rattle, smallLock, false)).toThrow(/checksum mismatch/);

      const linkTarget = join(dir, "outside", "real");
      mkdirSync(dirname(linkTarget));
      writeFileSync(linkTarget, "wrong content");
      rmSync(target);
      linkFixture(linkTarget, target);
      expect(() => verifyAnTTTree(anttHome, rattle, smallLock, false)).toThrow(/regular file/);
      expect(() => verifyAnTTTree(anttHome, rattle, matchingLock, false)).toThrow(/regular file/);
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

  test("package ships antt.lock.json for bend2rattle setup --antt", () => {
    expect(manifest.files).toContain("antt.lock.json");
  });

  test("a cached native executable still requires its pinned AnTT sources", () => {
    const dir = mkdtempSync(join(tmpdir(), "b2r-antt-cache-"));
    try {
      const { lockSha256 } = readAnTTLock();
      const bin = join(dir, "bend2rattle", "antt", lockSha256, "bin");
      mkdirSync(bin, { recursive: true });
      writeFileSync(join(bin, process.platform === "win32" ? "antt.exe" : "antt"), "", { mode: 0o755 });
      const result = Bun.spawnSync([process.execPath, "-e", 'import { resolveAnTT } from "./antt_lock.ts"; resolveAnTT()'], {
        cwd: import.meta.dir, env: { ...process.env, XDG_CACHE_HOME: dir, ANTT: "", RATTLE_ROOT: "" },
        stderr: "pipe",
      });
      expect(result.exitCode).toBe(1);
      expect(result.stderr.toString()).toContain("Pinned AnTT file missing:");
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  test("setupAnTTDeps enables only nat by default and provides Rattle.core.specs.Lemmas.Auto", () => {
    const resolved = resolveAnTT(ANTT_LOCK_PATH);
    if (!resolved) return;
    const dir = mkdtempSync(join(tmpdir(), "b2r-antt-deps-test-"));
    try {
      setupAnTTDeps(dir, resolved);
      const genProj = JSON.parse(readFileSync(join(dir, "rattlegenerated/antt-project.json"), "utf8"));
      const coreProj = JSON.parse(readFileSync(join(dir, "rattlecore/antt-project.json"), "utf8"));
      expect(genProj["native-extensions"]).toEqual(["nat"]);
      expect(coreProj["native-extensions"]).toEqual(["nat"]);
      expect(existsSync(join(dir, "rattlecore/src/Lemmas/Auto.antt"))).toBe(true);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  test("parseNativeExtensions validates names and dependency order", () => {
    expect(parseNativeExtensions("none")).toEqual([]);
    expect(parseNativeExtensions("")).toEqual([]);
    expect(parseNativeExtensions("nat")).toEqual(["nat"]);
    expect(parseNativeExtensions("nat,char")).toEqual(["nat", "char"]);
    expect(parseNativeExtensions("nat,char,string")).toEqual(["nat", "char", "string"]);
    expect(() => parseNativeExtensions("char")).toThrow(/requires `nat`/);
    expect(() => parseNativeExtensions("nat,string")).toThrow(/requires `nat,char`/);
    expect(() => parseNativeExtensions("bogus")).toThrow(/Unknown AnTT native extension/);
  });

  test("CLI bend2rattle setup --antt verifies pinned Bend and AnTT", async () => {
    const resolved = resolveAnTT(ANTT_LOCK_PATH);
    if (!resolved) return;
    const proc = Bun.spawn(["bun", "src/cli.ts", "setup", "--antt"], {
      cwd: join(import.meta.dir, ".."),
      env: process.env,
      stdout: "pipe",
      stderr: "pipe",
    });
    const [stdout, stderr, code] = await Promise.all([
      new Response(proc.stdout).text(),
      new Response(proc.stderr).text(),
      proc.exited,
    ]);
    expect(code).toBe(0);
    expect(stderr).toBe("");
    expect(stdout).toContain("Bend ");
    expect(stdout).toContain("AnTT 3237c1496bb7");
  });
});
