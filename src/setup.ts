import { existsSync, mkdirSync, mkdtempSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { ANTT_LOCK_PATH, setupAnTT } from "./antt_lock.ts";
import { compilerCache, defaultLock, sha256Hex, verifyCompilerTree } from "./loader.ts";

/** Download the pinned Bend compiler (and with `--antt`, build pinned AnTT), checking every file. */
export async function setup(options?: { antt?: boolean }): Promise<void> {
  const { lock, compilerDir } = compilerCache(defaultLock);
  if (existsSync(compilerDir)) {
    verifyCompilerTree(compilerDir, lock);
    console.log(`Bend ${lock.version} compiler verified: ${compilerDir}`);
  } else {
    mkdirSync(dirname(compilerDir), { recursive: true });
    const scratch = mkdtempSync(join(dirname(compilerDir), ".setup-"));
    try {
      const response = await fetch(lock.url, { signal: AbortSignal.timeout(120_000) });
      if (!response.ok) throw new Error(`Compiler download HTTP ${response.status}`);
      const bytes = new Uint8Array(await response.arrayBuffer());
      if (sha256Hex(bytes) !== lock.archive_sha256) throw new Error("Bend compiler archive checksum mismatch");
      const archive = join(scratch, "source.tar.gz");
      writeFileSync(archive, bytes, { mode: 0o600 });
      const extraction = Bun.spawn(["tar", "-xzf", archive, "-C", scratch,
        ...Object.keys(lock.files).map((file) => `${lock.archive_root}/${file}`)],
      { env: process.env, stdin: "ignore", stdout: "inherit", stderr: "inherit" });
      if (await extraction.exited !== 0) throw new Error("Pinned Bend source extraction failed");
      const extracted = join(scratch, lock.archive_root);
      verifyCompilerTree(extracted, lock);
      // Another setup may finish first. Never replace a compiler that is in use.
      if (existsSync(compilerDir)) verifyCompilerTree(compilerDir, lock);
      else renameSync(extracted, compilerDir);
      console.log(`Bend ${lock.version} compiler installed: ${compilerDir}`);
    } finally {
      rmSync(scratch, { recursive: true, force: true });
    }
  }
  if (options?.antt) {
    await setupAnTT(ANTT_LOCK_PATH);
  }
}
