// Discover user AnTT theorem files and check source freshness against bend2rattle.manifest.json.
import { createHash } from "node:crypto";
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import { basename, dirname, join, resolve } from "node:path";
import type { CrateManifest } from "./prove.ts";

export interface UserTheoremFile {
  readonly label: string;
  readonly moduleName: string;
  readonly path: string;
}

function sha256Hex(bytes: Uint8Array): string {
  return createHash("sha256").update(bytes).digest("hex");
}

function toModuleIdent(filePath: string, used: Set<string>): string {
  const stem = basename(filePath, ".antt").replace(/[^A-Za-z0-9_]/g, "_");
  const base = /^[A-Za-z]/.test(stem) ? stem : `M_${stem}`;
  if (base !== "Lib" && !used.has(base)) {
    used.add(base);
    return base;
  }
  for (let n = 2; ; n++) {
    const cand = `${base}_${n}`;
    if (!used.has(cand)) {
      used.add(cand);
      return cand;
    }
  }
}

function collectAnttInDir(dirPath: string): string[] {
  const found: string[] = [];
  for (const entry of readdirSync(dirPath).sort()) {
    const full = join(dirPath, entry);
    const st = statSync(full);
    if (st.isFile() && entry.endsWith(".antt") && entry !== "Lib.antt") {
      found.push(full);
    }
  }
  return found;
}

export function collectTheoremFiles(crateDir: string, extraPaths: readonly string[]): UserTheoremFile[] {
  const seenPaths = new Set<string>();
  const usedMods = new Set<string>();
  const files: UserTheoremFile[] = [];

  const addFile = (filePath: string, label: string) => {
    const abs = resolve(filePath);
    if (seenPaths.has(abs)) return;
    seenPaths.add(abs);
    files.push({ label, moduleName: toModuleIdent(abs, usedMods), path: abs });
  };

  const theoremsDir = join(crateDir, "theorems");
  if (existsSync(theoremsDir) && statSync(theoremsDir).isDirectory()) {
    for (const full of collectAnttInDir(theoremsDir)) {
      addFile(full, `theorems/${basename(full)}`);
    }
  }

  for (const raw of extraPaths) {
    const abs = resolve(raw);
    if (!existsSync(abs)) {
      throw new Error(`Proof file or directory not found: ${raw}`);
    }
    const st = statSync(abs);
    if (st.isDirectory()) {
      const inDir = collectAnttInDir(abs);
      if (inDir.length === 0) {
        throw new Error(`No .antt files found in proof directory: ${raw}`);
      }
      for (const full of inDir) addFile(full, basename(full));
    } else if (st.isFile() && abs.endsWith(".antt")) {
      addFile(abs, basename(abs));
    } else {
      throw new Error(`Proof path must be a .antt file or directory: ${raw}`);
    }
  }

  return files;
}

function matchManifestKey(absPath: string, keys: readonly string[]): string | undefined {
  const normalized = absPath.replaceAll("\\", "/");
  const exact = keys.find((k) => normalized.endsWith(`/${k}`) || basename(absPath) === k);
  return exact;
}

/**
 * Verify that user-supplied Bend source files (`--kernel`, `--laws`) still match the SHA-256
 * hashes recorded in `bend2rattle.manifest.json`, so an old proof cannot pass against a stale spec.
 */
export function checkSourceFreshness(
  manifest: CrateManifest,
  crateDir: string,
  sources: { readonly kernel?: string; readonly laws?: string },
): string | undefined {
  if (!sources.kernel && !sources.laws) return undefined;
  const inputs = manifest.inputs;
  if (!inputs || Object.keys(inputs).length === 0) {
    return `Cannot verify source freshness: ${crateDir}/bend2rattle.manifest.json has no input hashes`;
  }
  const keys = Object.keys(inputs);
  const checkedRoots = new Set<string>();

  for (const [flag, raw] of [["--kernel", sources.kernel], ["--laws", sources.laws]] as const) {
    if (!raw) continue;
    const abs = resolve(raw);
    if (!existsSync(abs)) {
      return `Source file for ${flag} not found: ${raw}`;
    }
    const key = matchManifestKey(abs, keys);
    if (!key) {
      return `stale specification: ${basename(abs)} is not listed in ${crateDir}/bend2rattle.manifest.json inputs (${keys.join(", ")})`;
    }
    const actual = sha256Hex(readFileSync(abs));
    if (actual !== inputs[key]) {
      return `stale specification: ${key} has changed since ${crateDir} was generated (re-run b2r to update it)`;
    }
    // Infer the source root directory from the matched relative key and verify sibling local inputs.
    const parts = key.split("/");
    let root = dirname(abs);
    for (let i = 1; i < parts.length; i++) root = dirname(root);
    checkedRoots.add(root);
  }

  for (const root of checkedRoots) {
    for (const [rel, expected] of Object.entries(inputs)) {
      const candidate = join(root, rel);
      if (existsSync(candidate) && statSync(candidate).isFile()) {
        const actual = sha256Hex(readFileSync(candidate));
        if (actual !== expected) {
          return `stale specification: ${rel} has changed since ${crateDir} was generated (re-run b2r to update it)`;
        }
      }
    }
  }

  return undefined;
}
