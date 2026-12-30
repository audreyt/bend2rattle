// not Bend: file system staging and the manifest codec. src/retention/kernel.bend decides what may change.
import {
  copyFileSync,
  existsSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  realpathSync,
  renameSync,
  rmdirSync,
  rmSync,
  unlinkSync,
  writeFileSync,
} from "node:fs";
import { dirname, join, sep } from "node:path";
import { sha256Hex } from "./loader.ts";
import retention from "./retention/kernel.mjs";

export interface OutputFile {
  readonly relPath: string;
  readonly content: string | Uint8Array;
}

export interface KeptFile {
  readonly relPath: string;
  readonly reason: string;
}

export interface CommitHooks {
  readonly beforeSwap?: (relPath: string) => void;
  readonly beforeRemove?: (relPath: string) => void;
}

const MANIFEST_PATH = "bend2rattle.manifest.json";
export const WASM_PATH = "wasm/index.wasm";

// Exact relative paths that bend2rattle 0.1.0 could write (used only when an
// existing valid 0.1.0 bend2rattle.manifest.json has no generated_files table).
const LEGACY_010_COMMON = [
  "BUILD.bazel",
  "dependent.json",
  "proofs/Invariants.antt",
  "proofs/Lib.antt",
  "roundtrip/Back.bend",
  "roundtrip/CoreSpec.bend",
  "roundtrip/EffectsCore.bend",
  "roundtrip/bin.bend",
  "roundtrip/bin_lemmas.bend",
  "roundtrip/f32.bend",
  "roundtrip/guards.bend",
  "roundtrip/laws_core.bend",
  "roundtrip/meaning.bend",
  "roundtrip/ranges.bend",
  "roundtrip/syntax.bend",
  "roundtrip/u32_lemmas.bend",
  "roundtrip/word_lemmas.bend",
  "specs/Lib.antt",
  "src/callbacks.rt",
  "src/kernel.rt",
  "src/lib.rt",
  "validation/equivalence.bend",
  "validation/kernel.bend",
] as const;

function toBytes(content: string | Uint8Array): Buffer {
  return typeof content === "string" ? Buffer.from(content, "utf8") : Buffer.from(content);
}

function isSafeRelPath(relPath: string): boolean {
  if (!relPath || relPath.startsWith("/") || relPath.includes("\\") || relPath.includes("\0")) return false;
  const parts = relPath.split("/");
  return parts.every((part) => part.length > 0 && part !== "." && part !== "..");
}

function lstatOrNull(path: string) {
  try {
    return lstatSync(path);
  } catch (error) {
    if ((error as NodeJS.ErrnoException)?.code === "ENOENT") return null;
    throw error;
  }
}

/**
 * Inspect every segment of relPath inside outDir without following symlinks.
 * Returns "missing" if target does not exist yet (and all existing ancestors
 * are real directories), "file" if target is a regular file with real directory
 * ancestors, or a human-readable obstacle description if a symlink or wrong
 * entry type is encountered.
 */
function inspectRelPath(outDir: string, relPath: string): { kind: "missing" | "file" } | { kind: "blocked"; at: string; why: string } {
  if (!isSafeRelPath(relPath)) return { kind: "blocked", at: relPath, why: "unsafe relative path" };
  const parts = relPath.split("/");
  let cur = outDir;
  for (let i = 0; i < parts.length; i++) {
    const partial = parts.slice(0, i + 1).join("/");
    cur = join(cur, parts[i]!);
    const st = lstatOrNull(cur);
    if (!st) return { kind: "missing" };
    if (st.isSymbolicLink()) return { kind: "blocked", at: partial, why: "symlink" };
    if (i < parts.length - 1) {
      if (!st.isDirectory()) return { kind: "blocked", at: partial, why: "not a directory" };
    } else if (!st.isFile()) {
      return { kind: "blocked", at: partial, why: st.isDirectory() ? "directory" : "not a regular file" };
    }
  }
  return { kind: "file" };
}

function isInsideRealOut(realOut: string, target: string): boolean {
  const realParent = realpathSync(dirname(target));
  return realParent === realOut || realParent.startsWith(realOut.endsWith(sep) ? realOut : realOut + sep);
}

function collectLegacy010Files(outDir: string, manifest: Record<string, unknown>): Map<string, string> {
  const found = new Map<string, string>();
  const candidates: string[] = [...LEGACY_010_COMMON];
  const laws = Array.isArray(manifest.laws) ? manifest.laws : [];
  if (laws.some((l) => l && typeof l === "object" && (l as { placement?: unknown }).placement === "laws_module")) {
    candidates.push("src/laws.rt");
  }
  // 0.1.0 emitted src/main.rt and src/wire.rt only in binary (--wire) mode (rattle_binary in BUILD.bazel).
  if (
    inspectRelPath(outDir, "BUILD.bazel").kind === "file" &&
    readFileSync(join(outDir, "BUILD.bazel"), "utf8").includes("rattle_binary")
  ) {
    candidates.push("src/main.rt", "src/wire.rt");
  }
  const rtStat = lstatOrNull(join(outDir, "roundtrip"));
  if (rtStat && !rtStat.isSymbolicLink() && rtStat.isDirectory()) {
    for (const entry of readdirSync(join(outDir, "roundtrip"))) {
      if (/^LawsCore\d*\.bend$/.test(entry)) candidates.push(`roundtrip/${entry}`);
    }
  }
  for (const rel of candidates) {
    if (inspectRelPath(outDir, rel).kind === "file") found.set(rel, "legacy");
  }
  return found;
}

function readPreviousGenerated(outDir: string): Map<string, string> {
  const outStat = lstatOrNull(outDir);
  if (!outStat) return new Map();
  if (outStat.isSymbolicLink() || !outStat.isDirectory()) {
    throw new Error(`Refusing to write into ${outDir}: path is not a real directory (symlink or file).`);
  }
  const manifestCheck = inspectRelPath(outDir, MANIFEST_PATH);
  if (manifestCheck.kind === "missing") return new Map();
  if (manifestCheck.kind === "blocked") {
    throw new Error(`Refusing to overwrite ${manifestCheck.why} at ${manifestCheck.at}.`);
  }
  let parsed: unknown;
  try {
    parsed = JSON.parse(readFileSync(join(outDir, MANIFEST_PATH), "utf8"));
  } catch {
    throw new Error(
      `Refusing to overwrite existing ${MANIFEST_PATH} in ${outDir} (not a valid bend2rattle manifest). Move it or choose a separate --out directory.`,
    );
  }
  if (
    !parsed ||
    typeof parsed !== "object" ||
    Array.isArray(parsed) ||
    typeof (parsed as Record<string, unknown>).crate_name !== "string" ||
    !Array.isArray((parsed as Record<string, unknown>).runtime_defs)
  ) {
    throw new Error(
      `Refusing to overwrite existing ${MANIFEST_PATH} in ${outDir} (not created by bend2rattle). Move it or choose a separate --out directory.`,
    );
  }
  const record = parsed as Record<string, unknown>;
  if ("generated_files" in record) {
    const gf = record.generated_files;
    if (!gf || typeof gf !== "object" || Array.isArray(gf)) {
      throw new Error(`Invalid generated_files table in ${join(outDir, MANIFEST_PATH)}.`);
    }
    const prev = new Map<string, string>();
    for (const [rel, digest] of Object.entries(gf as Record<string, unknown>)) {
      // Only collectLegacy010Files may call a file "legacy".
      if (isSafeRelPath(rel) && typeof digest === "string" && digest !== "legacy") prev.set(rel, digest);
    }
    return prev;
  }
  return collectLegacy010Files(outDir, record);
}

/** The marker, legacy and same of src/retention/kernel.bend. */
function facts(recorded: string | undefined, bytes: Uint8Array) {
  return [recorded === "binary", recorded === "legacy", recorded === sha256Hex(bytes)] as const;
}

/**
 * The entry for the Wasm binary that --check expects. Another rustc gives other
 * bytes, so --check takes the digest that the manifest on disk has and compares
 * every other byte of that manifest. A tree of 0.7.0 or earlier has "binary".
 */
export function recordedWasm(outDir: string): string {
  const path = join(outDir, MANIFEST_PATH);
  const text = existsSync(path) ? readFileSync(path, "utf8") : "";
  return /^ {4}"wasm\/index\.wasm": "([0-9a-f]{64})",?$/m.exec(text)?.[1] ?? "binary";
}

/**
 * Attach a generated_files map (relPath -> sha256) to bend2rattle.manifest.json
 * so later runs know which files bend2rattle wrote and whether the user edited
 * any of them. `unbuilt` is the entry for a Wasm binary that is not in `files`.
 */
export function withGeneratedFiles(files: readonly OutputFile[], unbuilt?: string): OutputFile[] {
  const idx = files.findIndex((f) => f.relPath === MANIFEST_PATH);
  const manifestFile = files[idx];
  if (typeof manifestFile?.content !== "string") return [...files];
  const entries: [string, string][] = [];
  for (const file of files) {
    if (file.relPath === MANIFEST_PATH) continue;
    entries.push([file.relPath, sha256Hex(toBytes(file.content))]);
  }
  if (unbuilt !== undefined) entries.push([WASM_PATH, unbuilt]);
  entries.sort(([a], [b]) => a.localeCompare(b));
  const parsed = JSON.parse(manifestFile.content) as Record<string, unknown>;
  const updated = `${JSON.stringify({ ...parsed, generated_files: Object.fromEntries(entries) }, null, 2)}\n`;
  return files.map((f, i) => (i === idx ? { relPath: f.relPath, content: updated } : f));
}

function ensureDirTracked(dir: string, createdDirs: string[]): void {
  if (existsSync(dir)) return;
  const parent = dirname(dir);
  if (parent !== dir) ensureDirTracked(parent, createdDirs);
  mkdirSync(dir);
  createdDirs.push(dir);
}

/**
 * Safely and atomically write generated files into outDir and unlink only
 * unmodified stale files written by an earlier bend2rattle run. Never removes
 * user files, directories, symlinks, or anything outside outDir. If any swap
 * or unlink fails mid-commit, rolls back to the exact previous state.
 */
export function commitOutputFiles(
  outDir: string,
  files: readonly OutputFile[],
  inputs: readonly string[],
  hooks?: CommitHooks,
): { kept: KeptFile[] } {
  const prevFiles = readPreviousGenerated(outDir);
  // Two paths to one file can differ, for instance below a linked directory.
  const realInputs = new Set(inputs.map((p) => realpathSync(p)));
  const isInput = (target: string) => realInputs.has(realpathSync(target));
  const newPaths = new Set(files.map((f) => f.relPath));

  const unowned: string[] = [];
  const unhashed: string[] = [];
  const modified: string[] = [];
  const inputCollisions: string[] = [];

  for (const file of files) {
    const check = inspectRelPath(outDir, file.relPath);
    if (check.kind === "blocked") {
      throw new Error(
        `Refusing to write ${file.relPath} through ${check.why} at ${check.at}. Remove it or choose a separate --out directory.`,
      );
    }
    if (check.kind === "missing") continue;
    if (file.relPath === MANIFEST_PATH) continue; // validated in readPreviousGenerated
    const target = join(outDir, file.relPath);
    const diskBytes = readFileSync(target);
    const equal = diskBytes.equals(toBytes(file.content));
    const recorded = prevFiles.get(file.relPath);
    const input = isInput(target);
    if (!retention.refuse_write(equal, recorded !== undefined, input, ...facts(recorded, diskBytes))) continue;
    // Bend refused. This only picks the message.
    const why = input ? inputCollisions : recorded === undefined ? unowned : recorded === "binary" ? unhashed : modified;
    why.push(file.relPath);
  }

  if (inputCollisions.length) {
    throw new Error(
      `Refusing to overwrite input file(s): ${inputCollisions.join(", ")}. Choose a separate --out directory.`,
    );
  }
  if (unowned.length) {
    throw new Error(
      `Refusing to overwrite existing file(s) not written by bend2rattle: ${unowned.join(", ")}. Move or remove them, or choose a separate --out directory.`,
    );
  }
  if (unhashed.length) {
    throw new Error(
      `Refusing to overwrite file(s) without a recorded digest: ${unhashed.join(", ")} (bend2rattle 0.7.0 and earlier kept none, so an edit would not show). If you did not edit them, remove them and run again, or choose a separate --out directory.`,
    );
  }
  if (modified.length) {
    throw new Error(
      `Refusing to overwrite modified file(s): ${modified.join(", ")} (changed since bend2rattle wrote them). Back up or remove them, or choose a separate --out directory.`,
    );
  }

  const toRemove: string[] = [];
  const kept: KeptFile[] = [];
  const realOutBefore = existsSync(outDir) ? realpathSync(outDir) : null;

  for (const [relPath, recorded] of prevFiles) {
    if (newPaths.has(relPath)) continue;
    const check = inspectRelPath(outDir, relPath);
    if (check.kind === "missing") continue;
    if (check.kind === "blocked") {
      kept.push({ relPath, reason: `${check.why} at ${check.at} (not removed)` });
      continue;
    }
    const target = join(outDir, relPath);
    if (realOutBefore && !isInsideRealOut(realOutBefore, target)) {
      kept.push({ relPath, reason: "resolves outside --out (not removed)" });
      continue;
    }
    const input = isInput(target);
    if (retention.keep_stale(input, ...facts(recorded, readFileSync(target)))) {
      kept.push({ relPath, reason: input ? "input file (not removed)" : recorded === "binary"
        ? "no recorded digest; remove it yourself if no longer needed"
        : "modified since bend2rattle wrote it; remove it yourself if no longer needed" });
      continue;
    }
    toRemove.push(relPath);
  }

  // Stage all new files and back up overwritten/removed originals on the same
  // filesystem before touching any destination path.
  const createdDirs: string[] = [];
  ensureDirTracked(outDir, createdDirs);
  const realOut = realpathSync(outDir);
  const stageDir = mkdtempSync(join(outDir, ".bend2rattle-tmp-"));
  const newStage = join(stageDir, "new");
  const oldBackup = join(stageDir, "old");

  const swapped: { relPath: string; existed: boolean }[] = [];
  const removed: string[] = [];
  let committed = false;

  try {
    // Phase 1: stage all new files & back up every existing file we will touch.
    for (const file of files) {
      const staged = join(newStage, file.relPath);
      mkdirSync(dirname(staged), { recursive: true });
      writeFileSync(staged, file.content, { mode: 0o644 });
      const target = join(outDir, file.relPath);
      if (lstatOrNull(target)?.isFile()) {
        const backup = join(oldBackup, file.relPath);
        mkdirSync(dirname(backup), { recursive: true });
        copyFileSync(target, backup);
      }
    }
    for (const relPath of toRemove) {
      const target = join(outDir, relPath);
      const backup = join(oldBackup, relPath);
      mkdirSync(dirname(backup), { recursive: true });
      copyFileSync(target, backup);
    }

    // Phase 2: swap new files in atomically (manifest last), then unlink stale files.
    const ordered = [
      ...files.filter((f) => f.relPath !== MANIFEST_PATH),
      ...files.filter((f) => f.relPath === MANIFEST_PATH),
    ];
    for (const file of ordered) {
      const target = join(outDir, file.relPath);
      ensureDirTracked(dirname(target), createdDirs);
      if (!isInsideRealOut(realOut, target)) {
        throw new Error(`Refusing to write outside --out: ${file.relPath}`);
      }
      const existed = lstatOrNull(target)?.isFile() ?? false;
      hooks?.beforeSwap?.(file.relPath);
      renameSync(join(newStage, file.relPath), target);
      swapped.push({ relPath: file.relPath, existed });
    }
    for (const relPath of toRemove) {
      const target = join(outDir, relPath);
      const st = lstatOrNull(target);
      if (!st || st.isSymbolicLink() || !st.isFile() || !isInsideRealOut(realOut, target)) continue;
      hooks?.beforeRemove?.(relPath);
      unlinkSync(target);
      removed.push(relPath);
    }
    committed = true;
    return { kept };
  } catch (error) {
    if (!committed) {
      for (const relPath of removed.reverse()) {
        try {
          renameSync(join(oldBackup, relPath), join(outDir, relPath));
        } catch {}
      }
      for (const entry of swapped.reverse()) {
        const target = join(outDir, entry.relPath);
        try {
          if (entry.existed) renameSync(join(oldBackup, entry.relPath), target);
          else unlinkSync(target);
        } catch {}
      }
    }
    throw error;
  } finally {
    rmSync(stageDir, { recursive: true, force: true });
    if (!committed) {
      for (const dir of [...createdDirs].reverse()) {
        try {
          rmdirSync(dir);
        } catch {}
      }
    }
  }
}
