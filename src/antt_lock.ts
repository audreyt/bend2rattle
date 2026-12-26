// Resolve, verify, install and drive the pinned AnTT executable from antt.lock.json.
import { createHash } from "node:crypto";
import {
  accessSync,
  chmodSync,
  constants,
  existsSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  renameSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { homedir } from "node:os";
import { dirname, isAbsolute, join, resolve } from "node:path";
import { isRecord } from "./prove_input.ts";

export const ANTT_LOCK_PATH = join(import.meta.dir, "..", "antt.lock.json");
const executable = process.platform === "win32" ? "antt.exe" : "antt";

export type AnTTNativeExt = "nat" | "char" | "string";

/**
 * Generated specs import `Prim.Native.Nat` and proofs use `grind`, both of which
 * require `nat`. Neither generated specs nor Rattle's core specs use `char` or `string`.
 */
export const DEFAULT_NATIVE_EXTENSIONS: readonly AnTTNativeExt[] = ["nat"];

export interface AnTTLock {
  readonly repository: string;
  readonly revision: string;
  readonly antt_dir: string;
  readonly rattle_dir: string;
  readonly rust_toolchain: string;
  readonly files: Record<string, string>;
}

export interface ResolvedAnTT {
  readonly antt: string;
  readonly anttHome: string;
  readonly rattle: string;
  readonly lock: AnTTLock;
  readonly lockSha256: string;
  readonly source: "env" | "rattle-root" | "cache";
}

export const ELEMENTARY_MODEL_FILES = [
  "Arc",
  "ArcTable",
  "CubeTable",
  "Double",
  "Exp",
  "ExpTable",
  "Log",
  "LogTable",
  "Ops",
  "Power",
  "QuarterTurns",
  "SineTable",
  "Trig",
] as const;

const MODEL_DEPS: Record<string, readonly string[]> = {
  arc_model: ["Arc", "ArcTable", "Double", "Exp", "Ops", "QuarterTurns"],
  exp_model: ["Exp", "ExpTable", "Double", "Ops", "QuarterTurns"],
  log_model: ["Log", "LogTable", "Double", "Exp", "Ops", "QuarterTurns"],
  power_model: ["Power", "CubeTable", "Double", "Exp", "ExpTable", "Log", "LogTable", "Ops", "QuarterTurns"],
  trig_model: ["Trig", "SineTable", "Double", "Exp", "Ops", "QuarterTurns"],
};

const REQUIRED_LOCK_FILES = [
  "antt/Cargo.toml",
  "antt/Cargo.lock",
  "antt/rust-toolchain.toml",
  "antt/lib/antt-project.json",
  "antt/lib/native/antt-project.json",
  "rattle/logic/semantics/integers/src/Integer.antt",
  "rattle/logic/semantics/integers/src/Lib.antt",
  "rattle/logic/semantics/ieee/src/Float.antt",
  "rattle/library/core/specs/Traits/Cmp.antt",
  "rattle/library/core/specs/Numbers/Int.antt",
  "rattle/library/core/specs/Numbers/Int/Conversions.antt",
  "rattle/library/core/specs/Numbers/Int/Operators.antt",
  "rattle/library/core/specs/Numbers/Int/Widths.antt",
  ...ELEMENTARY_MODEL_FILES.map((m) => `rattle/library/core/specs/Numbers/Elementary/Models/${m}.antt`),
];

function sha256Hex(bytes: string | Uint8Array): string {
  return createHash("sha256").update(bytes).digest("hex");
}

export function parseNativeExtensions(spec: string): AnTTNativeExt[] {
  const trimmed = spec.trim();
  if (trimmed === "" || trimmed === "none") return [];
  const raw = trimmed.split(",").map((s) => s.trim()).filter(Boolean);
  const out: AnTTNativeExt[] = [];
  for (const name of raw) {
    if (name !== "nat" && name !== "char" && name !== "string") {
      throw new TypeError(`Unknown AnTT native extension: ${name} (expected none, nat, char, string)`);
    }
    if (!out.includes(name)) out.push(name);
  }
  if (out.includes("char") && !out.includes("nat")) {
    throw new TypeError("AnTT native extension `char` requires `nat`");
  }
  if (out.includes("string") && (!out.includes("nat") || !out.includes("char"))) {
    throw new TypeError("AnTT native extension `string` requires `nat,char`");
  }
  return out;
}

export function validateAnTTLock(lock: unknown): asserts lock is AnTTLock {
  if (
    !isRecord(lock) || !isRecord(lock.files) ||
    lock.repository !== "https://github.com/anthropics/rattle" ||
    typeof lock.revision !== "string" || !/^[a-f0-9]{40}$/.test(lock.revision) ||
    lock.antt_dir !== "antt" ||
    lock.rattle_dir !== "rattle" ||
    typeof lock.rust_toolchain !== "string" || !/^[a-zA-Z0-9._-]+$/.test(lock.rust_toolchain)
  ) {
    throw new Error("Invalid AnTT lock metadata");
  }
  for (const [file, hash] of Object.entries(lock.files)) {
    if (
      isAbsolute(file) ||
      file.split("/").some((part) => !part || part === "." || part === "..") ||
      !(file.startsWith("antt/") || file.startsWith("rattle/")) ||
      !/^[a-zA-Z0-9_./-]+$/.test(file) ||
      typeof hash !== "string" || !/^[a-f0-9]{64}$/.test(hash)
    ) {
      throw new Error(`Invalid AnTT lock file entry: ${file}`);
    }
  }
  for (const required of REQUIRED_LOCK_FILES) {
    if (!Object.hasOwn(lock.files, required)) {
      throw new Error(`AnTT lock omits required file: ${required}`);
    }
  }
}

export function readAnTTLock(lockPath = ANTT_LOCK_PATH): { lock: AnTTLock; lockSha256: string } {
  const bytes = readFileSync(lockPath);
  const lockSha256 = sha256Hex(bytes);
  const lock: unknown = JSON.parse(bytes.toString("utf8"));
  validateAnTTLock(lock);
  return { lock, lockSha256 };
}

export function anttCacheDir(lockSha256: string): string {
  return resolve(
    process.env.XDG_CACHE_HOME || join(homedir(), ".cache"),
    "bend2rattle",
    "antt",
    lockSha256,
  );
}

export function anttRequirementsMessage(lock: AnTTLock): string {
  return `Building pinned AnTT ${lock.revision.slice(0, 12)} from source (needs git, Rust ${lock.rust_toolchain}/cargo, ~51 MB in cache plus ~1.5 GB temporary build space, ~8 min on first build)...`;
}

function isExecutable(path: string): boolean {
  try {
    accessSync(path, constants.X_OK);
    return statSync(path).isFile();
  } catch {
    return false;
  }
}

export function verifyAnTTTree(
  anttHome: string,
  rattle: string,
  lock: AnTTLock,
  allowSymlinks: boolean,
): void {
  for (const [rel, hash] of Object.entries(lock.files)) {
    const full = rel.startsWith("antt/")
      ? join(anttHome, rel.slice("antt/".length))
      : join(rattle, rel.slice("rattle/".length));
    if (!existsSync(full)) {
      throw new Error(`Pinned AnTT file missing: ${rel}`);
    }
    const stat = allowSymlinks ? statSync(full) : lstatSync(full);
    if (!stat.isFile() || (!allowSymlinks && stat.isSymbolicLink())) {
      throw new Error(`Pinned AnTT path is not a regular file: ${rel}`);
    }
    if (sha256Hex(readFileSync(full)) !== hash) {
      throw new Error(`Pinned AnTT checksum mismatch: ${rel}`);
    }
  }
}

/**
 * Find an installed AnTT that matches `antt.lock.json`:
 *   1. ANTT + ANTT_HOME + RATTLE environment variables
 *   2. RATTLE_ROOT (either repository root or its rattle/ subdirectory)
 *   3. Cached build installed by `b2r setup --antt`
 */
export function resolveAnTT(lockPath = ANTT_LOCK_PATH): ResolvedAnTT | undefined {
  const { lock, lockSha256 } = readAnTTLock(lockPath);

  if (process.env.ANTT && process.env.ANTT_HOME && process.env.RATTLE) {
    const antt = resolve(process.env.ANTT);
    const anttHome = resolve(process.env.ANTT_HOME);
    const rattle = resolve(process.env.RATTLE);
    if (!isExecutable(antt)) {
      throw new Error(`ANTT is not executable: ${antt}`);
    }
    verifyAnTTTree(anttHome, rattle, lock, true);
    return { antt, anttHome, rattle, lock, lockSha256, source: "env" };
  }

  if (process.env.RATTLE_ROOT) {
    const root = resolve(process.env.RATTLE_ROOT);
    const candidates: [string, string][] = [
      [join(root, "antt"), join(root, "rattle")],
      [resolve(root, "..", "antt"), root],
    ];
    for (const [anttHome, rattle] of candidates) {
      const antt = join(anttHome, "target/release", executable);
      if (isExecutable(antt) && existsSync(join(anttHome, "Cargo.toml"))) {
        verifyAnTTTree(anttHome, rattle, lock, true);
        return { antt, anttHome, rattle, lock, lockSha256, source: "rattle-root" };
      }
    }
  }

  const cacheDir = anttCacheDir(lockSha256);
  const cachedBin = join(cacheDir, "bin", executable);
  if (isExecutable(cachedBin)) {
    const anttHome = join(cacheDir, "antt");
    const rattle = join(cacheDir, "rattle");
    verifyAnTTTree(anttHome, rattle, lock, false);
    return { antt: cachedBin, anttHome, rattle, lock, lockSha256, source: "cache" };
  }

  return undefined;
}

async function runChecked(cmd: string[], cwd: string): Promise<void> {
  const proc = Bun.spawn(cmd, {
    cwd,
    env: process.env,
    stdin: "ignore",
    stdout: "inherit",
    stderr: "inherit",
  });
  const code = await proc.exited;
  if (code !== 0) {
    throw new Error(`Command failed (${code}): ${cmd.join(" ")}`);
  }
}

/**
 * Fetch the pinned rattle commit, verify checksums, build `antt` in release mode,
 * and stage the executable with its pinned standard library and spec files into cache.
 */
export async function setupAnTT(lockPath = ANTT_LOCK_PATH): Promise<ResolvedAnTT> {
  const { lock, lockSha256 } = readAnTTLock(lockPath);
  const cacheDir = anttCacheDir(lockSha256);
  const cachedBin = join(cacheDir, "bin", executable);
  if (isExecutable(cachedBin)) {
    verifyAnTTTree(join(cacheDir, "antt"), join(cacheDir, "rattle"), lock, false);
    console.log(`AnTT ${lock.revision.slice(0, 12)} verified: ${cacheDir}`);
    return {
      antt: cachedBin,
      anttHome: join(cacheDir, "antt"),
      rattle: join(cacheDir, "rattle"),
      lock,
      lockSha256,
      source: "cache",
    };
  }

  console.log(anttRequirementsMessage(lock));
  mkdirSync(dirname(cacheDir), { recursive: true });
  const scratch = mkdtempSync(join(dirname(cacheDir), ".setup-antt-"));
  try {
    const src = join(scratch, "src");
    mkdirSync(src, { recursive: true });
    await runChecked(["git", "init", "-q"], src);
    await runChecked(["git", "remote", "add", "origin", lock.repository], src);
    await runChecked(["git", "fetch", "--depth", "1", "origin", lock.revision], src);
    // Keep the bytes named by the lock, even with Git for Windows' CRLF setting.
    await runChecked(["git", "-c", "core.autocrlf=false", "checkout", "-q", "--detach", "FETCH_HEAD"], src);

    const anttSrc = join(src, lock.antt_dir);
    const rattleSrc = join(src, lock.rattle_dir);
    verifyAnTTTree(anttSrc, rattleSrc, lock, true);

    await runChecked(["cargo", "build", "--release", "-p", "antt"], anttSrc);
    const built = join(anttSrc, "target/release", executable);
    if (!isExecutable(built)) {
      throw new Error(`cargo build did not produce target/release/${executable}`);
    }

    const stage = join(scratch, "stage");
    mkdirSync(join(stage, "bin"), { recursive: true });
    const stagedBin = join(stage, "bin", executable);
    writeFileSync(stagedBin, readFileSync(built));
    chmodSync(stagedBin, 0o755);

    for (const [rel, hash] of Object.entries(lock.files)) {
      const bytes = readFileSync(join(src, rel));
      if (sha256Hex(bytes) !== hash) {
        throw new Error(`Checksum changed while staging: ${rel}`);
      }
      const dst = join(stage, rel);
      mkdirSync(dirname(dst), { recursive: true });
      writeFileSync(dst, bytes);
    }

    verifyAnTTTree(join(stage, "antt"), join(stage, "rattle"), lock, false);
    if (existsSync(cacheDir)) {
      verifyAnTTTree(join(cacheDir, "antt"), join(cacheDir, "rattle"), lock, false);
    } else {
      renameSync(stage, cacheDir);
    }
    console.log(`AnTT ${lock.revision.slice(0, 12)} installed: ${cacheDir}`);
    return {
      antt: cachedBin,
      anttHome: join(cacheDir, "antt"),
      rattle: join(cacheDir, "rattle"),
      lock,
      lockSha256,
      source: "cache",
    };
  } finally {
    rmSync(scratch, { recursive: true, force: true });
  }
}

let cachedModelUnfolds: Map<string, string[]> | undefined;
let cachedModelRoot: string | undefined;

export function elementaryUnfolds(rattleDir: string, specText: string): {
  imports: string[];
  names: string[];
} {
  if (!cachedModelUnfolds || cachedModelRoot !== rattleDir) {
    cachedModelUnfolds = new Map();
    cachedModelRoot = rattleDir;
    const base = join(rattleDir, "library/core/specs/Numbers/Elementary/Models");
    for (const mod of ELEMENTARY_MODEL_FILES) {
      const text = readFileSync(join(base, `${mod}.antt`), "utf8");
      const defs: string[] = [];
      for (const m of text.matchAll(/^unfoldable pub ([A-Za-z0-9_'-]+)/gm)) {
        defs.push(m[1]!);
      }
      cachedModelUnfolds.set(mod, defs);
    }
  }
  const mods = new Set<string>();
  for (const [alias, deps] of Object.entries(MODEL_DEPS)) {
    if (specText.includes(`b2r_core.${alias}.`)) {
      for (const d of deps) mods.add(d);
    }
  }
  const imports: string[] = [];
  const names: string[] = [];
  for (const mod of [...mods].sort()) {
    const defs = cachedModelUnfolds.get(mod) ?? [];
    if (defs.length === 0) continue;
    const path = `Rattle.core.specs.Numbers.Elementary.Models.${mod}`;
    imports.push(`use ${path}`);
    for (const d of defs) names.push(`${path}.${d}`);
  }
  return { imports, names };
}

function copyAnttTree(srcDir: string, dstDir: string): void {
  mkdirSync(dstDir, { recursive: true });
  for (const entry of readdirSync(srcDir)) {
    const src = join(srcDir, entry);
    const dst = join(dstDir, entry);
    const st = statSync(src);
    if (st.isDirectory()) copyAnttTree(src, dst);
    else if (st.isFile() && entry.endsWith(".antt")) writeFileSync(dst, readFileSync(src));
  }
}

function nativeField(exts: readonly AnTTNativeExt[]): { "native-extensions": readonly AnTTNativeExt[] } | Record<string, never> {
  return exts.length > 0 ? { "native-extensions": exts } : {};
}

/**
 * Create the AnTT dependency projects (`RattleIntegers`, `RattleIeee`,
 * `RattleGenerated`, `RattleCoreSpecs`) inside `baseDir`.
 */
export function setupAnTTDeps(
  baseDir: string,
  resolved: ResolvedAnTT,
  nativeExtensions: readonly AnTTNativeExt[] = DEFAULT_NATIVE_EXTENSIONS,
): void {
  const stdDir = join(resolved.anttHome, "lib");
  const nativeDir = join(resolved.anttHome, "lib/native");
  const natOnly: readonly AnTTNativeExt[] = nativeExtensions.includes("nat") ? ["nat"] : [];

  const integersDir = join(baseDir, "rattleintegers");
  const ieeeDir = join(baseDir, "rattleieee");
  const genDir = join(baseDir, "rattlegenerated");
  const coreDir = join(baseDir, "rattlecore");

  copyAnttTree(join(resolved.rattle, "logic/semantics/integers/src"), join(integersDir, "src"));
  copyAnttTree(join(resolved.rattle, "logic/semantics/ieee/src"), join(ieeeDir, "src"));
  mkdirSync(join(genDir, "src"), { recursive: true });
  mkdirSync(join(coreDir, "src/Traits"), { recursive: true });
  mkdirSync(join(coreDir, "src/Lemmas"), { recursive: true });
  mkdirSync(join(coreDir, "src/Numbers/Int"), { recursive: true });
  mkdirSync(join(coreDir, "src/Numbers/Elementary/Models"), { recursive: true });

  writeFileSync(
    join(integersDir, "antt-project.json"),
    JSON.stringify({
      name: "RattleIntegers",
      mounts: { native: nativeDir, std: stdDir },
      ...nativeField(natOnly),
    }, null, 2),
  );

  writeFileSync(
    join(ieeeDir, "antt-project.json"),
    JSON.stringify({
      name: "RattleIeee",
      mounts: { RattleIntegers: "../rattleintegers", native: nativeDir, std: stdDir },
      ...nativeField(natOnly),
    }, null, 2),
  );

  writeFileSync(
    join(genDir, "antt-project.json"),
    JSON.stringify({
      name: "RattleGenerated",
      mounts: { RattleIntegers: "../rattleintegers", native: nativeDir, std: stdDir },
      ...nativeField(nativeExtensions),
    }, null, 2),
  );
  writeFileSync(join(genDir, "src/Lib.antt"), "pub mod Prelude\n");
  writeFileSync(
    join(genDir, "src/Prelude.antt"),
    [
      "-- Pure subset of RattleGenerated.Prelude (omits Hoare-triple and target-machine clauses).",
      "pub from Prim.Native.Nat use",
      "    bit_and, bit_or, bit_xor, max, min, ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌<◌, ◌^◌, ◌≤◌",
      "pub from RattleIntegers.Integer use pos, ℤ, ◌*ℤ◌, ◌+ℤ◌, ◌-ℤ◌, ◌<ℤ◌, ◌>ℤ◌, ◌≤ℤ◌, ◌≥ℤ◌",
      "pub from native.Bool use eqb, leb, ltb",
      "pub from native.List use drop, length, take",
      "pub from std.Bool use Bool, cond, false, not, true, ◌&&◌, ◌||◌",
      "pub from std.List use List, [], ◌++◌, ◌∷◌",
      "pub from std.Logic use Lift, inl, inr, ◌↔◌, ◌≢◌, ◌⊎◌",
      "pub from std.Option use Option, none as None, some as Some",
      "pub from std.Path use refl, ◌≡◌",
      "",
      "pub data Result (T E : Type 0) : Type 0 where",
      "  Ok : T → Result T E",
      "  Err : E → Result T E",
      "",
    ].join("\n"),
  );

  const realCoreSpecs = join(resolved.rattle, "library/core/specs");
  for (const name of ["Conversions", "Operators", "Widths"]) {
    writeFileSync(
      join(coreDir, `src/Numbers/Int/${name}.antt`),
      readFileSync(join(realCoreSpecs, `Numbers/Int/${name}.antt`)),
    );
  }
  for (const name of ELEMENTARY_MODEL_FILES) {
    writeFileSync(
      join(coreDir, `src/Numbers/Elementary/Models/${name}.antt`),
      readFileSync(join(realCoreSpecs, `Numbers/Elementary/Models/${name}.antt`)),
    );
  }

  const intOrig = readFileSync(join(realCoreSpecs, "Numbers/Int.antt"), "utf8");
  writeFileSync(
    join(coreDir, "src/Numbers/Int.antt"),
    intOrig.replace(/^pub mod Duration\r?\n/m, ""),
  );

  const cmpOrig = readFileSync(join(realCoreSpecs, "Traits/Cmp.antt"), "utf8");
  writeFileSync(
    join(coreDir, "src/Traits/Cmp.antt"),
    cmpOrig
      .replace(/^from Rattle\.core\.specs\.Sequences\.Slice use HasAt\r?\n/m, "")
      .replace(/^  abbrev pub IsSorted :[\s\S]*?\n\n/m, "\n"),
  );

  writeFileSync(join(coreDir, "src/Lemmas.antt"), "pub mod Auto\n");
  writeFileSync(
    join(coreDir, "src/Lemmas/Auto.antt"),
    [
      "-- Standalone placeholder ruleset for generated law proofs (no axioms).",
      "from std.Bool use Bool",
      "from std.Path use refl, ◌≡◌",
      "pub bool_refl : (b : Bool) → b ≡ b",
      "bool_refl _ = refl",
      "pub ruleset with_elements = (bool_refl)",
      "",
    ].join("\n"),
  );

  writeFileSync(
    join(coreDir, "antt-project.json"),
    JSON.stringify({
      name: "RattleCoreSpecs",
      mounts: {
        "Rattle.core.specs": ".",
        RattleGenerated: "../rattlegenerated",
        RattleIeee: "../rattleieee",
        RattleIntegers: "../rattleintegers",
        native: nativeDir,
        std: stdDir,
      },
      ...nativeField(nativeExtensions),
    }, null, 2),
  );
  writeFileSync(
    join(coreDir, "src/Lib.antt"),
    [
      "pub mod Traits",
      "pub mod Lemmas",
      "pub mod Numbers",
      "pub use Rattle.core.specs.Numbers.Elementary.Models.Arc as arc_model",
      "pub use Rattle.core.specs.Numbers.Elementary.Models.Exp as exp_model",
      "pub use Rattle.core.specs.Numbers.Elementary.Models.Log as log_model",
      "pub use Rattle.core.specs.Numbers.Elementary.Models.Power as power_model",
      "pub use Rattle.core.specs.Numbers.Elementary.Models.Trig as trig_model",
      "",
    ].join("\n"),
  );
  writeFileSync(join(coreDir, "src/Traits.antt"), "pub mod Cmp\n");
  writeFileSync(join(coreDir, "src/Numbers.antt"), "pub mod Int\npub mod Elementary\n");
  writeFileSync(join(coreDir, "src/Numbers/Elementary.antt"), "pub mod Models\n");
  writeFileSync(
    join(coreDir, "src/Numbers/Elementary/Models.antt"),
    ELEMENTARY_MODEL_FILES.map((m) => `pub mod ${m}`).join("\n") + "\n",
  );
}

export interface BatchModule {
  readonly id: string;
  readonly specContent: string;
  readonly verifyContent: string;
}

export interface ModuleCheckResult {
  readonly id: string;
  readonly specAdmitted: number;
  readonly specRejected: number;
  readonly verifyAdmitted: number;
  readonly verifyRejected: number;
  readonly verifyHoles: number;
  readonly ok: boolean;
  readonly errors: string[];
}

export interface BatchCheckResult {
  readonly elapsedSec: number;
  readonly exitCode: number;
  readonly results: Map<string, ModuleCheckResult>;
  readonly rawStderr: string;
}

export async function runAnTTBatch(
  depsBaseDir: string,
  batchDir: string,
  batchName: string,
  items: readonly BatchModule[],
  resolved: ResolvedAnTT,
  options?: {
    jobs?: number;
    stepLimit?: number;
    memoryLimit?: string;
    timeoutMs?: number;
    nativeExtensions?: readonly AnTTNativeExt[];
  },
): Promise<BatchCheckResult> {
  const nativeExtensions = options?.nativeExtensions ?? DEFAULT_NATIVE_EXTENSIONS;
  const srcDir = join(batchDir, "src");
  mkdirSync(srcDir, { recursive: true });
  writeFileSync(
    join(batchDir, "antt-project.json"),
    JSON.stringify({
      name: batchName,
      mounts: {
        "Rattle.core.specs": join(depsBaseDir, "rattlecore"),
        RattleGenerated: join(depsBaseDir, "rattlegenerated"),
        RattleIeee: join(depsBaseDir, "rattleieee"),
        RattleIntegers: join(depsBaseDir, "rattleintegers"),
        native: join(resolved.anttHome, "lib/native"),
        std: join(resolved.anttHome, "lib"),
      },
      ...nativeField(nativeExtensions),
    }, null, 2),
  );

  const libLines: string[] = [];
  for (const item of items) {
    const specMod = `Spec_${item.id}`;
    const verMod = `Verify_${item.id}`;
    libLines.push(`pub mod ${specMod}`, `pub mod ${verMod}`);
    writeFileSync(join(srcDir, `${specMod}.antt`), item.specContent);
    writeFileSync(join(srcDir, `${verMod}.antt`), item.verifyContent);
  }
  writeFileSync(join(srcDir, "Lib.antt"), libLines.join("\n") + "\n");

  const jobs = options?.jobs ?? 4;
  const cmd = [
    resolved.antt,
    "check",
    "-j",
    String(jobs),
    "--memory-limit",
    options?.memoryLimit ?? "2GiB",
    ...(options?.stepLimit ? ["--step-limit", String(options.stepLimit)] : []),
    batchDir,
  ];

  const anttCache = join(depsBaseDir, "antt-cache");
  mkdirSync(anttCache, { recursive: true });
  const t0 = performance.now();
  const proc = Bun.spawn(cmd, {
    env: { ...process.env, TERM: "dumb", XDG_CACHE_HOME: anttCache },
    stdout: "pipe",
    stderr: "pipe",
    timeout: options?.timeoutMs ?? 180_000,
  });
  const [stdout, stderr, exitCode] = await Promise.all([
    new Response(proc.stdout).text(),
    new Response(proc.stderr).text(),
    proc.exited,
  ]);
  const elapsedSec = (performance.now() - t0) / 1000;

  const combined = `${stdout}\n${stderr}`;
  const results = new Map<string, ModuleCheckResult>();
  const summaryMap = new Map<string, { admitted: number; rejected: number; holes: number; stopped: boolean; outsideErrors: boolean }>();
  const errorMap = new Map<string, string[]>();

  const summaryRe = /(?:^|[\\/])(Spec|Verify)_([A-Za-z0-9_]+)\.antt:\s+(\d+) declaration\(s\) admitted,\s+(\d+) rejected,\s+(\d+) with holes(.*)/;
  const cachedRe = /(?:^|[\\/])(Spec|Verify)_([A-Za-z0-9_]+)\.antt:\s+(\d+) declaration\(s\) admitted \(unchanged since it was last checked/;
  const errorRe = /(?:^|[\\/])(Spec|Verify)_([A-Za-z0-9_]+)\.antt:(\d+:\d+:.*)/;

  for (const line of combined.split("\n")) {
    const sm = summaryRe.exec(line);
    if (sm) {
      const key = `${sm[1]}_${sm[2]}`;
      const tail = sm[6] ?? "";
      summaryMap.set(key, {
        admitted: Number(sm[3]),
        rejected: Number(sm[4]),
        holes: Number(sm[5]),
        stopped: tail.includes("stopped") || tail.includes("not accepted"),
        outsideErrors: tail.includes("error"),
      });
      continue;
    }
    const cm = cachedRe.exec(line);
    if (cm) {
      const key = `${cm[1]}_${cm[2]}`;
      summaryMap.set(key, {
        admitted: Number(cm[3]),
        rejected: 0,
        holes: 0,
        stopped: false,
        outsideErrors: false,
      });
      continue;
    }
    const em = errorRe.exec(line);
    if (em && !/^\d+:\d+:\s*warning:/.test(em[3]!)) {
      const key = `${em[1]}_${em[2]}`;
      const list = errorMap.get(key) ?? [];
      if (list.length < 5) list.push(`${em[1]}:${em[3]!.trim()}`);
      errorMap.set(key, list);
    }
  }

  for (const item of items) {
    const s = summaryMap.get(`Spec_${item.id}`);
    const v = summaryMap.get(`Verify_${item.id}`);
    const errs = [...(errorMap.get(`Spec_${item.id}`) ?? []), ...(errorMap.get(`Verify_${item.id}`) ?? [])];
    const specOk = !!s && s.rejected === 0 && s.holes === 0 && !s.stopped && !s.outsideErrors;
    const verifyOk = !!v && v.admitted > 0 && v.rejected === 0 && v.holes === 0 && !v.stopped && !v.outsideErrors;
    results.set(item.id, {
      id: item.id,
      specAdmitted: s?.admitted ?? 0,
      specRejected: s?.rejected ?? 0,
      verifyAdmitted: v?.admitted ?? 0,
      verifyRejected: v?.rejected ?? 0,
      verifyHoles: v?.holes ?? 0,
      ok: specOk && verifyOk && errs.length === 0,
      errors: errs,
    });
  }

  return { elapsedSec, exitCode, results, rawStderr: stderr };
}
