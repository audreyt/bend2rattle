// CLI driver for `b2r lean`: load verified Bend inputs, lower structural IR,
// emit dependency-free Lean 4.37.1 (`B2R.lean`), run elaboration & axiom checks,
// and atomically publish into a fresh directory (or verify byte-for-byte with --check).
import {
  lstatSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  renameSync,
  rmdirSync,
  rmSync,
  statSync,
  writeFileSync,
  type Stats,
} from "node:fs";
import { basename, dirname, join, resolve } from "node:path";
import { ALLOWED_LEAN_AXIOMS, checkLean, PINNED_LEAN_VERSION, type LeanCheckResult } from "./lean_check.ts";
import { emitLean } from "./lean.ts";
import { Bend2RattleUnsupportedError, extractIrModule, type IrModule } from "./ir.ts";
import { defaultLock, loadVerifiedBendBundle, sha256Hex, type LoadedBendBundle } from "./loader.ts";

export const LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.1\n";

export const LAKEFILE_TOML = [
  'name = "b2r"',
  'version = "0.1.0"',
  'defaultTargets = ["B2R"]',
  "",
  "[[lean_lib]]",
  'name = "B2R"',
  "",
].join("\n");

export const LEAN_NOTE =
  "Note: Lean checked the generated B2R.lean specification and law theorems in dependency-free Lean 4.37.1 (import Std, no Mathlib). " +
  "This does not check Bend read-back equivalence, Rust/WebAssembly/machine code, or application semantics.";

const LEAN_USAGE = `usage: b2r lean --kernel FILE.bend [--laws FILE.bend] [--proof PROOF.bend] --out FRESH_DIR [--check] [--json]

Translate Bend structural IR to dependency-free Lean 4.37.1 (import Std, namespace B2R),
check elaboration and axioms with Lean, and atomically publish B2R.lean, lean-toolchain,
and lakefile.toml into a fresh directory.

Options:
  --kernel FILE.bend      Bend kernel source file (required)
  --laws FILE.bend        Bend laws file (without --proof, Lean proves laws independently)
  --proof PROOF.bend      Bend proof file only (requires --laws; never accepts Lean files)
  --out FRESH_DIR         fresh output directory (must not exist unless --check is set)
  --check                 compare existing --out against fresh emission byte for byte and recheck
  --json                  print structured JSON result to stdout
  --compiler-lock FILE    override Bend compiler lock file
  --compiler-cache DIR    override Bend compiler cache directory
  -h, --help              show this help

Exit codes:
  0  Lean elaboration and axiom checks passed (and files published or verified byte for byte)
  1  Bend/IR/Lean verification failed, unsupported input, existing --out, link, or --check mismatch
  2  Invalid arguments, missing input file, or missing Bend/Lean toolchain
  3  Lean check timed out or hit a resource limit`;

const EXPECTED_FILE_NAMES = ["B2R.lean", "lean-toolchain", "lakefile.toml"] as const;
type ExpectedFileName = (typeof EXPECTED_FILE_NAMES)[number];

const VALUE_OPTIONS: ReadonlySet<string> = new Set([
  "--kernel",
  "--laws",
  "--proof",
  "--out",
  "--compiler-lock",
  "--compiler-cache",
]);

const SWITCH_OPTIONS: ReadonlySet<string> = new Set(["--check", "--json"]);

export type LeanCliStage =
  | "args"
  | "preflight"
  | "bend"
  | "ir"
  | "emit"
  | "compare"
  | "lean_check"
  | "publish"
  | "complete";

export interface LeanFileDigest {
  readonly path: ExpectedFileName;
  readonly bytes: number;
  readonly sha256: string;
}

export interface LeanCheckSummary {
  readonly ok: boolean;
  readonly expectedLaws: number;
  readonly checkedLaws: number;
  readonly axioms: readonly string[];
  readonly leanVersion: string;
}

export interface LeanCliResult {
  readonly ok: boolean;
  readonly exitCode: 0 | 1 | 2 | 3;
  readonly mode: "publish" | "check";
  readonly stage: LeanCliStage;
  readonly out: string | null;
  readonly toolchain: string;
  readonly inputs: {
    readonly kernel: string | null;
    readonly laws: string | null;
    readonly proof: string | null;
    readonly hashes?: Readonly<Record<string, string>>;
  };
  readonly bend: {
    readonly compilerVersion?: string;
    readonly proofSupplied: boolean;
    readonly proofVerified: boolean;
    readonly lawsProvedInBend: boolean;
  };
  readonly ir?: {
    readonly adts: number;
    readonly defs: number;
    readonly laws: number;
    readonly lawNames: readonly string[];
  };
  readonly files?: readonly LeanFileDigest[];
  readonly check?: LeanCheckSummary;
  readonly claims: {
    readonly leanElaborated: boolean;
    readonly axiomsChecked: boolean;
    readonly dependencyFreeStdOnly: true;
    readonly mathlibChecked: false;
    readonly bendReadBackChecked: false;
    readonly rustOrMachineCodeChecked: false;
    readonly applicationSemanticsChecked: false;
  };
  readonly elapsedSec: number;
  readonly error?: string;
  readonly hint?: string;
  readonly note: string;
}

interface ParsedLeanArgs {
  readonly kernel: string;
  readonly laws?: string;
  readonly proof?: string;
  readonly out: string;
  readonly check: boolean;
  readonly json: boolean;
  readonly compilerLock: string;
  readonly compilerCache?: string;
}

interface GeneratedFile {
  readonly name: ExpectedFileName;
  readonly bytes: Buffer;
  readonly digest: LeanFileDigest;
}

class LeanCliError extends Error {
  constructor(
    readonly exitCode: 1 | 2 | 3,
    readonly stage: LeanCliStage,
    message: string,
    readonly hint?: string,
    readonly checkSummary?: LeanCheckSummary,
  ) {
    super(message);
    this.name = "LeanCliError";
  }
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function errnoCode(error: unknown): string | undefined {
  if (typeof error !== "object" || error === null || !("code" in error)) return undefined;
  return typeof error.code === "string" ? error.code : undefined;
}

function errorMessage(error: unknown): string {
  return error instanceof Error ? error.message : String(error);
}

function lstatOrNull(targetPath: string): Stats | null {
  try {
    return lstatSync(targetPath);
  } catch (error) {
    if (errnoCode(error) === "ENOENT") return null;
    throw error;
  }
}

function statOrNull(targetPath: string): Stats | null {
  try {
    return statSync(targetPath);
  } catch (error) {
    if (errnoCode(error) === "ENOENT") return null;
    throw error;
  }
}

function isDarwinSystemLink(p: string): boolean {
  return process.platform === "darwin" && (p === "/tmp" || p === "/var" || p === "/etc");
}

function normalizeSystemPrefix(p: string): string {
  if (process.platform !== "darwin") return p;
  if (p === "/tmp" || p.startsWith("/tmp/")) return `/private${p}`;
  if (p === "/var" || p.startsWith("/var/")) return `/private${p}`;
  if (p === "/etc" || p.startsWith("/etc/")) return `/private${p}`;
  return p;
}

function parseLeanArgs(argv: readonly string[]): ParsedLeanArgs {
  const values = new Map<string, string>();
  const switches = new Set<string>();

  for (let i = 0; i < argv.length; i++) {
    const raw = argv[i];
    if (raw === undefined || raw.length === 0) {
      throw new LeanCliError(2, "args", "Empty CLI argument.", "Run `b2r lean --help` for usage.");
    }
    if (raw.includes("\0")) {
      throw new LeanCliError(2, "args", "CLI arguments must not contain NUL bytes.");
    }

    let flag = raw;
    let inlineValue: string | undefined;
    const eqIndex = raw.indexOf("=");
    if (raw.startsWith("--") && eqIndex > 2) {
      const candidate = raw.slice(0, eqIndex);
      if (VALUE_OPTIONS.has(candidate)) {
        flag = candidate;
        inlineValue = raw.slice(eqIndex + 1);
      } else if (SWITCH_OPTIONS.has(candidate)) {
        throw new LeanCliError(
          2,
          "args",
          `Option ${candidate} does not take a value.`,
          "Pass it as a bare flag (run `b2r lean --help` for usage).",
        );
      }
    }

    if (switches.has(flag) || values.has(flag)) {
      throw new LeanCliError(
        2,
        "args",
        `Option ${flag} was passed more than once.`,
        "Pass each option at most once (run `b2r lean --help` for usage).",
      );
    }

    if (SWITCH_OPTIONS.has(flag)) {
      switches.add(flag);
      continue;
    }

    if (!VALUE_OPTIONS.has(flag)) {
      if (!flag.startsWith("-")) {
        throw new LeanCliError(
          2,
          "args",
          `Unexpected positional argument: ${flag}.`,
          "Pass inputs with `--kernel FILE.bend --out FRESH_DIR` (run `b2r lean --help` for usage).",
        );
      }
      throw new LeanCliError(
        2,
        "args",
        `Unknown option for lean: ${flag}.`,
        "Run `b2r lean --help` to see supported options.",
      );
    }

    let val: string | undefined;
    if (inlineValue !== undefined) {
      val = inlineValue;
    } else {
      val = argv[++i];
      if (val !== undefined && (val.startsWith("--") || val === "-h")) {
        throw new LeanCliError(
          2,
          "args",
          `Option ${flag} requires a value.`,
          "Run `b2r lean --help` for usage.",
        );
      }
    }

    if (val === undefined || val.length === 0) {
      throw new LeanCliError(
        2,
        "args",
        `Option ${flag} requires a non-empty value.`,
        "Run `b2r lean --help` for usage.",
      );
    }
    if (val.includes("\0")) {
      throw new LeanCliError(2, "args", `Option ${flag} value must not contain NUL bytes.`);
    }
    values.set(flag, val);
  }

  const kernel = values.get("--kernel");
  if (!kernel) {
    throw new LeanCliError(
      2,
      "args",
      "Missing required option: --kernel FILE.bend.",
      "Pass `--kernel FILE.bend --out FRESH_DIR` (run `b2r lean --help` for usage).",
    );
  }
  const out = values.get("--out");
  if (!out) {
    throw new LeanCliError(
      2,
      "args",
      "Missing required option: --out FRESH_DIR.",
      "Pass `--kernel FILE.bend --out FRESH_DIR` (run `b2r lean --help` for usage).",
    );
  }
  const laws = values.get("--laws");
  const proof = values.get("--proof");
  if (proof && !laws) {
    throw new LeanCliError(
      2,
      "args",
      "--proof requires --laws FILE.bend.",
      "Pass `--laws LAWS.bend` alongside `--proof PROOF.bend`, or omit `--proof`.",
    );
  }

  if (proof && proof.toLowerCase().endsWith(".lean")) {
    throw new LeanCliError(
      2,
      "args",
      `--proof accepts a Bend proof file (.bend) only, not a Lean file (${proof}).`,
      "User Lean proof injection is not allowed; omit --proof to let Lean prove --laws independently, or pass a Bend PROOF.bend file.",
    );
  }

  for (const [flag, path] of [
    ["--kernel", kernel],
    ...(laws ? ([["--laws", laws]] as const) : []),
    ...(proof ? ([["--proof", proof]] as const) : []),
  ] as const) {
    if (!path.endsWith(".bend")) {
      throw new LeanCliError(
        2,
        "args",
        `${flag} expects a .bend source file, got: ${path}.`,
        "Pass a Bend .bend file (run `b2r lean --help` for usage).",
      );
    }
  }

  return {
    kernel,
    laws,
    proof,
    out,
    check: switches.has("--check"),
    json: switches.has("--json"),
    compilerLock: values.get("--compiler-lock") ?? defaultLock,
    compilerCache: values.get("--compiler-cache"),
  };
}

function validateInputFiles(opts: ParsedLeanArgs): void {
  const labeled: readonly (readonly [string, string])[] = [
    ["--kernel", opts.kernel],
    ...(opts.laws ? ([["--laws", opts.laws]] as const) : []),
    ...(opts.proof ? ([["--proof", opts.proof]] as const) : []),
  ];

  const seenReal = new Map<string, string>();
  for (const [flag, rawPath] of labeled) {
    const abs = resolve(rawPath);
    const st = statOrNull(abs);
    if (!st) {
      throw new LeanCliError(
        2,
        "preflight",
        `Input file for ${flag} not found: ${rawPath}.`,
        `Check the path passed to ${flag}.`,
      );
    }
    if (!st.isFile()) {
      throw new LeanCliError(
        2,
        "preflight",
        `Input path for ${flag} is not a regular file: ${rawPath}.`,
        `Pass a regular .bend file to ${flag}.`,
      );
    }
    const real = realpathSync(abs);
    const prevFlag = seenReal.get(real);
    if (prevFlag) {
      throw new LeanCliError(
        2,
        "preflight",
        `${prevFlag} and ${flag} resolve to the same file (${real}).`,
        "Pass distinct .bend files for --kernel, --laws, and --proof.",
      );
    }
    seenReal.set(real, flag);
  }

  const lockAbs = resolve(opts.compilerLock);
  const lockStat = statOrNull(lockAbs);
  if (!lockStat || !lockStat.isFile()) {
    throw new LeanCliError(
      2,
      "preflight",
      `Bend compiler lock file not found: ${opts.compilerLock}.`,
      "Check the path passed to --compiler-lock.",
    );
  }
}

function assertCleanAncestorForPublish(outDir: string): string {
  const existingOut = lstatOrNull(outDir);
  if (existingOut !== null) {
    throw new LeanCliError(
      1,
      "preflight",
      `Refusing to overwrite existing output path: ${outDir}.`,
      "Pass a fresh --out directory that does not exist yet, or pass --check to verify an existing output directory.",
    );
  }

  let cur = dirname(outDir);
  while (true) {
    const st = lstatOrNull(cur);
    if (st !== null) {
      if (st.isSymbolicLink() && !isDarwinSystemLink(cur)) {
        throw new LeanCliError(
          1,
          "preflight",
          `Refusing to publish under symlinked directory: ${cur}.`,
          "Pass a fresh --out path whose existing parent directory is a real directory.",
        );
      }
      const targetStat = statOrNull(cur);
      if (!targetStat || !targetStat.isDirectory()) {
        throw new LeanCliError(
          1,
          "preflight",
          `Existing ancestor of --out is not a directory: ${cur}.`,
          "Choose a valid parent directory for --out.",
        );
      }
      const realAnc = realpathSync(cur);
      if (realAnc !== normalizeSystemPrefix(cur)) {
        throw new LeanCliError(
          1,
          "preflight",
          `Refusing to publish through symlinked path: ${cur} (resolves to ${realAnc}).`,
          "Pass a fresh --out path with real directory ancestors.",
        );
      }
      return cur;
    }
    const parent = dirname(cur);
    if (parent === cur) {
      throw new LeanCliError(1, "preflight", `Cannot locate an existing parent directory for ${outDir}.`);
    }
    cur = parent;
  }
}

function readAndVerifyCheckOut(outDir: string): Map<ExpectedFileName, Buffer> {
  const outLstat = lstatOrNull(outDir);
  if (!outLstat) {
    throw new LeanCliError(
      1,
      "preflight",
      `Output directory not found for --check: ${outDir}.`,
      "Re-run without --check into a fresh --out directory first.",
    );
  }
  if (outLstat.isSymbolicLink()) {
    throw new LeanCliError(
      1,
      "preflight",
      `Refusing --check on symlink: ${outDir}.`,
      "--check only verifies real directories and regular files (no symlinks or hard links).",
    );
  }
  if (!outLstat.isDirectory()) {
    throw new LeanCliError(
      1,
      "preflight",
      `Refusing --check on non-directory: ${outDir}.`,
      "Pass the generated Lean output directory to --out alongside --check.",
    );
  }

  const realOut = realpathSync(outDir);
  if (realOut !== normalizeSystemPrefix(outDir)) {
    throw new LeanCliError(
      1,
      "preflight",
      `Refusing --check through symlinked path: ${outDir} (resolves to ${realOut}).`,
      "--check requires a real directory path without user symlink components.",
    );
  }

  const onDisk = new Map<ExpectedFileName, Buffer>();
  for (const name of EXPECTED_FILE_NAMES) {
    const filePath = join(outDir, name);
    const fst = lstatOrNull(filePath);
    if (!fst) {
      throw new LeanCliError(
        1,
        "compare",
        `Missing generated file in --check mode: ${name} (in ${outDir}).`,
        "Re-run without --check into a fresh --out directory to generate all required Lean files.",
      );
    }
    if (fst.isSymbolicLink()) {
      throw new LeanCliError(
        1,
        "preflight",
        `Refusing --check on symlink: ${name} (in ${outDir}).`,
        "--check only verifies regular files and refuses symlinks or hard links.",
      );
    }
    if (!fst.isFile()) {
      throw new LeanCliError(
        1,
        "preflight",
        `Refusing --check on non-regular file: ${name} (in ${outDir}).`,
        "--check expects regular generated files B2R.lean, lean-toolchain, and lakefile.toml.",
      );
    }
    if (fst.nlink !== 1) {
      throw new LeanCliError(
        1,
        "preflight",
        `Refusing --check on hard-linked file: ${name} (nlink=${fst.nlink} in ${outDir}).`,
        "--check refuses linked files; re-run without --check into a fresh --out directory.",
      );
    }
    const realFile = realpathSync(filePath);
    if (realFile !== join(realOut, name)) {
      throw new LeanCliError(
        1,
        "preflight",
        `Refusing --check on file resolving outside ${outDir}: ${name}.`,
        "--check only verifies files physically stored inside --out.",
      );
    }
    onDisk.set(name, readFileSync(filePath));
  }

  return onDisk;
}

function moduleOf(name: string): string {
  return name.slice(0, Math.max(0, name.lastIndexOf(":")));
}

function auditBendBundle(bundle: LoadedBendBundle, opts: ParsedLeanArgs): void {
  if (opts.proof && (!bundle.proofVerified || !bundle.lawsProved)) {
    throw new LeanCliError(
      1,
      "bend",
      `Bend proof verification failed for ${opts.proof}; refusing to downgrade.`,
      "Fix the Bend proof in --proof, or omit --proof to let Lean prove --laws independently.",
    );
  }

  const unsafeDefs: string[] = [];
  const foreignDefs: string[] = [];
  const kernelInlineLaws: string[] = [];
  const unexpectedOpenDefs: string[] = [];

  for (const [name, tld] of Object.entries(bundle.book.tlds)) {
    if (bundle.baseNames.has(name) || tld.$ !== "Def") continue;
    if (tld.u) unsafeDefs.push(name);
    if (!tld.b && tld.i !== undefined) foreignDefs.push(name);

    const mod = moduleOf(name);
    if (mod === bundle.kernelNamespace && tld.l === true) {
      kernelInlineLaws.push(name);
    }

    const isOpen = !tld.b && tld.v === null && tld.i === undefined;
    if (isOpen) {
      const allowedOpenLaw =
        opts.laws !== undefined &&
        opts.proof === undefined &&
        bundle.lawsNamespace !== null &&
        mod === bundle.lawsNamespace &&
        tld.l === true;
      if (!allowedOpenLaw) {
        unexpectedOpenDefs.push(name);
      }
    }
  }

  if (unsafeDefs.length > 0) {
    throw new LeanCliError(
      1,
      "bend",
      `Disallowed @unsafe Bend definition(s): ${unsafeDefs.join(", ")}.`,
      "Remove @unsafe definitions; Lean translation rejects unsafe Bend definitions.",
    );
  }

  if (foreignDefs.length > 0) {
    throw new LeanCliError(
      1,
      "bend",
      `Disallowed foreign Bend definition(s): ${foreignDefs.join(", ")}.`,
      "Remove foreign/host imports; Lean translation supports pure Bend definitions only.",
    );
  }

  if (unexpectedOpenDefs.length > 0) {
    throw new LeanCliError(
      1,
      "bend",
      `Unexpected unproved/open Bend definition(s) outside --laws: ${unexpectedOpenDefs.join(", ")}.`,
      "Provide complete bodies in --kernel and imported modules; place open laws only in --laws FILE.bend.",
    );
  }

  if (kernelInlineLaws.length > 0) {
    const label = kernelInlineLaws.join(", ");
    if (opts.laws) {
      throw new LeanCliError(
        1,
        "bend",
        `--kernel ${basename(opts.kernel)} contains law declaration(s) (${label}); --kernel and --laws may be swapped or mixed.`,
        "Put runtime definitions in --kernel FILE.bend and law declarations only in --laws FILE.bend.",
      );
    }
    throw new LeanCliError(
      1,
      "bend",
      `--kernel ${basename(opts.kernel)} contains inline law declaration(s) (${label}) that would not be verified without --laws.`,
      "Move law declarations into a separate --laws FILE.bend file so they are emitted and proved in Lean.",
    );
  }
}

function auditIrModule(ir: IrModule, opts: ParsedLeanArgs): void {
  if (opts.laws && ir.laws.length === 0) {
    throw new LeanCliError(
      1,
      "ir",
      `--laws ${basename(opts.laws)} produced 0 laws to verify.`,
      "Check that --laws FILE.bend declares at least one law and that --kernel, --laws, and --proof were not swapped.",
    );
  }
  if (ir.defs.length === 0 && ir.adts.length === 0 && ir.laws.length === 0) {
    throw new LeanCliError(
      1,
      "ir",
      `No definitions, datatypes, or laws were extracted from --kernel ${basename(opts.kernel)}.`,
      "Check that --kernel points to a Bend file defining functions or datatypes.",
    );
  }
  if (ir.programs && ir.programs.length > 0) {
    throw new LeanCliError(
      1,
      "ir",
      `IO programs / host effects are unsupported in Lean (${ir.programs.length} IO program(s) found).`,
      "Translate pure Bend kernels without IO effects.",
    );
  }
  if (ir.cellStore) {
    throw new LeanCliError(
      1,
      "ir",
      "Shared mutable array cell stores are unsupported in Lean.",
      "Translate pure Bend kernels without shared mutable array stores.",
    );
  }
}

function buildGeneratedFiles(leanSource: string): GeneratedFile[] {
  const pairs: readonly (readonly [ExpectedFileName, string])[] = [
    ["B2R.lean", leanSource],
    ["lean-toolchain", LEAN_TOOLCHAIN],
    ["lakefile.toml", LAKEFILE_TOML],
  ];
  return pairs.map(([name, content]) => {
    const bytes = Buffer.from(content, "utf8");
    return {
      name,
      bytes,
      digest: {
        path: name,
        bytes: bytes.length,
        sha256: sha256Hex(bytes),
      },
    };
  });
}

function compareOnDiskBytes(
  outDir: string,
  onDisk: ReadonlyMap<ExpectedFileName, Buffer>,
  expected: readonly GeneratedFile[],
  phase: "before" | "after",
): void {
  const diffs: string[] = [];
  for (const file of expected) {
    const disk = onDisk.get(file.name);
    if (!disk) {
      diffs.push(`${file.name} (missing)`);
      continue;
    }
    if (Buffer.compare(disk, file.bytes) !== 0) {
      const diskSha = sha256Hex(disk).slice(0, 12);
      const expSha = file.digest.sha256.slice(0, 12);
      diffs.push(`${file.name} (disk sha256=${diskSha}..., expected sha256=${expSha}...)`);
    }
  }
  if (diffs.length > 0) {
    const detail = phase === "after"
      ? `Output directory ${outDir} changed during Lean check: ${diffs.join("; ")}.`
      : `Generated file(s) in ${outDir} differ from fresh emission: ${diffs.join("; ")}. The on-disk file was not executed.`;
    throw new LeanCliError(
      1,
      "compare",
      detail,
      "Re-run without --check into a fresh --out directory to regenerate B2R.lean, lean-toolchain, and lakefile.toml.",
    );
  }
}

function validateCheckResult(result: LeanCheckResult, expectedLaws: number): LeanCheckSummary {
  if (result.version !== PINNED_LEAN_VERSION || result.checked !== expectedLaws) {
    throw new LeanCliError(1, "lean_check", `Expected Lean ${PINNED_LEAN_VERSION} to audit ${expectedLaws} theorems; got ${result.version}, ${result.checked}.`);
  }
  for (const axiom of result.axioms) {
    if (!ALLOWED_LEAN_AXIOMS.includes(axiom)) {
      throw new LeanCliError(1, "lean_check", `The generated module depends on an unapproved axiom: ${axiom}.`);
    }
  }
  return { ok: true, expectedLaws, checkedLaws: result.checked, axioms: result.axioms, leanVersion: result.version };
}
function classifyLeanCheckException(error: unknown): LeanCliError {
  if (error instanceof LeanCliError) return error;
  const msg = errorMessage(error);
  const code = errnoCode(error);
  if (
    code === "ENOENT" ||
    /\blean\b.*(?:not found|not installed|ENOENT)/i.test(msg) ||
    /executable.*not found/i.test(msg)
  ) {
    return new LeanCliError(
      2,
      "lean_check",
      `Lean toolchain unavailable: ${msg}`,
      "Install Lean 4.37.1 locally (leanprover/lean4:v4.37.1) and ensure `lean` is on PATH.",
    );
  }
  if (
    code === "ETIMEDOUT" ||
    /\b(?:timed?\s*out|timeout|heartbeat|resource\s+limit|memory\s+limit|step\s+limit)\b/i.test(msg)
  ) {
    return new LeanCliError(
      3,
      "lean_check",
      `Lean check hit a timeout or resource limit: ${msg}`,
      "Nothing was written to --out; simplify the law or increase proof structure.",
    );
  }
  return new LeanCliError(
    1,
    "lean_check",
    `Lean elaboration/axiom check failed: ${msg}`,
    "Inspect the failing law or kernel definition; nothing was written to --out.",
  );
}

function ensureParentsTracked(dir: string, createdDirs: string[]): void {
  if (lstatOrNull(dir) !== null) return;
  const parent = dirname(dir);
  if (parent !== dir) ensureParentsTracked(parent, createdDirs);
  mkdirSync(dir, { mode: 0o755 });
  createdDirs.push(dir);
}

function atomicPublishFreshDir(outDir: string, files: readonly GeneratedFile[]): void {
  assertCleanAncestorForPublish(outDir);
  const parentDir = dirname(outDir);
  const createdParents: string[] = [];
  let stageDir: string | undefined;
  let published = false;

  try {
    ensureParentsTracked(parentDir, createdParents);
    const parentReal = realpathSync(parentDir);
    if (parentReal !== normalizeSystemPrefix(parentDir)) {
      throw new LeanCliError(
        1,
        "publish",
        `Refusing to publish into symlinked parent directory: ${parentDir} (resolves to ${parentReal}).`,
      );
    }

    stageDir = mkdtempSync(join(parentReal, ".b2r-lean-stage-"));
    for (const file of files) {
      writeFileSync(join(stageDir, file.name), file.bytes, { mode: 0o644 });
    }

    const finalTarget = join(parentReal, basename(outDir));
    if (lstatOrNull(outDir) !== null || lstatOrNull(finalTarget) !== null) {
      throw new LeanCliError(
        1,
        "publish",
        `Output path appeared before atomic publish completed: ${outDir}.`,
        "Pass a fresh --out directory not shared with another writer.",
      );
    }

    renameSync(stageDir, finalTarget);
    published = true;
  } catch (error) {
    if (error instanceof LeanCliError) throw error;
    throw new LeanCliError(
      1,
      "publish",
      `Failed to atomically publish Lean output to ${outDir}: ${errorMessage(error)}`,
      "Check directory permissions and verify --out does not already exist.",
    );
  } finally {
    if (!published) {
      if (stageDir) {
        try {
          rmSync(stageDir, { recursive: true, force: true });
        } catch {}
      }
      for (const dir of [...createdParents].reverse()) {
        try {
          rmdirSync(dir);
        } catch {}
      }
    }
  }
}

function formatTextResult(res: LeanCliResult): string {
  if (!res.ok) {
    const lines = [`error [lean/${res.stage}]: ${res.error ?? "Lean command failed."}`];
    if (res.hint) lines.push(`hint: ${res.hint}`);
    return lines.join("\n");
  }

  const header = res.mode === "check"
    ? `Bend2Rattle LEAN CHECKED out=${res.out}`
    : `Bend2Rattle LEAN PUBLISHED out=${res.out}`;

  const kernelLabel = res.inputs.kernel ? basename(res.inputs.kernel) : "(none)";
  const lawsLabel = res.inputs.laws ? basename(res.inputs.laws) : undefined;
  const proofLabel = res.inputs.proof ? basename(res.inputs.proof) : undefined;
  const bendSummary = lawsLabel
    ? proofLabel
      ? `kernel=${kernelLabel} laws=${lawsLabel} proof=${proofLabel} (verified in Bend)`
      : `kernel=${kernelLabel} laws=${lawsLabel} (no Bend proof; proved independently in Lean)`
    : `kernel=${kernelLabel} (no laws supplied)`;

  const ir = res.ir;
  const lawList = ir && ir.lawNames.length > 0 ? ` (${ir.lawNames.join(", ")})` : "";
  const irSummary = ir
    ? `adts=${ir.adts} defs=${ir.defs} laws=${ir.laws}${lawList}`
    : "none";

  const check = res.check;
  const lawCountText = check
    ? `${check.checkedLaws}/${check.expectedLaws} law(s)`
    : "0/0 law(s)";
  const axiomText = check?.axioms === undefined
    ? "axioms checked by Lean"
    : check.axioms.length === 0
      ? "axioms=none"
      : `axioms=${check.axioms.join(",")} (standard Lean only)`;
  const leanVerb = res.mode === "check" ? "rechecked fresh emission; " : "";
  const versionText = check?.leanVersion ? ` [${check.leanVersion}]` : "";

  const filesText = (res.files ?? [])
    .map((f) => `${f.path} (${f.sha256.slice(0, 12)}..., ${f.bytes} bytes)`)
    .join(", ");

  const lines = [
    header,
    `  module:  B2R (namespace B2R, import Std, ${res.toolchain})`,
    `  ir:      ${irSummary}`,
    `  bend:    ${bendSummary}`,
    ...(res.mode === "check"
      ? ["  compare: B2R.lean, lean-toolchain, lakefile.toml match fresh emission byte for byte (no links)"]
      : []),
    `  lean:    ${leanVerb}elaboration and axiom check ok (${lawCountText}; ${axiomText})${versionText}`,
    `  files:   ${filesText}`,
    `  time:    ${res.elapsedSec.toFixed(2)}s`,
    res.note,
  ];
  return lines.join("\n");
}

function classifyBendLoadError(error: unknown, opts: ParsedLeanArgs): LeanCliError {
  const msg = errorMessage(error);
  if (/compiler is not installed/i.test(msg) || /compiler file missing/i.test(msg)) {
    return new LeanCliError(
      2,
      "bend",
      msg,
      "Run `b2r setup` to install and verify the pinned Bend compiler.",
    );
  }
  if (opts.proof && /Bend proof incomplete|relies on @unsafe/i.test(msg)) {
    return new LeanCliError(
      1,
      "bend",
      msg,
      "Fix the Bend proof in --proof, or omit --proof to let Lean prove --laws independently.",
    );
  }
  if (/Missing declared Bend input in import graph/i.test(msg)) {
    return new LeanCliError(
      1,
      "bend",
      msg,
      "Ensure --laws imports --kernel and (when supplied) --proof imports --laws using matching paths.",
    );
  }
  return new LeanCliError(1, "bend", msg);
}

export async function leanCli(argv: string[]): Promise<number> {
  if (argv.includes("-h") || argv.includes("--help")) {
    console.log(LEAN_USAGE);
    return 0;
  }

  const t0 = performance.now();
  const wantsJson = argv.includes("--json");
  const modeHint: "publish" | "check" = argv.includes("--check") ? "check" : "publish";

  let opts: ParsedLeanArgs | undefined;
  let outDir: string | null = null;
  let bundle: LoadedBendBundle | undefined;
  let ir: IrModule | undefined;
  let generatedFiles: GeneratedFile[] | undefined;
  let checkSummary: LeanCheckSummary | undefined;

  const emitResult = (result: LeanCliResult): number => {
    if (wantsJson) {
      console.log(JSON.stringify(result, null, 2));
    } else if (result.ok) {
      console.log(formatTextResult(result));
    } else {
      console.error(formatTextResult(result));
    }
    return result.exitCode;
  };

  try {
    opts = parseLeanArgs(argv);
    outDir = resolve(opts.out);
    validateInputFiles(opts);

    let onDiskBefore: Map<ExpectedFileName, Buffer> | undefined;
    if (opts.check) {
      onDiskBefore = readAndVerifyCheckOut(outDir);
    } else {
      assertCleanAncestorForPublish(outDir);
    }

    try {
      bundle = await loadVerifiedBendBundle({
        compilerLockPath: opts.compilerLock,
        compilerCacheDir: opts.compilerCache,
        kernelPath: opts.kernel,
        lawsPath: opts.laws,
        proofPath: opts.proof,
        allowUnprovedLaws: Boolean(opts.laws && !opts.proof),
        structural: true,
      });
    } catch (error) {
      throw classifyBendLoadError(error, opts);
    }

    auditBendBundle(bundle, opts);

    try {
      ir = extractIrModule(bundle, { structural: true });
    } catch (error) {
      if (error instanceof Bend2RattleUnsupportedError) {
        throw new LeanCliError(
          1,
          "ir",
          error.message,
          "Restrict the Bend input to the supported pure subset (Nat, Bool, pairs, ADTs/matches, applications, and equations with hypotheses).",
        );
      }
      throw new LeanCliError(1, "ir", errorMessage(error));
    }

    auditIrModule(ir, opts);

    let leanSource: string;
    try {
      leanSource = emitLean(ir);
    } catch (error) {
      throw new LeanCliError(
        1,
        "emit",
        errorMessage(error),
        "Simplify unsupported IR constructs before emitting Lean.",
      );
    }
    if (typeof leanSource !== "string" || leanSource.trim().length === 0) {
      throw new LeanCliError(1, "emit", "emitLean returned empty Lean output.");
    }

    generatedFiles = buildGeneratedFiles(leanSource);

    // In --check mode, verify byte-for-byte match before invoking Lean, and
    // execute Lean strictly on the freshly emitted source string (never on disk bytes).
    if (opts.check && onDiskBefore) {
      compareOnDiskBytes(outDir, onDiskBefore, generatedFiles, "before");
    }

    let rawCheck: LeanCheckResult;
    try {
      rawCheck = await checkLean(leanSource, ir.laws.length);
    } catch (error) {
      throw classifyLeanCheckException(error);
    }

    checkSummary = validateCheckResult(rawCheck, ir.laws.length);

    if (opts.check) {
      const onDiskAfter = readAndVerifyCheckOut(outDir);
      compareOnDiskBytes(outDir, onDiskAfter, generatedFiles, "after");
    } else {
      atomicPublishFreshDir(outDir, generatedFiles);
    }

    return emitResult({
      ok: true,
      exitCode: 0,
      mode: opts.check ? "check" : "publish",
      stage: "complete",
      out: outDir,
      toolchain: LEAN_TOOLCHAIN.trim(),
      inputs: {
        kernel: resolve(opts.kernel),
        laws: opts.laws ? resolve(opts.laws) : null,
        proof: opts.proof ? resolve(opts.proof) : null,
        hashes: bundle.inputHashes,
      },
      bend: {
        compilerVersion: bundle.lock.version,
        proofSupplied: Boolean(opts.proof),
        proofVerified: bundle.proofVerified,
        lawsProvedInBend: bundle.lawsProved,
      },
      ir: {
        adts: ir.adts.length,
        defs: ir.defs.length,
        laws: ir.laws.length,
        lawNames: ir.laws.map((l) => l.shortName),
      },
      files: generatedFiles.map((f) => f.digest),
      check: checkSummary,
      claims: {
        leanElaborated: true,
        axiomsChecked: true,
        dependencyFreeStdOnly: true,
        mathlibChecked: false,
        bendReadBackChecked: false,
        rustOrMachineCodeChecked: false,
        applicationSemanticsChecked: false,
      },
      elapsedSec: (performance.now() - t0) / 1000,
      note: LEAN_NOTE,
    });
  } catch (error) {
    const failure = error instanceof LeanCliError
      ? error
      : new LeanCliError(1, "preflight", errorMessage(error));
    const failedCheck = failure.checkSummary ?? checkSummary;
    const elaboratedOk = Boolean(checkSummary?.ok);

    return emitResult({
      ok: false,
      exitCode: failure.exitCode,
      mode: opts ? (opts.check ? "check" : "publish") : modeHint,
      stage: failure.stage,
      out: outDir,
      toolchain: LEAN_TOOLCHAIN.trim(),
      inputs: {
        kernel: opts ? resolve(opts.kernel) : null,
        laws: opts?.laws ? resolve(opts.laws) : null,
        proof: opts?.proof ? resolve(opts.proof) : null,
        ...(bundle ? { hashes: bundle.inputHashes } : {}),
      },
      bend: {
        ...(bundle ? { compilerVersion: bundle.lock.version } : {}),
        proofSupplied: Boolean(opts?.proof),
        proofVerified: bundle?.proofVerified ?? false,
        lawsProvedInBend: bundle?.lawsProved ?? false,
      },
      ...(ir
        ? {
            ir: {
              adts: ir.adts.length,
              defs: ir.defs.length,
              laws: ir.laws.length,
              lawNames: ir.laws.map((l) => l.shortName),
            },
          }
        : {}),
      ...(generatedFiles ? { files: generatedFiles.map((f) => f.digest) } : {}),
      ...(failedCheck ? { check: failedCheck } : {}),
      claims: {
        leanElaborated: elaboratedOk,
        axiomsChecked: elaboratedOk,
        dependencyFreeStdOnly: true,
        mathlibChecked: false,
        bendReadBackChecked: false,
        rustOrMachineCodeChecked: false,
        applicationSemanticsChecked: false,
      },
      elapsedSec: (performance.now() - t0) / 1000,
      error: failure.message,
      ...(failure.hint ? { hint: failure.hint } : {}),
      note: elaboratedOk
        ? "Lean checked the fresh source, but the requested operation failed. See the error and claims."
        : "No successful Lean verification. See the error and claims.",
    });
  }
}
