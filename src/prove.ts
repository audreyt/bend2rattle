// Prove specs/Lib.antt and laws of a translated bend2rattle crate using AnTT alone.
import { randomBytes } from "node:crypto";
import { existsSync, mkdirSync, mkdtempDisposableSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";
import {
  ANTT_LOCK_PATH,
  DEFAULT_NATIVE_EXTENSIONS,
  parseNativeExtensions,
  resolveAnTT,
  setupAnTTDeps,
  type AnTTNativeExt,
  type ResolvedAnTT,
} from "./antt_lock.ts";
import { toSnakeIdent } from "./ir.ts";
import { ordered, slot } from "./parallel.ts";
import { resolveBindings, stageTheorems, verifiedTheorem } from "./prove_bindings.ts";
import { isAnTTReport, isManifest } from "./prove_input.ts";
import {
  classifyDeclaration,
  collectUsedNativeOps,
  computeTaintMap,
  isIndeterminateVerdict,
  reportHasAxiomsOrHoles,
  type AnTTReport,
  type LawOutcome,
} from "./prove_report.ts";
import {
  buildLawVerifyModule,
  describeSourceCheck,
  reemitExpectedFromBend,
  type ExpectedBendSource,
  type ProveSourceCheck,
} from "./prove_source.ts";
import {
  buildLawSubsetModule,
  collectLawDependencies,
  extractPublicNames,
  removeFailedLawsForRetry,
  stripProofsForAnTT,
  type PublicSpecNames,
} from "./prove_strip.ts";
import { checkSourceFreshness, collectTheoremFiles, type UserTheoremFile } from "./prove_theorems.ts";

export interface ProveOptions {
  readonly dir: string;
  readonly clients?: string;
  readonly onlyTheorems?: boolean;
  readonly proofs?: readonly string[];
  /** Explicit proof file label, AnTT declaration name and original Bend short name. */
  readonly bindings?: readonly { readonly file: string; readonly theorem: string; readonly law: string }[];
  readonly kernel?: string;
  readonly laws?: string;
  readonly nativeExtensions?: readonly AnTTNativeExt[];
  readonly noCache?: boolean;
  readonly stepLimit?: number;
  readonly memoryLimit?: string;
  readonly json?: boolean;
  readonly lockPath?: string;
}

export interface TheoremOutcome extends LawOutcome {
  readonly file: string;
}

export interface ManifestLaw {
  readonly name: string;
  readonly placement: string;
  readonly rattle_fn: string;
  readonly clause_name?: string;
}

export interface CrateManifest {
  readonly crate_name?: string;
  readonly inputs?: Record<string, string>;
  readonly laws?: readonly ManifestLaw[];
}

export interface ProveResult {
  readonly exitCode: 0 | 1 | 2 | 3;
  readonly dir: string;
  readonly crateName: string;
  readonly spec: {
    readonly ok: boolean;
    readonly declarations: number;
    readonly verdict: string;
    readonly error?: string;
  };
  readonly laws: readonly LawOutcome[];
  readonly lawsSkipped?: true;
  /** A definite failure can mask a separate resource limit in exitCode. */
  readonly inconclusive?: true;
  readonly theorems: readonly TheoremOutcome[];
  readonly trust: {
    readonly nativeExtensions: readonly AnTTNativeExt[];
    readonly nativeUsed: readonly string[];
    readonly cacheUsed: boolean;
    readonly axioms: readonly string[];
    readonly holes: number;
  };
  readonly source: ProveSourceCheck;
  readonly elapsedSec: number;
  readonly note: string;
  readonly message?: string;
}

export const DISCLAIMER =
  "Note: checked specs/Lib.antt and laws in AnTT alone. This proves nothing about the Rust or WebAssembly code or any executable; that is Rattle's part.";

function nativeField(exts: readonly AnTTNativeExt[]) {
  return exts.length > 0 ? { "native-extensions": exts } : {};
}

function checkCacheDir(resolved: ResolvedAnTT, exts: readonly AnTTNativeExt[]): string {
  const key = exts.length > 0 ? exts.join("-") : "none";
  return resolve(
    process.env.XDG_CACHE_HOME || join(homedir(), ".cache"),
    "bend2rattle",
    "antt-check-cache",
    resolved.lockSha256,
    key,
  );
}

async function runAnTTReport(
  resolved: ResolvedAnTT,
  file: string,
  cacheDir: string,
  opts: { noCache?: boolean; stepLimit?: number; memoryLimit?: string },
): Promise<{ report?: AnTTReport; exitCode: number; stderr: string }> {
  const cmd = [
    resolved.antt,
    "report",
    "--memory-limit",
    opts.memoryLimit ?? "2GiB",
    ...(opts.stepLimit ? ["--step-limit", String(opts.stepLimit)] : []),
    ...(opts.noCache ? ["--no-cache"] : []),
    file,
  ];
  const env = opts.noCache
    ? { ...process.env, TERM: "dumb" }
    : { ...process.env, TERM: "dumb", ANTT_CACHE_DIR: cacheDir };
  const [stdout, stderr, exitCode] = await slot(async signal => {
    await using proc = Bun.spawn(cmd, { env, signal, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
    return await Promise.all([
      new Response(proc.stdout).text(),
      new Response(proc.stderr).text(),
      proc.exited,
    ]);
  });
  const trimmed = stdout.trim();
  if (!trimmed) return { exitCode, stderr: stderr.trim() };
  try {
    const report: unknown = JSON.parse(trimmed);
    if (!isAnTTReport(report)) return { exitCode, stderr: "Invalid AnTT report" };
    return { report, exitCode, stderr: stderr.trim() };
  } catch {
    return { exitCode, stderr: `${stderr.trim()}\n${trimmed.slice(0, 300)}`.trim() };
  }
}

function expectedLawDeclName(
  law: ManifestLaw,
  goalToLaw?: ReadonlyMap<string, string>,
  presentDecls?: ReadonlySet<string>,
): string {
  if (law.placement === "laws_module" && law.rattle_fn.startsWith("laws::")) {
    const slug = law.rattle_fn.slice("laws::".length);
    return goalToLaw?.get(`laws-${slug}-returns`) ?? `law-${slug}`;
  }
  const clause = law.clause_name ?? toSnakeIdent(law.name);
  const byGoal = goalToLaw?.get(`kernel-${law.rattle_fn}-returns-clause-${clause}`);
  if (byGoal) return byGoal;
  if (law.rattle_fn.startsWith("law_")) {
    const fromFn = `law-${law.rattle_fn.slice("law_".length)}`;
    if (!presentDecls || presentDecls.has(fromFn)) return fromFn;
  }
  const snake = `law-${toSnakeIdent(law.name)}`;
  if (presentDecls?.has(snake)) return snake;
  return `law-${clause}`;
}

function writeShimProject(
  dir: string,
  name: string,
  specsDir: string,
  pubNames: PublicSpecNames,
  depsMounts: Record<string, string>,
  exts: readonly AnTTNativeExt[],
): void {
  mkdirSync(join(dir, "src"), { recursive: true });
  writeFileSync(
    join(dir, "antt-project.json"),
    JSON.stringify({
      name,
      mounts: { ...depsMounts, specs: specsDir },
      ...nativeField(exts),
    }, null, 2),
  );
  const lines: string[] = [];
  if (pubNames.plain.length > 0) lines.push(`pub from specs use ${pubNames.plain.join(", ")}`);
  if (pubNames.unfoldable.length > 0) lines.push(`unfoldable pub from specs use ${pubNames.unfoldable.join(", ")}`);
  writeFileSync(join(dir, "src/Lib.antt"), (lines.length > 0 ? lines.join("\n") : "-- empty spec") + "\n");
}

export async function proveCrate(options: ProveOptions): Promise<ProveResult> {
  const t0 = performance.now();
  const dir = resolve(options.dir);
  const exts = options.nativeExtensions ?? DEFAULT_NATIVE_EXTENSIONS;
  const specPath = join(dir, "specs/Lib.antt");

  const failUsage = (message: string, exitCode: 1 | 2 = 2): ProveResult => ({
    exitCode,
    dir,
    crateName: basename(dir),
    spec: { ok: false, declarations: 0, verdict: "error", error: message },
    laws: [],
    theorems: [],
    trust: { nativeExtensions: exts, nativeUsed: [], cacheUsed: false, axioms: [], holes: 0 },
    source: describeSourceCheck({ dir, kernel: options.kernel, laws: options.laws, hasLaws: false, specMatched: false }),
    elapsedSec: (performance.now() - t0) / 1000,
    note: DISCLAIMER,
    message,
  });

  if (options.onlyTheorems && (options.clients !== undefined || options.bindings || !options.proofs?.length)) {
    return failUsage("--only-theorems requires --proof and cannot be combined with client bindings.");
  }
  if (options.clients !== undefined) {
    if (options.proofs?.length || options.bindings) return failUsage("--clients cannot be combined with explicit proofs or bindings.");
    const { stageClients } = await import("./verify_report_inputs.ts");
    const { auditClients } = await import("./verify_clients.ts");
    using scratch = mkdtempDisposableSync(join(tmpdir(), "b2r-prove-clients-"));
    try {
      const staged = stageClients(options.clients, join(scratch.path, "clients"));
      const { paths, bindings } = staged.clients;
      const result = await proveCrate({ ...options, clients: undefined, proofs: paths, bindings, noCache: true });
      staged.assertUnchanged();
      if (result.exitCode === 0) auditClients(staged.clients, result);
      return result;
    } catch (error) {
      if (!(error instanceof Error)) throw error;
      return failUsage(error.message, 1);
    }
  }
  if (options.bindings !== undefined && (!Array.isArray(options.bindings) || !options.bindings.length ||
      !options.kernel || !options.laws || !options.proofs?.length)) {
    return failUsage("Law bindings require a nonempty list, --kernel, --laws and explicit AnTT proof files.");
  }
  if (options.laws && !options.kernel) {
    return failUsage("--laws requires --kernel FILE.bend so bend2rattle can re-emit and verify specs/Lib.antt and law statements", 2);
  }

  if (!existsSync(specPath)) {
    return failUsage(`Missing specs/Lib.antt in ${dir}`);
  }

  let resolved: ResolvedAnTT | undefined;
  try {
    resolved = resolveAnTT(options.lockPath ?? ANTT_LOCK_PATH);
  } catch (err) {
    return failUsage(err instanceof Error ? err.message : String(err));
  }
  if (!resolved) {
    return failUsage("Pinned AnTT is not installed. Run `b2r setup --antt` first.");
  }

  const manifestPath = join(dir, "bend2rattle.manifest.json");
  let manifest: CrateManifest = {};
  if (existsSync(manifestPath)) {
    try {
      const input: unknown = JSON.parse(readFileSync(manifestPath, "utf8"));
      if (!isManifest(input)) return failUsage("Invalid bend2rattle.manifest.json: malformed crate, inputs or laws");
      manifest = input;
    } catch (err) {
      return failUsage(`Invalid bend2rattle.manifest.json: ${err instanceof Error ? err.message : String(err)}`);
    }
  }
  const crateName = manifest.crate_name ?? basename(dir).replace(/[^a-zA-Z0-9_]/g, "_");
  const specText = readFileSync(specPath, "utf8");

  let expectedSource: ExpectedBendSource | undefined;
  if (options.kernel) {
    const staleError = options.onlyTheorems || (manifest.inputs && Object.keys(manifest.inputs).length > 0)
      ? checkSourceFreshness(manifest, dir, { kernel: options.kernel, laws: options.laws })
      : undefined;
    try {
      expectedSource = await reemitExpectedFromBend({
        kernelPath: options.kernel,
        lawsPath: options.laws,
        crateName,
      });
    } catch (err) {
      if (staleError) return failUsage(staleError, 1);
      return failUsage(err instanceof Error ? err.message : String(err), 1);
    }
    if (specText !== expectedSource.specText) {
      if (staleError) return failUsage(staleError, 1);
      const suffix = options.laws
        ? ` and ${options.laws}`
        : " (if this directory was generated with --laws, pass --laws FILE.bend as well)";
      return failUsage(
        `specification mismatch: ${specPath} does not match what bend2rattle writes for ${options.kernel}${suffix}`,
        1,
      );
    }
    if (staleError) return failUsage(staleError, 1);
  }

  let theoremFiles: UserTheoremFile[];
  try {
    theoremFiles = collectTheoremFiles(dir, options.proofs ?? []);
  } catch (err) {
    return failUsage(err instanceof Error ? err.message : String(err), 2);
  }

  // Fresh per-run tag ensures this crate's specs and laws are always kernel-checked fresh,
  // while std/native/RattleCoreSpecs can still reuse the shared AnTT cache.
  const runTag = `b2r_${randomBytes(6).toString("hex")}`;
  const theoremLibrary = `${runTag}_theorems`;

  const proofsPath = join(dir, "proofs/Lib.antt");
  const rawProofs = !options.onlyTheorems && existsSync(proofsPath) ? readFileSync(proofsPath, "utf8") : undefined;
  let stripped = rawProofs !== undefined
    ? stripProofsForAnTT(rawProofs, crateName, "specs")
    : undefined;
  let bindings: ReturnType<typeof resolveBindings> | undefined;
  if (options.bindings) {
    if (!expectedSource || !stripped) return failUsage("Law bindings require fresh source and proofs/Lib.antt.");
    try {
      bindings = resolveBindings(options, theoremFiles, expectedSource);
      stripped = bindings.apply(stripped, theoremLibrary);
    } catch (err) {
      if (err instanceof TypeError) return failUsage(err.message);
      throw err;
    }
  }

  const manifestLaws = manifest.laws ?? [];
  const hasExpectedLaws = Boolean(
    (expectedSource && expectedSource.laws.length > 0) ||
    (stripped && stripped.lawDeclNames.length > 0) ||
    manifestLaws.length > 0,
  );
  const sourceCheck = (checkedLaws = false) => describeSourceCheck({
    dir,
    kernel: options.kernel,
    laws: options.laws,
    hasLaws: hasExpectedLaws,
    specMatched: Boolean(expectedSource),
    checkedLaws,
  });
  const isStructuralCrate = rawProofs !== undefined && (
    rawProofs.includes("-returns-clause-def_eq") ||
    stripped!.lawDeclNames.length > 0 ||
    manifestLaws.some((l) => l.placement === "laws_module")
  );
  if (!options.onlyTheorems && manifestLaws.length > 0 && !isStructuralCrate) {
    return failUsage(
      `${dir} lists ${manifestLaws.length} law(s) in bend2rattle.manifest.json, but proofs/Lib.antt has no standalone AnTT law proofs (re-translate with --structural).`,
    );
  }

  const work = mkdtempSync(join(process.env.TMPDIR || tmpdir(), "b2r-prove-"));
  const cacheDir = checkCacheDir(resolved, exts);
  if (!options.noCache) mkdirSync(cacheDir, { recursive: true });

  try {
    setupAnTTDeps(work, resolved, exts);
    const depsMounts: Record<string, string> = {
      "Rattle.core.specs": join(work, "rattlecore"),
      RattleGenerated: join(work, "rattlegenerated"),
      RattleIeee: join(work, "rattleieee"),
      RattleIntegers: join(work, "rattleintegers"),
      native: join(resolved.anttHome, "lib/native"),
      std: join(resolved.anttHome, "lib"),
    };

    const specsDir = join(work, "specs_pkg");
    mkdirSync(join(specsDir, "src"), { recursive: true });
    writeFileSync(
      join(specsDir, "antt-project.json"),
      JSON.stringify({ name: `${runTag}_specs`, mounts: depsMounts, ...nativeField(exts) }, null, 2),
    );
    writeFileSync(join(specsDir, "src/Lib.antt"), specText);

    const pubNames = extractPublicNames(specText);
    const crateShimDir = join(work, "crate_shim");
    if (crateName && crateName !== "specs") {
      writeShimProject(crateShimDir, `${runTag}_crate`, specsDir, pubNames, depsMounts, exts);
    }
    const clientMounts: Record<string, string> = {
      ...depsMounts,
      specs: specsDir,
      ...(crateName && crateName !== "specs"
        ? {
            [crateName]: crateShimDir,
            [`${crateName}_spec`]: crateShimDir,
            [`Rattle.${crateName}.specs`]: crateShimDir,
          }
        : { [`Rattle.${crateName}.specs`]: specsDir }),
    };

    const reportOpts = {
      noCache: options.noCache,
      stepLimit: options.stepLimit,
      memoryLimit: options.memoryLimit,
    };

    // 1. Check specs/Lib.antt itself.
    const specRun = await runAnTTReport(resolved, join(specsDir, "src/Lib.antt"), cacheDir, reportOpts);
    if (!specRun.report) {
      const code = specRun.exitCode === 3 ? 3 : 1;
      return {
        exitCode: code,
        dir,
        crateName,
        spec: { ok: false, declarations: 0, verdict: "error", error: specRun.stderr || `antt exited ${specRun.exitCode}` },
        laws: [],
        theorems: [],
        trust: { nativeExtensions: exts, nativeUsed: [], cacheUsed: !options.noCache, axioms: [], holes: 0 },
        source: sourceCheck(),
        elapsedSec: (performance.now() - t0) / 1000,
        note: DISCLAIMER,
      };
    }

    const specRep = specRun.report;
    const specHasBad = reportHasAxiomsOrHoles(specRep);
    const specLimited = !specHasBad && isIndeterminateVerdict(specRep.verdict);
    const specOk = specRep.verdict === "accepted" && !specHasBad && specRep.stopped === null;
    const specErr = specOk
      ? undefined
      : specRep.stopped?.message ??
        (specHasBad ? "specs/Lib.antt contains axioms or holes" : undefined) ??
        specRep.declarations.find((d) => d.status !== "admitted")?.errors[0]?.summary ??
        `verdict ${specRep.verdict}`;

    const allReports: AnTTReport[] = [specRep];
    const outcomes: LawOutcome[] = [];
    const theorems: TheoremOutcome[] = [];
    let indeterminate = isIndeterminateVerdict(specRep.verdict);

    const thDir = join(work, "theorems_pkg");
    const stageClients = () => stageTheorems(thDir, { name: theoremLibrary, mounts: clientMounts, ...nativeField(exts) }, theoremFiles);
    if (!specLimited && theoremFiles.length) stageClients();
    const specMounts = bindings ? { ...clientMounts, [theoremLibrary]: thDir } : clientMounts;

    // 2. Check laws in proofs/Lib.antt (if any).
    let pendingLaws: {
      readonly expected: readonly { displayName: string; declName: string }[];
      readonly mergedDecls: Map<string, { report: AnTTReport; decl: AnTTReport["declarations"][number] }>;
      readonly firstStopped?: string;
    } | undefined;
    let verifiedLawsDir: string | undefined;
    let verifiedLawsClean = false;

    const presentLawDecls = stripped ? new Set(stripped.lawDeclNames) : undefined;
    const expectedLawList: { displayName: string; declName: string }[] = options.onlyTheorems ? [] : expectedSource && options.laws
      ? expectedSource.laws.map((l) => ({ displayName: l.displayName, declName: l.declName }))
      : manifestLaws.length > 0
        ? manifestLaws.map((l) => ({ displayName: l.name, declName: expectedLawDeclName(l, stripped?.goalToLaw, presentLawDecls) }))
        : stripped
          ? stripped.lawDeclNames.map((dn) => ({ displayName: dn.replace(/^law-/, ""), declName: dn }))
          : [];

    const lawsDir = join(work, "laws_pkg");
    const hasLaws = stripped && (stripped.lawDeclNames.length > 0 || expectedLawList.length > 0);
    if (!specLimited && stripped && hasLaws) {
      mkdirSync(join(lawsDir, "src"), { recursive: true });
      writeFileSync(join(lawsDir, "antt-project.json"), JSON.stringify({
        name: `${runTag}_laws`, mounts: specMounts, ...nativeField(exts),
      }, null, 2));
      writeFileSync(join(lawsDir, "src/Lib.antt"), stripped.text);
    }
    // Each report checks its own complete import graph. Never let separate
    // writers race in a shared AnTT cache; verify always uses --no-cache.
    const files = specLimited ? [] : [
      ...(hasLaws ? [join(lawsDir, "src/Lib.antt")] : []),
      ...theoremFiles.map(f => join(thDir, `src/${f.moduleName}.antt`)),
    ];
    const runs = await ordered(files, path => runAnTTReport(resolved, path, cacheDir, reportOpts),
      options.noCache ? undefined : 1);
    if (specLimited) {
      for (const law of expectedLawList) {
        outcomes.push({ name: law.displayName, declName: law.declName, status: "limit", detail: specErr });
      }
      for (const file of theoremFiles) {
        theorems.push({ file: file.label, name: "(file)", declName: "", status: "limit", detail: specErr });
      }
    } else if (stripped && (stripped.lawDeclNames.length > 0 || expectedLawList.length > 0)) {
      const lawsRun = runs[0];
      if (!lawsRun) throw new TypeError("Missing AnTT laws report.");
      if (!lawsRun.report) {
        return {
          exitCode: lawsRun.exitCode === 3 ? 3 : 1,
          dir,
          crateName,
          spec: { ok: specOk, declarations: specRep.declarations.length, verdict: specRep.verdict, error: specErr },
          laws: [{ name: "(laws)", declName: "", status: "unproved", detail: lawsRun.stderr || `antt exited ${lawsRun.exitCode}` }],
          theorems: [],
          trust: { nativeExtensions: exts, nativeUsed: collectUsedNativeOps(allReports), cacheUsed: !options.noCache, axioms: [], holes: 0 },
          source: sourceCheck(),
          elapsedSec: (performance.now() - t0) / 1000,
          note: DISCLAIMER,
        };
      }

      const firstRep = lawsRun.report;
      allReports.push(firstRep);
      if (isIndeterminateVerdict(firstRep.verdict)) indeterminate = true;
      verifiedLawsDir = lawsDir;
      verifiedLawsClean = firstRep.verdict === "accepted" && !reportHasAxiomsOrHoles(firstRep) && firstRep.stopped === null;

      const mergedDecls = new Map(firstRep.declarations.map((d) => [d.name, { report: firstRep, decl: d }]));
      const lawDeps = collectLawDependencies(stripped.text);
      const allLawNames = new Set(stripped.lawDeclNames);
      const admittedMounts: Record<string, string> = {};
      const exportedBy = new Map<string, string>();
      let admittedChunkIdx = 0;

      const exportAdmittedChunk = async (
        needed: ReadonlySet<string>,
        provedSet: ReadonlySet<string>,
      ): Promise<boolean> => {
        const toExport = new Set<string>();
        const queue = [...needed].filter((n) => provedSet.has(n) && !exportedBy.has(n));
        while (queue.length > 0) {
          const cur = queue.pop()!;
          if (toExport.has(cur) || exportedBy.has(cur)) continue;
          toExport.add(cur);
          for (const dep of lawDeps.get(cur) ?? []) {
            if (provedSet.has(dep) && !exportedBy.has(dep) && !toExport.has(dep)) queue.push(dep);
          }
        }
        if (toExport.size === 0) return true;
        const importsByMod = new Map<string, string[]>();
        for (const n of toExport) {
          for (const dep of lawDeps.get(n) ?? []) {
            const mod = exportedBy.get(dep);
            if (!mod) continue;
            const list = importsByMod.get(mod) ?? [];
            if (!list.includes(dep)) list.push(dep);
            importsByMod.set(mod, list);
          }
        }
        const modName = `b2r_adm_${admittedChunkIdx++}`;
        const admDir = join(work, modName);
        mkdirSync(join(admDir, "src"), { recursive: true });
        writeFileSync(
          join(admDir, "antt-project.json"),
          JSON.stringify({
            name: `${runTag}_${modName}`,
            mounts: { ...specMounts, ...admittedMounts },
            ...nativeField(exts),
          }, null, 2),
        );
        const stripGrind = new Set([...allLawNames].filter((n) => !provedSet.has(n)));
        writeFileSync(
          join(admDir, "src/Lib.antt"),
          buildLawSubsetModule(stripped.text, {
            keepLaws: toExport,
            stripGrind,
            imports: [...importsByMod.entries()].map(([mod, names]) => ({ mod, names })),
          }),
        );
        const admRun = await runAnTTReport(resolved, join(admDir, "src/Lib.antt"), cacheDir, reportOpts);
        if (admRun.exitCode === 3 || (admRun.report && isIndeterminateVerdict(admRun.report.verdict))) indeterminate = true;
        if (!admRun.report || reportHasAxiomsOrHoles(admRun.report) || admRun.report.stopped !== null) {
          return false;
        }
        allReports.push(admRun.report);
        admittedMounts[modName] = admDir;
        for (const d of admRun.report.declarations) {
          if (toExport.has(d.name) && d.status === "admitted") {
            exportedBy.set(d.name, modName);
            mergedDecls.set(d.name, { report: admRun.report, decl: d });
          }
        }
        return true;
      };

      // Cascade recovery: if some laws were rejected (with ZERO axioms/holes anywhere) and later laws
      // were only skipped via DependsOnUnadmitted, check only the skipped laws in independent waves
      // (importing already-proved laws from cached helper modules instead of re-elaborating all laws).
      if (specOk && !reportHasAxiomsOrHoles(firstRep) && firstRep.stopped === null) {
        const provedSet = new Set<string>();
        const failedSet = new Set<string>();
        let pendingSet = new Set<string>();
        for (const d of firstRep.declarations) {
          if (!d.name.startsWith("law-")) continue;
          const ownPrefix = `b2r_law_${d.name.slice("law-".length)}__`;
          const externalUnadmitted = d.depends_on_unadmitted.filter((u) => !u.startsWith(ownPrefix));
          if (d.status === "admitted" && d.depends_on_unadmitted.length === 0) provedSet.add(d.name);
          else if (externalUnadmitted.length > 0 || (d.status === "skipped" && d.depends_on_unadmitted.length === 0)) {
            pendingSet.add(d.name);
          } else {
            failedSet.add(d.name);
          }
        }

        let round = 0;
        while (pendingSet.size > 0) {
          round++;
          const neededProved = new Set<string>();
          for (const n of pendingSet) {
            for (const dep of lawDeps.get(n) ?? []) {
              if (provedSet.has(dep)) neededProved.add(dep);
            }
          }
          if (!(await exportAdmittedChunk(neededProved, provedSet))) break;

          const importsByMod = new Map<string, string[]>();
          for (const dep of neededProved) {
            const mod = exportedBy.get(dep);
            if (!mod) continue;
            const list = importsByMod.get(mod) ?? [];
            if (!list.includes(dep)) list.push(dep);
            importsByMod.set(mod, list);
          }

          const retryDir = join(work, `laws_retry_${round}`);
          mkdirSync(join(retryDir, "src"), { recursive: true });
          writeFileSync(
            join(retryDir, "antt-project.json"),
            JSON.stringify({
              name: `${runTag}_laws_r${round}`,
              mounts: { ...specMounts, ...admittedMounts },
              ...nativeField(exts),
            }, null, 2),
          );
          // Strip every non-proved law (both failed and sibling pending laws) so pending laws
          // cannot cascade-block one another; any law that needs a newly proved sibling is retried next.
          const stripGrind = new Set([...allLawNames].filter((n) => !provedSet.has(n)));
          writeFileSync(
            join(retryDir, "src/Lib.antt"),
            buildLawSubsetModule(stripped.text, {
              keepLaws: pendingSet,
              stripGrind,
              imports: [...importsByMod.entries()].map(([mod, names]) => ({ mod, names })),
            }),
          );
          const retryRun = await runAnTTReport(resolved, join(retryDir, "src/Lib.antt"), cacheDir, reportOpts);
          if (retryRun.exitCode === 3 || (retryRun.report && isIndeterminateVerdict(retryRun.report.verdict))) indeterminate = true;
          if (!retryRun.report || reportHasAxiomsOrHoles(retryRun.report)) break;
          allReports.push(retryRun.report);

          const newlyAdmitted = new Set<string>();
          for (const d of retryRun.report.declarations) {
            if (!pendingSet.has(d.name)) continue;
            mergedDecls.set(d.name, { report: retryRun.report, decl: d });
            if (d.status === "admitted" && d.depends_on_unadmitted.length === 0) {
              provedSet.add(d.name);
              newlyAdmitted.add(d.name);
            } else {
              failedSet.add(d.name);
            }
          }
          if (newlyAdmitted.size === 0) break;

          // Only retry still-failing laws whose original body referenced at least one newly proved law.
          const nextPending = new Set<string>();
          for (const f of failedSet) {
            const deps = lawDeps.get(f);
            if (deps && [...newlyAdmitted].some((a) => deps.has(a))) {
              nextPending.add(f);
            }
          }
          for (const n of nextPending) failedSet.delete(n);
          pendingSet = nextPending;
        }
      }

      pendingLaws = { expected: expectedLawList, mergedDecls, firstStopped: firstRep.stopped?.message };
    } else if (expectedLawList.length > 0) {
      pendingLaws = { expected: expectedLawList, mergedDecls: new Map(), firstStopped: "missing proofs/Lib.antt" };
    }

    // 2b. When --kernel and --laws are provided, verify in an independent AnTT module that
    //     every admitted law in proofs/Lib.antt proves the exact statement emitted from LAWS.bend.
    const statementVerifyDecls = new Map<string, { report: AnTTReport; decl: AnTTReport["declarations"][number] }>();
    let statementVerifyError: string | undefined;
    if (specOk && expectedSource && options.laws && expectedSource.laws.length > 0 && pendingLaws && stripped) {
      const admittedForVerify = new Set<string>();
      for (const law of expectedSource.laws) {
        const entry = pendingLaws.mergedDecls.get(law.declName);
        if (entry && entry.decl.status === "admitted" && !reportHasAxiomsOrHoles(entry.report)) {
          admittedForVerify.add(law.declName);
        }
      }
      if (admittedForVerify.size > 0) {
        let userLawsDir = verifiedLawsDir!;
        if (!verifiedLawsClean) {
          const allLawDecls = new Set(stripped.lawDeclNames);
          const drop = new Set([...allLawDecls].filter((n) => !admittedForVerify.has(n)));
          const cleanDir = join(work, "admitted_laws_pkg");
          mkdirSync(join(cleanDir, "src"), { recursive: true });
          writeFileSync(
            join(cleanDir, "antt-project.json"),
            JSON.stringify({ name: `${runTag}_admitted`, mounts: specMounts, ...nativeField(exts) }, null, 2),
          );
          writeFileSync(join(cleanDir, "src/Lib.antt"), removeFailedLawsForRetry(stripped.text, drop));
          userLawsDir = cleanDir;
        }
        const verifyDir = join(work, "verify_laws_pkg");
        mkdirSync(join(verifyDir, "src"), { recursive: true });
        writeFileSync(
          join(verifyDir, "antt-project.json"),
          JSON.stringify({
            name: `${runTag}_verify`,
            mounts: { ...depsMounts, specs: specsDir, user_laws: userLawsDir },
            ...nativeField(exts),
          }, null, 2),
        );
        writeFileSync(
          join(verifyDir, "src/Lib.antt"),
          buildLawVerifyModule(expectedSource, admittedForVerify, stripped.text),
        );
        const verifyRun = await runAnTTReport(resolved, join(verifyDir, "src/Lib.antt"), cacheDir, reportOpts);
        if (verifyRun.report) {
          allReports.push(verifyRun.report);
          if (isIndeterminateVerdict(verifyRun.report.verdict)) indeterminate = true;
          if (verifyRun.report.stopped) {
            statementVerifyError = verifyRun.report.stopped.message;
          } else {
            for (const d of verifyRun.report.declarations) {
              statementVerifyDecls.set(d.name, { report: verifyRun.report, decl: d });
            }
          }
        } else {
          if (verifyRun.exitCode === 3) indeterminate = true;
          statementVerifyError = verifyRun.stderr || `antt exited ${verifyRun.exitCode}`;
        }
      }
    }

    // 3. Check user AnTT theorem files against the live spec.
    const theoremReports: { readonly file: UserTheoremFile; readonly report?: AnTTReport; readonly err?: string }[] = [];
    if (!specLimited && theoremFiles.length > 0) {
      for (const [index, f] of theoremFiles.entries()) {
        const run = runs[index + (hasLaws ? 1 : 0)];
        if (!run) throw new TypeError(`Missing AnTT report for ${f.label}.`);
        if (run.report) {
          allReports.push(run.report);
          if (isIndeterminateVerdict(run.report.verdict)) indeterminate = true;
          theoremReports.push({ file: f, report: run.report });
        } else {
          if (run.exitCode === 3) indeterminate = true;
          theoremReports.push({ file: f, err: run.stderr || `antt exited ${run.exitCode}` });
        }
      }
    }

    const tainted = computeTaintMap(allReports);

    if (pendingLaws) {
      for (const { displayName, declName } of pendingLaws.expected) {
        const entry = pendingLaws.mergedDecls.get(declName);
        if (!entry) {
          const missing = pendingLaws.firstStopped === undefined && !indeterminate && !presentLawDecls?.has(declName);
          outcomes.push({
            name: displayName,
            declName,
            status: "unproved",
            diagnostic: missing ? { kind: "missing-declaration" } : undefined,
            detail: pendingLaws.firstStopped ?? (missing ? "missing from proofs/Lib.antt" : "no declaration result from AnTT"),
          });
          continue;
        }
        const binding = bindings?.byDecl.get(declName);
        const item = classifyDeclaration(displayName, entry.report, entry.decl, tainted, specOk, binding ? "theorem" : "law");
        if (binding && item.status === "unproved" && !item.diagnostic && entry.decl.depends_on_unadmitted.length) {
          const report = theoremReports.find(t => t.file === binding.client)?.report;
          const blocked = entry.decl.depends_on_unadmitted.every(dep =>
            dep === binding.theorem || dep === `${report?.module}.${binding.theorem}`);
          if (report?.module && !report.stopped && blocked) {
            outcomes.push({ ...item, blockedBy: { file: binding.client.label, theorem: binding.theorem } });
            continue;
          }
        }
        const theorem = binding && verifiedTheorem(binding, theoremReports, tainted);
        if (binding && item.status === "proved" && (!theorem || !entry.decl.depends_on.includes(theorem))) {
          outcomes.push({ name: displayName, declName, status: "unproved",
            detail: `Missing or unverified binding ${binding.client.label}:${binding.theorem}` });
          continue;
        }
        if (item.status === "proved" && expectedSource && options.laws) {
          const vEntry = statementVerifyDecls.get(`verify-${declName}`);
          const vItem = vEntry
            ? classifyDeclaration(displayName, vEntry.report, vEntry.decl, tainted, specOk)
            : undefined;
          if (!vItem || vItem.status !== "proved") {
            const detail = statementVerifyError
              ? `statement check failed: ${statementVerifyError}`
              : `statement in proofs/Lib.antt does not match law ${displayName} from ${basename(options.laws)}`;
            outcomes.push({ name: displayName, declName, status: "unproved", detail });
            continue;
          }
        }
        if (item.status === "limit") indeterminate = true;
        outcomes.push(item);
      }
    }

    for (const { file, report, err } of theoremReports) {
      if (!report) {
        theorems.push({ file: file.label, name: "(file)", declName: "", status: "unproved", detail: err });
        continue;
      }
      if (report.stopped) {
        theorems.push({ file: file.label, name: "(file)", declName: "", status: "unproved", detail: report.stopped.message });
        continue;
      }
      if (options.onlyTheorems && !report.declarations.some(d => d.kind === "definition")) {
        theorems.push({ file: file.label, name: "(file)", declName: "", status: "unproved", detail: "No theorem definitions in file." });
      }
      for (const decl of report.declarations) {
        const keep = decl.kind === "definition" || decl.kind === "axiom" || decl.status !== "admitted" || decl.goals.length > 0;
        if (!keep) continue;
        const item = classifyDeclaration(decl.name, report, decl, tainted, specOk, "theorem");
        if (item.status === "limit") indeterminate = true;
        theorems.push({ ...item, file: file.label });
      }
    }

    const axioms = [...new Set(allReports.flatMap((r) => [...(r.trust?.assumed ?? []), ...(r.axioms ?? [])]))].sort();
    const holes = allReports.reduce((n, r) => n + (r.holes?.declarations ?? 0), 0);
    const allItems = [...outcomes, ...theorems];
    const allProved = allItems.every((o) => o.status === "proved");
    const unsafe = allReports.some(reportHasAxiomsOrHoles);
    const failed = (!specOk && !specLimited) || unsafe ||
      allItems.some((o) => o.status !== "proved" && o.status !== "limit");
    const exitCode = failed ? 1 : indeterminate ? 3 : allProved ? 0 : 1;

    return {
      exitCode,
      dir,
      crateName,
      spec: {
        ok: specOk,
        declarations: specRep.declarations.length,
        verdict: specRep.verdict,
        error: specErr,
      },
      laws: outcomes,
      ...(options.onlyTheorems && { lawsSkipped: true as const }),
      ...((indeterminate || unsafe || allReports.some(r => r.stopped ||
        r.declarations.some(d => d.errors.some(error => error.kind === "ResourceLimit")))) && { inconclusive: true as const }),
      theorems,
      trust: {
        nativeExtensions: exts,
        nativeUsed: collectUsedNativeOps(allReports),
        cacheUsed: !options.noCache && allReports.some((r) => (r.trust?.on_trust?.length ?? 0) > 0 || (r.trust?.on_trust_elsewhere ?? 0) > 0),
        axioms,
        holes,
      },
      source: sourceCheck(specOk && expectedLawList.length > 0 &&
        expectedLawList.every((law) => statementVerifyDecls.has(`verify-${law.declName}`))),
      elapsedSec: (performance.now() - t0) / 1000,
      note: options.onlyTheorems
        ? "Note: checked specs and external theorems only. Generated laws were skipped. No executable was proved."
        : DISCLAIMER,
    };
  } finally {
    rmSync(work, { recursive: true, force: true });
    if (!options.noCache && existsSync(cacheDir)) {
      for (const sub of [cacheDir, join(cacheDir, "without-holes")]) {
        if (!existsSync(sub)) continue;
        for (const entry of readdirSync(sub)) {
          if (entry.startsWith(`${runTag}_`)) rmSync(join(sub, entry), { force: true });
        }
      }
    }
  }
}

export function formatProveResult(res: ProveResult): string {
  const lines: string[] = [];
  if (res.message) {
    lines.push(`error: ${res.message}`);
    return lines.join("\n");
  }
  lines.push(
    res.spec.ok
      ? `spec    ok         specs/Lib.antt (${res.spec.declarations} declarations)`
      : `spec    failed     specs/Lib.antt — ${res.spec.error ?? res.spec.verdict}`,
  );
  for (const law of res.laws) {
    const label = law.status.padEnd(10);
    lines.push(`law     ${label} ${law.name}${law.detail ? ` — ${law.detail}` : ""}`);
  }
  for (const th of res.theorems) {
    const label = th.status.padEnd(10);
    lines.push(`theorem ${label} ${th.file}:${th.name}${th.detail ? ` — ${th.detail}` : ""}`);
  }
  const count = (items: readonly LawOutcome[], s: LawOutcome["status"]) => items.filter((l) => l.status === s).length;
  const thSummary = res.theorems.length > 0
    ? ` theorems=${count(res.theorems, "proved")}/${res.theorems.length} proved`
    : "";
  const lawSummary = res.lawsSkipped ? "skipped" : `${count(res.laws, "proved")}/${res.laws.length} proved`;
  lines.push(
    `Summary: spec=${res.spec.ok ? "ok" : "failed"} laws=${lawSummary}` +
      ` (${count(res.laws, "refuted")} refuted, ${count(res.laws, "not found")} not found, ${count(res.laws, "unproved")} unproved` +
      `${count(res.laws, "limit") ? `, ${count(res.laws, "limit")} limit` : ""})${thSummary} time=${res.elapsedSec.toFixed(2)}s`,
  );
  const exts = res.trust.nativeExtensions;
  const extDesc = exts.length === 0
    ? "none"
    : `${exts.join(",")} (${exts.includes("char") || exts.includes("string") ? "trusted native code" : "char and string off"}${
        res.trust.nativeUsed.length ? `; ${res.trust.nativeUsed.length} native op/type(s) used` : ""
      })`;
  lines.push(
    `Trust: native extensions=${extDesc}; cache=${res.trust.cacheUsed ? "on (--no-cache to recheck all)" : "off"}; axioms=${res.trust.axioms.length}; holes=${res.trust.holes}`,
  );
  lines.push(`Source: ${res.source.summary}`);
  lines.push(res.note);
  return lines.join("\n");
}

export function parseProveArgs(argv: string[]): ProveOptions {
  let dir: string | undefined;
  let clients: string | undefined;
  let onlyTheorems = false;
  const proofs: string[] = [];
  let kernel: string | undefined;
  let laws: string | undefined;
  let nativeExtensions: AnTTNativeExt[] | undefined;
  let noCache = false;
  let stepLimit: number | undefined;
  let memoryLimit: string | undefined;
  let json = false;
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!;
    if (arg === "--no-cache") {
      noCache = true;
    } else if (arg === "--no-native") {
      nativeExtensions = [];
    } else if (arg === "--json") {
      json = true;
    } else if (arg === "--only-theorems") {
      if (onlyTheorems) throw new TypeError("Repeated --only-theorems");
      onlyTheorems = true;
    } else if (arg === "--clients") {
      if (clients) throw new TypeError("Repeated --clients");
      const val = argv[++i];
      if (!val?.trim() || val.startsWith("--")) throw new TypeError("Missing value for --clients");
      clients = val;
    } else if (arg === "--proof") {
      const val = argv[++i];
      if (!val || val.startsWith("--")) throw new TypeError("Missing value for --proof");
      proofs.push(val);
    } else if (arg === "--kernel") {
      const val = argv[++i];
      if (!val || val.startsWith("--")) throw new TypeError("Missing value for --kernel");
      kernel = val;
    } else if (arg === "--laws") {
      const val = argv[++i];
      if (!val || val.startsWith("--")) throw new TypeError("Missing value for --laws");
      laws = val;
    } else if (arg === "--native-ext") {
      const val = argv[++i];
      if (val === undefined) throw new TypeError("Missing value for --native-ext");
      nativeExtensions = parseNativeExtensions(val);
    } else if (arg === "--step-limit") {
      const val = Number(argv[++i]);
      if (!Number.isInteger(val) || val <= 0) throw new TypeError("Invalid --step-limit");
      stepLimit = val;
    } else if (arg === "--memory-limit") {
      const val = argv[++i];
      if (!val || !/^\d+(MiB|GiB)$/.test(val)) throw new TypeError("Invalid --memory-limit (e.g. 2GiB)");
      memoryLimit = val;
    } else if (arg.startsWith("--")) {
      throw new TypeError(`Unknown option for prove: ${arg}`);
    } else if (!dir) {
      dir = arg;
    } else {
      throw new TypeError(`Unexpected argument for prove: ${arg}`);
    }
  }
  if (!dir) {
    throw new TypeError(
      "usage: b2r prove DIR [--clients DIR | --proof FILE|DIR ... [--only-theorems]] [--kernel FILE.bend] [--laws FILE.bend] [--no-native | --native-ext EXT,...] [--no-cache] [--json]",
    );
  }
  if (clients && proofs.length) throw new TypeError("--clients and --proof are mutually exclusive.");
  if (onlyTheorems && !proofs.length) throw new TypeError("--only-theorems requires --proof.");
  return { dir, proofs, clients, onlyTheorems, kernel, laws, nativeExtensions, noCache, stepLimit, memoryLimit, json };
}
