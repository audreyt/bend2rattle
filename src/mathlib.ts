import { readdirSync, readFileSync, realpathSync } from "node:fs";
import { isAbsolute, join, relative, resolve, sep } from "node:path";
import { parseNativeExtensions, resolveAnTT } from "./antt_lock.ts";
import { sha256Hex } from "./loader.ts";
import { auditProject, names, record, same } from "./mathlib_report.ts";
import { proveCrate } from "./prove.ts";
import { reemitExpectedFromBend } from "./prove_source.ts";
import { checkSourceFreshness } from "./prove_theorems.ts";

interface Crate {
  readonly dir: string;
  readonly kernel?: string;
  readonly laws?: { readonly flag: "--laws" | "--source-laws"; readonly path: string };
}

const usage = "b2r mathlib PROJECT --mathlib DIR --crate DIR [--kernel FILE [--laws FILE | --source-laws FILE]] ... " +
  "[--allow-axioms A,B] [--native-ext nat,char,string] [--memory-limit SIZE] [--expect-sha256 HEX] [--json]";

function parse([project, ...args]: string[]) {
  if (!project || project.startsWith("-")) throw new TypeError(usage);
  const crates: Crate[] = [];
  const options = new Map<string, string>();
  for (let i = 0; i < args.length; i++) {
    const flag = args[i];
    if (!flag || options.has(flag)) throw new TypeError(`Repeated option: ${flag}`);
    if (flag === "--json") {
      options.set(flag, "yes");
      continue;
    }
    const arg = args[++i];
    if (!arg || arg.startsWith("--")) throw new TypeError(`Missing value for ${flag}`);
    const last = crates.at(-1);
    if (flag === "--crate") crates.push({ dir: resolve(arg) });
    else if (flag === "--kernel" && last && !last.kernel) crates[crates.length - 1] = { ...last, kernel: resolve(arg) };
    else if (flag === "--laws" || flag === "--source-laws") {
      if (!last?.kernel) throw new TypeError(`${flag} requires --kernel FILE for the same --crate`);
      if (last.laws?.flag === flag) throw new TypeError(`Repeated option: ${flag}`);
      if (last.laws) throw new TypeError("--laws and --source-laws are mutually exclusive for the same --crate");
      crates[crates.length - 1] = { ...last, laws: { flag, path: resolve(arg) } };
    } else if (["--mathlib", "--allow-axioms", "--native-ext", "--memory-limit", "--expect-sha256"].includes(flag)) {
      options.set(flag, arg);
    } else throw new TypeError(`Unexpected ${flag}. Usage: ${usage}`);
  }
  const mathlib = options.get("--mathlib");
  if (!mathlib || !crates.length) throw new TypeError(usage);
  const limit = options.get("--memory-limit");
  if (limit && !/^[1-9]\d*(MiB|GiB)$/.test(limit)) throw new TypeError("Invalid --memory-limit");
  const expected = options.get("--expect-sha256");
  if (expected && !/^[0-9a-f]{64}$/.test(expected)) throw new TypeError("Invalid --expect-sha256");
  const extensions = options.get("--native-ext");
  const native = parseNativeExtensions(extensions ?? "");
  if (extensions && extensions !== "none" && native.join(",") !== extensions) {
    throw new TypeError("Expected a comma-separated --native-ext list without duplicates");
  }
  const axioms = names(options.get("--allow-axioms")?.split(",") ?? [], "allowed axioms");
  return { project, mathlib, crates, native, axioms, limit, expected, json: options.has("--json") };
}

function local(parent: string, value: unknown, label: string) {
  if (typeof value !== "string" || !value) throw new Error(`Missing or invalid ${label}`);
  return realpathSync(isAbsolute(value) ? value : `${parent}/${value}`);
}

function library(dir: string) {
  const file = join(dir, "antt-project.json");
  const bytes = readFileSync(file);
  const data = record(JSON.parse(bytes.toString("utf8")), file);
  if (typeof data.name !== "string" || !data.name) throw new Error(`Missing library name in ${file}`);
  const src = local(dir, data.src === undefined ? "src" : data.src, `${file} src`);
  return { name: data.name, src, data, file, configHash: sha256Hex(bytes) };
}

function sources(dir: string): string[] {
  const files: string[] = [];
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const file = join(dir, entry.name);
    if (entry.isSymbolicLink()) throw new Error(`Unexpected link in project sources: ${file}`);
    if (entry.isDirectory()) files.push(...sources(file));
    else if (entry.name.endsWith(".antt")) files.push(file);
  }
  return files.sort();
}

function snapshot(project: ReturnType<typeof library>) {
  const files = sources(project.src);
  const hashes = files.map(file => [relative(project.src, file).split(sep).join("/"), sha256Hex(readFileSync(file))]);
  return { files, sha256: sha256Hex(JSON.stringify([project.configHash, hashes])) };
}

async function prepare(opts: ReturnType<typeof parse>) {
  const dir = realpathSync(opts.project);
  const project = library(dir);
  const { data, name, src, file } = project;
  if (src !== join(dir, "src")) throw new Error(`Expected project sources in ${dir}/src`);
  const native = names(data["native-extensions"] === undefined ? [] : data["native-extensions"], "native extensions");
  const axioms = names(data.axioms === undefined ? [] : data.axioms, "axioms");
  same(native, opts.native, "--native-ext");
  same(axioms, opts.axioms, "--allow-axioms");
  const { files, sha256 } = snapshot(project);
  if (opts.expected && opts.expected !== sha256) throw new Error(`Project SHA-256 mismatch: got ${sha256}`);
  const mounts = Object.fromEntries(Object.entries(record(data.mounts, "mounts"))
    .map(([key, path]) => [key, local(dir, path, `mount ${key}`)] as const));
  const mathDir = realpathSync(opts.mathlib);
  if (mounts.mathlib !== mathDir) throw new Error(`Expected mathlib mount at ${mathDir}`);
  const mathlib = library(mathDir);
  const crates = [];
  const sourceRechecks: (() => void)[] = [];
  const seen = new Set([name, mathlib.name]);
  for (const input of opts.crates) {
    const root = realpathSync(input.dir);
    const manifestPath = join(root, "bend2rattle.manifest.json");
    const manifest = record(JSON.parse(readFileSync(manifestPath, "utf8")), manifestPath);
    const id = manifest.crate_name;
    if (manifest.format !== "bend2rattle-manifest-v1" || typeof id !== "string" ||
        !/^[a-z][a-z0-9_]*$/.test(id) || seen.has(id)) throw new Error(`Invalid or duplicate crate at ${root}`);
    seen.add(id);
    if (mounts[id] !== root) throw new Error(`Expected ${id} mount at ${root}`);
    const mounted = library(root);
    const spec = join(root, "specs/Lib.antt");
    if (mounted.name !== id || realpathSync(join(mounted.src, "Lib.antt")) !== spec) {
      throw new Error(`Mount ${id} must load ${spec} as its root module`);
    }
    const bytes = readFileSync(spec);
    const { kernel, laws } = input;
    const standaloneLaws = laws?.flag === "--laws" ? laws.path : null;
    const sourceLaws = laws?.flag === "--source-laws" ? laws.path : null;
    if (kernel) {
      const inputs = Object.fromEntries(Object.entries(record(manifest.inputs, "input hashes")).map(([key, hash]) => {
        if (typeof hash !== "string" || !/^[0-9a-f]{64}$/.test(hash) || isAbsolute(key) || key.split("/").includes("..")) {
          throw new Error(`Invalid manifest input: ${key}`);
        }
        return [key, hash] as const;
      }));
      const checkInputs = () => {
        const stale = checkSourceFreshness({ inputs }, root, { kernel, laws: laws?.path });
        if (stale) {
          const message = sourceLaws ? stale.replace(/^Source file for --laws /, "Source file for --source-laws ") : stale;
          throw new Error(message);
        }
      };
      checkInputs();
      if (sourceLaws) sourceRechecks.push(checkInputs);
      if (standaloneLaws) {
        const result = await proveCrate({
          dir: root, kernel, laws: standaloneLaws, nativeExtensions: opts.native, noCache: true, memoryLimit: opts.limit,
        });
        if (result.exitCode || !result.laws.length) {
          throw new Error(`${id}: standalone law check failed: ${result.message ?? result.spec.error ??
            result.laws.find(l => l.status !== "proved")?.detail ?? "no verified laws or failed standalone theorem"}`);
        }
      } else {
        const fresh = await reemitExpectedFromBend({ kernelPath: kernel, lawsPath: sourceLaws ?? undefined, crateName: id });
        if (!bytes.equals(Buffer.from(fresh.specText))) {
          throw new Error(`Specification mismatch: ${spec} vs ${kernel}${sourceLaws ? ` and ${sourceLaws}` : ""}`);
        }
      }
    }
    crates.push({
      name: id, spec, sha256: sha256Hex(bytes), kernel: kernel ?? null,
      sourceLaws, standaloneLaws, standaloneLawsChecked: standaloneLaws !== null,
    });
  }
  return { name, file, src, mounts, mathlib, crates, native, axioms, files, sha256, sourceRechecks };
}

class CheckFailure extends Error {
  constructor(readonly code: number, message: string) { super(message); }
}

async function check(opts: ReturnType<typeof parse>) {
  const tool = resolveAnTT();
  if (!tool) throw new Error("Pinned AnTT is not installed");
  const project = await prepare(opts);
  const cmd = [tool.antt, "report", "--no-cache", ...(opts.limit ? ["--memory-limit", opts.limit] : []), project.src];
  const child = Bun.spawn(cmd, {
    env: { ...process.env, TERM: "dumb" }, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 1_800_000,
  });
  const [stdout, stderr, code] = await Promise.all([
    new Response(child.stdout).text(), new Response(child.stderr).text(), child.exited,
  ]);
  if (!stdout.trim() || child.signalCode) {
    throw new CheckFailure(code === 3 || child.signalCode ? 3 : 1, `AnTT stopped (${child.signalCode ?? code}): ${stderr.trim()}`);
  }
  const value: unknown = JSON.parse(stdout);
  if (code !== 0) {
    const report = record(value, "AnTT failure");
    const failed = Array.isArray(report.modules) ? report.modules.map((m: unknown) => record(m, "module"))
      .find(m => m.verdict !== "accepted" && m.verdict !== "accepted:with-axioms") : undefined;
    const reason = failed ? `${failed.name}: ${JSON.stringify(failed.stopped ?? failed.counts)}` : JSON.stringify(report.sums);
    throw new CheckFailure(code === 3 ? 3 : 1, `AnTT exited ${code} (${report.verdict}): ${reason}\n${stderr.trim()}`);
  }
  const audit = auditProject(value, project);
  for (const checkInputs of project.sourceRechecks) checkInputs();
  if (snapshot(library(realpathSync(opts.project))).sha256 !== project.sha256 ||
      project.crates.some(c => sha256Hex(readFileSync(c.spec)) !== c.sha256)) {
    throw new Error("Project or specification changed during the check");
  }
  return {
    ...audit, project: project.file, projectSha256: project.sha256, crates: project.crates, mounts: project.mounts,
    statementPinChecked: Boolean(opts.expected),
    antt: tool.antt, revision: tool.lock.revision, executableSha256: sha256Hex(readFileSync(tool.antt)),
    diagnostics: stderr.trim(),
    note: "Checked project statements as written. Imports do not show which function a theorem concerns. " +
      "Project theorems were not compared with Bend laws. No Bend proof file was verified. No machine code was checked." +
      (project.crates.some(c => c.sourceLaws) ? " This check used --source-laws only to rebuild the spec, not to prove its laws." : ""),
  };
}

export async function mathlibCli(argv: string[]): Promise<number> {
  let opts;
  try {
    opts = parse(argv);
  } catch (e) {
    console.error(e instanceof Error ? e.message : String(e));
    return 2;
  }
  try {
    const result = await check(opts);
    if (opts.json) console.log(JSON.stringify(result, null, 2));
    else {
      console.log(`AnTT ${result.verdict} (no cache)`);
      console.log(`Project modules: ${result.modules}; declarations: ${result.admitted}; dependency modules: ${result.dependencies} (${result.mathlibModules} from Mathlib)`);
      console.log(`Project: ${result.project} SHA-256 ${result.projectSha256} (${result.statementPinChecked ? "matched" : "not pinned"})`);
      console.log(`AnTT: ${result.antt} SHA-256 ${result.executableSha256} (lock revision ${result.revision})`);
      for (const c of result.crates) {
        const source = c.kernel ? `matched ${c.kernel}` : "not compared to Bend";
        const extra = c.sourceLaws ? ` and ${c.sourceLaws} (spec only)` : "";
        const laws = c.standaloneLaws ? `proved against ${c.standaloneLaws}` : "not checked";
        console.log(`${c.spec} SHA-256 ${c.sha256}: ${source}${extra}; standalone laws: ${laws}`);
      }
      console.log(`Axioms allowed: ${result.allowedAxioms.join(", ") || "none"}`);
      console.log(`Axioms used by the project: ${result.usedAxioms.join(", ") || "none"}`);
      console.log(`Axioms across checked modules: ${result.reachedAxioms.join(", ") || "none"}`);
      console.log(`Native extensions: ${result.nativeExtensions.join(", ") || "none"}; native answers: ${result.nativeAnswers}; used: ${result.nativeUsed.join(", ") || "none"}`);
      for (const [key, path] of Object.entries(result.mounts)) console.log(`Mount ${key}: ${path}`);
      if (result.diagnostics) console.error(result.diagnostics);
      console.log(result.note);
    }
    return 0;
  } catch (e) {
    const exitCode = e instanceof CheckFailure ? e.code : 1;
    const error = e instanceof Error ? e.message : String(e);
    console.error(opts.json ? JSON.stringify({ exitCode, error }) : error);
    return exitCode;
  }
}
