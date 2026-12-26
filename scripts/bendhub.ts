#!/usr/bin/env bun
import { execFileSync } from "node:child_process";
import { appendFileSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { defaultLock, resolveCompilerCache, sha256Hex } from "../src/loader.ts";
import { corpusPath, prepareCorpus, repo, type Entry } from "./bendhub-corpus.ts";
import { auditHashes } from "./bendhub-hashes.ts";
import { packageLimits, readCohort } from "./bendhub-origin.ts";
import { prepareOrigin, type Blocked } from "./bendhub-packages.ts";
import { budgets, cacheHome, invoke, limits, type Invocation } from "./bendhub-process.ts";
import { anttVerdict, emission, fail, failure, pass, readbackVerdict, skipped, sourceVerdict, summarize, type Row, type Verdict } from "./bendhub-verdict.ts";

const usage = `usage: bun scripts/bendhub.ts [--cohort ORIGINS.json] --verify-inputs [--store DIR]
       bun scripts/bendhub.ts --cohort ORIGINS.json --hashes FRESH_DIR --store DIR [--allow-hashes IDS.json]
       bun scripts/bendhub.ts [--cohort ORIGINS.json] --out FRESH_DIR [--store DIR] [--expect-revision COMMIT]
--hashes only hashes staged bytes: object and per-file expected/observed SHA-256 receipts;
no Bend parser, translation or proof. Optional --allow-hashes adds staged official dependency IDs.
Offline, fixed-input survey. --cohort selects one row per Hub origin, preserves unavailable rows,
and reads official <hash>/.manifest plus unchanged sources. Optional --aliases FILE freezes
additional name@version mappings. Without --cohort, run the older module/control regression.
Default store: $BEND_LIB or ~/.bend/lib.
The tested src/, checker/, package and locks must match COMMIT (default HEAD).
One POSIX process group per stage, serial: translate 20s, read-back 30s,
source proof 20s, AnTT 45s; core is attribution from read-back. Rattle is not run.
Writes meta.json, calls.jsonl (argv, stdout, stderr), rows.jsonl, summary.json.
Stage failures are data. --verify-inputs exits nonzero for blocked origins; none is compiled.
No setup, package commands, source main, generated executables or network access.`;

function implementation(requested: string, corpusSha256: string) {
  if (requested !== "HEAD" && !/^[0-9a-f]{7,40}$/.test(requested)) throw new Error("Expected a Git commit hash");
  const git = (...args: string[]) => execFileSync("git", ["-C", repo, ...args], { encoding: "utf8", timeout: 5000,
    env: { ...process.env, GIT_NO_LAZY_FETCH: "1", GIT_TERMINAL_PROMPT: "0" } }).trim();
  const revision = git("rev-parse", "--verify", `${requested}^{commit}`);
  const paths = ["src", "checker", "package.json", "bend-compiler.lock.json", "antt.lock.json"];
  if (git("diff", "--no-ext-diff", "--no-textconv", "--name-only", revision, "--", ...paths) ||
      git("ls-files", "--others", "--", ...paths)) throw new Error(`Implementation differs from ${revision}`);
  const digest = (path: string) => sha256Hex(readFileSync(path));
  const toolFiles = readdirSync(import.meta.dir).filter(n => /^bendhub(?:-[\w-]+)?\.ts$/.test(n)).sort();
  return { revision, srcTree: git("rev-parse", `${revision}:src`), checkerTree: git("rev-parse", `${revision}:checker`),
    toolCheckout: git("rev-parse", "HEAD"), toolSha256: Object.fromEntries(toolFiles.map(n => [n, digest(join(import.meta.dir, n))])),
    corpusSha256, bendLockSha256: digest(defaultLock), anttLockSha256: digest(join(repo, "antt.lock.json")) };
}

type Run = (stage: keyof typeof budgets, args: readonly string[]) => Promise<Invocation>;
function message(e: unknown) { return e instanceof Error ? e.message : String(e); }
function decode(text: string): unknown { return JSON.parse(text); }
function checked(check: () => Verdict): Verdict {
  try { return check(); } catch (e) { return fail(message(e)); }
}

async function surveyRow(entry: Entry, run: Run, context: { work: string; stem: string; lock: string; antt: boolean }): Promise<Row> {
  const { work, stem, lock } = context;
  const cli = join(repo, "src/cli.ts");
  const main = ["--kernel", entry.kernel], law = entry.laws ? ["--laws", entry.laws] : [];
  const structural = [cli, "--structural", ...main, ...law, ...(entry.laws ? ["--laws-module"] : []),
    ...(entry.proof && !entry.package ? ["--proof", entry.proof] : entry.laws ? ["--allow-unproved-laws"] : [])];
  const crate = `crates/${stem}`;
  let source = skipped("no declared source laws");
  if (entry.package?.sourceIssue) source = skipped(entry.package.sourceIssue);
  else if (entry.declared.length) {
    const call = await run("source", [join(repo, "scripts/bendhub-source.ts"), entry.kernel,
      ...(entry.laws ? [entry.laws] : []), ...(entry.proof ? [entry.proof] : [])]);
    source = failure(call) ?? checked(() => sourceVerdict(decode(call.stdout), entry, lock));
  }
  const tr = await run("translate", [...structural, "--out", crate]);
  let emitted: Row["emitted"];
  const translate = failure(tr) ?? checked(() => {
    emitted = emission(join(work, crate), lock);
    if (entry.laws && entry.declared.some(n => !emitted?.laws.includes(n))) return fail("emitter omitted a declared law");
    return emitted.functions ? pass : { status: "empty", reason: "emitted no runtime definitions" };
  });
  let readback = skipped("no translation"), core = skipped("no complete read-back"), antt = skipped("no translation");
  let roundtrip: Row["roundtrip"], readbackFiles: Row["readbackFiles"], readbackManifestSha256: string | undefined;
  if (translate.status === "pass" && emitted) {
    const emittedLaws = emitted.laws;
    const rb = await run("readback", [...structural, "--read-back", "--out", `${crate}-back`]);
    readback = failure(rb) ?? checked(() => {
      const second = emission(join(work, `${crate}-back`), lock, true);
      readbackFiles = second.receipts;
      readbackManifestSha256 = second.manifestSha256;
      if (second.targetManifestSha256 !== emitted?.targetManifestSha256) return fail("read-back used different target bytes or metadata");
      const verdict = readbackVerdict(rb.stdout, emittedLaws.length);
      core = verdict.core;
      roundtrip = verdict.counts;
      return verdict.all;
    });
    if (!entry.laws || !emittedLaws.length || entry.package && !entry.declared.length) antt = skipped("no separate nonempty emitted law set");
    else if (!context.antt) antt = skipped("pinned AnTT not installed");
    else {
      const proof = await run("antt", [cli, "prove", crate, ...main, ...law, "--json", "--no-cache",
        "--native-ext", "nat", "--memory-limit", `${limits.anttMiB}MiB`]);
      antt = failure(proof) ?? checked(() => anttVerdict(decode(proof.stdout), emittedLaws));
    }
  }
  return { group: entry.group, id: entry.id, kernel: entry.kernel, laws: entry.laws, proof: entry.proof, declaredLaws: entry.declared.length, package: entry.package,
    emitted, roundtrip, readbackFiles, readbackManifestSha256,
    stages: { translate, readback, core, source, antt, rattle: skipped("no x86-64 Rattle contract check invoked") } };
}

function blocked(job: Blocked): Row {
  const no = skipped("package input preflight refused");
  return { ...job, declaredLaws: null, stages: { translate: no, readback: no, core: no, source: no, antt: no,
    rattle: skipped("no x86-64 Rattle contract check invoked") } };
}

async function main() {
  const { values } = parseArgs({ options: { out: { type: "string" }, store: { type: "string" },
    cohort: { type: "string" }, aliases: { type: "string" }, hashes: { type: "string" }, "allow-hashes": { type: "string" },
    "expect-revision": { type: "string" }, "verify-inputs": { type: "boolean" }, help: { type: "boolean", short: "h" } },
  });
  if (values.help) return console.log(usage);
  if ([values.out, values["verify-inputs"], values.hashes].filter(Boolean).length !== 1 ||
    values.aliases && !values.cohort || values["allow-hashes"] && !values.hashes) throw new Error(usage);
  const store = resolve(values.store ?? process.env.BEND_LIB ?? join(homedir(), ".bend/lib"));
  if (values.hashes) {
    if (!values.cohort || values.aliases || values["expect-revision"]) throw new Error(usage);
    if (!auditHashes({ cohort: values.cohort, store, out: values.hashes, allow: values["allow-hashes"] })) process.exitCode = 1;
    return;
  }
  const work = realpathSync(mkdtempSync(join(tmpdir(), "hub-sweep-")));
  try {
    const cohort = values.cohort ? readCohort(values.cohort, values.aliases) : undefined;
    const inputs = cohort?.origins ?? prepareCorpus(store, work);
    const corpusSha256 = cohort?.sha256 ?? sha256Hex(readFileSync(corpusPath));
    async function each(visit: (job: Entry | Blocked, cwd: string, stem: string) => Promise<void>) {
      for (const [i, input] of inputs.entries()) {
        const stem = String(i + 1).padStart(2, "0");
        if ("group" in input) { await visit(input, work, stem); continue; }
        if (!cohort) throw new Error("Missing origins table");
        const cwd = join(work, `pkg-${stem}`);
        mkdirSync(cwd);
        try { await visit(prepareOrigin(input, { store, work: cwd, aliases: cohort.aliases }), cwd, stem); }
        finally { rmSync(cwd, { recursive: true, force: true }); }
      }
    }
    if (values["verify-inputs"]) {
      console.log(`Corpus ${corpusSha256}, rows=${inputs.length}`);
      let refused = 0, refusedProof = 0;
      await each(async e => {
        if (!("kernel" in e)) {
          refused++;
          console.log(`${e.group} ${e.id} ${e.package.input.status}: ${e.package.input.reason}`);
        } else {
          if (e.package?.sourceIssue) refusedProof++;
          console.log(`${e.group} ${e.id} kernel=${e.kernel} laws=${e.laws ?? "-"} declared_laws=${e.declared.length}` +
            (e.package?.sourceIssue ? ` source_preflight=${JSON.stringify(e.package.sourceIssue)}` : ""));
        }
      });
      console.log(`INPUTS ready=${inputs.length - refused} blocked=${refused} total=${inputs.length} separate_proof_blocked=${refusedProof}`);
      if (refused || refusedProof) process.exitCode = 1;
      return;
    }
    const stamp = implementation(values["expect-revision"] ?? "HEAD", corpusSha256);
    const compiler = resolveCompilerCache(defaultLock); // fail preflight rather than report N bad packages for a broken setup
    const binary = join(cacheHome, "bend2rattle", "antt", stamp.anttLockSha256, "bin", "antt");
    const anttBinarySha256 = existsSync(binary) ? sha256Hex(readFileSync(binary)) : null;
    const out = resolve(values.out ?? "");
    mkdirSync(out); // never merge with or overwrite a past survey
    const json = (name: string, value: unknown) => writeFileSync(join(out, name), JSON.stringify(value, null, 2) + "\n", { flag: "wx" });
    const scrub = (s: string) => s.replaceAll(work, "$WORK").replaceAll(repo, "$REPO")
      .replaceAll(cacheHome, "$CACHE").replaceAll(process.execPath, "$BUN");
    const log = (row: string, stage: string, call: Invocation, cwd: string) => {
      appendFileSync(join(out, "calls.jsonl"), JSON.stringify({ row, stage, ...call, ...(cohort && { cwd: scrub(cwd) }),
        argv: call.argv.map(scrub), stdout: scrub(call.stdout), stderr: scrub(call.stderr) }) + "\n");
    };
    const version = await invoke(work, [join(repo, "src/cli.ts"), "--version"], 5000);
    log("preflight", "version", version, work);
    if (failure(version) || !/^\d+\.\d+\.\d+\S*$/.test(version.stdout.trim())) throw new Error("Versioned CLI preflight failed");
    json("meta.json", { format: "b2r-bendhub-survey-v1", ...stamp, b2r: version.stdout.trim(), bun: Bun.version,
      platform: process.platform, arch: process.arch, compilerRevision: compiler.lock.revision, anttBinarySha256,
      ...(cohort && { unit: "package-origin", aliasesSha256: cohort.aliasSha256, inputLimits: packageLimits }),
      budgetsMs: { ...budgets, core: "part of readback", rattle: 0 }, limits, workers: 1, entries: inputs.length });
    const rows: Row[] = [];
    await each(async (entry, cwd, stem) => {
      const key = `${entry.group}:${entry.id}`;
      const run: Run = async (stage, args) => {
        const call = await invoke(cwd, args, budgets[stage]);
        log(key, stage, call, cwd);
        return { ...call, stdout: scrub(call.stdout), stderr: scrub(call.stderr) };
      };
      const row = "kernel" in entry ? await surveyRow(entry, run, { work: cwd, stem, lock: stamp.bendLockSha256, antt: anttBinarySha256 !== null }) : blocked(entry);
      rows.push(row);
      appendFileSync(join(out, "rows.jsonl"), scrub(JSON.stringify(row)) + "\n");
      const issue = row.package?.input;
      console.log(`${stem} ${key} ${Object.entries(row.stages).map(([k, v]) => `${k}=${v.status}`).join(" ")}${issue && issue.status !== "ready" ? ` input=${issue.status}: ${issue.reason}` : ""}`);
    });
    json("summary.json", summarize(rows));
    console.log(`COMPLETE ${rows.length} rows`);
  } finally { rmSync(work, { recursive: true, force: true }); }
}

if (import.meta.main) main().catch((e: unknown) => {
  console.error(message(e));
  process.exitCode = 1;
});
