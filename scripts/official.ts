#!/usr/bin/env bun
// Try the translator on every program in Bend's own repository, at the pinned
// version. This downloads the repository and takes a few minutes.
//
//   bun scripts/official.ts            print a summary
//   bun scripts/official.ts --write    update docs/official.md
import { mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { cpus, tmpdir } from "node:os";
import { join } from "node:path";
import { emitRattleCrate } from "../src/emit_rattle.ts";
import { Bend2RattleUnsupportedError, extractIrModule } from "../src/ir.ts";
import { loadVerifiedBendBundle, sha256Hex } from "../src/loader.ts";
import { lock, pinned } from "./coverage-probes.ts";
import { differential, type Outcome } from "./differential.ts";

const report = join(import.meta.dir, "../docs/official.md");
const TRANSLATE_MS = 60_000;

type Kind = "translated" | "refused" | "proofs" | "rejected" | "incomplete" | "missing" | "too large" | "crash";
interface Result {
  readonly file: string;
  readonly kind: Kind;
  readonly reason: string;
  readonly outcome?: Outcome;
}

async function translate(root: string, file: string): Promise<Result> {
  const said = (kind: Kind, reason = "") => ({ file, kind, reason: reason.replace(/\s+/g, " ").trim() });
  try {
    const bundle = await loadVerifiedBendBundle({ compilerLockPath: lock, kernelPath: join(root, file), structural: true });
    const ir = extractIrModule(bundle, { structural: true });
    emitRattleCrate(bundle, ir, { crateName: "official" });
    return said(ir.defs.length ? "translated" : "proofs");
  } catch (error) {
    const message = error instanceof Error ? error.message : String(error);
    if (error instanceof Bend2RattleUnsupportedError) {
      return said(message.includes("nothing uses it at a type") ? "proofs" : "refused", message.replace(/^\[Bend2Rattle unsupported\] /, ""));
    }
    return said(message.startsWith("Bend checker rejected input") ? "rejected" : /unresolved holes|open laws/.test(message) ? "incomplete"
      : /ENOENT|^Package /.test(message) ? "missing" : "crash", message);
  }
}

// Bend's checker keeps some state, and a program can take too long or run out
// of stack. So each step has a process of its own.
async function step<T>(name: "--translate" | "--compare", root: string, file: string, timeout?: number) {
  const child = Bun.spawn(["bun", import.meta.path, name, root, file], { stdout: "pipe", stderr: "pipe", ...(timeout && { timeout }) });
  const [out, failure] = await Promise.all([new Response(child.stdout).text(), new Response(child.stderr).text()]);
  await child.exited;
  return { answer: out ? JSON.parse(out) as T : undefined, late: child.signalCode !== null, failure: failure.trim().slice(0, 200) };
}

async function attempt(root: string, file: string): Promise<Result> {
  const { answer, late, failure } = await step<Result>("--translate", root, file, TRANSLATE_MS);
  if (!answer) return late ? { file, kind: "too large", reason: "" } : { file, kind: "crash", reason: failure };
  if (answer.kind !== "translated" || !/^def main\(\)/m.test(readFileSync(join(root, file), "utf8"))) return answer;
  const compared = await step<Outcome>("--compare", root, file);
  return { ...answer, outcome: compared.answer ?? { name: file, cases: 0, stopped: 0, problem: `cannot compare: ${compared.failure}` } };
}

async function attemptAll(root: string): Promise<Result[]> {
  const queue = [...new Bun.Glob("**/*.bend").scanSync(root)];
  const results: Result[] = [];
  await Promise.all(Array.from({ length: Math.max(2, cpus().length - 2) }, async () => {
    for (let file = queue.shift(); file; file = queue.shift()) results.push(await attempt(root, file));
  }));
  return results.sort((a, b) => a.file.localeCompare(b.file));
}

/**
 * Take only the Bend files out of the repository. Bend also reads the JavaScript
 * of a program's own effects. The scripted host plays those, so an empty file
 * in its place will do, and nothing but Bend's compiler runs from the download.
 */
async function download(dir: string): Promise<string> {
  const response = await fetch(pinned.url, { signal: AbortSignal.timeout(300_000) });
  const bytes = Buffer.from(await response.arrayBuffer());
  if (sha256Hex(bytes) !== pinned.archive_sha256) throw new Error("Bend's archive has another checksum");
  const [archive, names, programs] = [join(dir, "bend.tar.gz"), join(dir, "names"), join(dir, "programs")];
  writeFileSync(archive, bytes);
  mkdirSync(programs);
  const all = (await Bun.$`tar -tzf ${archive}`.text()).split("\n").filter((f) => !f.startsWith(`${pinned.archive_root}/bend2/`));
  writeFileSync(names, all.filter((f) => f.endsWith(".bend")).join("\n"));
  await Bun.$`tar -xzf ${archive} -C ${programs} --strip-components=1 -T ${names}`.quiet();
  await Promise.all(all.filter((f) => f.endsWith(".js")).map((f) => Bun.write(join(programs, f.slice(pinned.archive_root.length + 1)), "")));
  return programs;
}

/** Why a program is refused, for a reader who does not know the translator's messages. */
const REASONS: readonly (readonly [RegExp, string])[] = [
  [/share their cells|holds an array and is used twice/, "Two uses of one array see each other's writes. A function here has one answer."],
  [/lexicographic order|structurally decreasing argument/, "It never ends, or nothing in its shape shows that it does."],
  [/ grows inside |unfolds into itself|larger type/, "Its types never end, and each needs a datatype."],
];
const reasonFor = (r: Result) => r.kind === "too large" ? `Its translation takes more than ${TRANSLATE_MS / 1000} seconds.`
  : REASONS.find(([pattern]) => pattern.test(r.reason))?.[1] ?? r.reason.replaceAll("|", "\\|").replaceAll("<", "&lt;");

/** Why no answer of a program was compared. */
const uncompared = ({ problem = "" }: Outcome) => problem === "Bend cannot run it: timeout" ? "Bend needs more than a minute"
  : problem.startsWith("Bend ") ? "Bend refuses to run it, or stops with an error"
  : problem === "run: " ? "the Rust projection needs more than a minute"
  : problem.includes("no samples for") ? "the answer is a function, and the script has no value to call it with"
  : /has overflowed its stack|Maximum call stack size exceeded/.test(problem) ? "too deep for the stack of one of the two"
  : problem === "nothing to run" ? "`main` is a type or a proof" : undefined;

function markdown(results: readonly Result[]): string {
  const count = (...kinds: readonly Kind[]) => results.filter((r) => kinds.includes(r.kind)).length;
  const left = results.filter((r) => ["refused", "too large", "crash"].includes(r.kind));
  const outcomes = results.flatMap((r) => r.outcome ?? []);
  const silent = outcomes.filter((o) => o.problem && uncompared(o));
  const differ = outcomes.filter((o) => o.problem && !uncompared(o));
  return [
    "# Bend's own programs",
    "",
    `Generated by \`bun scripts/official.ts --write\` for Bend ${pinned.version}. Do not edit.`,
    "",
    `Bend's repository has ${results.length} Bend files besides its library: tests, demos,`,
    "benchmarks and a linter. The script tries `--structural` on each.",
    "",
    "| Files | Count |",
    "| --- | --- |",
    `| Bend has to reject them | ${count("rejected")} |`,
    `| unfinished on purpose | ${count("incomplete")} |`,
    `| import a file that is not there | ${count("missing")} |`,
    `| only proofs and generic definitions, so nothing runs | ${count("proofs")} |`,
    `| **translated** | **${count("translated")}** |`,
    `| not translated, [see below](#not-translated) | ${left.length} |`,
    "",
    `${outcomes.length} of the translated programs have a \`main\` that takes nothing. The script runs`,
    "it with Bend and in the Rust projection. An IO program gets the same scripted",
    "host in both, and has to ask for the same things in the same order.",
    "",
    "| Answer | Programs |",
    "| --- | --- |",
    `| the same | ${outcomes.filter((o) => !o.problem).length} |`,
    `| another | ${differ.length} |`,
    ...[...Map.groupBy(silent, (o) => uncompared(o)!)].sort((a, b) => b[1].length - a[1].length).map(([why, os]) => `| not compared: ${why} | ${os.length} |`),
    "",
    "This compares answers. See [structural mode](structural.md#evidence) for what a",
    "real Rattle proved.",
    ...(differ.length ? ["", "## Another answer", "", ...differ.map((o) => `* \`${o.name}\`: ${o.problem!.replace(/\s+/g, " ").slice(0, 200)}`)] : []),
    "",
    "## Not translated",
    "",
    ...[...Map.groupBy(left, reasonFor)].sort((a, b) => b[1].length - a[1].length)
      .flatMap(([why, rs]) => [`* ${why} (${rs.length})`, ...rs.map((r) => `  * \`${r.file}\``)]),
  ].join("\n") + "\n";
}

const [command, root = "", file = ""] = process.argv.slice(2);
if (command === "--translate") {
  console.log(JSON.stringify(await translate(root, file)));
} else if (command === "--compare") {
  const path = join(root, file);
  console.log(JSON.stringify((await differential([], [{ group: "official", name: file, entry: "main", path, source: readFileSync(path, "utf8") }]))[0]));
} else if (import.meta.main) {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "b2r-official-")));
  try {
    const results = await attemptAll(await download(dir));
    const count = (...kinds: readonly Kind[]) => results.filter((r) => kinds.includes(r.kind)).length;
    const outcomes = results.flatMap((r) => r.outcome ?? []);
    const differ = outcomes.filter((o) => o.problem && !uncompared(o));
    for (const r of results) if (r.kind === "crash") console.error(`crash ${r.file}: ${r.reason}`);
    for (const o of differ) console.error(`DIFFERENT ${o.name}: ${o.problem!.replace(/\s+/g, " ").slice(0, 200)}`);
    if (process.argv.includes("--json")) console.log(JSON.stringify(results));
    console.log(`OFFICIAL bend=${pinned.version} programs=${count("translated", "refused", "too large", "crash")} translated=${count("translated")} ` +
      `ran=${outcomes.length} same=${outcomes.filter((o) => !o.problem).length} different=${differ.length} crash=${count("crash")}`);
    if (process.argv.includes("--write")) writeFileSync(report, markdown(results));
    if (differ.length > 0 || count("crash") > 0) process.exitCode = 1;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}
