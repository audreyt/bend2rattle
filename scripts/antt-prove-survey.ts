#!/usr/bin/env bun
// Measure standalone AnTT proving across all examples, boot, mutated laws (1 change per law),
// all 778 small libraries, and native-extension cost comparisons.
//
//   bun scripts/antt-prove-survey.ts [--examples] [--mutations] [--probes] [--native-bench] [--official DIR]
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { ANTT_LOCK_PATH, resolveAnTT, setupAnTTDeps } from "../src/antt_lock.ts";
import { isRecord } from "../src/prove_input.ts";
import { runBend2Rattle } from "../src/cli.ts";
import { emitRattleCrate } from "../src/emit_rattle.ts";
import { extractIrModule } from "../src/ir.ts";
import { defaultLock, loadVerifiedBendBundle, type LoadedBendBundle, type LTerm } from "../src/loader.ts";
import { proveCrate } from "../src/prove.ts";
import { allProbes, fixedOrder, lock as probeLock, programProbes, writeProbe } from "./coverage-probes.ts";

const REPO = resolve(import.meta.dir, "..");
const CONCURRENCY = 4;

interface ExampleTarget {
  readonly group: "example" | "boot";
  readonly name: string;
  readonly kernel: string;
  readonly laws?: string;
  readonly proof?: string;
}

const TARGETS: readonly ExampleTarget[] = [
  { group: "example", name: "transfer", kernel: join(REPO, "examples/transfer/kernel.bend"), laws: join(REPO, "examples/transfer/LAWS.bend"), proof: join(REPO, "examples/transfer/PROOF.bend") },
  { group: "example", name: "laws", kernel: join(REPO, "examples/laws/kernel.bend"), laws: join(REPO, "examples/laws/LAWS.bend") },
  { group: "example", name: "lists", kernel: join(REPO, "examples/lists/kernel.bend"), laws: join(REPO, "examples/lists/LAWS.bend") },
  { group: "example", name: "checkin", kernel: join(REPO, "examples/checkin/kernel.bend"), laws: join(REPO, "examples/checkin/LAWS.bend"), proof: join(REPO, "examples/checkin/PROOF.bend") },
  { group: "example", name: "press", kernel: join(REPO, "examples/press/press_kernel.bend"), laws: join(REPO, "examples/press/LAWS.bend"), proof: join(REPO, "examples/press/PROOF.bend") },
  { group: "example", name: "prefix", kernel: join(REPO, "examples/prefix/kernel.bend"), laws: join(REPO, "examples/prefix/LAWS.bend"), proof: join(REPO, "examples/prefix/PROOF.bend") },
  { group: "example", name: "higher", kernel: join(REPO, "examples/higher/kernel.bend"), laws: join(REPO, "examples/higher/LAWS.bend"), proof: join(REPO, "examples/higher/PROOF.bend") },
  { group: "example", name: "recursive", kernel: join(REPO, "examples/recursive/kernel.bend"), laws: join(REPO, "examples/recursive/LAWS.bend"), proof: join(REPO, "examples/recursive/PROOF.bend") },
  { group: "example", name: "brackets", kernel: join(REPO, "examples/brackets/kernel.bend"), laws: join(REPO, "examples/brackets/LAWS.bend"), proof: join(REPO, "examples/brackets/PROOF.bend") },
  { group: "example", name: "probe", kernel: join(REPO, "examples/probe.bend") },
  { group: "boot", name: "boot", kernel: join(REPO, "boot/backend.bend"), laws: join(REPO, "boot/LAWS.bend"), proof: join(REPO, "boot/PROOF.bend") },
];

async function runPool<T, R>(items: readonly T[], concurrency: number, fn: (item: T, idx: number) => Promise<R>): Promise<R[]> {
  const out = new Array<R>(items.length);
  let next = 0;
  await Promise.all(
    Array.from({ length: Math.min(concurrency, items.length) }, async () => {
      while (true) {
        const i = next++;
        if (i >= items.length) return;
        out[i] = await fn(items[i]!, i);
      }
    }),
  );
  return out;
}

function parseNullaryEnums(kernelSrc: string): Map<string, string[]> {
  const enums = new Map<string, string[]>();
  const lines = kernelSrc.split("\n");
  let cur: string | undefined;
  for (const line of lines) {
    const tm = /^type\s+([A-Za-z0-9_.]+)\s+is\s+Data:/.exec(line);
    if (tm) {
      cur = tm[1]!;
      enums.set(cur, []);
      continue;
    }
    if (cur) {
      if (line.trim() === "" || !line.startsWith("  ")) {
        cur = undefined;
        continue;
      }
      const cm = /^\s+([A-Za-z0-9_]+)\{\}\s*$/.exec(line);
      if (cm) enums.get(cur)!.push(cm[1]!);
    }
  }
  return enums;
}

interface LawBlock {
  readonly name: string;
  readonly start: number;
  readonly end: number;
  readonly text: string;
}

function parseLawBlocks(lawsSrc: string): LawBlock[] {
  const lines = lawsSrc.split("\n");
  const blocks: LawBlock[] = [];
  for (let i = 0; i < lines.length; i++) {
    const m = /^law\s+([A-Za-z0-9_.]+):\s*$/.exec(lines[i]!);
    if (!m) continue;
    let end = i + 1;
    while (end < lines.length && (lines[end]!.startsWith("  ") || lines[end]!.trim() === "")) {
      if (lines[end]!.trim() === "" && (end + 1 >= lines.length || !lines[end + 1]!.startsWith("  "))) break;
      end++;
    }
    blocks.push({ name: m[1]!, start: i, end, text: lines.slice(i, end).join("\n") });
  }
  return blocks;
}

function mutateLawBlock(block: LawBlock, enums: ReadonlyMap<string, readonly string[]>): string {
  const lines = block.text.split("\n");
  // Find where the conclusion starts (first indented line after all `for ...` lines).
  let conclStart = 1;
  while (conclStart < lines.length && /^\s+for\s+/.test(lines[conclStart]!)) conclStart++;
  const header = lines.slice(0, conclStart);
  const conclRaw = lines.slice(conclStart).join("\n");
  const indent = /^(\s+)/.exec(lines[conclStart] ?? "  ")?.[1] ?? "  ";
  const trimmed = conclRaw.trim();

  // Case 1: Or(first, rest) -> drop the first branch (falsifies the disjunction for inputs taking branch 1).
  if (trimmed.startsWith("Or(")) {
    let depth = 0;
    let comma = -1;
    for (let i = 3; i < trimmed.length; i++) {
      const ch = trimmed[i]!;
      if (ch === "(" || ch === "{" || ch === "[") depth++;
      else if (ch === ")" || ch === "}" || ch === "]") depth--;
      else if (ch === "," && depth === 0) {
        comma = i;
        break;
      }
    }
    if (comma > 0 && trimmed.endsWith(")")) {
      const rest = trimmed.slice(comma + 1, -1).trim();
      return [...header, `${indent}${rest}`].join("\n");
    }
  }

  // Case 2: { lhs == rhs : Type } or { lhs != rhs : Type }
  const m = /^\{\s*([\s\S]+?)\s*(==|!=)\s*([\s\S]+?)\s*:\s*([^}]+)\s*\}$/.exec(trimmed);
  if (!m) throw new Error(`Cannot mutate law conclusion for ${block.name}: ${trimmed.slice(0, 100)}`);
  const [, lhs, op, rhs, tyRaw] = m;
  const ty = tyRaw!.trim();

  let mutated: string;
  if (op === "!=") {
    mutated = `{${lhs} == ${rhs} : ${ty}}`;
  } else if (ty === "Bool") {
    const r = rhs!.trim();
    const flipped = r === "True{}" ? "False{}" : r === "False{}" ? "True{}" : `Bool.not(${r})`;
    mutated = `{${lhs} == ${flipped} : Bool}`;
  } else if (ty === "Nat") {
    mutated = `{${lhs} == 1n+(${rhs}) : Nat}`;
  } else if (ty === "String") {
    mutated = `{${lhs} == "!" ++ (${rhs}) : String}`;
  } else if (ty === "List<&2, Nat>") {
    mutated = `{${lhs} == 0n <> (${rhs}) : List<&2, Nat>}`;
  } else if (ty.endsWith(".Tree") || ty === "Tree") {
    const prefix = ty.includes(".") ? ty.slice(0, ty.lastIndexOf(".") + 1) : "";
    mutated = `{${lhs} == ${prefix}Node{${rhs}, 0n, ${rhs}} : ${ty}}`;
  } else {
    const dot = ty.lastIndexOf(".");
    const prefix = dot >= 0 ? ty.slice(0, dot + 1) : "";
    const typeName = dot >= 0 ? ty.slice(dot + 1) : ty;
    const ctors = enums.get(typeName);
    if (!ctors || ctors.length < 2) {
      throw new Error(`No alternate constructor for type ${ty} in law ${block.name}`);
    }
    const r = rhs!.trim();
    const curCtor = r.startsWith(prefix) && r.endsWith("{}") ? r.slice(prefix.length, -2) : undefined;
    const alt = curCtor ? ctors.find((c) => c !== curCtor)! : ctors[ctors.length - 1]!;
    mutated = `{${lhs} == ${prefix}${alt}{} : ${ty}}`;
  }
  return [...header, `${indent}${mutated}`].join("\n");
}

async function runExamplesAndMutations(doExamples: boolean, doMutations: boolean) {
  const work = mkdtempSync(join(process.env.TMPDIR || tmpdir(), "b2r-survey-ex-"));
  try {
    let exProved = 0;
    let exTotal = 0;
    let bootProved = 0;
    let bootTotal = 0;
    let proveSec = 0;
    let failed = false;

    if (doExamples) {
      console.log("=== Examples & boot (standalone AnTT) ===");
      for (const target of TARGETS) {
        const out = join(work, `ok_${target.name}`);
        await runBend2Rattle({
          compilerLock: defaultLock,
          kernel: target.kernel,
          laws: target.laws,
          proof: target.proof,
          out,
          crateName: target.name,
          allowUnprovedLaws: Boolean(target.laws && !target.proof),
          check: false,
          structural: true,
          lawsModule: Boolean(target.laws),
        });
        const res = await proveCrate({ dir: out });
        proveSec += res.elapsedSec;
        const proved = res.laws.filter((l) => l.status === "proved").length;
        if (target.group === "example") {
          exProved += proved;
          exTotal += res.laws.length;
        } else {
          bootProved += proved;
          bootTotal += res.laws.length;
        }
        console.log(
          `  ${target.name.padEnd(10)} exit=${res.exitCode} spec=${res.spec.ok ? "ok" : "FAIL"} ` +
            `laws=${proved}/${res.laws.length} axioms=${res.trust.axioms.length} holes=${res.trust.holes} time=${res.elapsedSec.toFixed(2)}s`,
        );
        if (res.exitCode !== 0) failed = true;
      }
      console.log(`EXAMPLES_PROVED examples=${exProved}/${exTotal} boot=${bootProved}/${bootTotal} total=${exProved + bootProved}/${exTotal + bootTotal} prove_s=${proveSec.toFixed(2)}`);
    }

    if (doMutations) {
      console.log("\n=== Single-law false mutations (change every law once) ===");
      const jobs: { target: ExampleTarget; block: LawBlock; mutatedSource: string }[] = [];
      for (const target of TARGETS) {
        if (!target.laws) continue;
        const kernelSrc = readFileSync(target.kernel, "utf8");
        const lawsSrc = readFileSync(target.laws, "utf8");
        const enums = parseNullaryEnums(kernelSrc);
        const blocks = parseLawBlocks(lawsSrc);
        const lines = lawsSrc.split("\n");
        for (const block of blocks) {
          const mutBlock = mutateLawBlock(block, enums);
          const mutatedSource = [
            ...lines.slice(0, block.start),
            mutBlock,
            ...lines.slice(block.end),
          ].join("\n");
          if (mutatedSource === lawsSrc) throw new Error(`Mutation was a no-op for ${target.name}:${block.name}`);
          jobs.push({ target, block, mutatedSource });
        }
      }

      const t0 = performance.now();
      let refused = 0;
      let refuted = 0;
      let notFound = 0;
      let falselyProved = 0;

      const results = await runPool(jobs, CONCURRENCY, async (job, idx) => {
        const mdir = join(work, `mut_${idx}`);
        mkdirSync(mdir, { recursive: true });
        // Copy kernel beside mutated LAWS.bend so relative imports `./kernel.bend` resolve cleanly.
        const kernelBase = basename(job.target.kernel);
        writeFileSync(join(mdir, kernelBase), readFileSync(job.target.kernel));
        const mutLaws = join(mdir, "LAWS.bend");
        writeFileSync(mutLaws, job.mutatedSource);
        const out = join(mdir, "out");
        await runBend2Rattle({
          compilerLock: defaultLock,
          kernel: join(mdir, kernelBase),
          laws: mutLaws,
          out,
          crateName: job.target.name,
          allowUnprovedLaws: true,
          check: false,
          structural: true,
          lawsModule: true,
        });
        const res = await proveCrate({ dir: out });
        const entry = res.laws.find((l) => l.name === job.block.name);
        return { job, exitCode: res.exitCode, status: entry?.status ?? "missing" };
      });

      const byTarget = new Map<string, { total: number; refused: number; refuted: number; notFound: number; bad: string[] }>();
      for (const r of results) {
        const key = r.job.target.name;
        const bucket = byTarget.get(key) ?? { total: 0, refused: 0, refuted: 0, notFound: 0, bad: [] };
        bucket.total++;
        if (r.exitCode !== 0 && r.status !== "proved") {
          refused++;
          bucket.refused++;
          if (r.status === "refuted") {
            refuted++;
            bucket.refuted++;
          } else {
            notFound++;
            bucket.notFound++;
          }
        } else {
          falselyProved++;
          failed = true;
          bucket.bad.push(r.job.block.name);
        }
        byTarget.set(key, bucket);
      }

      for (const [name, b] of byTarget) {
        console.log(`  ${name.padEnd(10)} refused=${b.refused}/${b.total} (refuted=${b.refuted}, not_found=${b.notFound})`);
        if (b.bad.length) console.error(`  FAIL FALSE LAWS ACCEPTED in ${name}: ${b.bad.join(", ")}`);
      }
      const dt = (performance.now() - t0) / 1000;
      console.log(`MUTATIONS_REFUSED refused=${refused}/${jobs.length} refuted=${refuted} not_found=${notFound} accepted=${falselyProved} wall_s=${dt.toFixed(2)}`);
    }

    if (failed) process.exitCode = 1;
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
}

async function run778Probes() {
  const resolved = resolveAnTT(ANTT_LOCK_PATH);
  if (!resolved) throw new Error("Pinned AnTT is not installed");
  const work = mkdtempSync(join(process.env.TMPDIR || tmpdir(), "b2r-survey-778-"));
  const scratch = join(work, "scratch");
  mkdirSync(scratch, { recursive: true });
  try {
    setupAnTTDeps(work, resolved, ["nat"]);
    const probes = [...await allProbes(), ...programProbes].sort(
      (a, b) => Number(fixedOrder.has(a.name)) - Number(fixedOrder.has(b.name)),
    );
    const items: { id: string; name: string; spec: string }[] = [];
    const tEmit0 = performance.now();
    for (const probe of probes) {
      if (probe.source === null) continue;
      const kernelPath = join(scratch, "probe.bend");
      writeProbe(kernelPath, probe);
      const id = `p${items.length}`;
      try {
        const bundle = await loadVerifiedBendBundle({ compilerLockPath: probeLock, kernelPath, structural: true });
        const ir = extractIrModule(bundle, { structural: true });
        const emitted = emitRattleCrate(bundle, ir, { crateName: id });
        items.push({ id, name: probe.name, spec: emitted.files.find((f) => f.relPath === "specs/Lib.antt")!.content });
      } catch {
        continue;
      }
    }
    const emitSec = (performance.now() - tEmit0) / 1000;

    const anttCache = join(work, "antt-cache");
    mkdirSync(anttCache, { recursive: true });
    let ok = 0;
    let fail = 0;
    const tCheck0 = performance.now();
    for (let i = 0; i < items.length; i += 40) {
      const batch = items.slice(i, i + 40);
      const bdir = join(work, `b_${i}`);
      mkdirSync(join(bdir, "src"), { recursive: true });
      writeFileSync(
        join(bdir, "antt-project.json"),
        JSON.stringify({
          name: `P_${i}`,
          mounts: {
            "Rattle.core.specs": join(work, "rattlecore"),
            RattleGenerated: join(work, "rattlegenerated"),
            RattleIeee: join(work, "rattleieee"),
            RattleIntegers: join(work, "rattleintegers"),
            native: join(resolved.anttHome, "lib/native"),
            std: join(resolved.anttHome, "lib"),
          },
          "native-extensions": ["nat"],
        }),
      );
      const mods: string[] = [];
      for (const item of batch) {
        mods.push(`pub mod S_${item.id}`);
        writeFileSync(join(bdir, `src/S_${item.id}.antt`), item.spec);
      }
      writeFileSync(join(bdir, "src/Lib.antt"), mods.join("\n") + "\n");
      const proc = Bun.spawn([resolved.antt, "report", "-j", "4", "--memory-limit", "2GiB", bdir], {
        env: { ...process.env, TERM: "dumb", ANTT_CACHE_DIR: anttCache },
        stdout: "pipe",
        stderr: "pipe",
      });
      const [stdout, , code] = await Promise.all([
        new Response(proc.stdout).text(),
        new Response(proc.stderr).text(),
        proc.exited,
      ]);
      const rep = JSON.parse(stdout);
      if (code === 0 && rep.verdict === "accepted" && (rep.trust?.assumed?.length ?? 0) === 0) {
        ok += batch.length;
      } else {
        for (const m of rep.modules ?? []) {
          if (!String(m.name ?? "").startsWith(`P_${i}.S_`)) continue;
          if (m.verdict === "accepted" && (m.holes?.declarations ?? 0) === 0) ok++;
          else {
            fail++;
            console.error(`  PROBE FAIL ${m.name}: ${m.verdict}`);
          }
        }
      }
    }
    const checkSec = (performance.now() - tCheck0) / 1000;
    console.log(`\n=== 778 small libraries (nat-only, 0 axioms, 0 holes) ===`);
    console.log(`PROBES_CHECKED ok=${ok}/${items.length} fail=${fail} emit_s=${emitSec.toFixed(2)} antt_s=${checkSec.toFixed(2)}`);
    if (fail > 0) process.exitCode = 1;
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
}

async function runNativeBench() {
  const resolved = resolveAnTT(ANTT_LOCK_PATH);
  if (!resolved) throw new Error("Pinned AnTT is not installed");
  const work = mkdtempSync(join(process.env.TMPDIR || tmpdir(), "b2r-survey-nat-"));
  try {
    console.log("\n=== Native extensions comparison (nat vs nat,char,string vs none / unary std.Nat) ===");
    const out = join(work, "lists");
    await runBend2Rattle({
      compilerLock: defaultLock,
      kernel: join(REPO, "examples/lists/kernel.bend"),
      laws: join(REPO, "examples/lists/LAWS.bend"),
      out,
      crateName: "lists",
      allowUnprovedLaws: true,
      check: false,
      structural: true,
      lawsModule: true,
    });
    for (const [label, exts] of [
      ["nat (default)", ["nat"]],
      ["nat,char,string", ["nat", "char", "string"]],
      ["none (--no-native)", []],
    ] as const) {
      const r = await proveCrate({ dir: out, nativeExtensions: exts, noCache: true });
      const proved = r.laws.filter((l) => l.status === "proved").length;
      console.log(`  lists [${label.padEnd(19)}] --no-cache: exit=${r.exitCode} spec=${r.spec.ok ? "ok" : "fail"} laws=${proved}/${r.laws.length} time=${r.elapsedSec.toFixed(2)}s`);
    }

    // Measure pure unary std.Nat (0 native extensions) vs Prim.Native.Nat (nat) on closed arithmetic.
    for (const n of [100, 1000, 2000, 5000]) {
      const pureDir = join(work, `pure_${n}`);
      const natDir = join(work, `nat_${n}`);
      mkdirSync(join(pureDir, "src"), { recursive: true });
      mkdirSync(join(natDir, "src"), { recursive: true });
      writeFileSync(join(pureDir, "antt-project.json"), JSON.stringify({ name: "Pure", mounts: { std: join(resolved.anttHome, "lib") } }));
      writeFileSync(
        join(pureDir, "src/Lib.antt"),
        `from std.Nat use ℕ, ◌+◌\nfrom std.Path use refl, ◌≡◌\npub eq : ${n} + ${n} ≡ ${2 * n}\neq = refl\n`,
      );
      writeFileSync(
        join(natDir, "antt-project.json"),
        JSON.stringify({ name: "Nat", mounts: { std: join(resolved.anttHome, "lib") }, "native-extensions": ["nat"] }),
      );
      writeFileSync(
        join(natDir, "src/Lib.antt"),
        `from Prim.Native.Nat use ℕ, ◌+◌\nfrom std.Path use refl, ◌≡◌\npub eq : ${n} + ${n} ≡ ${2 * n}\neq = refl\n`,
      );
      const runOne = async (file: string) => {
        const proc = Bun.spawn([resolved.antt, "report", "--no-cache", file], {
          env: { ...process.env, TERM: "dumb" },
          stdout: "pipe",
          stderr: "pipe",
        });
        const out = await new Response(proc.stdout).text();
        await proc.exited;
        const rep = JSON.parse(out);
        const d = rep.declarations[0];
        return {
          status: d?.status ?? rep.verdict,
          steps: d?.steps?.kernel ?? 0,
          us: (d?.counters?.elab_micros ?? 0) + (d?.counters?.kernel_micros ?? 0),
        };
      };
      const p = await runOne(join(pureDir, "src/Lib.antt"));
      const na = await runOne(join(natDir, "src/Lib.antt"));
      console.log(`  ${n} + ${n} == ${2 * n}: unary(no-native)=${p.status} ${p.steps} kernel steps (${(p.us / 1000).toFixed(2)} ms) vs nat=${na.status} ${na.steps} kernel steps (${(na.us / 1000).toFixed(2)} ms)`);
    }
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
}

const OFFICIAL_SPEC_MS = 60_000;
const OFFICIAL_INLINE_MS = 120_000;

interface OfficialSpecResult {
  readonly translated: boolean;
  readonly specPath?: string;
  readonly hasInlineCandidate: boolean;
}

interface OfficialInlineResult {
  readonly inlineLawsOut?: string;
  readonly inlineLawsCount: number;
}

function isPropLike(term: LTerm, book: LoadedBendBundle["book"]): boolean {
  let cur = term;
  while (cur.$ === "All") cur = cur.B;
  if (cur.$ === "Eql") return true;
  if (cur.$ === "Ref") {
    if (cur.k === "Empty" || cur.k.endsWith(":Empty")) return true;
    return book.tlds[cur.k]?.$ === "Def";
  }
  if (cur.$ === "ADT") {
    if (cur.k === "Empty" || cur.k.endsWith(":Empty")) return true;
    if (cur.k === "Sigma" && cur.x.length >= 2) {
      const fst = cur.x[0]!;
      const snd = cur.x[1]!;
      return isPropLike(fst, book) || (snd.$ === "Lam" ? isPropLike(snd.f, book) : isPropLike(snd, book));
    }
    return false;
  }
  if (cur.$ === "App") {
    let head: LTerm = cur;
    while (head.$ === "App") head = head.f;
    if (head.$ === "Ref") {
      return head.k === "Or" || head.k === "Not" || book.tlds[head.k]?.$ === "Def";
    }
  }
  return false;
}

async function runOfficialSpec(officialRoot: string, rel: string, outBase: string): Promise<OfficialSpecResult> {
  const kernelPath = join(officialRoot, rel);
  let bundle;
  try {
    bundle = await loadVerifiedBendBundle({ compilerLockPath: defaultLock, kernelPath, structural: true });
  } catch {
    return { translated: false, hasInlineCandidate: false };
  }
  const base = basename(rel);
  const kPrefix = bundle.kernelNamespace ? `${bundle.kernelNamespace}:` : "";
  const isKernel = (name: string) => !bundle.libraryNames.has(name) && (kPrefix ? name.startsWith(kPrefix) : !name.includes(":"));
  const hasInlineCandidate =
    base !== "LAWS.bend" &&
    base !== "PROOF.bend" &&
    Object.entries(bundle.book.tlds).some(
      ([name, tld]) => isKernel(name) && tld.$ === "Def" && tld.l === true && isPropLike(bundle.bend.term_lower(tld.T, 0), bundle.book),
    );
  try {
    const ir = extractIrModule(bundle, { structural: true });
    if (ir.defs.length === 0) return { translated: false, hasInlineCandidate };
    const emitted = emitRattleCrate(bundle, ir, { crateName: "official" });
    const specFile = emitted.files.find((f) => f.relPath === "specs/Lib.antt");
    if (!specFile) return { translated: false, hasInlineCandidate };
    const specPath = `${outBase}.spec.antt`;
    writeFileSync(specPath, specFile.content);
    return { translated: true, specPath, hasInlineCandidate };
  } catch {
    return { translated: false, hasInlineCandidate };
  }
}

async function runOfficialInline(officialRoot: string, rel: string, outBase: string): Promise<OfficialInlineResult> {
  const kernelPath = join(officialRoot, rel);
  try {
    const bundle = await loadVerifiedBendBundle({ compilerLockPath: defaultLock, kernelPath, structural: true });
    const irLaws = extractIrModule(bundle, { structural: true, inlineLaws: true });
    if (irLaws.laws.length === 0) return { inlineLawsCount: 0 };
    const emittedLaws = emitRattleCrate(bundle, irLaws, { crateName: "official_laws" });
    const inlineLawsOut = `${outBase}_laws`;
    for (const f of emittedLaws.files) {
      const target = join(inlineLawsOut, f.relPath);
      mkdirSync(dirname(target), { recursive: true });
      writeFileSync(target, f.content);
    }
    return { inlineLawsOut, inlineLawsCount: irLaws.laws.length };
  } catch {
    return { inlineLawsCount: 0 };
  }
}

async function checkOfficialSpecsBatched(
  items: readonly { readonly rel: string; readonly specPath: string }[],
  work: string,
): Promise<{ ok: number; failures: { rel: string; detail: string }[] }> {
  const resolved = resolveAnTT(ANTT_LOCK_PATH);
  if (!resolved) throw new Error("Pinned AnTT is not installed");
  const specWork = join(work, "spec_batches");
  mkdirSync(specWork, { recursive: true });
  setupAnTTDeps(specWork, resolved, ["nat"]);
  const anttCache = join(work, "antt-cache");
  mkdirSync(anttCache, { recursive: true });

  const baseMounts = {
    "Rattle.core.specs": join(specWork, "rattlecore"),
    RattleGenerated: join(specWork, "rattlegenerated"),
    RattleIeee: join(specWork, "rattleieee"),
    RattleIntegers: join(specWork, "rattleintegers"),
    native: join(resolved.anttHome, "lib/native"),
    std: join(resolved.anttHome, "lib"),
  };

  const checkSingle = async (item: { rel: string; specPath: string }, tag: string): Promise<string | undefined> => {
    const sdir = join(specWork, `single_${tag}`);
    mkdirSync(join(sdir, "src"), { recursive: true });
    writeFileSync(
      join(sdir, "antt-project.json"),
      JSON.stringify({ name: `S_${tag}`, mounts: baseMounts, "native-extensions": ["nat"] }),
    );
    writeFileSync(join(sdir, "src/Lib.antt"), readFileSync(item.specPath, "utf8"));
    const proc = Bun.spawn([resolved.antt, "report", "--memory-limit", "2GiB", join(sdir, "src/Lib.antt")], {
      env: { ...process.env, TERM: "dumb", ANTT_CACHE_DIR: anttCache },
      stdout: "pipe",
      stderr: "pipe",
    });
    const [stdout, stderr, code] = await Promise.all([
      new Response(proc.stdout).text(),
      new Response(proc.stderr).text(),
      proc.exited,
    ]);
    try {
      const rep = JSON.parse(stdout);
      if (code === 0 && rep.verdict === "accepted" && (rep.trust?.assumed?.length ?? 0) === 0 && (rep.holes?.declarations ?? 0) === 0) {
        return undefined;
      }
      return rep.stopped?.message ?? rep.verdict ?? `exit ${code}`;
    } catch {
      return stderr.trim().slice(0, 200) || `exit ${code}`;
    }
  };

  let ok = 0;
  const failures: { rel: string; detail: string }[] = [];
  for (let i = 0; i < items.length; i += 30) {
    const batch = items.slice(i, i + 30);
    const bdir = join(specWork, `b_${i}`);
    mkdirSync(join(bdir, "src"), { recursive: true });
    writeFileSync(
      join(bdir, "antt-project.json"),
      JSON.stringify({ name: `OB_${i}`, mounts: baseMounts, "native-extensions": ["nat"] }),
    );
    const mods: string[] = [];
    batch.forEach((item, j) => {
      mods.push(`pub mod M_${j}`);
      writeFileSync(join(bdir, `src/M_${j}.antt`), readFileSync(item.specPath, "utf8"));
    });
    writeFileSync(join(bdir, "src/Lib.antt"), mods.join("\n") + "\n");
    const proc = Bun.spawn([resolved.antt, "report", "-j", "4", "--memory-limit", "2GiB", bdir], {
      env: { ...process.env, TERM: "dumb", ANTT_CACHE_DIR: anttCache },
      stdout: "pipe",
      stderr: "pipe",
    });
    const [stdout, , code] = await Promise.all([
      new Response(proc.stdout).text(),
      new Response(proc.stderr).text(),
      proc.exited,
    ]);
    let batchOk = false;
    try {
      const rep = JSON.parse(stdout);
      if (code === 0 && rep.verdict === "accepted" && (rep.trust?.assumed?.length ?? 0) === 0 && (rep.holes?.declarations ?? 0) === 0) {
        batchOk = true;
      }
    } catch {
      batchOk = false;
    }
    if (batchOk) {
      ok += batch.length;
    } else {
      for (let j = 0; j < batch.length; j++) {
        const err = await checkSingle(batch[j]!, `${i}_${j}`);
        if (!err) ok++;
        else failures.push({ rel: batch[j]!.rel, detail: err });
      }
    }
  }
  return { ok, failures };
}

async function runOfficial(officialRoot: string) {
  const work = mkdtempSync(join(process.env.TMPDIR || tmpdir(), "b2r-survey-official-"));
  try {
    const t0 = performance.now();
    const files = [...new Bun.Glob("**/*.bend").scanSync(officialRoot)]
      .filter((rel) => !rel.startsWith("bend2/") && !rel.split("/").some((part) => part.startsWith("._")))
      .sort();

    // 1. Translate every single-file program's spec in isolated subprocesses (avoiding Bend checker hangs/OOM).
    const translatedSpecs: { rel: string; specPath: string }[] = [];
    const inlineCandidates: string[] = [];
    let specTimeouts = 0;

    await runPool(files, CONCURRENCY, async (rel, idx) => {
      const outBase = join(work, `f_${idx}`);
      const child = Bun.spawn(["bun", import.meta.path, "--official-spec", officialRoot, rel, outBase], {
        stdout: "pipe",
        stderr: "pipe",
        timeout: OFFICIAL_SPEC_MS,
      });
      const [stdout] = await Promise.all([new Response(child.stdout).text(), child.exited]);
      if (child.signalCode !== null) {
        specTimeouts++;
        return;
      }
      if (!stdout.trim()) return;
      try {
        const res: unknown = JSON.parse(stdout);
        if (!isRecord(res)) return;
        if (res.translated === true && typeof res.specPath === "string") translatedSpecs.push({ rel, specPath: res.specPath });
        if (res.hasInlineCandidate === true) inlineCandidates.push(rel);
      } catch {
        // ignore malformed worker line
      }
    });

    translatedSpecs.sort((a, b) => a.rel.localeCompare(b.rel));
    inlineCandidates.sort();
    const tSpec0 = performance.now();
    const specRes = await checkOfficialSpecsBatched(translatedSpecs, work);
    const specSec = (performance.now() - tSpec0) / 1000;

    // 2. Translate inline-law single-file programs in isolated subprocesses.
    const lawTargets: { kind: "inline" | "pair"; label: string; outDir: string }[] = [];
    let inlineTimeouts = 0;
    await runPool(inlineCandidates, CONCURRENCY, async (rel, idx) => {
      const outBase = join(work, `inl_${idx}`);
      const child = Bun.spawn(["bun", import.meta.path, "--official-inline", officialRoot, rel, outBase], {
        stdout: "pipe",
        stderr: "pipe",
        timeout: OFFICIAL_INLINE_MS,
      });
      const [stdout] = await Promise.all([new Response(child.stdout).text(), child.exited]);
      if (child.signalCode !== null) {
        inlineTimeouts++;
        return;
      }
      if (!stdout.trim()) return;
      try {
        const res: unknown = JSON.parse(stdout);
        if (isRecord(res) && typeof res.inlineLawsOut === "string" &&
          typeof res.inlineLawsCount === "number" && res.inlineLawsCount > 0) {
          lawTargets.push({ kind: "inline", label: rel, outDir: res.inlineLawsOut });
        }
      } catch {
        // ignore malformed worker line
      }
    });

    // 3. Also translate every separate `main.bend` + `LAWS.bend` pair (e.g. `demos/*/`).
    const lawFiles = files.filter((f) => basename(f) === "LAWS.bend");
    let pairTranslated = 0;
    for (let i = 0; i < lawFiles.length; i++) {
      const rel = lawFiles[i]!;
      const dir = dirname(join(officialRoot, rel));
      const kernelPath = join(dir, "main.bend");
      if (!existsSync(kernelPath)) continue;
      const lawsPath = join(officialRoot, rel);
      const proofPath = join(dir, "PROOF.bend");
      try {
        const bundle = await loadVerifiedBendBundle({
          compilerLockPath: defaultLock,
          kernelPath,
          lawsPath,
          proofPath: existsSync(proofPath) ? proofPath : undefined,
          structural: true,
        });
        const ir = extractIrModule(bundle, { structural: true });
        if (ir.laws.length === 0) continue;
        const outDir = join(work, `pair_${i}`);
        const emitted = emitRattleCrate(bundle, ir, { crateName: `pair_${i}` });
        for (const f of emitted.files) {
          const target = join(outDir, f.relPath);
          mkdirSync(dirname(target), { recursive: true });
          writeFileSync(target, f.content);
        }
        pairTranslated++;
        lawTargets.push({ kind: "pair", label: rel, outDir });
      } catch {
        // Unsupported law shape, widened binder, or open law without proof
      }
    }

    // 4. Prove every program with laws using standalone AnTT.
    lawTargets.sort((a, b) => a.label.localeCompare(b.label));
    const tLaws0 = performance.now();
    const counts = {
      programsTotal: lawTargets.length,
      programsAllProved: 0,
      programsWithRefuted: 0,
      programsSpecFail: 0,
      lawsTotal: 0,
      proved: 0,
      notFound: 0,
      refuted: 0,
      unproved: 0,
      limit: 0,
    };
    const refutedList: { kind: string; label: string; law: string; detail: string }[] = [];
    const unprovedList: { kind: string; label: string; law: string; detail: string }[] = [];
    const lawSpecFails: { kind: string; label: string; detail: string }[] = [];
    const notFoundList: { kind: string; label: string; law: string }[] = [];

    const lawResults = await runPool(lawTargets, CONCURRENCY, async (target) => {
      const res = await proveCrate({ dir: target.outDir });
      return { target, res };
    });

    for (const { target, res } of lawResults) {
      if (!res.spec.ok) {
        counts.programsSpecFail++;
        lawSpecFails.push({ kind: target.kind, label: target.label, detail: res.spec.error ?? res.spec.verdict });
      }
      counts.lawsTotal += res.laws.length;
      let anyRefuted = false;
      let allProved = res.spec.ok && res.laws.length > 0;
      for (const l of res.laws) {
        if (l.status === "proved") counts.proved++;
        else {
          allProved = false;
          if (l.status === "not found") {
            counts.notFound++;
            notFoundList.push({ kind: target.kind, label: target.label, law: l.name });
          } else if (l.status === "refuted") {
            counts.refuted++;
            anyRefuted = true;
            refutedList.push({ kind: target.kind, label: target.label, law: l.name, detail: l.detail ?? "" });
          } else if (l.status === "limit") {
            counts.limit++;
          } else {
            counts.unproved++;
            unprovedList.push({ kind: target.kind, label: target.label, law: l.name, detail: l.detail ?? "" });
          }
        }
      }
      if (allProved) counts.programsAllProved++;
      if (anyRefuted) counts.programsWithRefuted++;
    }
    const lawsSec = (performance.now() - tLaws0) / 1000;
    const totalSec = (performance.now() - t0) / 1000;

    console.log(`\n=== Official Bend programs (${officialRoot}) ===`);
    console.log(`  files=${files.length} translated=${translatedSpecs.length} spec_timeouts=${specTimeouts} inline_candidates=${inlineCandidates.length} inline_timeouts=${inlineTimeouts}`);
    console.log(`  specs: accepted=${specRes.ok}/${translatedSpecs.length} failed=${specRes.failures.length} (${specSec.toFixed(2)}s)`);
    for (const f of specRes.failures) {
      console.log(`  SPEC_FAIL ${f.rel}: ${f.detail}`);
    }
    console.log(
      `  programs_with_laws=${counts.programsTotal} (pairs=${pairTranslated}, inline=${counts.programsTotal - pairTranslated}) ` +
        `all_proved=${counts.programsAllProved} with_refuted=${counts.programsWithRefuted} spec_fail=${counts.programsSpecFail} (${lawsSec.toFixed(2)}s)`,
    );
    console.log(
      `  laws: total=${counts.lawsTotal} proved=${counts.proved} not_found=${counts.notFound} ` +
        `refuted=${counts.refuted} unproved=${counts.unproved} limit=${counts.limit}`,
    );
    for (const s of lawSpecFails) {
      console.log(`  LAW_SPEC_FAIL [${s.kind}] ${s.label}: ${s.detail}`);
    }
    for (const r of refutedList) {
      console.log(`  REFUTED [${r.kind}] ${r.label} :: ${r.law} — ${r.detail.slice(0, 260)}`);
    }
    for (const u of unprovedList) {
      console.log(`  UNPROVED [${u.kind}] ${u.label} :: ${u.law} — ${u.detail.slice(0, 260)}`);
    }
    if (notFoundList.length > 0 && notFoundList.length <= 80) {
      for (const nf of notFoundList) {
        console.log(`  NOT_FOUND [${nf.kind}] ${nf.label} :: ${nf.law}`);
      }
    }
    console.log(
      `OFFICIAL_PROVED files=${files.length} translated=${translatedSpecs.length} spec_ok=${specRes.ok} spec_fail=${specRes.failures.length} ` +
        `law_programs=${counts.programsTotal} law_programs_proved=${counts.programsAllProved} ` +
        `laws_proved=${counts.proved} laws_not_found=${counts.notFound} laws_refuted=${counts.refuted} laws_unproved=${counts.unproved} laws_limit=${counts.limit} wall_s=${totalSec.toFixed(2)}`,
    );
    if (specRes.failures.length > 0 || counts.refuted > 0 || counts.programsSpecFail > 0 || counts.unproved > 0) process.exitCode = 1;
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
}

async function main() {
  const argv = process.argv.slice(2);
  if (argv[0] === "--official-spec") {
    const [, root = "", rel = "", outBase = ""] = argv;
    console.log(JSON.stringify(await runOfficialSpec(root, rel, outBase)));
    return;
  }
  if (argv[0] === "--official-inline") {
    const [, root = "", rel = "", outBase = ""] = argv;
    console.log(JSON.stringify(await runOfficialInline(root, rel, outBase)));
    return;
  }
  const args = new Set(argv);
  const offIdx = argv.indexOf("--official");
  const officialDir = offIdx >= 0 ? argv[offIdx + 1] : undefined;
  const anyFlag = args.has("--examples") || args.has("--mutations") || args.has("--probes") || args.has("--native-bench") || Boolean(officialDir);
  const doExamples = !anyFlag || args.has("--examples");
  const doMutations = !anyFlag || args.has("--mutations");
  const doProbes = !anyFlag || args.has("--probes");
  const doBench = !anyFlag || args.has("--native-bench");

  if (doExamples || doMutations) await runExamplesAndMutations(doExamples, doMutations);
  if (doProbes) await run778Probes();
  if (doBench) await runNativeBench();
  if (officialDir) await runOfficial(officialDir);
}

if (import.meta.main) {
  await main().catch((err: unknown) => {
    console.error(err instanceof Error ? err.message : String(err));
    process.exitCode = 1;
  });
}
