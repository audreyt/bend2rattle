#!/usr/bin/env bun
// Measure which parts of Bend the translator accepts. Nothing here is typed in
// by hand except probes: each status is what the translator did with one.
//
//   bun scripts/coverage.ts            print a summary
//   bun scripts/coverage.ts --write    update docs/coverage.md
//   bun scripts/coverage.ts --check    fail if docs/coverage.md is out of date
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { emitClosures } from "../src/closures.ts";
import { emitDependent } from "../src/dependent.ts";
import { emitRattleCrate } from "../src/emit_rattle.ts";
import { extractIrModule } from "../src/ir.ts";
import { loadVerifiedBendBundle, resolveCompilerCache, type BendModule, type LTerm } from "../src/loader.ts";
import { syntaxProbes, templateProbes } from "./coverage-probes.ts";

const root = join(import.meta.dir, "..");
const lock = join(root, "bend-compiler.lock.json");
const report = join(root, "docs/coverage.md");
const { compilerDir, lock: pinned } = resolveCompilerCache(lock);
const bend = (await import(pathToFileURL(join(compilerDir, "bend2/bend.ts")).href)) as BendModule;

type Status =
  | { readonly kind: "translates"; readonly mode: string }
  | { readonly kind: "proof" }
  | { readonly kind: "refused"; readonly reason: string }
  | { readonly kind: "bad-probe"; readonly reason: string };
export interface Entry {
  readonly group: string;
  readonly name: string;
  readonly probe: string;
  readonly status: Status;
}

const modes = {
  default: (b: Bundle) => emitRattleCrate(b, extractIrModule(b), { crateName: "probe" }),
  "--recursive": (b: Bundle) => emitRattleCrate(b, extractIrModule(b, { recursive: true }), { crateName: "probe" }),
  "--closures": (b: Bundle) => emitClosures(b, "probe", undefined),
  "--dependent": (b: Bundle) => emitDependent(b, "probe", undefined, undefined),
};
type Bundle = Awaited<ReturnType<typeof loadVerifiedBendBundle>>;

const ref = (k: string): LTerm => ({ $: "Ref", k });

function occurs(i: number, t: unknown): boolean {
  if (Array.isArray(t)) return t.some((x) => occurs(i, x));
  if (typeof t !== "object" || t === null) return false;
  if ("$" in t && t.$ === "Var" && "i" in t && t.i === i) return true;
  return Object.values(t).some((x) => occurs(i, x));
}

function replace<T>(i: number, by: LTerm, t: T): T {
  if (Array.isArray(t)) return t.map((x) => replace(i, by, x)) as T;
  if (typeof t !== "object" || t === null) return t;
  if ("$" in t && t.$ === "Var" && "i" in t && t.i === i) return by as T;
  const out = Object.fromEntries(Object.entries(t).map(([k, v]) => [k, replace(i, by, v)])) as LTerm;
  if (out.$ === "App" && out.f.$ === "Lam") return replace(out.f.i, out.x, out.f.f) as T;
  return out as T;
}

// Give each erased or type-level parameter one concrete value, and pass every
// other parameter through. The probe then has an ordinary, closed signature.
function probeFor(name: string, type: LTerm): string | null {
  const params: string[] = [];
  const args: string[] = [];
  let t = type;
  let final = type;
  while (final.$ === "All") final = final.B;
  while (t.$ === "All") {
    let result = t.A;
    while (result.$ === "All") result = result.B;
    const fixed: [string, LTerm] | null =
      t.A.$ === "Qnt" ? ["&2", { $: "Qua", q: { $: "Many" } }]
      : t.A.$ === "Typ" ? ["Nat", ref("Nat")]
      : result.$ === "Typ" ? ["_ => Nat", { $: "Lam", k: "_", i: -1, f: ref("Nat") }]
      : bend.term_show(t.A) === "Nat" && (t.q.$ === "None" || final.$ === "Typ" || occurs(t.i, t.B)) ? ["3n", ref("3n")]
      : null;
    if (fixed) {
      args.push(fixed[0]);
      t = replace(t.i, fixed[1], t.B);
    } else {
      const x = `x${params.length}`;
      const mark = t.q.$ === "None" ? "-" : t.q.$ === "Many" ? "+" : "";
      params.push(`${mark}${x}: ${bend.term_show(t.A)}`);
      args.push(x);
      t = replace(t.i, { $: "Var", k: x, i: 1000 + params.length }, t.B);
    }
  }
  if (t.$ === "Eql") return null;
  if (t.$ === "Typ") return `def probe(x: ${name}(${args.join(", ")})) -> ${name}(${args.join(", ")}):\n  x`;
  return `def probe(${params.join(", ")}) -> ${bend.term_show(t)}:\n  ${name}(${args.join(", ")})`;
}

function typeProbe(name: string, type: LTerm): string {
  const args: string[] = [];
  let t = type;
  while (t.$ === "All") {
    args.push(t.A.$ === "Qnt" ? "&2" : t.A.$ === "Typ" ? "Nat" : bend.term_show(t.A) === "Nat" ? "3n" : "_ => Nat");
    t = t.B;
  }
  const full = args.length ? `${name}<${args.join(", ")}>` : name;
  return `def probe(x: ${full}) -> ${full}:\n  x`;
}

const message = (error: unknown) => (error instanceof Error ? error.message : String(error)).replace(/\s+/g, " ").trim();

async function measure(dir: string, source: string): Promise<Status> {
  const kernelPath = join(dir, "probe.bend");
  writeFileSync(kernelPath, `import Base\n\n${source}\n`);
  let bundle: Bundle;
  try {
    bundle = await loadVerifiedBendBundle({ compilerLockPath: lock, kernelPath });
  } catch (error) {
    const reason = message(error);
    return { kind: reason.startsWith("Disallowed @unsafe or foreign") ? "refused" : "bad-probe", reason };
  }
  let first = "";
  for (const [mode, emit] of Object.entries(modes)) {
    try {
      await emit(bundle);
      return { kind: "translates", mode };
    } catch (error) {
      first ||= message(error).replace(/^\[Bend2Rattle unsupported\] /, "");
    }
  }
  return { kind: "refused", reason: first };
}

export async function coverage(): Promise<Entry[]> {
  const book = bend.book_nil();
  await bend.book_load(book, join(compilerDir, "bend2/base.bend"), "", new Map());
  const probes: { group: string; name: string; source: string | null }[] = [];
  for (const [name, source] of Object.entries(syntaxProbes)) probes.push({ group: "syntax", name, source });
  for (const name of new Set(book.order)) {
    const tld = book.tlds[name];
    if (!tld || name.includes("~")) continue;
    const type = bend.term_lower(tld.T, 0);
    const source = tld.$ === "ADT" ? typeProbe(name, type) : probeFor(name, type);
    probes.push({ group: tld.$ === "ADT" ? "type" : name.split(".")[0]!, name, source });
  }
  for (const name of Object.keys(book.tmps)) {
    const source = templateProbes[name];
    if (!source) throw new Error(`no probe for template ${name}`);
    probes.push({ group: name.split(".")[0]!, name, source });
  }
  const dir = mkdtempSync(join(tmpdir(), "b2r-coverage-"));
  try {
    const entries: Entry[] = [];
    for (const { group, name, source } of probes) {
      const status: Status = source === null ? { kind: "proof" } : await measure(dir, source);
      entries.push({ group, name, probe: source ?? "", status });
    }
    return entries;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const cell = (text: string) => text.replaceAll("|", "\\|").replaceAll("<", "&lt;");

function markdown(entries: readonly Entry[]): string {
  const accepted = (e: Entry) => e.status.kind === "translates" || e.status.kind === "proof";
  const groups = Map.groupBy(entries, (e) => e.group);
  const lines = [
    "# Language coverage",
    "",
    `Generated by \`bun scripts/coverage.ts --write\` for Bend ${pinned.version}. Do not edit.`,
    "",
    "The goal is the entire language. The script gives the translator one small",
    "module per form of the Syntax Reference in `bend guide` and per definition",
    "of the Base library, and records what happened. **Accepted** means that the",
    "translator produced a crate, not that the crate was run or proved; see",
    "[verification](verification.md) for that. A proof-only entry has no runtime",
    "content: Bend checks it and the translator erases it.",
    "",
    `**${entries.filter(accepted).length} of ${entries.length} accepted.**`,
    "",
    "| Group | Accepted |",
    "| --- | --- |",
    ...[...groups].map(([group, es]) => `| [${group}](#${group.toLowerCase()}) | ${es.filter(accepted).length} of ${es.length} |`),
  ];
  for (const [group, es] of groups) {
    lines.push("", `## ${group}`, "", "| Entry | Result |", "| --- | --- |");
    for (const { name, status } of es) {
      const result = status.kind === "translates" ? (status.mode === "default" ? "accepted" : `accepted with \`${status.mode}\``)
        : status.kind === "proof" ? "proof only"
        : `**refused**: ${cell(status.reason)}`;
      lines.push(`| ${cell(name)} | ${result} |`);
    }
  }
  return lines.join("\n") + "\n";
}

if (import.meta.main) {
  const entries = await coverage();
  const count = (kind: Status["kind"]) => entries.filter((e) => e.status.kind === kind).length;
  console.log(`COVERAGE bend=${pinned.version} entries=${entries.length} translates=${count("translates")} ` +
    `proof=${count("proof")} refused=${count("refused")} bad-probe=${count("bad-probe")}`);
  if (process.argv.includes("--json")) console.log(JSON.stringify(entries));
  const bad = entries.filter((e) => e.status.kind === "bad-probe");
  for (const e of bad) console.error(`bad probe ${e.name}: ${(e.status as { reason: string }).reason}`);
  if (bad.length > 0) process.exit(1);
  if (process.argv.includes("--write")) writeFileSync(report, markdown(entries));
  if (process.argv.includes("--check") && readFileSync(report, "utf8") !== markdown(entries)) {
    console.error("docs/coverage.md is out of date: run bun scripts/coverage.ts --write");
    process.exit(1);
  }
}
