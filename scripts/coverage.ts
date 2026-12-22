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
import { emitClosures } from "../src/closures.ts";
import { emitDependent } from "../src/dependent.ts";
import { emitRattleCrate } from "../src/emit_rattle.ts";
import { extractIrModule } from "../src/ir.ts";
import { loadVerifiedBendBundle } from "../src/loader.ts";
import { allProbes, compilerDir, fixedOrder, lock, pinned, programProbes, writeProbe, type Probe } from "./coverage-probes.ts";
import { differential } from "./differential.ts";

const root = join(import.meta.dir, "..");
const report = join(root, "docs/coverage.md");

type Status =
  /** `answers` counts the inputs on which Bend and the translation agreed. */
  | { readonly kind: "translates"; readonly mode: string; readonly answers?: number; readonly checker?: true; readonly untested?: string }
  | { readonly kind: "proof" }
  | { readonly kind: "refused"; readonly reason: string }
  /** Bend refuses to run it too. */
  | { readonly kind: "incomplete"; readonly reason: string }
  | { readonly kind: "bad-probe"; readonly reason: string };
export interface Entry {
  readonly group: string;
  readonly name: string;
  readonly probe: string;
  readonly status: Status;
}

// Structural mode is the route to the entire language, so the others only show
// what is left of a refusal.
const modes = {
  "--structural": (b: Bundle) => emitRattleCrate(b, extractIrModule(b, { structural: true }), { crateName: "probe" }),
  default: (b: Bundle) => emitRattleCrate(b, extractIrModule(b), { crateName: "probe" }),
  "--recursive": (b: Bundle) => emitRattleCrate(b, extractIrModule(b, { recursive: true }), { crateName: "probe" }),
  "--closures": (b: Bundle) => emitClosures(b, "probe", undefined),
  "--dependent": (b: Bundle) => emitDependent(b, "probe", undefined, undefined),
};
type Bundle = Awaited<ReturnType<typeof loadVerifiedBendBundle>>;

const message = (error: unknown) => (error instanceof Error ? error.message : String(error)).replace(/\s+/g, " ").trim();

async function measure(dir: string, probe: Probe): Promise<Status> {
  const kernelPath = join(dir, "probe.bend");
  writeProbe(kernelPath, probe);
  let reason = "";
  for (const [mode, emit] of Object.entries(modes)) {
    try {
      await emit(await loadVerifiedBendBundle({ compilerLockPath: lock, kernelPath, structural: mode === "--structural" }));
      return { kind: "translates", mode };
    } catch (error) {
      // Structural mode covers the most, so its reason is the useful one.
      if (mode === "--structural") reason = message(error).replace(/^\[Bend2Rattle unsupported\] /, "");
      if (reason.startsWith("Bend checker rejected input")) return { kind: "bad-probe", reason };
    }
  }
  if (reason.includes("unresolved holes")) {
    const bend = Bun.spawn(["bun", join(compilerDir, "bend2/main.ts"), kernelPath], { stdout: "pipe", stderr: "pipe", timeout: 20_000 });
    const said = message((await Promise.all([new Response(bend.stdout).text(), new Response(bend.stderr).text()])).join(" "));
    // On a new machine, Bend also says that there is an update.
    const [refusal] = /\d+ TODOs? found\. The code is incomplete[^.]*\./.exec(said) ?? [];
    if (refusal) return { kind: "incomplete", reason: refusal };
  }
  return { kind: "refused", reason };
}

export async function coverage(): Promise<Entry[]> {
  const probes = [...await allProbes(), ...programProbes.filter((p) => fixedOrder.has(p.name)).map((p) => ({ ...p, group: "Array" }))];
  const tested = new Map((await differential()).map((o) => [o.name, o]));
  const dir = mkdtempSync(join(tmpdir(), "b2r-coverage-"));
  try {
    const entries: Entry[] = [];
    for (const probe of probes) {
      const { group, name, source } = probe;
      const status: Status = source === null ? { kind: "proof" } : await measure(dir, probe);
      const outcome = tested.get(name);
      const evidence = status.kind !== "translates" || !outcome ? {}
        : outcome.problem === undefined ? { answers: outcome.cases, ...(outcome.checker && { checker: true }) } : { untested: outcome.problem };
      entries.push({ group, name, probe: source ?? "", status: { ...status, ...evidence } as Status });
    }
    return entries;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const cell = (text: string) => text.replaceAll("|", "\\|").replaceAll("<", "&lt;");

function markdown(entries: readonly Entry[]): string {
  const tested = (e: Entry) => e.status.kind === "proof" || (e.status.kind === "translates" && (e.status.answers ?? 0) > 0);
  const accepted = (e: Entry) => e.status.kind === "translates" || e.status.kind === "proof";
  const refused = entries.filter((e) => e.status.kind === "refused").length;
  const groups = Map.groupBy(entries, (e) => e.group);
  const lines = [
    "# Language coverage",
    "",
    `Generated by \`bun scripts/coverage.ts --write\` for Bend ${pinned.version}. Do not edit.`,
    "",
    "The goal is the entire language. The script gives the translator one small",
    "module per form of the Syntax Reference in `bend guide` and per definition",
    "of the Base library, and records what happened. **Tested** means that",
    "`--structural` translated the module, and that the Rust projection gave the",
    "same answer as Bend's own runtime on every generated input. **Accepted**",
    "alone means that a crate was produced, but not compared. Neither is a proof;",
    "see [structural mode](structural.md) for that. A proof-only entry has no",
    "runtime content: Bend checks it and the translator erases it.",
    "**Refused** is what is left to do.",
    "For shared arrays the tests run the left lane first. Bend can give this",
    "answer, but a race on one cell can give another when the lanes run together.",
    "",
    `**${entries.filter(tested).length} of ${entries.length} tested or proof only, ${entries.filter(accepted).length} accepted, ${refused} refused.**`,
    "",
    "| Group | Tested | Accepted |",
    "| --- | --- | --- |",
    ...[...groups].map(([group, es]) => `| [${group}](#${group.toLowerCase()}) | ${es.filter(tested).length} | ${es.filter(accepted).length} of ${es.length} |`),
  ];
  for (const [group, es] of groups) {
    lines.push("", `## ${group}`, "", "| Entry | Result |", "| --- | --- |");
    for (const { name, status } of es) {
      const mode = status.kind === "translates" && status.mode !== "--structural" ? ` with \`${status.mode}\`` : "";
      const result = status.kind === "translates" ? (status.answers ? `tested on ${status.answers} input${status.answers === 1 ? "" : "s"}${status.checker ? ", in Bend's checker" : ""}`
          : `accepted${mode}, not compared${status.untested ? `: ${cell(status.untested)}` : ""}`)
        : status.kind === "proof" ? "proof only"
        : status.kind === "incomplete" ? `no program: Bend refuses to run it too, with "${cell(status.reason)}"`
        : `**refused**: ${cell(status.reason)}`;
      const order = fixedOrder.has(name) && status.kind === "translates" ? ", in a fixed order" : "";
      lines.push(`| ${cell(name)} | ${result}${order} |`);
    }
  }
  return lines.join("\n") + "\n";
}

if (import.meta.main) {
  const entries = await coverage();
  const count = (kind: Status["kind"]) => entries.filter((e) => e.status.kind === kind).length;
  console.log(`COVERAGE bend=${pinned.version} entries=${entries.length} translates=${count("translates")} ` +
    `proof=${count("proof")} incomplete=${count("incomplete")} refused=${count("refused")} bad-probe=${count("bad-probe")}`);
  if (process.argv.includes("--json")) console.log(JSON.stringify(entries));
  const bad = entries.filter((e) => e.status.kind === "bad-probe");
  for (const e of bad) console.error(`bad probe ${e.name}: ${(e.status as { reason: string }).reason}`);
  if (bad.length > 0) process.exit(1);
  if (process.argv.includes("--write")) writeFileSync(report, markdown(entries));
  if (process.argv.includes("--check")) {
    const [written, now] = [readFileSync(report, "utf8"), markdown(entries)].map((text) => text.split("\n")) as [string[], string[]];
    const changed = now.filter((line) => !written.includes(line));
    if (written.join("\n") !== now.join("\n")) {
      console.error(`docs/coverage.md is out of date: run bun scripts/coverage.ts --write\n${changed.slice(0, 20).join("\n")}`);
      process.exit(1);
    }
  }
}
