import { expect, onTestFinished, test } from "bun:test";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { resolveAnTT } from "./antt_lock.ts";
import { auditProject, record } from "./mathlib_report.ts";

const tool = resolveAnTT();

async function fixture(mode: "mixed" | "local" | "unapproved" | "unused" = "mixed") {
  if (!tool) throw new Error("AnTT unavailable");
  const dir = mkdtempSync(join(import.meta.dir, "../.mathlib-axioms-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const src = join(dir, "demo/src");
  const file = join(dir, "demo/antt-project.json");
  const mathlib = { name: "mathlib", src: join(dir, "mathlib/src") };
  const local = mode === "local";
  const axioms = ["mathlib.seed"];
  if (mode !== "unapproved") axioms.push(local ? "demo.spare" : "mathlib.spare");
  mkdirSync(src, { recursive: true });
  mkdirSync(mathlib.src, { recursive: true });
  writeFileSync(file, JSON.stringify({ name: "demo", mounts: { mathlib: "../mathlib" }, axioms }));
  writeFileSync(join(dir, "mathlib/antt-project.json"), JSON.stringify({ name: mathlib.name }));
  const spare = "axiom pub spare : Type 1\n";
  writeFileSync(join(mathlib.src, "Lib.antt"),
    `axiom pub seed : Type 1\n${local ? "" : spare}pub echo : Type 1 → Type 1\necho t = t\n`);
  const main = join(src, "Lib.antt");
  writeFileSync(main, mode === "unused"
    ? "from mathlib use echo\npub result : Type 1\nresult = echo (Type 0)\n"
    : `from mathlib use seed, echo\n${local ? spare : ""}pub result : Type 1\nresult = echo seed\n`);
  const child = Bun.spawn([tool.antt, "report", "--no-cache", src], {
    env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 5000,
  });
  const [out, err, code] = await Promise.all([
    new Response(child.stdout).text(), new Response(child.stderr).text(), child.exited,
  ]);
  expect(code, err).toBe(0);
  const report = record(JSON.parse(out), "report");
  const project = { name: "demo", file, src, files: [main], mathlib, axioms, crates: [], native: [] };
  if (!Array.isArray(report.modules)) throw new Error("Missing modules");
  const [dependency, own] = report.modules.map((m: unknown) => record(m, "module"));
  if (!dependency || !own || !Array.isArray(dependency.declaration_reports)) throw new Error("Missing dependency report");
  const rows = dependency.declaration_reports.map((d: unknown) => record(d, "declaration"));
  return { report, project, dependency, own, rows };
}

test.if(Boolean(tool))("distinguishes used and dependency-only axioms in a fresh mixed module", async () => {
  const { report, project } = await fixture();
  expect(auditProject(report, project)).toMatchObject({
    admitted: 1, dependencies: 1, cacheUsed: false,
    usedAxioms: ["mathlib.seed"], reachedAxioms: ["mathlib.seed", "mathlib.spare"],
  });
});

test.if(Boolean(tool))("counts a project axiom as used even if no proof cites it", async () => {
  const { report, project } = await fixture("local");
  expect(auditProject(report, project).usedAxioms).toEqual(["demo.spare", "mathlib.seed"]);
});

test.if(Boolean(tool))("reports dependency assumptions even when the project rests on none", async () => {
  const { report, project } = await fixture("unused");
  expect(auditProject(report, project)).toMatchObject({
    verdict: "accepted", usedAxioms: [], reachedAxioms: ["mathlib.seed", "mathlib.spare"],
  });
});

test.if(Boolean(tool))("requires approval even for a dependency axiom the project never uses", async () => {
  const { report, project } = await fixture("unapproved");
  expect(() => auditProject(report, project)).toThrow("Unapproved axiom: mathlib.spare");
});

test.if(Boolean(tool))("using an axiom does not excuse an unchecked ordinary module", async () => {
  const { report, project, dependency, own } = await fixture();
  const modules = [dependency, { ...own, kernel_checked: false }];
  expect(() => auditProject({ ...report, modules }, project)).toThrow("demo: incomplete kernel check");
});

test.if(Boolean(tool))("requires an exact account of the assumptions in a mixed module", async () => {
  const { report, project, dependency, own, rows } = await fixture();
  const [first, second] = rows;
  if (!first || !second) throw new Error("Expected two axiom reports");
  const audit = (change: object) => auditProject({ ...report, modules: [{ ...dependency, ...change }, own] }, project);
  expect(() => audit({ declaration_reports: [first] })).toThrow("axiom count");
  expect(() => audit({ declaration_reports: [first, first] })).toThrow("duplicate");
  expect(() => audit({ declaration_reports: [first, { ...second, assumed: false }] })).toThrow("incomplete declaration");
  expect(() => audit({ declaration_reports: [first, { ...second, name: "other" }] })).toThrow("Unapproved axiom: mathlib.other");
  expect(() => audit({ kernel_checked: true })).toThrow("incomplete kernel check");
  expect(() => audit({ verdict: "accepted" })).toThrow("axiom verdict");
  expect(() => auditProject({ ...report, axioms_reached: ["mathlib.seed"] }, project)).toThrow("Declared axioms mismatch");
  expect(() => auditProject({ ...report, axioms_only_in_dependencies: ["mathlib.other"] }, project))
    .toThrow("Unapproved axiom: mathlib.other");
  const trust = record(report.trust, "trust");
  const hidden = { ...report, axioms: [], trust: { ...trust, assumed: [] }, verdict: "accepted" };
  expect(() => auditProject(hidden, project)).toThrow("Project axioms mismatch");
  const missing = {
    ...dependency, counts: { ...record(dependency.counts, "counts"), axioms: 1 },
    declaration_reports: rows.filter(d => d.name !== "seed"),
  };
  expect(() => auditProject({ ...report, modules: [missing, own], axioms_reached: ["mathlib.spare"] }, project))
    .toThrow("Missing axiom declaration: mathlib.seed");
});

test.if(Boolean(tool))("a declared axiom does not excuse holes, reuse or unchecked ordinary declarations", async () => {
  const { report, project, dependency, own, rows } = await fixture();
  const audit = (change: object) => auditProject({ ...report, modules: [{ ...dependency, ...change }, own] }, project);
  expect(() => audit({ holes: { declarations: 1, goals: 1 } })).toThrow("declarations must be zero");
  expect(() => audit({ reused_declarations: 1 })).toThrow("incomplete kernel check");
  expect(() => audit({ came: "partly-installed" })).toThrow("incomplete kernel check");
  expect(() => audit({ kernel_items: 1 })).toThrow("incomplete kernel check");
  const cache = record(dependency.checked_file, "cache");
  expect(() => audit({ checked_file: { ...cache, found: "held" } })).toThrow("incomplete kernel check");
  const trust = record(report.trust, "trust");
  expect(() => auditProject({ ...report, trust: { ...trust, elaboration_from_cache: ["mathlib"] } }, project))
    .toThrow("Unexpected AnTT trust: elaboration_from_cache");
  const echo = { ...rows[0], name: "echo", status: "admitted", assumed: false };
  expect(audit({ declaration_reports: [...rows, echo] }).usedAxioms).toEqual(["mathlib.seed"]);
  for (const change of [{ kernel_checked: false }, { reused: true }, { assumed: true }, { goal_count: 1 }]) {
    expect(() => audit({ declaration_reports: [...rows, { ...echo, ...change }] }))
      .toThrow("mathlib.echo: incomplete declaration");
  }
});
