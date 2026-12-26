// Audit the directory report, not the single-file format used by `prove`.
import { realpathSync } from "node:fs";
import { isAbsolute, sep } from "node:path";

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

export function record(value: unknown, label: string): Record<string, unknown> {
  if (!isRecord(value)) throw new TypeError(`Missing or invalid ${label}`);
  return value;
}

function list(value: unknown, label: string): unknown[] {
  if (!Array.isArray(value)) throw new TypeError(`Missing or invalid ${label}`);
  return value;
}

export function names(value: unknown, label: string): string[] {
  const items = list(value, label);
  if (!items.every((x): x is string => typeof x === "string" && x.length > 0) ||
      new Set(items).size !== items.length) throw new TypeError(`Invalid or duplicate ${label}`);
  return items.sort();
}

export function same(actual: readonly string[], expected: readonly string[], label: string): void {
  const wanted = new Set(expected);
  if (actual.length !== wanted.size || actual.some(x => !wanted.has(x))) {
    throw new Error(`${label} mismatch: got [${actual.join(", ")}], expected [${expected.join(", ")}]`);
  }
}

function zero(row: Record<string, unknown>, keys: readonly string[], label: string): void {
  for (const key of keys) {
    if (row[key] !== 0) throw new Error(`${label}: ${key} must be zero, got ${row[key]}`);
  }
}

function accepted(value: unknown): boolean {
  return value === "accepted" || value === "accepted:with-axioms";
}

function path(value: unknown): string {
  if (typeof value !== "string" || !isAbsolute(value)) throw new Error("Missing absolute AnTT source path");
  return realpathSync(value);
}

interface Project {
  readonly file: string;
  readonly src: string;
  readonly files: readonly string[];
  readonly name: string;
  readonly mathlib: { readonly name: string; readonly src: string };
  readonly crates: readonly { readonly name: string; readonly spec: string }[];
  readonly native: readonly string[];
  readonly axioms: readonly string[];
}

function optionalNames(value: unknown, label: string) {
  return value === undefined ? [] : names(value, label);
}

function requireApproved(axioms: readonly string[], project: Project) {
  for (const ax of axioms) {
    if (!project.axioms.includes(ax)) throw new Error(`Unapproved axiom: ${ax}`);
  }
}

function auditModule(m: Record<string, unknown>, project: Project) {
  if (typeof m.name !== "string" || !m.name || typeof m.library !== "string") {
    throw new Error("Incomplete module identity");
  }
  const label = m.name;
  const counts = record(m.counts, `${label} counts`);
  zero(counts, ["with_holes", "rejected", "undetermined", "errors_outside", "admitted_by_signature"], label);
  zero(record(m.holes, `${label} holes`), ["declarations", "goals"], `${label} holes`);
  const cache = record(m.checked_file, `${label} cache`);
  if (!accepted(m.verdict) || m.stopped !== null || m.opened !== true ||
      m.came !== "elaborated" || m.elaborated_this_run !== true || m.reused_declarations !== 0 ||
      m.kernel_items !== null || cache.found !== "not-found" || cache.read_at !== null ||
      cache.wrote !== "nothing" || cache.file_written !== false || cache.in_part !== false ||
      cache.over_a_file_in_part !== false || optionalNames(m.axioms_not_accepted, "refused axioms").length ||
      typeof counts.admitted !== "number" || !Number.isSafeInteger(counts.admitted) || counts.admitted < 0) {
    throw new Error(`${label}: incomplete kernel check (${m.verdict})`);
  }
  // Directory reports omit ordinary declarations without diagnostics. Freshness
  // comes from the module and trust checks, not from counting these sparse rows.
  const declarations: string[] = [];
  let reportedAdmissions = 0;
  for (const entry of list(m.declaration_reports, `${label} declarations`)) {
    const d = record(entry, "declaration");
    const axiom = d.status === "axiom";
    if ((!axiom && d.status !== "admitted") || d.assumed !== axiom ||
        typeof d.name !== "string" || !d.name || d.kind === "none" ||
        (d.reused !== undefined && d.reused !== false) ||
        (d.kernel_checked !== undefined && d.kernel_checked !== !axiom) ||
        d.clauses_unconfirmed !== false || optionalNames(d.depends_on_holes, "hole dependencies").length ||
        (d.goals !== undefined && list(d.goals, "goals").length) ||
        d.goal_count !== 0 || list(d.errors, "errors").length || list(d.depends_on_unadmitted, "dependencies").length) {
      throw new Error(`${label}.${d.name}: incomplete declaration (${d.status})`);
    }
    if (axiom) declarations.push(`${label}.${d.name}`);
    else reportedAdmissions++;
  }
  const declared = names(declarations, `${label} declared axioms`);
  if (counts.axioms !== declared.length) throw new Error(`${label}: inconsistent axiom count`);
  // AnTT cannot kernel-prove an explicit axiom. Merely resting on one does
  // not change the kernel flag, even for an accepted:with-axioms module.
  if (m.kernel_checked !== (declared.length === 0) || reportedAdmissions > counts.admitted) {
    throw new Error(`${label}: incomplete kernel check (${m.verdict})`);
  }
  const rests = [...new Set([...declared, ...optionalNames(m.rests_on, `${label} axioms`)])];
  requireApproved(rests, project);
  if ((m.verdict === "accepted:with-axioms") !== Boolean(rests.length)) {
    throw new Error(`${label}: inconsistent axiom verdict`);
  }
  return { name: label, library: m.library, file: path(m.file), admitted: counts.admitted, declared, rests };
}

export function auditProject(value: unknown, project: Project) {
  const report = record(value, "AnTT project report");
  if (report.exit_status !== 0 || !accepted(report.verdict) || report.only !== project.name ||
      path(report.project) !== project.file || list(report.caught, "caught").length) {
    throw new Error(`Wrong or incomplete project report (${report.verdict}, status ${report.exit_status})`);
  }
  const libraries = list(report.libraries, "libraries");
  const lib = record(libraries[0], "project library");
  if (libraries.length !== 1 || lib.name !== project.name || path(lib.src) !== project.src ||
      lib.not_checked !== null || list(lib.files_that_are_no_modules, "non-module files").length) {
    throw new Error("Wrong source root, skipped library or unchecked files");
  }
  const sums = record(report.sums, "project sums");
  const totals = record(lib.sums, "library sums");
  const deps = record(totals.dependencies, "dependency sums");
  zero(sums, ["libraries_unchecked", "files_that_are_no_modules", "modules_at_a_limit_among_dependencies",
    "modules_with_errors_among_dependencies", "modules_over_axioms_not_accepted"], project.name);
  for (const row of [sums, totals]) {
    zero(row, ["modules_at_a_limit", "modules_stopped_early", "modules_with_errors", "not_admitted"], project.name);
  }
  zero(totals, ["admitted_by_signature", "installed_declarations", "installed_in_modules", "kernel_items_on_trust",
    "kernel_items_unopened", "modules_loaded", "modules_only_waiting", "modules_unopened",
    "modules_with_holes", "modules_with_only_internal_errors"], project.name);
  zero(deps, ["loaded", "not_admitted_in_full", "with_holes"], "dependencies");

  const modules = list(report.modules, "modules").map(m => auditModule(record(m, "module"), project));
  const own = modules.filter(m => m.library === project.name);
  const reached = modules.filter(m => m.library !== project.name);
  const admitted = own.reduce((n, m) => n + m.admitted, 0);
  if (new Set(modules.map(m => m.name)).size !== modules.length || sums.libraries !== 1 ||
      own.length !== sums.modules || own.length !== totals.modules || reached.length !== deps.modules ||
      !admitted || admitted !== sums.admitted || admitted !== totals.admitted) {
    throw new Error("Empty or inconsistent project counts");
  }
  same(names(lib.own_modules, "own modules"), own.map(m => m.name), "Project modules");
  same(names(lib.reached_modules, "reached modules"), reached.map(m => m.name), "Dependencies");
  same(names(own.map(m => m.file), "project files"), project.files, "Checked files");
  const math = reached.filter(m => m.library === project.mathlib.name);
  if (!math.length || math.some(m => !m.file.startsWith(project.mathlib.src + sep))) {
    throw new Error(`Project did not reach the requested Mathlib sources at ${project.mathlib.src}`);
  }
  for (const crate of project.crates) {
    const root = reached.find(m => m.library === crate.name && m.name === crate.name);
    if (root?.file !== crate.spec || !root.admitted || root.rests.length) {
      throw new Error(`Missing, empty, assumed or wrong spec import for ${crate.name}: expected ${crate.spec}, got ${root?.file}`);
    }
  }

  const trust = record(report.trust, "trust");
  if (list(trust.on_trust_by_module, "on_trust_by_module").length) throw new Error("Unexpected cached trust");
  for (const key of ["elaboration_from_cache", "opened_for_nothing", "interfaces", "plugins"]) {
    if (trust[key] !== undefined && list(trust[key], key).length) throw new Error(`Unexpected AnTT trust: ${key}`);
  }
  const native = names(trust.native_extensions, "native extensions");
  same(native, project.native, "Enabled native extensions");
  // AnTT omits the native detail arrays entirely when no extension is enabled.
  const detail = (key: string) => list(!native.length && trust[key] === undefined ? [] : trust[key], key);
  for (const key of ["cached_with_natives", "native_warnings"]) {
    if (detail(key).length) throw new Error(`Unexpected AnTT trust: ${key}`);
  }
  same(names(detail("native_extensions_by_the_project_file"), "project extensions"), native, "Project extensions");
  const used = names(trust.assumed, "assumed axioms");
  const reported = optionalNames(report.axioms, "axioms");
  const declared = optionalNames(report.axioms_reached, "reached axioms");
  const dependencyOnly = optionalNames(report.axioms_only_in_dependencies, "dependency-only axioms");
  requireApproved([...used, ...reported, ...declared, ...dependencyOnly], project);
  same(reported, used, "Reported axioms");
  same(used, own.flatMap(m => m.rests), "Project axioms");
  // axioms_reached lists explicit declarations, not built-in assumptions
  // such as Prim.Axiom.lem, which are visible in modules' rests_on lists.
  same(declared, names(modules.flatMap(m => m.declared), "axiom declarations"), "Declared axioms");
  if (optionalNames(report.axioms_not_accepted, "refused axioms").length ||
      (report.verdict === "accepted:with-axioms") !== Boolean(used.length)) {
    throw new Error("Inconsistent axiom verdict");
  }
  const reachedAxioms = [...new Set(modules.flatMap(m => m.rests))].sort();
  for (const ax of reachedAxioms) {
    // Prim.Axiom is compiled into AnTT. Its names still require approval.
    if (!ax.startsWith("Prim.Axiom.") && !declared.includes(ax)) {
      throw new Error(`Missing axiom declaration: ${ax}`);
    }
  }
  if (report.axioms_only_in_dependencies !== undefined) {
    same(dependencyOnly, reachedAxioms.filter(ax => !used.includes(ax)), "Dependency-only axioms");
  }
  const answers = detail("native_answers");
  if (!native.length && answers.length) throw new Error("Native answers with no extension enabled");
  const operations = new Set<string>();
  for (const item of answers) {
    const answer = record(item, "native answer");
    for (const key of ["literals", "operations"]) {
      for (const op of names(answer[key], key)) operations.add(op);
    }
  }
  return {
    verdict: report.verdict, modules: own.length, admitted, dependencies: reached.length, mathlibModules: math.length,
    allowedAxioms: project.axioms, usedAxioms: used, reachedAxioms, nativeExtensions: native,
    nativeAnswers: answers.length, nativeUsed: [...operations].sort(), cacheUsed: false,
  };
}
