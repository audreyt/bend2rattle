import { expect, onTestFinished, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { resolveAnTT, setupAnTTDeps } from "./antt_lock.ts";
import { runBend2Rattle } from "./cli.ts";
import { defaultLock } from "./loader.ts";
import { auditProject, record } from "./mathlib_report.ts";

const tool = resolveAnTT();
const trust = ["--native-ext", "nat", "--allow-axioms", "Prim.Axiom.ac,Prim.Axiom.lem"];
const theorem = `from tiny use pick
from mathlib use twice
from Prim.Native.Nat use ℕ
from Prim.Axiom use Lem, lem
pub decision : Lem {0}
decision = lem
pub result : ℕ
result = twice (pick 1)
`;

function fixture(crate: "handwritten" | "generated" = "handwritten") {
  const dir = mkdtempSync(join(import.meta.dir, "../.mathlib-test-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const write = (path: string, text: string) => writeFileSync(join(dir, path), text);
  for (const sub of ["project/src", "tiny/specs", "mathlib/src"]) mkdirSync(join(dir, sub), { recursive: true });
  const mounts = { tiny: "../tiny", mathlib: "../mathlib" };
  const project = {
    name: "demo", mounts, "native-extensions": ["nat"], axioms: ["Prim.Axiom.lem", "Prim.Axiom.ac"],
  };
  write("project/antt-project.json", JSON.stringify(project));
  write("project/src/Lib.antt", "pub mod Trial\n");
  write("project/src/Trial.antt", theorem);
  write("mathlib/antt-project.json", JSON.stringify({ name: "mathlib" }));
  write("mathlib/src/Lib.antt", "from Prim.Native.Nat use ℕ, ◌+◌\nabbrev pub twice : ℕ → ℕ\ntwice n = n + n\n");
  if (crate === "handwritten") {
    write("tiny/antt-project.json", JSON.stringify({ name: "tiny", src: "specs" }));
    write("tiny/bend2rattle.manifest.json", JSON.stringify({ format: "bend2rattle-manifest-v1", crate_name: "tiny" }));
    write("tiny/specs/Lib.antt", "from Prim.Native.Nat use ℕ\npub pick : ℕ → ℕ\npick n = n\n");
  }
  const run = async (args: string[] = trust) => {
    const child = Bun.spawn([process.execPath, join(import.meta.dir, "cli.ts"), "mathlib", "project",
      "--mathlib", "mathlib", "--crate", "tiny", "--json", ...args], {
      cwd: dir, env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 10_000,
    });
    const [out, err, code] = await Promise.all([
      new Response(child.stdout).text(), new Response(child.stderr).text(), child.exited,
    ]);
    return { out, err, code };
  };
  return { dir, project, mounts, write, run };
}

test("a report must identify its project by an absolute native path", () => {
  const { dir } = fixture();
  const file = join(dir, "project/antt-project.json");
  const context = {
    name: "demo", file, src: join(dir, "project/src"), files: [],
    mathlib: { name: "mathlib", src: join(dir, "mathlib/src") }, crates: [], native: [], axioms: [],
  };
  const audit = (project: string) => auditProject({
    exit_status: 0, verdict: "accepted", only: "demo", project, caught: [], libraries: [],
  }, context);
  expect(() => audit("project/antt-project.json")).toThrow("Missing absolute AnTT source path");
  expect(() => audit(join(dir, "mathlib/antt-project.json"))).toThrow("Wrong or incomplete project report");
  expect(() => audit(file)).toThrow("Missing or invalid project library");
});

test("rejects --proof rather than interpreting it as a project option", async () => {
  const result = await fixture().run(["--proof", "project/src/Trial.antt"]);
  expect(result.code).toBe(2);
  expect(result.err).toContain("Unexpected --proof");
});

for (const [args, reason] of [
  ["--source-laws L", "--source-laws requires --kernel"],
  ["--kernel K --crate other --source-laws L", "--source-laws requires --kernel"],
  ["--kernel K --laws L --source-laws L", "mutually exclusive"],
  ["--kernel K --source-laws L --laws L", "mutually exclusive"],
  ["--kernel K --source-laws L --source-laws M", "Repeated option: --source-laws"],
  ["--kernel K --source-laws", "Missing value for --source-laws"],
] as const) {
  test(`rejects invalid crate options: ${args}`, async () => {
    const result = await fixture().run(args.split(" "));
    expect(result.code, result.err).toBe(2);
    expect(result.err).toContain(reason);
  });
}

test.if(Boolean(tool))("checks a project with neither axioms nor native extensions by default", async () => {
  const { mounts, write, run } = fixture();
  write("project/antt-project.json", JSON.stringify({ name: "demo", mounts }));
  write("tiny/specs/Lib.antt", "pub pick : Type 1 → Type 1\npick t = t\n");
  write("mathlib/src/Lib.antt", "pub twice : Type 1 → Type 1\ntwice t = t\n");
  write("project/src/Trial.antt", "from tiny use pick\nfrom mathlib use twice\npub x : Type 1\nx = twice (pick (Type 0))\n");
  const result = await run([]);
  expect(result.code, result.err).toBe(0);
  expect(JSON.parse(result.out)).toMatchObject({ usedAxioms: [], nativeExtensions: [], nativeAnswers: 0 });
});

test.if(Boolean(tool))("checks both project modules and two spec paths; distinguishes allowed and used axioms", async () => {
  const { dir, project, mounts, write, run } = fixture();
  mkdirSync(join(dir, "other/specs"), { recursive: true });
  write("other/antt-project.json", JSON.stringify({ name: "other", src: "specs" }));
  write("other/bend2rattle.manifest.json", JSON.stringify({ format: "bend2rattle-manifest-v1", crate_name: "other" }));
  write("other/specs/Lib.antt", "from Prim.Native.Nat use ℕ\npub seed : ℕ\nseed = 3\n");
  write("project/src/Trial.antt", `from other use seed\n${theorem.replace("pick 1", "pick seed")}`);
  write("project/antt-project.json", JSON.stringify({ ...project, mounts: { ...mounts, other: "../other" } }));
  const result = await run([...trust, "--crate", "other"]);
  expect(result.code, result.err).toBe(0);
  expect(JSON.parse(result.out)).toMatchObject({
    modules: 2, admitted: 2, dependencies: 3, mathlibModules: 1, cacheUsed: false,
    allowedAxioms: ["Prim.Axiom.ac", "Prim.Axiom.lem"], usedAxioms: ["Prim.Axiom.lem"], nativeExtensions: ["nat"],
    crates: [{ name: "tiny", kernel: null }, { name: "other", kernel: null }],
  });
});

for (const [label, args, reason] of [
  ["native code", trust.slice(2), "--native-ext mismatch"],
  ["even an unused allowed axiom", [...trust.slice(0, 2), "--allow-axioms", "Prim.Axiom.lem"], "--allow-axioms mismatch"],
] as const) {
  test.if(Boolean(tool))(`requires explicit approval for ${label}`, async () => {
    const result = await fixture().run([...args]);
    expect(result.code).toBe(1);
    expect(result.err).toContain(reason);
  });
}

for (const [label, file, replacement, reason] of [
  ["unused spec mount", "Trial", theorem.replace("from tiny use pick\n", "").replace("(pick 1)", "1"), "wrong spec import"],
  ["unused Mathlib mount", "Trial", theorem.replace("from mathlib use twice\n", "").replace("twice (pick 1)", "pick 1"), "did not reach"],
  ["hole", "Trial", theorem.replace("twice (pick 1)", "?"), /with_holes\\?":1/],
  ["rejected declaration", "Trial", theorem.replace("twice (pick 1)", "lem"), /rejected\\?":1/],
  ["unlisted file", "Forgotten", "pub x : Type 1\nx = Type 0\n", "no-module"],
] as const) {
  test.if(Boolean(tool))(`refuses ${label} with the project otherwise intact`, async () => {
    const { write, run } = fixture();
    write(`project/src/${file}.antt`, replacement);
    const result = await run();
    expect(result.code).toBe(1);
    expect(result.err).toMatch(reason);
  });
}

test.if(Boolean(tool))("rejects a mount pointing at another directory", async () => {
  const { project, write, run } = fixture();
  write("project/antt-project.json", JSON.stringify({ ...project, mounts: { mathlib: "../mathlib", tiny: "../mathlib" } }));
  const result = await run();
  expect(result.code).toBe(1);
  expect(result.err).toContain("Expected tiny mount");
});

test.if(Boolean(tool))("rejects a second copy under src even with identical bytes", async () => {
  const { dir, write, run } = fixture();
  mkdirSync(join(dir, "tiny/src"));
  write("tiny/src/Lib.antt", readFileSync(join(dir, "tiny/specs/Lib.antt"), "utf8"));
  write("tiny/antt-project.json", JSON.stringify({ name: "tiny" }));
  const result = await run();
  expect(result.code).toBe(1);
  expect(result.err).toContain("must load");
});

test.if(Boolean(tool))("a previously reviewed digest rejects a different well-typed statement", async () => {
  const { write, run } = fixture();
  const original = await run();
  expect(original.code, original.err).toBe(0);
  const hash = record(JSON.parse(original.out), "result").projectSha256;
  if (typeof hash !== "string") throw new Error("Missing project digest");
  write("project/src/Trial.antt", theorem.replace("decision : Lem {0}", "decision : Lem {1}"));
  const valid = await run();
  expect(valid.code, valid.err).toBe(0);
  const changed = await run([...trust, "--expect-sha256", hash]);
  expect(changed.code).toBe(1);
  expect(changed.err).toContain("Project SHA-256 mismatch");
});

test.if(Boolean(tool))("refuses incomplete directory reports even with an accepted verdict", async () => {
  if (!tool) throw new Error("AnTT unavailable");
  const { dir } = fixture();
  const src = join(dir, "project/src");
  const child = Bun.spawn([tool.antt, "report", "--no-cache", src], {
    env: process.env, stdout: "pipe", stderr: "pipe", stdin: "ignore", timeout: 5000,
  });
  const [out, err, code] = await Promise.all([
    new Response(child.stdout).text(), new Response(child.stderr).text(), child.exited,
  ]);
  expect(code, err).toBe(0);
  const report = record(JSON.parse(out), "report");
  const context = {
    name: "demo", src, file: join(dir, "project/antt-project.json"),
    files: [join(src, "Lib.antt"), join(src, "Trial.antt")],
    mathlib: { name: "mathlib", src: join(dir, "mathlib/src") },
    crates: [{ name: "tiny", spec: join(dir, "tiny/specs/Lib.antt") }],
    native: ["nat"], axioms: ["Prim.Axiom.lem", "Prim.Axiom.ac"],
  };
  expect(auditProject(report, context).admitted).toBe(2);
  if (!Array.isArray(report.modules)) throw new Error("Missing modules");
  const [first, ...rest] = report.modules;
  const m = record(first, "first module");
  const audit = (change: object) => auditProject({ ...report, ...change }, context);
  expect(() => audit({ exit_status: 3 })).toThrow("status 3");
  const facts = record(report.trust, "trust");
  expect(() => audit({ trust: { ...facts, native_answers: undefined } })).toThrow("invalid native_answers");
  expect(() => audit({ trust: { ...facts, native_extensions: ["nat", "char"] } })).toThrow("Enabled native extensions");
  expect(() => audit({ trust: { ...facts, on_trust_by_module: ["demo"] } })).toThrow("cached trust");
  expect(() => audit({ modules: rest })).toThrow("inconsistent project counts");
  expect(() => audit({ modules: [{ ...m, kernel_checked: false }, ...rest] })).toThrow("incomplete kernel check");
  expect(() => audit({ modules: [{ ...m, rests_on: ["other.unknown"] }, ...rest] })).toThrow("Unapproved axiom");
  const skipped = { ...m, declaration_reports: [{ name: "missed", status: "skipped" }] };
  expect(() => audit({ modules: [skipped, ...rest] })).toThrow("incomplete declaration (skipped)");
});

async function translation(withLaw: boolean) {
  if (!tool) throw new Error("AnTT unavailable");
  const { dir, project, write, run } = fixture("generated");
  const kernel = join(dir, "kernel.bend");
  const laws = withLaw ? join(dir, "LAWS.bend") : undefined;
  const out = join(dir, "tiny");
  write("kernel.bend", "import Base\ndef pick(n: Nat) -> Nat:\n  n\n");
  if (laws) write("LAWS.bend", "import Base\nimport ./kernel.bend as K\nlaw kept:\n  for n: Nat\n  {K.pick(n) == n : Nat}\n");
  await runBend2Rattle({
    compilerLock: defaultLock, kernel, laws, out, structural: true, crateName: "tiny",
    lawsModule: withLaw, allowUnprovedLaws: withLaw, check: false,
  });
  setupAnTTDeps(dir, tool);
  const mounts = {
    "Rattle.core.specs": "../rattlecore", RattleGenerated: "../rattlegenerated", RattleIntegers: "../rattleintegers",
    RattleIeee: "../rattleieee", native: join(tool.anttHome, "lib/native"), std: join(tool.anttHome, "lib"),
  };
  write("tiny/antt-project.json", JSON.stringify({ name: "tiny", src: "specs", mounts }));
  write("project/antt-project.json", JSON.stringify({ ...project, mounts: { ...project.mounts, ...mounts } }));
  const args = [...trust, "--kernel", kernel, ...(laws ? ["--laws", laws] : [])];
  return { run, args, kernel, out, write };
}

test.if(Boolean(tool))("matches a real structural translation, rejects changed spec bytes and stale Bend input", async () => {
  const { run, args, kernel, out, write } = await translation(false);
  const good = await run(args);
  expect(good.code, good.err).toBe(0);
  expect(JSON.parse(good.out)).toMatchObject({ crates: [{ name: "tiny", kernel }] });
  const spec = readFileSync(join(out, "specs/Lib.antt"), "utf8");
  write("tiny/specs/Lib.antt", spec.replace("pick n = n", "pick n = 0"));
  const altered = await run(args);
  expect(altered.code).toBe(1);
  expect(altered.err).toContain("Specification mismatch");
  write("tiny/specs/Lib.antt", spec);
  write("kernel.bend", "import Base\ndef pick(n: Nat) -> Nat:\n  0\n");
  const stale = await run(args);
  expect(stale.code).toBe(1);
  expect(stale.err).toContain("stale specification");
});

test.if(Boolean(tool))("checks standalone laws against Bend even if a changed claim has a proof", async () => {
  const { run, args, kernel, out, write } = await translation(true);
  const laws = join(out, "..", "LAWS.bend");
  const good = await run(args);
  expect(good.code, good.err).toBe(0);
  expect(JSON.parse(good.out)).toMatchObject({
    crates: [{ sourceLaws: null, standaloneLaws: laws, standaloneLawsChecked: true }],
  });
  const sourceOnly = await run([...trust, "--kernel", kernel, "--source-laws", laws]);
  expect(sourceOnly.code, sourceOnly.err).toBe(0);
  expect(JSON.parse(sourceOnly.out)).toMatchObject({
    crates: [{ sourceLaws: laws, standaloneLaws: null, standaloneLawsChecked: false }],
  });
  const proof = readFileSync(join(out, "proofs/Lib.antt"), "utf8");
  write("tiny/proofs/Lib.antt", proof.replace(/law-kept : \(n : ℕ\) → .*/, "law-kept : (n : ℕ) → (true ≡ true)"));
  const bad = await run(args);
  expect(bad.code, bad.err).toBe(1);
  expect(bad.err).toContain("statement in proofs/Lib.antt does not match law kept");
}, 15_000);
