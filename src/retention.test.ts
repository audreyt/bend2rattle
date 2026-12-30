// not Bend: the tests run the real command on real directories, and say the rule a second time.
import { expect, onTestFinished, test } from "bun:test";
import { cpSync, existsSync, mkdirSync, mkdtempDisposableSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { pathToFileURL } from "node:url";
import { emitKernel, renderKernel, RETENTION, unitDir, verifyGuardsProof } from "../scripts/build-guards.ts";
import { resolveAnTT } from "./antt_lock.ts";
import { runBend2Rattle } from "./cli.ts";
import { linkFixture } from "./link-fixture.test.ts";
import { sha256Hex } from "./loader.ts";
import { commitOutputFiles } from "./out.ts";
import cases from "./retention/cases.json" with { type: "json" };
import retention from "./retention/kernel.mjs";
import plan from "./retention/mutants/mutations.json" with { type: "json" };
import type { AssuranceV1 } from "./verify_report.ts";

const root = join(import.meta.dir, "..");
const kernelFile = join(unitDir(RETENTION), RETENTION.pass);
const binary = "wasm/index.wasm";
const manifest = "bend2rattle.manifest.json";
const edited = new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0]);
const lib = Bun.spawnSync([process.env.RUSTC ?? "rustc", "--print", "target-libdir", "--target=wasm32-unknown-unknown"],
  { stdout: "pipe", stderr: "pipe", timeout: 10_000 });
const hasWasm = lib.success && existsSync(lib.stdout.toString().trim());

test("the rows are all inputs of the kernel, it gives each answer, and exactly one law is about each", () => {
  const kernel: Record<string, (...facts: boolean[]) => boolean> = retention;
  const laws = [...readFileSync(join(unitDir(RETENTION), "LAWS.bend"), "utf8").matchAll(/^law \w+:[^{]*\{K\.(\w+)\((.*?)\) == /gm)]
    .map(([, fn, args]) => ({ fn, facts: args!.split(", ") }));
  expect(laws).toHaveLength(plan.mutations.length);
  const rows = new Set(cases.map(({ fn, args, expected }) => {
    const row = `${fn}(${args})`;
    expect(kernel[fn]!(...args), row).toBe(expected);
    const about = laws.filter(law => law.fn === fn &&
      law.facts.every((fact, i) => fact === "True{}" ? args[i] : fact !== "False{}" || !args[i]));
    expect(about, row).toHaveLength(1);
    return row;
  }));
  expect(rows.size).toBe(2 ** 3 + 2 ** 4 + 2 ** 6);
});

test("Bend proves every law, and kernel.mjs is what it emits for this source", async () => {
  const { text, summary } = await renderKernel(RETENTION);
  expect(summary).toContain("hols=0 unsafe=0");
  expect(readFileSync(join(unitDir(RETENTION), RETENTION.generated), "utf8")).toBe(text);
});

const source = readFileSync(kernelFile, "utf8");
const mutant = ({ find, replace }: { find: string; replace: string }) => {
  expect(source.split(find)).toHaveLength(2);
  return source.replace(find, () => replace);
};

test("each law refuses its own wrong kernel", async () => {
  for (const wrong of plan.mutations) {
    await expect(verifyGuardsProof({ [RETENTION.pass]: mutant(wrong) }, RETENTION)).rejects
      .toThrow(`Location: L.${wrong.expect.law}\n`);
  }
}, 30_000);

// With --mutations src/retention/mutants AnTT also refutes the nine wrong kernels, in about two minutes.
test.if(hasWasm && Boolean(resolveAnTT()))("AnTT proves the nine laws without axioms, and three backends give all 88 answers", () => {
  const run = Bun.spawnSync([process.execPath, join(import.meta.dir, "cli.ts"), "verify", kernelFile,
    "--proof", "antt", "--require-core", "--compare", "native,wasm,rust"], { stdout: "pipe", stderr: "pipe", timeout: 90_000 });
  expect(run.exitCode, run.stderr.toString()).toBe(0);
  const { antt, coverage, comparison }: AssuranceV1 = JSON.parse(run.stdout.toString());
  expect(antt.trust).toMatchObject({ axioms: [], holes: 0 });
  expect(coverage.map(({ law, readBack, proof }) => [law, readBack, proof]))
    .toEqual(plan.mutations.map(m => [m.expect.law, "core", "generated"]));
  expect(comparison?.results.map(({ fn, args, expected, native, rust, wasm }) => [fn, args, expected, native, rust, wasm]))
    .toEqual(cases.map(({ fn, args, expected }) => [fn, args, expected, expected, expected, expected]));
}, 95_000);

function contents(dir: string) {
  return readdirSync(dir, { recursive: true, withFileTypes: true })
    .map(item => {
      const path = join(item.parentPath, item.name);
      return [path, item.isDirectory() ? "dir" : readFileSync(path).toString("hex")];
    }).sort();
}

/** One file under --out, one build, for every way they can stand to each other. */
function outcomes(commit: typeof commitOutputFiles) {
  const seen: Record<string, string> = {};
  for (const record of ["unrecorded", "unchanged", "edited", "marker", "legacy"] as const) {
    for (const input of [false, true]) for (const build of ["equal", "other", "no"] as const) {
      using scratch = mkdtempDisposableSync(join(tmpdir(), "b2r-retention-"));
      const out = scratch.path;
      const path = record === "legacy" ? "src/lib.rt" : binary;
      const file = join(out, path);
      mkdirSync(dirname(file));
      writeFileSync(file, "on disk");
      const digest = { unrecorded: undefined, unchanged: sha256Hex("on disk"), edited: sha256Hex("as written"),
        marker: "binary", legacy: undefined }[record];
      // Only 0.1.0 wrote a manifest without generated_files.
      const old = { crate_name: "old", runtime_defs: [], ...(record !== "legacy" && { generated_files: { [path]: digest } }) };
      writeFileSync(join(out, manifest), JSON.stringify(old));
      const before = contents(out);
      const files = [{ relPath: manifest, content: JSON.stringify({ ...old, crate_name: "new" }) }];
      if (build !== "no") files.push({ relPath: path, content: build === "equal" ? "on disk" : "from this build" });
      let result: string;
      try {
        commit(out, files, input ? [file] : []);
        result = !existsSync(file) ? "removed" : readFileSync(file, "utf8") === "on disk" ? "stays" : "replaced";
      } catch (error) {
        expect(String(error)).toContain("Refusing to overwrite");
        expect(contents(out)).toEqual(before);
        result = "refused";
      }
      seen[`${record}${input ? " input" : ""}, ${build} bytes`] = result;
    }
  }
  return seen;
}

test("a file goes only if the record accounts for its bytes and the build does not read it", () => {
  const seen = outcomes(commitOutputFiles);
  expect(Object.keys(seen)).toHaveLength(5 * 2 * 3);
  for (const [name, result] of Object.entries(seen)) {
    const free = name.startsWith("unchanged,") || name.startsWith("legacy,");
    expect(result, name).toBe(name.endsWith("equal bytes") ? "stays"
      : name.endsWith("other bytes") ? free ? "replaced" : "refused"
      : free ? "removed" : "stays");
  }
});

/** src/out.ts with another kernel. */
async function withKernel(dir: string, source: string): Promise<typeof commitOutputFiles> {
  mkdirSync(join(dir, "retention"));
  cpSync(join(import.meta.dir, "out.ts"), join(dir, "out.ts"));
  writeFileSync(join(dir, "loader.ts"), `export * from ${JSON.stringify(pathToFileURL(join(import.meta.dir, "loader.ts")).href)};\n`);
  writeFileSync(join(dir, "retention", RETENTION.generated), await emitKernel(RETENTION, source));
  return (await import(pathToFileURL(join(dir, "out.ts")).href)).commitOutputFiles;
}

// What each wrong kernel does to files that the right one treats otherwise.
const damage: Record<string, string[]> = {
  "trust binary placeholder": ["marker, other bytes: replaced", "marker, no bytes: removed"],
  "drop modified outputs": ["edited, other bytes: replaced", "edited, no bytes: removed"],
  "keep all new outputs": ["unchanged, other bytes: refused", "unchanged, no bytes: stays"],
  "retain known old paths": ["legacy, other bytes: refused", "legacy, no bytes: stays"],
  "remove input files": ["unchanged input, other bytes: replaced", "unchanged input, no bytes: removed",
    "legacy input, other bytes: replaced", "legacy input, no bytes: removed"],
  "keep all stale files": ["unchanged, other bytes: refused", "unchanged, no bytes: stays",
    "legacy, other bytes: refused", "legacy, no bytes: stays"],
  "refuse equal bytes": ["unrecorded, equal bytes: refused", "unrecorded input, equal bytes: refused",
    "unchanged input, equal bytes: refused", "edited, equal bytes: refused", "edited input, equal bytes: refused",
    "marker, equal bytes: refused", "marker input, equal bytes: refused", "legacy input, equal bytes: refused"],
  // src/out.ts never calls an unrecorded file unchanged, so the second condition still refuses it.
  "take over unrecorded files": [],
  "ask about edits only before removal": ["unchanged input, other bytes: replaced", "edited, other bytes: replaced",
    "edited input, other bytes: replaced", "marker, other bytes: replaced", "marker input, other bytes: replaced",
    "legacy input, other bytes: replaced"],
};

test("a wrong kernel loses files or never lets go of them", async () => {
  expect(plan.mutations.map(m => m.name)).toEqual(Object.keys(damage));
  const right = outcomes(commitOutputFiles);
  using scratch = mkdtempDisposableSync(join(tmpdir(), "b2r-wrong-"));
  for (const [i, wrong] of [undefined, ...plan.mutations].entries()) {
    const dir = join(scratch.path, String(i));
    mkdirSync(dir);
    const found = Object.entries(outcomes(await withKernel(dir, wrong ? mutant(wrong) : source)))
      .filter(([name, result]) => result !== right[name]).map(entry => entry.join(": "));
    expect(found, wrong?.name).toEqual(wrong ? damage[wrong.name]! : []);
  }
}, 30_000);

test("an input stays when its name and --out reach it through different paths", () => {
  using scratch = mkdtempDisposableSync(join(tmpdir(), "b2r-alias-"));
  const real = join(scratch.path, "real"), link = join(scratch.path, "link");
  const path = "src/laws.rt";
  mkdirSync(join(real, "out/src"), { recursive: true });
  writeFileSync(join(real, "out", path), "an input");
  writeFileSync(join(real, "file"), "");
  linkFixture(join(real, "file"), link, "dir");
  const next = [{ relPath: manifest, content: "{}" }];
  for (const [out, input] of [[join(real, "out"), join(link, "out", path)], [join(link, "out"), join(real, "out", path)]] as const) {
    writeFileSync(join(out, manifest),
      JSON.stringify({ crate_name: "old", runtime_defs: [], generated_files: { [path]: sha256Hex("an input") } }));
    const before = contents(real);
    expect(() => commitOutputFiles(out, [...next, { relPath: path, content: "other" }], [input])).toThrow(`input file(s): ${path}`);
    expect(contents(real)).toEqual(before);
    expect(commitOutputFiles(out, next, [input]).kept).toEqual([{ relPath: path, reason: "input file (not removed)" }]);
    expect(readFileSync(input, "utf8")).toBe("an input");
  }
});

function cli(args: string[], { env = {}, main = join(import.meta.dir, "cli.ts") }: { env?: Record<string, string>; main?: string } = {}) {
  const run = Bun.spawnSync([process.execPath, main, ...args],
    { cwd: root, env: { ...process.env, ...env }, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  return { code: run.exitCode, out: run.stdout.toString(), error: run.stderr.toString() };
}

/** A program that every mode translates, and the arguments that put it under DIR/out. */
function program(dir: string) {
  const kernel = join(dir, "kernel.bend"), out = join(dir, "out");
  const say = (body: string) => writeFileSync(kernel, `import Base\n\ndef next(n: Nat) -> Nat:\n  ${body}\n`);
  say("n");
  return { out, say, args: ["--kernel", kernel, "--out", out], target: join(out, binary), record: join(out, manifest) };
}

test("a module that does not compile leaves the last build as it was", () => {
  using scratch = mkdtempDisposableSync(join(tmpdir(), "b2r-norust-"));
  const { out, args, say } = program(scratch.path);
  expect(cli(["--structural", ...args]).code).toBe(0);
  const before = contents(out);
  say("0n");
  const failed = cli(["--structural", "--wasm", ...args], { env: { RUSTC: join(scratch.path, "no-rustc") } });
  expect(failed).toMatchObject({ code: 1, out: "", error: expect.stringContaining("--wasm needs Rust") });
  expect(contents(out)).toEqual(before);
}, 30_000);

function emit(out: string, wasm: boolean, check = false, crateName = "sample") {
  return runBend2Rattle({
    kernel: join(root, "examples/transfer/kernel.bend"),
    compilerLock: join(root, "bend-compiler.lock.json"),
    out, wasm, check, crateName, structural: true, allowUnprovedLaws: false,
  });
}

async function fixture() {
  const dir = mkdtempSync(join(tmpdir(), "wasm-retention-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  await emit(dir, true);
  const target = join(dir, binary);
  const record = join(dir, manifest);
  const mark = () => {
    const meta = JSON.parse(readFileSync(record, "utf8"));
    meta.generated_files[binary] = "binary";
    writeFileSync(record, JSON.stringify(meta, null, 2) + "\n");
  };
  return { dir, target, record, mark };
}

test.if(hasWasm)("edited Wasm refuses the entire rebuild, even with other changes", async () => {
  const { dir, target } = await fixture();
  writeFileSync(target, edited);
  const before = contents(dir);
  await expect(emit(dir, true, false, "revised")).rejects.toThrow(binary);
  expect(contents(dir)).toEqual(before);
}, 30_000);

test.if(hasWasm)("switching modes keeps an edited Wasm unowned on the next build", async () => {
  const { dir, target } = await fixture();
  writeFileSync(target, edited);
  const result = await emit(dir, false);
  expect(result.kept.map(f => f.relPath)).toEqual([binary]);
  await expect(emit(dir, true)).rejects.toThrow(`not written by bend2rattle: ${binary}`);
  expect(readFileSync(target)).toEqual(Buffer.from(edited));
}, 30_000);

test.if(hasWasm)("unchanged Wasm supports regeneration and removal, including an identical legacy upgrade", async () => {
  const { dir, target, record, mark } = await fixture();
  mark();
  await emit(dir, true, true);
  await emit(dir, true);
  const generated = JSON.parse(readFileSync(record, "utf8")).generated_files;
  expect(generated[binary]).toBe(sha256Hex(readFileSync(target)));
  await emit(dir, true, false, "revised");
  expect((await emit(dir, false)).kept).toEqual([]);
  expect(readdirSync(dir, { recursive: true })).not.toContain(binary);
  await emit(dir, true);
  expect(readFileSync(target).length).toBeGreaterThan(edited.length);
}, 30_000);

test.if(hasWasm)("a legacy binary marker alone cannot authorize replacement or removal", async () => {
  const { dir, target, mark } = await fixture();
  mark();
  writeFileSync(target, edited);
  await expect(emit(dir, true)).rejects.toThrow(`without a recorded digest: ${binary}`);
  expect((await emit(dir, false)).kept).toEqual([{ relPath: binary, reason: expect.stringContaining("no recorded digest") }]);
  expect(readFileSync(target)).toEqual(Buffer.from(edited));
}, 30_000);

test.if(hasWasm)("check ignores local Wasm bytes, not other manifest bytes", async () => {
  const { dir, target, record } = await fixture();
  writeFileSync(target, edited);
  const before = contents(dir);
  await emit(dir, true, true);
  expect(contents(dir)).toEqual(before);
  writeFileSync(record, readFileSync(record, "utf8") + " ");
  await expect(emit(dir, true, true)).rejects.toThrow(manifest);
}, 30_000);

test.if(hasWasm)("check needs no rustc, follows links, and reports a damaged manifest as a difference", () => {
  using scratch = mkdtempDisposableSync(join(tmpdir(), "b2r-check-"));
  const { out, args, record } = program(scratch.path);
  expect(cli(["--structural", "--wasm", ...args]).code).toBe(0);
  const check = (dir: string) => cli(["--structural", "--wasm", "--check", ...args.slice(0, 2), "--out", dir],
    { env: { RUSTC: join(scratch.path, "no-rustc") } });
  const linked = join(scratch.path, "linked"), farm = join(scratch.path, "farm");
  const trees = [out, linked];
  linkFixture(record, linked, "dir");
  // On Windows a link to a file needs a privilege.
  if (process.platform !== "win32") {
    for (const item of readdirSync(out, { recursive: true, withFileTypes: true })) {
      const path = join(farm, item.parentPath.slice(out.length));
      mkdirSync(path, { recursive: true });
      if (item.isFile()) linkFixture(join(item.parentPath, item.name), join(path, item.name));
    }
    trees.push(farm);
  }
  const before = contents(out);
  for (const dir of trees) expect(check(dir)).toMatchObject({ code: 0, error: "" });
  expect(contents(out)).toEqual(before);
  writeFileSync(record, "{");
  expect(check(out)).toMatchObject({ code: 1, out: "", error: expect.stringContaining(`differs from emitted bytes: ${manifest}`) });
}, 30_000);

test.if(hasWasm)("a changed program replaces its module, and every other mode removes it unless it was edited", () => {
  using scratch = mkdtempDisposableSync(join(tmpdir(), "b2r-modes-"));
  const { out, args, say, target, record } = program(scratch.path);
  const build = () => {
    const run = cli(["--structural", "--wasm", ...args]);
    expect(run.code, run.error).toBe(0);
    const digest = sha256Hex(readFileSync(target));
    expect(JSON.parse(readFileSync(record, "utf8")).generated_files[binary]).toBe(digest);
    return digest;
  };
  say("0n");
  const first = build();
  say("n");
  expect(build()).not.toBe(first);
  const built = join(scratch.path, "built");
  cpSync(out, built, { recursive: true });
  for (const mode of [[], ["--recursive"], ["--closures"], ["--dependent"], ["--structural"]]) {
    for (const change of [false, true]) {
      rmSync(out, { recursive: true });
      cpSync(built, out, { recursive: true });
      if (change) writeFileSync(target, edited);
      const run = cli([...mode, ...args]);
      expect(run.code, run.error).toBe(0);
      expect(run.out.includes(`KEPT ${binary}: modified`), mode.join()).toBe(change);
      expect(existsSync(target) && readFileSync(target).equals(edited), mode.join()).toBe(change);
      expect(existsSync(target)).toBe(change);
    }
  }
}, 60_000);

test.if(hasWasm)("in a batch, an edited module stops only its own output", () => {
  using scratch = mkdtempDisposableSync(join(tmpdir(), "b2r-batch-"));
  const dirs = ["one", "two"].map(name => join(scratch.path, name));
  const programs = dirs.map(dir => (mkdirSync(dir), program(dir)));
  const file = join(scratch.path, "plan.json");
  const run = (crate: string) => {
    writeFileSync(file, JSON.stringify(programs.map(({ args }) => ["--structural", "--wasm", "--crate-name", crate, ...args])));
    return cli(["batch", file, "--workers", "1"]);
  };
  expect(run("before")).toMatchObject({ code: 0, error: "" });
  writeFileSync(programs[1]!.target, edited);
  const kept = contents(programs[1]!.out);
  expect(run("after")).toMatchObject({ code: 1, error: expect.stringContaining(`Translation 2: Refusing to overwrite modified file(s): ${binary}`) });
  expect(contents(programs[1]!.out)).toEqual(kept);
  expect(JSON.parse(readFileSync(programs[0]!.record, "utf8")).crate_name).toBe("after");
}, 30_000);

test.if(hasWasm)("a wrong kernel brings back the losses of 0.7.0 on the command line", async () => {
  using scratch = mkdtempDisposableSync(join(tmpdir(), "b2r-fault-"));
  const { out, args, target, record } = program(scratch.path);
  const copy = join(scratch.path, "copy");
  for (const part of ["src", "checker", "package.json", "antt.lock.json", "bend-compiler.lock.json"]) {
    cpSync(join(root, part), join(copy, part), { recursive: true });
  }
  expect(cli(["--structural", "--wasm", ...args]).code).toBe(0);
  const built = join(scratch.path, "built");
  cpSync(out, built, { recursive: true });
  // [wrong kernel, record, does a rebuild take the edit, does a build without --wasm]
  for (const [name, marker, rebuild, drop] of [
    [undefined, false, false, false], [undefined, true, false, false],
    ["drop modified outputs", false, true, true], ["trust binary placeholder", true, true, true],
    ["ask about edits only before removal", false, true, false],
  ] as const) {
    const wrong = plan.mutations.find(m => m.name === name);
    writeFileSync(join(copy, "src/retention", RETENTION.generated), await emitKernel(RETENTION, wrong ? mutant(wrong) : source));
    for (const [flags, lost] of [[["--wasm"], rebuild], [[], drop]] as const) {
      rmSync(out, { recursive: true });
      cpSync(built, out, { recursive: true });
      if (marker) writeFileSync(record, readFileSync(record, "utf8").replace(/("wasm\/index\.wasm": )"[0-9a-f]{64}"/, '$1"binary"'));
      writeFileSync(target, edited);
      const run = cli(["--structural", ...flags, ...args], { main: join(copy, "src/cli.ts") });
      const label = `${name ?? "the kernel"}, ${marker ? "marker" : "digest"}, ${flags.join() || "without --wasm"}: ${run.error}`;
      const refused = flags.length > 0 && !lost;
      expect(run.code, label).toBe(refused ? 1 : 0);
      expect(run.error.startsWith("Refusing to overwrite"), label).toBe(refused);
      expect(run.out.includes(`KEPT ${binary}`), label).toBe(!flags.length && !lost);
      expect(existsSync(target) && readFileSync(target).equals(edited), label).toBe(!lost);
    }
  }
}, 60_000);
