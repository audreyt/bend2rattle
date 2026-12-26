import { expect, onTestFinished, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { resolveAnTT, setupAnTTDeps } from "./antt_lock.ts";
import { runBend2Rattle } from "./cli.ts";
import { defaultLock } from "./loader.ts";

const tool = resolveAnTT();
const lawsText = `import Base
import ./kernel.bend as K
def increment(n: Nat) -> Nat:
  1n+K.pick(n)
law unchanged:
  for n: Nat
  {increment(n) == n : Nat}
`;
const theorem = `from tiny use increment
from mathlib use twice
from std.Path use refl, ◌≡◌
pub step : increment 1 ≡ twice 1
unfolding increment
step = refl
`;

async function fixture() {
  if (!tool) throw new Error("AnTT unavailable");
  const dir = mkdtempSync(join(import.meta.dir, "../.mathlib-test-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const write = (file: string, text: string) => writeFileSync(join(dir, file), text);
  const kernel = join(dir, "kernel.bend");
  const laws = join(dir, "LAWS.bend");
  write("kernel.bend", "import Base\ndef pick(n: Nat) -> Nat:\n  n\n");
  write("LAWS.bend", lawsText);
  await runBend2Rattle({
    compilerLock: defaultLock, kernel, laws, out: join(dir, "tiny"), structural: true, crateName: "tiny",
    lawsModule: true, allowUnprovedLaws: true, check: false,
  });
  setupAnTTDeps(dir, tool);
  const mounts = {
    "Rattle.core.specs": "../rattlecore", RattleGenerated: "../rattlegenerated", RattleIntegers: "../rattleintegers",
    RattleIeee: "../rattleieee", native: join(tool.anttHome, "lib/native"), std: join(tool.anttHome, "lib"),
  };
  write("tiny/antt-project.json", JSON.stringify({ name: "tiny", src: "specs", mounts }));
  mkdirSync(join(dir, "mathlib/src"), { recursive: true });
  write("mathlib/antt-project.json", JSON.stringify({ name: "mathlib" }));
  write("mathlib/src/Lib.antt", "from Prim.Native.Nat use ℕ, ◌+◌\nabbrev pub twice : ℕ → ℕ\ntwice n = n + n\n");
  mkdirSync(join(dir, "project/src"), { recursive: true });
  write("project/antt-project.json", JSON.stringify({
    name: "demo", mounts: { ...mounts, tiny: "../tiny", mathlib: "../mathlib" }, "native-extensions": ["nat"],
  }));
  write("project/src/Lib.antt", theorem);
  const run = async (args = ["--kernel", kernel, "--source-laws", laws], json = true) => {
    const child = Bun.spawn([process.execPath, join(import.meta.dir, "cli.ts"), "mathlib", "project",
      "--mathlib", "mathlib", "--crate", "tiny", "--native-ext", "nat", ...(json ? ["--json"] : []), ...args], {
      cwd: dir, env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 10_000,
    });
    const [out, err, code] = await Promise.all([
      new Response(child.stdout).text(), new Response(child.stderr).text(), child.exited,
    ]);
    return { out, err, code };
  };
  return { dir, kernel, laws, write, run };
}

test.if(Boolean(tool))("uses a helper from --source-laws in a project theorem without proving a false law", async () => {
  const { run, kernel, laws } = await fixture();
  const missing = await run(["--kernel", kernel]);
  expect(missing.code, missing.err).toBe(1);
  expect(missing.err).toContain("Specification mismatch");
  const result = await run();
  expect(result.code, result.err).toBe(0);
  expect(JSON.parse(result.out)).toMatchObject({
    verdict: "accepted", reachedAxioms: [],
    crates: [{ kernel, sourceLaws: laws, standaloneLaws: null, standaloneLawsChecked: false }],
  });
  const text = await run(undefined, false);
  expect(text.code, text.err).toBe(0);
  expect(text.out).toContain(`${laws} (spec only); standalone laws: not checked`);
  const strict = await run(["--kernel", kernel, "--laws", laws]);
  expect(strict.code, strict.err).toBe(1);
  expect(strict.err).toContain("standalone law check failed");
}, 15_000);

test.if(Boolean(tool))("--source-laws still rejects an incorrect project theorem", async () => {
  const { run, write } = await fixture();
  write("project/src/Lib.antt", theorem.replace("increment 1", "increment 2"));
  const result = await run();
  expect(result.code, result.err).toBe(1);
  expect(result.err).toMatch(/rejected\\?":1/);
});

test.if(Boolean(tool))("--source-laws compares the actual spec even when both input hashes match", async () => {
  const { run, dir, laws, write } = await fixture();
  const spec = readFileSync(join(dir, "tiny/specs/Lib.antt"), "utf8");
  write("tiny/specs/Lib.antt", `${spec}\n`);
  const result = await run();
  expect(result.code, result.err).toBe(1);
  expect(result.err).toContain("Specification mismatch");
  expect(result.err).toContain(laws);
});

for (const file of ["kernel.bend", "LAWS.bend"]) {
  test.if(Boolean(tool))(`--source-laws checks the hash even for a whitespace change in ${file}`, async () => {
    const { run, dir, write } = await fixture();
    write(file, `${readFileSync(join(dir, file), "utf8")}\n`);
    const result = await run();
    expect(result.code, result.err).toBe(1);
    expect(result.err).toContain(`stale specification: ${file} has changed`);
  });
}

test.if(Boolean(tool))("--source-laws requires a listed input even when a copy would emit the same spec", async () => {
  const { run, kernel, write } = await fixture();
  write("copy.bend", lawsText);
  const result = await run(["--kernel", kernel, "--source-laws", "copy.bend"]);
  expect(result.code, result.err).toBe(1);
  expect(result.err).toContain("copy.bend is not listed");
});

test.if(Boolean(tool))("reports the missing input by its actual option", async () => {
  const { run, kernel, laws } = await fixture();
  const missingKernel = await run(["--kernel", "missing.bend", "--source-laws", laws]);
  expect(missingKernel.code, missingKernel.err).toBe(1);
  expect(missingKernel.err).toContain("Source file for --kernel not found");
  const source = await run(["--kernel", kernel, "--source-laws", "missing.bend"]);
  expect(source.code, source.err).toBe(1);
  expect(source.err).toContain("Source file for --source-laws not found");
});
