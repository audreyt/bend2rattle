import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, unlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const plain = "import Base\n\ndef keep(n: Nat) -> Nat:\n  n\n";

type Options = {
  readonly unchecked?: boolean;
  readonly laws?: string;
  readonly change?: (dir: string) => void;
};

function example(source: string, options: Options = {}) {
  const dir = mkdtempSync(join(tmpdir(), "receipt-"));
  try {
    const kernel = join(dir, "sample.bend");
    writeFileSync(kernel, source);
    const args = ["--kernel", kernel, "--out", join(dir, "crate")];
    if (options.laws) {
      const laws = join(dir, "LAWS.bend");
      writeFileSync(laws, `import Base\nimport ./sample.bend as K\n\n${options.laws}\n`);
      args.push("--laws", laws, "--laws-module", "--allow-unproved-laws");
    }
    const check = options.unchecked ? [] : ["--read-back"];
    const emit = Bun.spawnSync([process.execPath, join(import.meta.dir, "../src/cli.ts"), "--structural", ...check, ...args], {
      env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 10_000,
    });
    if (!emit.success) throw new Error(`Could not produce the test crate: ${emit.stderr}`);
    options.change?.(dir);
    const run = Bun.spawnSync([process.execPath, join(import.meta.dir, "receipt.ts"), ...args], {
      env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 10_000,
    });
    return { code: run.exitCode, out: run.stdout.toString(), error: run.stderr.toString() };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("does not call a translated parametric function an omitted generic", () => {
  const result = example(plain + "\ndef same(-A: Type, x: A) -> A:\n  x\n");
  expect(result.code, result.error).toBe(0);
  expect(result.out).toContain("CHECKED same: reader");
  expect(result.out).toContain("CHECKED keep: reader");
  expect(result.out).toContain("equations=2 confirmed=2 core=0 reader=2");
  expect(result.out).toContain("Omitted generics: none reported.");
  expect(result.out).not.toContain("LEFT OUT");
});

test("separates core read-back, omitted generics and the absent machine-code proof", () => {
  const result = example(plain + "\ndef same(~f: Nat -> Nat, x: Nat) -> Nat:\n  f(f(x))\n");
  expect(result.code, result.error).toBe(0);
  expect(result.out).toContain("Bend2Rattle CHECKED crate=sample");
  expect(result.out).toContain("CHECKED keep: core");
  expect(result.out).toContain("equations=1 confirmed=1 core=1 reader=0");
  expect(result.out).toContain("LEFT OUT same: generic");
  expect(result.out).toContain("Rattle machine-code proof: not run.");
});

test("retains the fallback reader's attribution and reason", () => {
  const result = example(plain.replace("keep", "_keep"));
  expect(result.code, result.error).toBe(0);
  expect(result.out).toMatch(/CHECKED \w+: reader \(.+\)/);
  expect(result.out).toContain("core=0 reader=1");
});

test("reading back a false law does not prove it", () => {
  const result = example(plain, { laws: "law false_claim:\n  {K.keep(0n) == 1n : Nat}" });
  expect(result.code, result.error).toBe(0);
  expect(result.out).toContain("CHECKED laws: core=1 reader=0");
  expect(result.out).toContain("unproved laws allowed. No proof claimed.");
  expect(result.out).toContain("Rattle machine-code proof: not run.");
});

test("refuses different bytes even when both files decode to the same text", () => {
  const result = example(plain, {
    laws: "# \uFFFD\nlaw identity:\n  {K.keep(0n) == 0n : Nat}",
    change(dir) {
      const path = join(dir, "crate/src/laws.rt");
      const bytes = readFileSync(path);
      const i = bytes.indexOf(Buffer.from("\uFFFD"));
      expect(i).not.toBe(-1);
      const different = Buffer.concat([bytes.subarray(0, i), Buffer.from([0xff]), bytes.subarray(i + 3)]);
      expect(different.toString("utf8")).toBe(bytes.toString("utf8"));
      writeFileSync(path, different);
    },
  });
  expect(result.code).toBe(1);
  expect(result.error).toContain("differs from emitted bytes: src/laws.rt");
  expect(result.out).toBe("");
});

for (const [name, change, reason] of [
  ["stale source", (dir: string) => writeFileSync(join(dir, "sample.bend"), plain + "# changed\n"), "differs from emitted bytes: bend2rattle.manifest.json"],
  ["changed target", (dir: string) => writeFileSync(join(dir, "crate/src/kernel.rt"), ""), "differs from emitted bytes: src/kernel.rt"],
  ["missing proof file", (dir: string) => unlinkSync(join(dir, "crate/roundtrip/Back.bend")), "missing in --check mode: roundtrip/Back.bend"],
] as const) {
  test(`withholds early read-back results for a ${name}`, () => {
    const result = example(plain, { change });
    expect(result.code).toBe(1);
    expect(result.error).toContain(reason);
    expect(result.out).toBe("");
  });
}

test("refuses a translation produced without read-back", () => {
  const result = example(plain, { unchecked: true });
  expect(result.code).toBe(1);
  expect(result.error).toContain("differs from emitted bytes: bend2rattle.manifest.json");
  expect(result.out).toBe("");
});

test("preserves Bend's reason when a translated function cannot be read back", () => {
  const result = example("import Base\n\ndef text(x: F32) -> String:\n  F32.show(x)\n", { unchecked: true });
  expect(result.code).toBe(1);
  expect(result.error).toContain("--read-back wrote nothing");
  expect(result.error).toContain("F32.show");
  expect(result.out).toBe("");
});
