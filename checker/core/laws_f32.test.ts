import { expect, test } from "bun:test";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";

test("F32-to-Bool law read-back does not conflate kernel proof, law transport, or float equality", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-laws-f32-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const crate = join(dir, "crate");
    const strict = join(dir, "strict");
    const goal = "{K.gt_zero(x) == K.gt_zero(x) : Bool}";
    const sourceLaw = `import Base
import ./kernel.bend as K

law gt_zero_refl:
  for +x: F32
  ${goal}
`;
    writeFileSync(kernel, "import Base\n\ndef gt_zero(x: F32) -> Bool:\n  F32.is_gt(x, 0.0)\n");
    writeFileSync(laws, sourceLaw);
    const argv = [
      process.execPath, resolve(import.meta.dir, "../../src/cli.ts"),
      "--structural", "--laws-module", "--allow-unproved-laws", "--read-back",
      "--crate-name", "float_law", "--kernel", kernel, "--laws", laws,
    ];
    const emit = (out: string, flags: readonly string[] = []) =>
      Bun.spawnSync([...argv, ...flags, "--out", out], { env: process.env, stdout: "pipe", stderr: "pipe" });

    const honest = emit(crate);
    expect(honest.exitCode, honest.stderr.toString()).toBe(0);
    expect(honest.stdout.toString()).toContain("CHECKED gt_zero: core");
    expect(honest.stdout.toString()).toContain("CHECKED laws: core=1 reader=0");

    writeFileSync(laws, sourceLaw + "\nlaw natural:\n  for +n: Nat\n  {n == n : Nat}\n");
    const coreOnly = emit(strict, ["--require-core"]);
    expect(coreOnly.exitCode, coreOnly.stderr.toString()).toBe(0);
    expect(coreOnly.stdout.toString()).toContain("CHECKED laws: core=2 reader=0");
    expect(existsSync(join(strict, "roundtrip/LawsCore.bend"))).toBe(true);
    writeFileSync(laws, sourceLaw);

    const engine = await compiler();
    const check = () => roundtrip(engine, kernel, crate, { laws });
    const rt = join(crate, "src/laws.rt");
    const spec = join(crate, "specs/Lib.antt");
    for (const [label, path, from, to, rejected] of [
      ["missing Float import", rt, "ghost { use RattleIeee.Float as b2r_float };\n", "", "law gt_zero_refl"],
      ["commented-out Float import", rt, "ghost { use RattleIeee.Float", "// ghost { use RattleIeee.Float", "law gt_zero_refl"],
      ["different binder type", rt, "x : b2r_float.Float", "x : Bool", "law gt_zero_refl"],
      ["different Bool term", rt, "gt_zero x ≡ gt_zero x", "gt_zero x ≡ false", "law gt_zero_refl"],
      ["extra premise", rt, "gt_zero x ≡ gt_zero x", "gt_zero x ≡ false → gt_zero x ≡ gt_zero x", "law gt_zero_refl"],
      ["missing spec import", spec, "use RattleIeee.Float as b2r_float\n", "", "law gt_zero_refl"],
      ["non-strict comparison", spec, "b2r_compare.lt", "b2r_compare.le", "gt_zero"],
      ["negative instead of positive zero", spec, "b2r_float.binary32 0", "b2r_float.binary32 2147483648", "gt_zero"],
    ] as const) {
      const original = readFileSync(path, "utf8");
      const changed = original.replace(from, to);
      expect(changed, label).not.toBe(original);
      writeFileSync(path, changed);
      const report = await check();
      expect(report.unread.map((p) => p.name), label).toContain(rejected);
      expect(rejected === "gt_zero" ? report.checkedBy?.gt_zero : report.lawsCheckedBy?.gt_zero_refl, label).toBeUndefined();
      writeFileSync(path, original);
    }

    // The same binder may not be used to treat target Float equality as
    // Bend F32 equality, even when the law's two operands are identical.
    writeFileSync(laws, sourceLaw.replace(goal, "{x == x : F32}"));
    const lawRt = readFileSync(rt, "utf8");
    expect(lawRt).toContain("gt_zero x ≡ gt_zero x");
    writeFileSync(rt, lawRt.replace("gt_zero x ≡ gt_zero x", "x ≡ x"));
    const equality = await check();
    expect(equality.outside).toEqual([{ name: "law gt_zero_refl", reason: expect.stringContaining("NaN") }]);
    expect(equality.lawsCheckedBy).toEqual({});

    writeFileSync(kernel, "import Base\n\ndef result(x: F32) -> Nat:\n  1n\n");
    writeFileSync(laws, sourceLaw.replace(goal, "{K.result(x) == K.result(x) : Nat}"));
    const unsupported = join(dir, "unsupported");
    const refused = emit(unsupported, ["--require-core"]);
    expect(refused.exitCode).toBe(1);
    expect(refused.stderr.toString()).toContain("law gt_zero_refl: reader");
    expect(existsSync(unsupported)).toBe(false);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 60_000);

// From Pocket Polis, core/chance. The core has no meaning for an F32 operation that the law names itself.
test("a law that names an F32 operation goes to the reader, which still refuses a changed statement", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-laws-f32-direct-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const crate = join(dir, "crate");
    writeFileSync(kernel, "import Base\n\ndef matches(dealt: F32, real: F32) -> Bool:\n  Bool.not(F32.is_lt(dealt, real))\n");
    writeFileSync(laws, `import Base
import ./kernel.bend as K

law a_tie_counts:
  for +dealt: F32
  for +real: F32
  {K.matches(dealt, real) == Bool.not(F32.is_lt(dealt, real)) : Bool}

law natural:
  for +n: Nat
  {n == n : Nat}
`);
    const emit = (out: string, ...flags: string[]) => Bun.spawnSync([
      process.execPath, resolve(import.meta.dir, "../../src/cli.ts"),
      "--structural", "--laws-module", "--allow-unproved-laws", "--read-back", ...flags,
      "--crate-name", "float_direct", "--kernel", kernel, "--laws", laws, "--out", out,
    ], { env: process.env, stdout: "pipe", stderr: "pipe" });

    const honest = emit(crate);
    expect(honest.exitCode, honest.stderr.toString()).toBe(0);
    expect(honest.stdout.toString()).toContain("CHECKED laws: core=1 reader=1");

    const strict = emit(join(dir, "strict"), "--require-core");
    expect(strict.exitCode).toBe(1);
    expect(strict.stderr.toString()).toContain("law a_tie_counts: F32 operation F32.is_lt in a law");

    const rt = join(crate, "src/laws.rt");
    const original = readFileSync(rt, "utf8");
    const changed = original.replace("b2r_compare.lt dealt real", "b2r_compare.lt real dealt");
    expect(changed).not.toBe(original);
    writeFileSync(rt, changed);
    const report = await roundtrip(await compiler(), kernel, crate, { laws });
    expect(report.unread.map((p) => p.name)).toEqual(["law a_tie_counts"]);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 60_000);
