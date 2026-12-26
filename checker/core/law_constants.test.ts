import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";

test("strict law transport expands imported constants without identifying equal-valued declarations", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-constants-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const crate = join(dir, "crate");
    writeFileSync(kernel, "import Base\n\ndef slot() -> Nat:\n  1n\n");
    writeFileSync(join(dir, "constants.bend"), "import Base\n\ndef one() -> Nat:\n  1n\n\ndef same() -> Nat:\n  Nat.add(one(), 0n)\n\ndef id(x: Nat) -> Nat:\n  x\n");
    const header = "import Base\nimport ./kernel.bend as K\nimport ./constants.bend as C\n\n";
    writeFileSync(laws, header + "law first:\n  {K.slot() == C.one() : Nat}\n\nlaw second:\n  {K.slot() == C.same() : Nat}\n");
    const emit = (path: string) => Bun.spawnSync([process.execPath, resolve(import.meta.dir, "../../src/cli.ts"),
      "--structural", "--laws-module", "--allow-unproved-laws", "--require-core", "--read-back",
      "--kernel", kernel, "--laws", laws, "--out", path], { stdout: "pipe", stderr: "pipe" });
    const result = emit(crate);
    expect(result.exitCode, result.stderr.toString()).toBe(0);
    const engine = await compiler();
    const check = () => roundtrip(engine, kernel, crate, { laws });
    expect((await check()).lawsCheckedBy).toEqual({ first: "core", second: "core" });
    const path = join(crate, "src/laws.rt");
    const text = readFileSync(path, "utf8");
    expect(text).toContain("slot ≡ constants_one");
    writeFileSync(path, text.replace("slot ≡ constants_one", "slot ≡ constants_same"));
    expect((await check()).unread.map(p => p.name)).toContain("law first");

    writeFileSync(laws, header + "law parameterized:\n  {K.slot() == C.id(1n) : Nat}\n");
    const strict = join(dir, "strict");
    const accepted = emit(strict);
    expect(accepted.exitCode, accepted.stderr.toString()).toBe(0);
    const parameterized = join(strict, "src/laws.rt");
    const emitted = readFileSync(parameterized, "utf8");
    expect(emitted).toContain("constants_id 1");
    writeFileSync(parameterized, emitted.replace("constants_id 1", "1"));
    const changed = await roundtrip(engine, kernel, strict, { laws });
    expect(changed.unread.map(p => p.name)).toContain("law parameterized");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 60_000);
