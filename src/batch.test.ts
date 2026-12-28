import { expect, test } from "bun:test";
import { existsSync, mkdtempDisposableSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { batch } from "./batch.ts";

test("a nested output in a later batch row cannot start the first writer", async () => {
  using dir = mkdtempDisposableSync(join(tmpdir(), "b2r-overlap-"));
  const plan = join(dir.path, "plan.json");
  const target = join(dir.path, "out");
  const kernel = join(import.meta.dir, "../examples/transfer/kernel.bend");
  writeFileSync(plan, JSON.stringify([target, join(target, "src")].map(out => ["--kernel", kernel, "--out", out])));
  await expect(batch(plan)).rejects.toThrow(/Overlapping/);
  expect(existsSync(target)).toBe(false);
});

test("parallel law translations retain the input order and each crate's own declarations", () => {
  using dir = mkdtempDisposableSync(join(tmpdir(), "b2r-batch-"));
  const plan = join(dir.path, "plan.json");
  const names = ["transfer", "lists"];
  writeFileSync(plan, JSON.stringify(names.map(name => {
    const path = join(import.meta.dir, "../examples", name);
    return ["--structural", "--kernel", join(path, "kernel.bend"), "--laws", join(path, "LAWS.bend"),
      "--allow-unproved-laws", "--laws-module", "--crate-name", name, "--out", join(dir.path, name)];
  })));
  const result = Bun.spawnSync([process.execPath, join(import.meta.dir, "cli.ts"), "batch", plan, "--workers", "2"], {
    env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000,
  });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  expect(result.stdout.toString().match(/crate=\w+/g)).toEqual(["crate=transfer", "crate=lists"]);
  for (const name of names) {
    const manifest = JSON.parse(readFileSync(join(dir.path, name, "bend2rattle.manifest.json"), "utf8"));
    expect(manifest.crate_name).toBe(name);
    expect(manifest.laws[0].name).toBe(name === "lists" ? "join_nothing" : "transfer_keeps_total");
  }
}, 35_000);
