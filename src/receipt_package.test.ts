import { expect, onTestFinished, test } from "bun:test";
import { existsSync, mkdtempSync, readdirSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import type { Receipt } from "./receipt.ts";

function command(cmd: string[], cwd: string): string {
  const p = Bun.spawnSync(cmd, { cwd, env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 12_000 });
  expect(p.exitCode, `${cmd.join(" ")}\n${p.stderr}`).toBe(0);
  return p.stdout.toString();
}

test("the packed b2r bin compares an external crate without scripts, examples or runtime dependencies", () => {
  const root = resolve(import.meta.dir, "..");
  const dir = mkdtempSync(join(tmpdir(), "receipt-package-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  command([process.execPath, "pm", "pack", "--destination", dir], root);
  const archive = readdirSync(dir).find(name => name.endsWith(".tgz"));
  if (!archive) throw new Error("Missing package tarball");
  command(["tar", "-xzf", archive], dir);
  const pkg = join(dir, "package");
  const manifest = JSON.parse(readFileSync(join(pkg, "package.json"), "utf8"));
  for (const name of ["scripts", "examples", "docs", "node_modules"]) expect(existsSync(join(pkg, name))).toBe(false);
  expect(manifest.dependencies ?? {}).toEqual({});
  const bin = join(pkg, manifest.bin.b2r);
  const out = join(dir, "external");
  const transfer = join(root, "examples/transfer");
  const args = ["--kernel", join(transfer, "kernel.bend"), "--laws-module", "--laws", join(transfer, "LAWS.bend"),
    "--proof", join(transfer, "PROOF.bend"), "--out", out];
  command([process.execPath, bin, "--structural", "--read-back", ...args], dir);
  writeFileSync(join(out, "my-notes"), "not a generated file\n");
  const stdout = command([process.execPath, bin, "receipt", "--json", "--require-core", ...args], dir);
  const receipt: Receipt = JSON.parse(stdout);
  expect(receipt.format).toBe("bend2rattle-receipt-v1");
  expect(receipt.requireCore).toBe(true);
  expect(receipt.readBack.checkedBy).toEqual({ transfer: "core", sum: "core" });
  expect(receipt.readBack.lawsCheckedBy).toEqual({ transfer_keeps_total: "core" });
  expect(receipt.sourceProof).toEqual({ status: "checked-proof-file", laws: join(transfer, "LAWS.bend"),
    proof: join(transfer, "PROOF.bend"), allowUnprovedLaws: false });
  expect(receipt.translation.bendInputs).toEqual(Object.fromEntries(["kernel.bend", "LAWS.bend", "PROOF.bend"].map(
    name => [name, new Bun.CryptoHasher("sha256").update(readFileSync(join(transfer, name))).digest("hex")],
  )));
  const expected = new Bun.Glob("**/*").scanSync({ cwd: out, onlyFiles: true });
  expect([...receipt.translation.files].sort()).toEqual([...expected].filter(name => name !== "my-notes").sort());
  expect(readFileSync(join(out, "my-notes"), "utf8")).toBe("not a generated file\n");

  // A non-read-back command must not load either proof engine or the stack launcher.
  for (const name of ["book.ts", "roundtrip.ts", "stack.ts"]) renameSync(join(pkg, "checker", name), join(dir, name));
  expect(command([process.execPath, bin, "--version"], dir).trim()).toBe(manifest.version);
}, 60_000);
