// not Bend: exercise b2r verification cache identities and the CLI.
import { expect, test } from "bun:test";
import { appendFileSync, cpSync, mkdtempDisposableSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT } from "./antt_lock.ts";
import { fingerprint } from "./reuse.ts";
import { parseVerify } from "./verify_args.ts";
import type { AssuranceV1 } from "./verify_report.ts";

const cli = join(import.meta.dir, "cli.ts");
const hasAnTT = Boolean(resolveAnTT());

test.if(hasAnTT)("every proof input and semantic option participates in the cache identity", async () => {
  using scratch = mkdtempDisposableSync(join(tmpdir(), "b2r-hash-"));
  const dir = scratch.path;
  cpSync(join(import.meta.dir, "../examples/locked"), dir, { recursive: true });
  const path = (name: string) => join(dir, name);
  writeFileSync(path("mutations.json"), '{"format":"b2r-mutations-v1","mutations":[]}');
  const options = parseVerify([path("kernel.bend"), "--proof", "antt", "--clients", path("proofs"),
    "--compare", "native,wasm,rust", "--compare-harness", path("probe.bend"), "--mutations", dir]);
  const first = await fingerprint(options);
  for (const file of ["kernel.bend", "LAWS.bend", "PROOF.bend", "proofs/clients.json", "proofs/debt.antt",
    "probe.bend", "cases.json", "mutations.json"]) {
    const bytes = readFileSync(path(file));
    appendFileSync(path(file), "\n");
    expect(await fingerprint(options), file).not.toBe(first);
    writeFileSync(path(file), bytes);
  }
  if (Bun.which(process.env.B2R_PYTHON ?? "python3")) {
    expect(await fingerprint({ ...options, python: true })).not.toBe(first);
  }
  expect(await fingerprint({ ...options, requireCore: true })).not.toBe(first);
  expect(await fingerprint({ ...options, crateName: "other" })).not.toBe(first);
  expect(await fingerprint(options)).toBe(first);
}, 60_000);

test.if(hasAnTT)("only an explicit non-release run can return old evidence; a changed law fails", () => {
  using scratch = mkdtempDisposableSync(join(tmpdir(), "b2r-cache-"));
  const cwd = scratch.path;
  const cache = join(cwd, "cache");
  writeFileSync(join(cwd, "kernel.bend"), "import Base\n\ndef keep(n: Nat) -> Nat:\n  n\n");
  const laws = "import Base\nimport ./kernel.bend as K\n\nlaw keep_one:\n  {K.keep(1n) == 1n : Nat}\n";
  writeFileSync(join(cwd, "LAWS.bend"), laws);
  // The release workflow runs this test too, and there reuse is refused.
  const env = { ...process.env, B2R_RELEASE: "", GITHUB_REF: "", GITHUB_EVENT_NAME: "", GITHUB_WORKFLOW: "" };
  function run(...flags: string[]) {
    const child = Bun.spawnSync([process.execPath, cli, "verify", "kernel.bend", "--proof", "antt", ...flags], {
      env, cwd, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 60_000,
    });
    if (!child.success) throw new TypeError(child.stderr.toString());
    const report: AssuranceV1 = JSON.parse(child.stdout.toString());
    return report;
  }
  const first = run("--reuse", cache, "--workers", "1");
  expect(first.reuse).toBeUndefined();
  const { reuse, ...hit } = run("--reuse", cache, "--workers", "4");
  expect(reuse?.reused).toBe(true);
  expect(reuse?.verifiedAt).toMatch(/Z$/);
  expect(hit).toEqual(first);
  expect(run("--release", "--reuse", cache)).toEqual(first);
  env.GITHUB_WORKFLOW = "Release";
  expect(run("--reuse", cache)).toEqual(first);
  env.GITHUB_WORKFLOW = "";
  writeFileSync(join(cwd, "LAWS.bend"), laws.replace("== 1n", "== 2n"));
  expect(() => run("--reuse", cache)).toThrow(/antt-declaration-failed/);
}, 180_000);
