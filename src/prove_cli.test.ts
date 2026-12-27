import { expect, onTestFinished, test } from "bun:test";
import { copyFileSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT } from "./antt_lock.ts";
import { parseProveArgs, type ProveResult } from "./prove.ts";
import { parseVerify } from "./verify_args.ts";

const hasAnTT = Boolean(resolveAnTT());
const cli = join(import.meta.dir, "cli.ts");

function fixture() {
  const dir = mkdtempSync(join(tmpdir(), "prove-cli-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  mkdirSync(join(dir, "proofs"));
  for (const name of ["kernel.bend", "LAWS.bend", "proofs/clients.json", "proofs/one.antt"]) {
    copyFileSync(join(import.meta.dir, "../examples/one_story", name), join(dir, name));
  }
  const run = (...args: string[]) => Bun.spawnSync([process.execPath, cli, ...args], {
    cwd: dir, stdout: "pipe", stderr: "pipe", timeout: 30_000,
  });
  const source = ["--kernel", "kernel.bend", "--laws", "LAWS.bend"];
  const emit = run("--structural", "--laws-module", "--allow-unproved-laws", "--crate-name", "one_story",
    ...source, "--out", "crate");
  expect(emit.exitCode, emit.stderr.toString()).toBe(0);
  function prove(...args: string[]): ProveResult {
    const p = run("prove", "crate", ...source, "--json", ...args);
    const report: ProveResult = JSON.parse(p.stdout.toString());
    expect(p.exitCode, p.stderr.toString()).toBe(report.exitCode);
    return report;
  }
  return { dir, prove };
}

test.if(hasAnTT)("prove --clients binds the listed proof and audits the entire declaration inventory", () => {
  const { dir, prove } = fixture();
  const report = prove("--clients", "proofs");
  expect(report.exitCode, JSON.stringify(report)).toBe(0);
  expect(report.source.checkedLaws).toBe(true);
  expect(report.trust).toMatchObject({ cacheUsed: false, holes: 0, axioms: [] });
  expect(report.laws.find(row => row.name === "one_slot")?.status).toBe("proved");
  writeFileSync(join(dir, "proofs/clients.json"), JSON.stringify({
    format: "b2r-clients-v1", modules: [{ file: "one.antt", theorems: ["law-one_slot", "missing"] }],
    bindings: [{ file: "one.antt", theorem: "law-one_slot", law: "one_slot" }],
  }));
  const bad = prove("--clients", "proofs");
  expect(bad.exitCode).toBe(1);
  expect(bad.message).toContain("Missing client declarations");
}, 65_000);

test("prove refuses a second source of client declarations", () => {
  expect(() => parseProveArgs(["crate", "--clients", "proofs", "--proof", "extra.antt"])).toThrow(/mutually exclusive/);
});

test("skipping generated laws requires explicit probes and is never a verify option", () => {
  expect(() => parseProveArgs(["crate", "--only-theorems"])).toThrow(/requires --proof/);
  expect(() => parseVerify(["kernel.bend", "--proof", "antt", "--only-theorems"])).toThrow(/Unknown verify option/);
});

test.if(hasAnTT)("theorem-only checks skip generated proofs, not source freshness or empty probes", () => {
  const { dir, prove } = fixture();
  writeFileSync(join(dir, "crate/proofs/Lib.antt"), "invalid generated proof\n");
  const run = () => prove("--proof", "proofs/one.antt", "--only-theorems", "--no-cache");
  const report = run();
  expect(report.exitCode, JSON.stringify(report)).toBe(0);
  expect(report).toMatchObject({ lawsSkipped: true, laws: [], spec: { ok: true },
    source: { checkedSpec: true, checkedLaws: false },
    theorems: [{ file: "one.antt", declName: "law-one_slot", status: "proved" }] });
  expect(prove("--proof", "proofs/one.antt").exitCode).not.toBe(0);
  writeFileSync(join(dir, "proofs/one.antt"), "-- no probe\n");
  expect(run().exitCode).toBe(1);
  writeFileSync(join(dir, "LAWS.bend"), "import Base\nimport ./kernel.bend as K\n");
  expect(run().message).toContain("stale specification");
}, 95_000);
