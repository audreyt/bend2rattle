// not Bend: b2r's CLI and mutation harness. Bend checks both laws against the emitted equations.
import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkEffectsCore } from "./effects_core.ts";

const laws = `
law projected_successor:
  for +n: Nat
  {run(d_probe(), "probe", [Ok{Num{}, n}]) == Ok{Num{}, 1n+n} : Val}
def projected_successor(n):
  mean_probe(n)

law projected_guard:
  for +n: Nat
  {run(d_probe_fits(), "probe_fits", [Ok{Num{}, n}]) == Ok{Boo{}, B.fits_u64(Nat.add(n, 1n))} : Val}
def projected_guard(n):
  mean_probe_fits(n)
`;

const kernel = `import Base

def F() -> Type:
  Nat -> Nat
type Wrap is Type:
  Wrap{f: F()}
def make() -> Wrap:
  Wrap{x => 1n+x}
def get(w: Wrap) -> F():
  Wrap{f} = w
  f
def probe(n: Nat) -> Nat:
  get(make())(n)
`;

test("stored function result alias: the projected closure and its guard both use the closed factory", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-stored-alias-"));
  try {
    const input = join(root, "kernel.bend");
    const crate = join(root, "crate");
    writeFileSync(input, kernel);
    const emitted = Bun.spawnSync([process.execPath, resolve(import.meta.dir, "../../src/cli.ts"),
      "--structural", "--read-back", "--require-core", "--kernel", input, "--out", crate,
      "--crate-name", "stored_alias"], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 20_000 });
    expect(emitted.exitCode, emitted.stderr.toString()).toBe(0);
    const log = emitted.stdout.toString();
    expect(log).toContain("CHECKED make: core");
    expect(log).toContain("CHECKED probe: core");
    expect(log).toContain("core=2 reader=0 outside=0 unread=0");

    const engine = await compiler();
    const work = join(crate, "roundtrip");
    const back = readFileSync(join(work, "Back.bend"), "utf8");
    for (const name of ["mirror_call_make", "mean_make", "mean_apply_FnNatToNat",
      "mean_apply_FnNatToNat_fits", "mean_probe", "mean_probe_fits"]) {
      expect(back).toContain(`law ${name}:`);
    }
    const replay = join(work, "Projection.bend");
    writeFileSync(replay, back + laws);
    const source = new Source(engine, input);
    await source.checkFile(replay);

    // Even with the right equation, a missing nullary table case must fail the bridge.
    const missing = back.replace(/(def f_make\([^\n]+\n  match xs:\n    case Nil\{\}: )Ok\{[^\n]+/, "$1Bad{}");
    expect(missing).not.toBe(back);
    writeFileSync(replay, missing);
    await expect(source.checkFile(replay)).rejects.toThrow(/mirror_call_make/);

    const path = join(crate, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    // Keep the guard consistent with the wrong function: n=0 now gives 2, not 1.
    const wrong = spec.replaceAll(" + (1)", " + (2)");
    expect(wrong).not.toBe(spec);
    writeFileSync(path, wrong);
    const changed = await checkEffectsCore(engine, input, crate);
    expect(changed.errors.some(e => e.name === "make" && e.reason.includes("back_make"))).toBe(true);

    // The value is unchanged, but n=2^64-1 would now pass the overflow guard.
    const weak = spec.replace(/(\bltb \(\(\(\w+\) \+ )\(1\)/, "$1(0)");
    expect(weak).not.toBe(spec);
    writeFileSync(path, weak);
    const weakened = await checkEffectsCore(engine, input, crate);
    expect(weakened.errors.some(e => e.reason.includes("file_guards_ok"))).toBe(true);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 30_000);
