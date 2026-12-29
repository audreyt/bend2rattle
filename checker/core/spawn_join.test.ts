// not Bend: b2r's Bun harness generates a real crate and mutates the files Bend reads back.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { collectDatas, parseSpecFile } from "./spec_common.ts";

const engine = await compiler();
const source = `import Base

def publish(+pipe: Chan(Nat), payload: Nat) -> IO(Bool):
  do IO<Bool>:
    sent : Result<&1, &1, Nat, Unit> <- Chan.send(Nat, pipe, payload)
    IO.write("posted")
    IO.pure(Bool, True{})
def handoff(payload: Nat, pipe: Chan(Nat)) -> IO(Nat):
  +shared = pipe
  do IO<Nat>:
    IO.spawn(Bool, publish(shared, payload))
    IO.join(Nat, shared)
def run_job(payload: Nat) -> IO(Nat):
  do IO<Nat>:
    pipe : Chan(Nat) <- Chan.new(Nat, 1)
    handoff(payload, pipe)
`;

function fixture(text = source) {
  const root = mkdtempSync(join(tmpdir(), "b2r-spawn-join-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const crate = join(root, "crate");
  writeFileSync(kernel, text);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--kernel", kernel, "--crate-name", "handoff", "--out", crate],
  { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  const path = join(crate, "specs/Lib.antt");
  return { kernel, crate, path, spec: readFileSync(path, "utf8") };
}

const receive = /law mean_resume_AfterMaybeNatInNat_\w+:/;
test("the core checks the stored action and both replies to the join", async () => {
  const { kernel, crate } = fixture();
  const report = await roundtrip(engine, kernel, crate);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.fallback ?? []).toEqual([]);
  expect(report.equations).toBe(3);
  expect(report.confirmed).toBe(report.equations);
  expect(report.checkedBy).toEqual({ publish: "core", handoff: "core", run_job: "core" });
  const proof = readFileSync(join(crate, "roundtrip/Back.bend"), "utf8");
  expect(proof).toMatch(/law mean_start_IOBool_\w+:/);
  expect(proof).toContain("law guard_start_IOBool_fits_excludes_handle:");
  expect(proof).toMatch(receive);
  expect(proof).toContain("law channel_opaque:");
  expect([...proof.matchAll(/^law (join_close_\w+|mean_publish|mean_handoff|mean_run_job):/gm)].map(m => m[1]))
    .toEqual(expect.arrayContaining(["join_close_capture", "join_close_return", "mean_publish", "mean_handoff", "mean_run_job"]));
}, 30_000);

test("reject lost capture, forged close id, wrong halt text and lost reply", async () => {
  const { kernel, crate, path, spec } = fixture();
  const stored = collectDatas(parseSpecFile(spec)).find(d => d.name === "IOBool")?.ctors
    .find(c => c.fields.includes("ChanNat") && c.fields.includes("ℕ"));
  if (!stored) throw new Error("missing stored IO action");
  const capture = new RegExp(`\\b${stored.name} \\((\\w+)\\) \\((\\w+)\\)`);
  const lost = spec.replace(capture, stored.fields[0] === "ℕ" ? `${stored.name} (0) ($2)` : `${stored.name} ($1) (0)`);
  // Witnesses: send 7, close channel 7, receive None, receive Some{7n}.
  for (const [changed, branch] of [
    [lost, false],
    [spec.replace(/ChanCloseNatNat \(\w+\)/, "ChanCloseNatNat ((ChanNatHandle (0)))"), false],
    [spec.replace("SCon (73)", "SCon (74)"), true],
    [spec.replace(/(ChanCloseNatNat \(\w+\) \(\(AfterUnitInNat\d+) \(\w+\)/, "$1 (0)"), true],
  ] as const) {
    expect(changed).not.toBe(spec);
    writeFileSync(path, changed);
    const bad = await checkEffectsCore(engine, kernel, crate);
    expect(bad.checked).toEqual([]);
    expect(bad.errors.length).toBeGreaterThan(0);
    if (branch) expect(bad.errors[0]?.reason).toContain("mean_resume_AfterMaybeNatInNat_");
  }
}, 30_000);

test("a stored action cannot admit a host handle through the start guard", async () => {
  const { kernel, crate, path, spec } = fixture();
  const changed = spec.replace("IOBoolHandle b2r_unused ↦ false", "IOBoolHandle b2r_unused ↦ true");
  expect(changed).not.toBe(spec);
  writeFileSync(path, changed);
  const bad = await checkEffectsCore(engine, kernel, crate);
  expect(bad.checked).toEqual([]);
  expect(bad.fallback).toEqual([]);
  expect(bad.errors[0]?.reason).toContain("guard_start_IOBool_fits_excludes_handle");
}, 30_000);

test("even a discarded channel construction violates opacity", async () => {
  const { kernel, crate, path, spec } = fixture();
  const changed = spec.replace(/(SomeNat \w+ ↦ )/, "$1let fake = (ChanNatHandle (0)) in ");
  expect(changed).not.toBe(spec);
  writeFileSync(path, changed);
  const bad = await checkEffectsCore(engine, kernel, crate);
  expect(bad.checked).toEqual([]);
  expect(bad.errors[0]?.reason).toContain("channel_opaque");
}, 30_000);

test("a deep text alone does not relax the closure expansion limit", async () => {
  const { kernel, crate } = fixture(`import Base

def log_message(b: Bool) -> IO(Bool):
  do IO<Bool>:
    IO.write("a long message with no receive or join")
    IO.pure(Bool, b)
def launch(b: Bool) -> IO(Unit):
  IO.spawn(Bool, log_message(b))
`);
  const result = await checkEffectsCore(engine, kernel, crate, { deferWholeFile: true });
  expect(result.errors).toEqual([]);
  expect(result.checked).toEqual([]);
  expect(result.fallback).toContainEqual({ name: "launch", reason: "deeply nested closure expansion" });
}, 30_000);

test("a join payload still cannot flow to a discarded U32 exit code", async () => {
  const { kernel, crate, path, spec } = fixture();
  // Read the saved field after close: 2^32 cannot be an exit status.
  const changed = spec.replace(/(resume_AfterUnitInNat [^=\n]+ = [^\n]*?)\(EmitNat \((\w+)\)\)/,
    "$1(let discarded = (ExitNat ($2)) in (EmitNat ($2)))");
  expect(changed).not.toBe(spec);
  writeFileSync(path, changed);
  const bad = await checkEffectsCore(engine, kernel, crate);
  expect([bad.checked, bad.errors[0]?.reason]).toEqual([[], expect.stringContaining("file_ranges_ok")]);
}, 30_000);

test("the close callback must store the whole Nat, not just its low word", async () => {
  const { kernel, crate } = fixture();
  const path = join(crate, "src/kernel.rt");
  const rust = readFileSync(path, "utf8");
  const changed = rust.replace(/(AfterUnitInNat\d+)\(u64\),/, "$1(u32),");
  expect(changed).not.toBe(rust);
  writeFileSync(path, changed);
  const bad = await checkEffectsCore(engine, kernel, crate);
  expect([bad.checked, bad.errors[0]?.reason]).toEqual([[], expect.stringContaining("kernel_fits")]);
}, 30_000);
