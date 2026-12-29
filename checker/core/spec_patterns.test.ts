// not Bend: b2r's TypeScript harness runs the independent checker on real crates.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";

const scan = `import Base

type State is Data:
  Take{}
  Skip{cost: Nat}

type Row is Data:
  Row{active: Bool, state: State}

def scan(xs: List<&2, Row>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{Row{active, state}, tail}:
      match active:
        case False{}: scan(tail)
        case True{}:
          match state:
            case Take{}: True{}
            case Skip{_}: scan(tail)
`;

function emit(source: string, flags: readonly string[]) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-scan-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "kernel.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, source);
  const result = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural", ...flags,
    "--kernel", kernel, "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 12_000 });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  return { dir, crate, stdout: result.stdout.toString() };
}

const directOp = `import Base

def probe(x: IO.OP<Nat>) -> IO.OP<Nat>:
  x
`;
const emitZero = directOp.replace("\n  x\n", "\n  Emit{0n}\n");

test("direct IO.OP identity gets a whole-file core proof", () => {
  const { stdout } = emit(directOp, ["--read-back", "--require-core"]);
  expect(stdout).toContain("ROUNDTRIP functions=1 equations=1 confirmed=1 core=1 reader=0 outside=0 unread=0");
});

test("direct IO.OP identity rejects a translation that always emits zero", async () => {
  const { dir, crate } = emit(emitZero, []);
  const original = join(dir, "original.bend");
  writeFileSync(original, directOp);
  const report = await roundtrip(await compiler(), original, crate);
  expect(report.unread).toContainEqual({ name: "probe", reason: expect.stringMatching(/Bend rejected back_probe_1:/) });
  expect(report.confirmed).toBe(0);
});

test("direct IO.OP nonidentity remains outside the identity proof", async () => {
  const { dir, crate } = emit(emitZero, []);
  const report = await roundtrip(await compiler(), join(dir, "kernel.bend"), crate);
  expect(report.unread).toEqual([]);
  expect(report.checkedBy).toEqual({ probe: "reader" });
  expect(report.fallback).toContainEqual({ name: "probe", reason: "direct IO.OP param in probe" });
});

const longestPath = join(import.meta.dir, "../../examples/proof-names/kernel.bend");
const longest = readFileSync(longestPath, "utf8");
// enc_Text already worked before the fix; keep it as a positive control.
for (const binder of ["run", "trans", "d_longest", "enc_Text"]) {
  test(`strict core keeps the carried ${binder} distinct from the proof helper`, () => {
    const { stdout } = emit(longest.replaceAll("run", binder), ["--read-back", "--require-core"]);
    expect(stdout).toContain("ROUNDTRIP functions=1 equations=2 confirmed=2 core=1 reader=0 outside=0 unread=0");
  });
}

for (const [original, changed, equation] of [
  ["\n      run\n", "\n      Bool.not(run)\n", 1],
  ["longest(t, Bool.not(run))", "longest(t, run)", 2],
] as const) {
  test(`rejects a changed answer in longest equation ${equation} despite helper shadowing`, async () => {
    const { crate } = emit(longest.replace(original, changed), []);
    const report = await roundtrip(await compiler(), longestPath, crate);
    expect(report.unread).toContainEqual({
      name: "longest", reason: expect.stringContaining(`Bend rejected back_longest_${equation}:`),
    });
    expect(report.confirmed).toBe(0);
  });
}

test("strict core proves all four scan equations even when inactive rows leave state unknown", () => {
  const { stdout } = emit(scan, ["--read-back", "--require-core"]);
  expect(stdout).toContain("ROUNDTRIP functions=1 equations=4 confirmed=4 core=1 reader=0 outside=0 unread=0");
});

test("core resolves the trailing field before the constructor tag and earlier Boolean fields", () => {
  const source = `import Base

type State is Data:
  Take{cost: Nat}
  Skip{seen: Bool, cost: Nat}

type Row is Data:
  Row{active: Bool, valid: Bool, state: State}

def scan(xs: List<&2, Row>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{Row{active, valid, state}, tail}:
      match active:
        case False{}: scan(tail)
        case True{}:
          match valid:
            case False{}: False{}
            case True{}:
              match state:
                case Take{0n}: True{}
                case Take{1n+_}: False{}
                case Skip{_, _}: scan(tail)
`;
  const { stdout } = emit(source, ["--read-back", "--require-core"]);
  expect(stdout).toContain("ROUNDTRIP functions=1 equations=6 confirmed=6 core=1 reader=0 outside=0 unread=0");
});

const indexedScan = scan.slice(0, scan.indexOf("def scan(")) + `def scan(xs: List<&2, Row>, left: Nat, index: Nat) -> Nat:
  match xs:
    case Nil{}: index
    case Con{Row{active, state}, tail}:
      match active:
        case False{}: scan(tail, left, 1n+index)
        case True{}:
          match state:
            case Take{}: index
            case Skip{_}:
              match left:
                case 0n: index
                case 1n+less: scan(tail, less, 1n+index)
`;

const literalField = `import Base

type Item is Data:
  End{}
  Code{code: U32}
def probe(it: Item) -> Nat:
  match it:
    case End{}: 0n
    case Code{2}: 7n
    case Code{k}: U32.to_nat(k)
`;

// For every k, probe(Code{k}) returns 7 at 2 and the widened field otherwise.
// End, the exact hit and all 32 first-difference classes (including 2 + 2^31).
test("strict core proves the literal constructor field and its entire Nat default", () => {
  const { stdout } = emit(literalField, ["--read-back", "--require-core"]);
  expect(stdout).toContain("ROUNDTRIP functions=1 equations=34 confirmed=34 core=1 reader=0 outside=0 unread=0");
});

for (const [originalArm, wrongArm] of [["7n", "8n"], ["U32.to_nat(k)", "0n"]] as const) {
  test(`literal constructor field rejects translating ${originalArm} as ${wrongArm}`, async () => {
    const changed = literalField.replace(originalArm, wrongArm);
    expect(changed).not.toBe(literalField);
    const { dir, crate } = emit(changed, []);
    const original = join(dir, "original.bend");
    writeFileSync(original, literalField);
    const report = await roundtrip(await compiler(), original, crate);
    expect(report.unread).toContainEqual({ name: "probe", reason: expect.stringMatching(/Bend rejected literal case/) });
    expect(report.confirmed).toBe(0);
  });
}

test("literal constructor field rejects dropping the key differing only at bit 31", async () => {
  const { dir, crate } = emit(literalField, []);
  const original = join(dir, "original.bend");
  writeFileSync(original, literalField.replace("    case Code{k}", "    case Code{2147483650}: 9n\n    case Code{k}"));
  const report = await roundtrip(await compiler(), original, crate);
  expect(report.unread).toContainEqual({ name: "probe", reason: expect.stringMatching(/Bend rejected literal case/) });
  expect(report.unread[0]?.reason).toMatch(/Bend rejected literal case 3:.*expected : 9n.*observed : 256n/s);
  expect(report.confirmed).toBe(0);
});

test("splitting a carried Nat leaves it intact while the index advances", () => {
  const { stdout } = emit(indexedScan, ["--read-back", "--require-core"]);
  expect(stdout).toContain("ROUNDTRIP functions=1 equations=5 confirmed=5 core=1 reader=0");
});

for (const wrong of ["1n+left, 1n+index", "left, index"]) {
  test(`indexed scan rejects the wrong recursive arguments: ${wrong}`, async () => {
    const { dir, crate } = emit(indexedScan.replace("left, 1n+index", wrong), []);
    const original = join(dir, "original.bend");
    writeFileSync(original, indexedScan);
    const report = await roundtrip(await compiler(), original, crate);
    expect(report.unread.some(row => row.name === "scan")).toBe(true);
    expect(report.confirmed).toBe(0);
  });
}

for (const [branch, result] of [
  ["False{}", "scan(tail)"],
  ["Take{}", "True{}"],
  ["Skip{_}", "scan(tail)"],
] as const) {
  test(`read-back rejects a changed scan result for ${branch}`, async () => {
    // Translate a different program so the candidate is well formed, including its contracts.
    const changed = scan.replace(`case ${branch}: ${result}`, `case ${branch}: ${result === "True{}" ? "False{}" : "True{}"}`);
    const { dir, crate } = emit(changed, []);
    const original = join(dir, "original.bend");
    writeFileSync(original, scan);
    const report = await roundtrip(await compiler(), original, crate);
    expect(report.unread).toContainEqual({ name: "scan", reason: expect.stringMatching(/Bend rejected back_scan_/) });
    expect(report.confirmed).toBe(0);
  });
}
