import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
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
