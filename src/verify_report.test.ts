import { expect, test } from "bun:test";
import { createHash } from "node:crypto";
import { mkdtempDisposableSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import type { ProveResult } from "./prove.ts";
import { captureOutput } from "./verify_report_inputs.ts";
import { classifyFailure, normalizeReadBack, requireProof, VerifyFailure } from "./verify_report_refusal.ts";

test("AnTT proof refusal retains false-law and named-client outcomes and the trust boundary", () => {
  const proof: ProveResult = {
    exitCode: 1, dir: "crate", crateName: "rule", note: "", elapsedSec: 0,
    spec: { ok: true, declarations: 3, verdict: "accepted" },
    source: { checkedSpec: true, checkedLaws: false, summary: "Law was not confirmed." },
    trust: { nativeExtensions: ["nat"], nativeUsed: ["Nat"], cacheUsed: false, axioms: [], holes: 0 },
    laws: [{ name: "keep", declName: "law-keep", status: "refuted", detail: "A closed instance is false." }],
    theorems: [{
      file: "Client.antt", name: "keepOne", declName: "keepOne", status: "unproved",
      detail: "The expression does not have the declared type.",
      diagnostic: { kind: "declaration-rejected", anttKind: "TypeMismatch" },
    }],
  };
  const readBack = normalizeReadBack({ functions: 1, equations: 1, confirmed: 1, laws: 1,
    unread: [], outside: [], lawsCheckedBy: { keep: "core" } });
  try {
    requireProof(readBack, proof);
  } catch (error) {
    if (!(error instanceof VerifyFailure)) throw error;
    expect(JSON.parse(JSON.stringify(error.diagnostic()))).toMatchObject({
      stage: "antt", kind: "antt-declaration-failed",
      antt: {
        exitCode: 1, source: { checkedSpec: true, checkedLaws: false },
        trust: { cacheUsed: false, axioms: [], holes: 0, nativeExtensions: ["nat"] },
        laws: [{ name: "keep", status: "refuted", reason: "A closed instance is false." }],
        theorems: [{ file: "Client.antt", declName: "keepOne", status: "unproved",
          diagnostic: { kind: "declaration-rejected", anttKind: "TypeMismatch" } }],
      },
    });
    return;
  }
  throw new Error("A failed AnTT proof was accepted.");
});

test.each([
  ["comparison", "comparison-mismatch"],
  ["mutations", "mutation-witness-mismatch"],
] as const)("a %s diagnostic routes typed mismatch values without parsing the message", (stage, kind) => {
  const result = { fn: "decide", args: ["word", 1], expected: true, native: false, rust: true, wasm: true };
  const error = Object.assign(new Error("Arbitrary display wording."), { caseNumber: 2, result });
  const diagnostic = classifyFailure(stage, error).diagnostic();
  expect(diagnostic).toMatchObject({ stage, kind, caseNumber: 2, result });
});

test("output hashes bind the emitted bytes even if later output has the same filename", () => {
  using dir = mkdtempDisposableSync(join(tmpdir(), "b2r-report-"));
  const path = join(dir.path, "Lib.antt");
  const source = "proof bytes\n";
  writeFileSync(path, source);
  const output = captureOutput(dir.path);
  const files = output.check(["Lib.antt"], false);
  expect(files).toEqual({ "Lib.antt": createHash("sha256").update(source).digest("hex") });
  writeFileSync(path, "other bytes\n");
  expect(() => output.check(["Lib.antt"], false)).toThrow(VerifyFailure);
});

test("a binary32 mismatch preserves the sign of zero on the refusal wire", () => {
  const negative = { f32: "0x80000000" };
  const result = {
    fn: "keep", args: [negative], argTypes: ["F32"], resultType: "F32",
    expected: negative, native: negative, rust: negative, wasm: { f32: "0x00000000" },
  };
  const error = Object.assign(new Error("changed"), { caseNumber: 3, result });
  const wire = JSON.parse(JSON.stringify(classifyFailure("comparison", error).diagnostic()));
  expect(wire).toMatchObject({ kind: "comparison-mismatch", caseNumber: 3, result });
});
