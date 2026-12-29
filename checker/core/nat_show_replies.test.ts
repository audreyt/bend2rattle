// not Bend: b2r's integration harness translates a kernel and replays mutated Bend obligations.
import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { emitWholeFileProofs, parseSpecFile } from "./spec_common.ts";

const engine = await compiler();
const program = `import Base

def probe(name: String, +n: Nat) -> IO(Nat):
  do IO<Nat>:
    IO.print(name)
    t : Nat <- IO.now()
    u : Nat <- IO.now()
    IO.print_err(Nat.show(n))
    IO.pure(Nat, Nat.add(Nat.mul(t, 10n), Nat.add(u, n)))
`;

test("two Nat replies survive printing the original Nat in decimal", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-nat-show-"));
  try {
    const kernel = join(root, "probe.bend");
    const out = join(root, "crate");
    writeFileSync(kernel, program);
    const cli = Bun.spawnSync([process.execPath, "src/cli.ts", "--structural", "--kernel", kernel, "--out", out],
      { cwd: resolve(import.meta.dir, "../.."), stdin: "ignore", stdout: "pipe", stderr: "pipe" });
    expect(cli.exitCode, cli.stderr.toString()).toBe(0);
    const result = await roundtrip(engine, kernel, out);
    expect(result.unread).toEqual([]);
    expect(result.outside).toEqual([]);
    expect(result.fallback ?? []).toEqual([]);
    expect(result.checkedBy).toEqual({
      probe: "core", Nat_show_put: "core", Nat_show_go: "core", Nat_show_fin: "core", Nat_show: "core",
    });
    expect([result.functions, result.equations, result.confirmed]).toEqual([5, 9, 9]);

    const work = join(out, "roundtrip");
    const proof = readFileSync(join(work, "Back.bend"), "utf8");
    for (const law of ["show_tail", "mean_Nat_show_put", "mean_Nat_show_go", "mean_Nat_show_fin", "mean_Nat_show",
      "mean_probe", "mean_resume_AfterNatInNat_fits", "mean_resume_AfterUnitInNat_fits"]) {
      expect(proof).toContain(`law ${law}:`);
    }
    const path = join(out, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    // With n=42, t=2, u=7 both print "42", but the results are 69 and 114.
    const swap = spec.replace(/(AfterUnitInNat0 \(n\) )\((\w+)\) \(b2r_answer\)/, "$1(b2r_answer) ($2)");
    const wrongText = spec.replace("Nat_show (n)", "Nat_show (b2r_answer)");
    const wrongDigit = spec.replaceAll("(48) +", "(49) +");
    // Keep the let body and both branches intact; change only the input
    // to put in go and its guard. The tens digit of 99 becomes zero.
    const wrongRemainder = spec.replace(/^Nat_show_go(?:_fits)? \(suc .*$/gm,
      row => row.replaceAll("(n) % (10)", "(n) % (9)"));

    // Replay after discovery, replacing the actual d_* trees, spec() and
    // exact printer obligations together. No hint or stale text can reject
    // the swap for us, and a timeout is not a failure of the named law.
    const refs = new Set([...proof.matchAll(/^def d_(\w+)\(\) -> List<&2, Eq>:/gm)].map(m => m[1]!));
    const whole = (text: string) => emitWholeFileProofs(parseSpecFile(text), text, refs).join("\n");
    const original = whole(spec);
    expect(proof).toContain(original);
    for (const [name, text, failure] of [
      ["Swap", swap, /\bmean_probe\b/],
      ["Digit", wrongDigit, /\bmean_Nat_show_put\b/],
      ["Remainder", wrongRemainder, /\bmean_Nat_show_go\b/],
    ] as const) {
      expect(text, name).not.toBe(spec);
      const bad = join(work, `${name}.bend`);
      writeFileSync(bad, proof.replace(original, () => whole(text)));
      await expect(new Source(engine, kernel).checkFile(bad)).rejects.toThrow(failure);
    }
    for (const text of [swap, wrongText]) {
      expect(text).not.toBe(spec);
      writeFileSync(path, text);
      const bad = await checkEffectsCore(engine, kernel, out, { deferWholeFile: true });
      expect(bad.checked).toEqual([]);
      expect(bad.fallback).toEqual([]);
      expect(bad.errors).toContainEqual(expect.objectContaining({
        name: "probe", reason: expect.stringMatching(/^Bend rejected back_probe_1(?:_reply)*:/),
      }));
    }
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 30_000);
