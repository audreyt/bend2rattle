import { afterAll, expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkLawsCore } from "./laws.ts";

const engine = await compiler();
const scratch = mkdtempSync(join(tmpdir(), "laws-forms-"));
afterAll(() => rmSync(scratch, { recursive: true, force: true }));

interface Example {
  readonly kernel: string;
  readonly laws: string;
  readonly mutations: readonly (readonly [string, string, string])[];
}

// Use the real translator, then alter only the target contract. In particular,
// a different argument to a constant function can compute the same result.
function example(name: string, input: Example) {
  test(`core checks ${name} and refuses changed contracts without a reader retry`, async () => {
    const dir = mkdtempSync(join(scratch, "case-"));
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const crate = join(dir, "crate");
    writeFileSync(kernel, `import Base\n\n${input.kernel}\n`);
    writeFileSync(laws, `import Base\nimport ./kernel.bend as R\n\nlaw claim:\n${input.laws}\n`);
    const proc = Bun.spawn(["bun", resolve(import.meta.dir, "../../src/cli.ts"),
      "--structural", "--laws-module", "--allow-unproved-laws", "--crate-name", "forms",
      "--kernel", kernel, "--laws", laws, "--out", crate], { stdout: "ignore", stderr: "pipe" });
    const [exit, err] = await Promise.all([proc.exited, new Response(proc.stderr).text()]);
    expect(exit, err).toBe(0);

    const report = await roundtrip(engine, kernel, crate, { laws });
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.lawsCheckedBy, JSON.stringify(report.fallback)).toEqual({ claim: "core" });
    const path = join(crate, "src/laws.rt");
    const honest = readFileSync(path, "utf8");
    for (const [label, from, to] of input.mutations) {
      expect(honest, label).toContain(from);
      writeFileSync(path, honest.replace(from, to));
      const bad = await checkLawsCore(engine, kernel, laws, crate);
      expect(bad.checked, label).toEqual([]);
      expect(bad.fallback, label).toEqual([]);
      expect(bad.errors, label).toEqual([
        { name: "claim", reason: expect.stringMatching(/Location:\s+(from|to)_rattle_claim\b/) },
      ]);
    }
  }, 60_000);
}

example("different lists and options in the fields of one argument", {
  kernel: `type Inputs is Data:
  Both{a: List<&2, Maybe<&2, Nat>>, b: List<&2, Maybe<&2, Bool>>}

def accept(x: Inputs) -> Bool:
  True{}`,
  laws: `  for +n: Nat
  for +bs: List<&2, Maybe<&2, Bool>>
  {R.accept(R.Both{[Some{n}, None{}], Some{False{}} <> None{} <> bs}) == R.accept(R.Both{[], Nil{}}) : Bool}`,
  mutations: [
    ["other payload under Some", "SomeBool false", "SomeBool true"],
    ["wrong empty list instance", "NilMaybeNat NilMaybeBool", "NilMaybeBool NilMaybeNat"],
  ],
});
