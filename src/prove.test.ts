import { describe, expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { ANTT_LOCK_PATH, resolveAnTT } from "./antt_lock.ts";
import { runBend2Rattle } from "./cli.ts";
import { classifyDeclaration, computeTaintMap, type AnTTDeclReport, type AnTTReport } from "./prove_report.ts";

const REPO = resolve(import.meta.dir, "..");
const LOCK = join(REPO, "bend-compiler.lock.json");

function withTempDir<T>(fn: (dir: string) => Promise<T> | T): Promise<T> {
  const dir = mkdtempSync(join(tmpdir(), "b2r-prove-test-"));
  return Promise.resolve()
    .then(() => fn(dir))
    .finally(() => rmSync(dir, { recursive: true, force: true }));
}

async function runCli(args: string[]): Promise<{ code: number; stdout: string; stderr: string }> {
  const proc = Bun.spawn(["bun", "src/cli.ts", ...args], {
    cwd: REPO,
    env: process.env,
    stdout: "pipe",
    stderr: "pipe",
  });
  const [stdout, stderr, code] = await Promise.all([
    new Response(proc.stdout).text(),
    new Response(proc.stderr).text(),
    proc.exited,
  ]);
  return { code, stdout, stderr };
}

async function emitExample(
  dir: string,
  name: string,
  kernel: string,
  laws?: string,
  proof?: string,
): Promise<string> {
  const out = join(dir, name);
  await runBend2Rattle({
    compilerLock: LOCK,
    kernel,
    laws,
    proof,
    out,
    crateName: name,
    allowUnprovedLaws: Boolean(laws && !proof),
    check: false,
    structural: true,
    lawsModule: Boolean(laws),
  });
  return out;
}

describe("bend2rattle prove (standalone AnTT)", () => {
  const hasAnTT = Boolean(resolveAnTT(ANTT_LOCK_PATH));

  test("an unchecked or unconfirmed dependency prevents a theorem two calls away from passing", () => {
    const base: AnTTDeclReport = {
      name: "base", kind: "definition", status: "admitted", assumed: false, kernel_checked: true,
      clauses_unconfirmed: false, depends_on: [], depends_on_holes: [], depends_on_unadmitted: [], goals: [], errors: [],
    };
    const target = { ...base, name: "target", depends_on: ["M.middle"] };
    const check = (dependency: AnTTDeclReport) => {
      const report: AnTTReport = {
        verdict: "accepted", module: "M", stopped: null, holes: { declarations: 0, goals: 0 }, modules: [],
        trust: { assumed: [], clean: true, native_extensions: [], on_trust: [], on_trust_elsewhere: 0 },
        declarations: [target, { ...base, name: "middle", depends_on: ["base"] }, dependency],
      };
      return classifyDeclaration("target", report, target, computeTaintMap([report]), true);
    };
    expect(check(base).status).toBe("proved");
    expect(check({ ...base, kernel_checked: false })).toMatchObject({ status: "unproved", detail: "rests on base (not kernel-checked)" });
    expect(check({ ...base, clauses_unconfirmed: true })).toMatchObject({ status: "unproved", detail: "rests on base (clauses unconfirmed)" });
  });

  test("proves examples/transfer, examples/laws and examples/lists with exit 0 and plain disclaimer", async () => {
    if (!hasAnTT) return;
    await withTempDir(async (dir) => {
      const tr = await emitExample(
        dir,
        "transfer",
        join(REPO, "examples/transfer/kernel.bend"),
        join(REPO, "examples/transfer/LAWS.bend"),
        join(REPO, "examples/transfer/PROOF.bend"),
      );
      const res = await runCli(["prove", tr]);
      expect(res.code).toBe(0);
      expect(res.stdout).toContain("proved");
      expect(res.stdout).toContain("transfer_keeps_total");
      expect(res.stdout).toContain("native extensions=nat");
      expect(res.stdout).toContain("char and string off");
      expect(res.stdout).toContain("nothing about");
      expect(res.stdout).toContain("Rattle");

      const lists = await emitExample(
        dir,
        "lists",
        join(REPO, "examples/lists/kernel.bend"),
        join(REPO, "examples/lists/LAWS.bend"),
      );
      const lres = await runCli(["prove", lists, "--json"]);
      expect(lres.code).toBe(0);
      const report = JSON.parse(lres.stdout);
      expect(report.spec.ok).toBe(true);
      expect(report.laws.length).toBe(13);
      expect(report.laws.every((l: { status: string }) => l.status === "proved")).toBe(true);
      expect(report.trust.nativeExtensions).toEqual(["nat"]);
    });
  });

  test("refutes a false law with a counterexample and exits 1", async () => {
    if (!hasAnTT) return;
    await withTempDir(async (dir) => {
      const kernel = join(dir, "kernel.bend");
      const laws = join(dir, "LAWS.bend");
      writeFileSync(
        kernel,
        readFileSync(join(REPO, "examples/transfer/kernel.bend"), "utf8").replace(
          "Nat.is_le(amount, payer)",
          "True{}",
        ),
      );
      writeFileSync(laws, readFileSync(join(REPO, "examples/transfer/LAWS.bend"), "utf8"));
      const out = await emitExample(dir, "bad_transfer", kernel, laws);
      const res = await runCli(["prove", out]);
      expect(res.code).toBe(1);
      expect(res.stdout).toContain("refuted");
      expect(res.stdout).toContain("transfer_keeps_total");
      expect(res.stdout).not.toMatch(/proved\s+transfer_keeps_total/);
    });
  });

  // Each mutation starts from an unmodified crate and has its own test deadline.
  function rejectTransfer(label: string, check: (out: string, proofsPath: string, origProofs: string) => Promise<void>) {
    test.if(hasAnTT)(`never says proved for a law with ${label}`, () => withTempDir(async (dir) => {
      const out = await emitExample(
        dir,
        "transfer",
        join(REPO, "examples/transfer/kernel.bend"),
        join(REPO, "examples/transfer/LAWS.bend"),
        join(REPO, "examples/transfer/PROOF.bend"),
      );
      const proofsPath = join(out, "proofs/Lib.antt");
      const origProofs = readFileSync(proofsPath, "utf8");
      await check(out, proofsPath, origProofs);
    }));
  }

  rejectTransfer("a hole in the proof", async (out, proofsPath, origProofs) => {
    const holed = origProofs.replace(
      /law-transfer_keeps_total b2r_arg0 b2r_arg1 b2r_arg2 = .*/,
      "law-transfer_keeps_total b2r_arg0 b2r_arg1 b2r_arg2 = ?",
    );
    expect(holed).not.toBe(origProofs);
    writeFileSync(proofsPath, holed);
    const holeRes = await runCli(["prove", out, "--json"]);
    expect(holeRes.code).toBe(1);
    const holeJson = JSON.parse(holeRes.stdout);
    expect(holeJson.laws[0].status).not.toBe("proved");
    expect(holeJson.laws[0].detail).toContain("hole");
  });

  rejectTransfer("a transitive axiom", async (out, proofsPath, origProofs) => {
    const axiomed = origProofs
      .replace(
        "law-transfer_keeps_total :",
        [
          "axiom cheat : (amount payer payee : ℕ) → ((specs.sum ((specs.transfer (amount) (payer) (payee)))) ≡ ((payer) + (payee)))",
          "",
          "helper : (amount payer payee : ℕ) → ((specs.sum ((specs.transfer (amount) (payer) (payee)))) ≡ ((payer) + (payee)))",
          "helper a p q = cheat a p q",
          "",
          "law-transfer_keeps_total :",
        ].join("\n"),
      )
      .replace(
        /law-transfer_keeps_total b2r_arg0 b2r_arg1 b2r_arg2 = .*/,
        "law-transfer_keeps_total b2r_arg0 b2r_arg1 b2r_arg2 = helper b2r_arg0 b2r_arg1 b2r_arg2",
      );
    expect(axiomed).toContain("= helper b2r_arg0 b2r_arg1 b2r_arg2");
    writeFileSync(proofsPath, axiomed);
    const axRes = await runCli(["prove", out, "--json"]);
    expect(axRes.code).toBe(1);
    const axJson = JSON.parse(axRes.stdout);
    expect(axJson.laws[0].status).not.toBe("proved");
    expect(axJson.laws[0].detail).toContain("axiom");
  });

  rejectTransfer("a missing declaration listed by the manifest", async (out, proofsPath, origProofs) => {
    writeFileSync(
      proofsPath,
      origProofs.replace(/law-transfer_keeps_total[\s\S]*/, ""),
    );
    const missRes = await runCli(["prove", out, "--json"]);
    expect(missRes.code).toBe(1);
    const missJson = JSON.parse(missRes.stdout);
    expect(missJson.laws[0].name).toBe("transfer_keeps_total");
    expect(missJson.laws[0].status).toBe("unproved");
    expect(missJson.laws[0].detail).toContain("missing");
    expect(missJson.laws[0].diagnostic).toEqual({ kind: "missing-declaration" });
  });

  rejectTransfer("an axiom in specs/Lib.antt", async out => {
    const specPath = join(out, "specs/Lib.antt");
    const origSpec = readFileSync(specPath, "utf8");
    writeFileSync(specPath, origSpec + "\naxiom bad_spec_axiom : ℕ\n");
    const specAxRes = await runCli(["prove", out, "--json"]);
    expect(specAxRes.code).toBe(1);
    const specAxJson = JSON.parse(specAxRes.stdout);
    expect(specAxJson.spec.ok).toBe(false);
    expect(specAxJson.laws[0].status).not.toBe("proved");
  });

  test("reports not found (not refuted) when a true law lacks induction and avoids false cascades", async () => {
    if (!hasAnTT) return;
    await withTempDir(async (dir) => {
      const lists = await emitExample(
        dir,
        "lists",
        join(REPO, "examples/lists/kernel.bend"),
        join(REPO, "examples/lists/LAWS.bend"),
      );
      // Break ONLY law-count_join's proof (replace induction with bare grind so it is `not found`),
      // while leaving all later laws intact; later laws that don't need count_join must still prove.
      const proofsPath = join(lists, "proofs/Lib.antt");
      const orig = readFileSync(proofsPath, "utf8");
      const weakened = orig.replace(
        /law-count_join specs\.NilNat b2r_arg0 = .*\nlaw-count_join \(specs\.ConNat[^\n]*/,
        "law-count_join b2r_arg0 b2r_arg1 = grind",
      );
      expect(weakened).not.toBe(orig);
      writeFileSync(proofsPath, weakened);
      const res = await runCli(["prove", lists, "--json"]);
      expect(res.code).toBe(1);
      const rep = JSON.parse(res.stdout);
      const byName = new Map(rep.laws.map((l: { name: string; status: string }) => [l.name, l.status]));
      expect(byName.get("count_join")).toBe("not found");
      // Later laws like sort_sorted and times_sort must NOT be falsely skipped via DependsOnUnadmitted!
      expect(byName.get("sort_sorted")).toBe("proved");
      expect(byName.get("times_sort")).toBe("proved");
      expect(byName.get("mirror_twice")).toBe("proved");
    });
  });

  test("recovers past more than 8 failing laws in a cascade chain and still proves laws that depend on later admitted lemmas", async () => {
    if (!hasAnTT) return;
    await withTempDir(async (dir) => {
      const kernel = join(dir, "kernel.bend");
      const laws = join(dir, "LAWS.bend");
      writeFileSync(
        kernel,
        `import Base
def id_nat(x: Nat) -> Nat:
  x
`,
      );
      const lawDefs: string[] = ["import Base", "import ./kernel.bend as K"];
      for (let i = 1; i <= 10; i++) {
        // False laws fail quickly (refuted) to form a 10-deep cascade chain.
        lawDefs.push(`law bad_${i}:\n  for +x: Nat\n  {K.id_nat(x) == 1n+x : Nat}`);
      }
      // Two true laws after the 10 failing laws: good_helper and good_after.
      lawDefs.push(`law good_helper:\n  for +x: Nat\n  {K.id_nat(x) == x : Nat}`);
      lawDefs.push(`law good_after:\n  for +x: Nat\n  {K.id_nat(K.id_nat(x)) == x : Nat}`);
      writeFileSync(laws, lawDefs.join("\n\n") + "\n");

      const out = await emitExample(dir, "chain10", kernel, laws);
      // Inject a strict linear cascade chain bad_1 -> bad_2 -> ... -> bad_10 -> good_helper -> good_after.
      const proofsPath = join(out, "proofs/Lib.antt");
      let p = readFileSync(proofsPath, "utf8");
      for (let i = 2; i <= 10; i++) {
        const before = p;
        p = p.replace(
          new RegExp(`(law-bad_${i} b2r_arg0 = )[^\\n]+`),
          `$1grind (default_tactic, law-bad_${i - 1})`,
        );
        expect(p).not.toBe(before);
      }
      const beforeHelper = p;
      p = p.replace(
        /(law-good_helper b2r_arg0 = )[^\n]+/,
        "$1grind (default_tactic, law-bad_10)",
      );
      expect(p).not.toBe(beforeHelper);
      // Force good_after to genuinely need good_helper (by not unfolding specs.id_nat!).
      const beforeAfter = p;
      p = p.replace(
        /law-good_after :([^\n]*)\nunfolding[^\n]*\nlaw-good_after b2r_arg0 = [^\n]+/,
        "law-good_after :$1\nlaw-good_after b2r_arg0 = grind (default_tactic, law-bad_10, law-good_helper)",
      );
      expect(p).not.toBe(beforeAfter);
      writeFileSync(proofsPath, p);

      const res = await runCli(["prove", out, "--json"]);
      expect(res.code).toBe(1);
      const rep = JSON.parse(res.stdout);
      const byName = new Map(rep.laws.map((l: { name: string; status: string }) => [l.name, l.status]));
      for (let i = 1; i <= 10; i++) {
        expect(byName.get(`bad_${i}`)).toBe("refuted");
      }
      expect(byName.get("good_helper")).toBe("proved");
      expect(byName.get("good_after")).toBe("proved");
    });
  });

  test("a spec step limit exits 3 without claiming to have checked law statements", async () => {
    if (!hasAnTT) return;
    await withTempDir(async (dir) => {
      const kernel = join(REPO, "examples/transfer/kernel.bend");
      const laws = join(REPO, "examples/transfer/LAWS.bend");
      const out = await emitExample(dir, "transfer", kernel, laws);
      const res = await runCli(["prove", out, "--kernel", kernel, "--laws", laws, "--step-limit", "1", "--json"]);
      const report = JSON.parse(res.stdout);
      expect(report.spec.verdict).toBe("step-limit");
      expect(res.code).toBe(3);
      expect(report.source.checkedLaws).toBe(false);
      expect(report.laws[0].status).toBe("limit");
    });
  });

  test("exits 2 on missing directory or missing specs/Lib.antt", async () => {
    const res = await runCli(["prove", "/nonexistent/bend2rattle/dir"]);
    expect(res.code).toBe(2);
  });

  test("checks a crate with zero laws (specs/Lib.antt only) and rejects a corrupted spec", async () => {
    if (!hasAnTT) return;
    await withTempDir(async (dir) => {
      const out = await emitExample(dir, "probe", join(REPO, "examples/probe.bend"));
      const okRes = await runCli(["prove", out]);
      expect(okRes.code).toBe(0);
      expect(okRes.stdout).toContain("specs/Lib.antt");

      const specPath = join(out, "specs/Lib.antt");
      writeFileSync(specPath, readFileSync(specPath, "utf8") + "\npub broken : ℕ\nbroken = true\n");
      const badRes = await runCli(["prove", out]);
      expect(badRes.code).toBe(1);
    });
  });

  test("reports native extensions and refuses Prim.Native.Nat when --no-native is passed", async () => {
    if (!hasAnTT) return;
    await withTempDir(async (dir) => {
      const out = await emitExample(
        dir,
        "transfer",
        join(REPO, "examples/transfer/kernel.bend"),
        join(REPO, "examples/transfer/LAWS.bend"),
        join(REPO, "examples/transfer/PROOF.bend"),
      );
      const noNat = await runCli(["prove", out, "--no-native"]);
      expect(noNat.code).toBe(1);
      expect(noNat.stdout).toContain("native extensions=none");
    });
  });

  test("resolves witness-placed laws with dotted, uppercase, or reserved names", async () => {
    if (!hasAnTT) return;
    await withTempDir(async (dir) => {
      const kernel = join(dir, "kernel.bend");
      const laws = join(dir, "LAWS.bend");
      const out = join(dir, "out");
      writeFileSync(kernel, "import Base\ndef id(n: Nat) -> Nat:\n  n\n");
      writeFileSync(
        laws,
        `import Base
import ./kernel.bend as K
law Foo.Bar:
  for n: Nat
  {K.id(n) == n : Nat}
law use:
  for n: Nat
  {K.id(n) == n : Nat}
law refl:
  for n: Nat
  {K.id(n) == n : Nat}
`,
      );
      await runBend2Rattle({
        compilerLock: LOCK,
        kernel,
        laws,
        out,
        crateName: "law_names",
        allowUnprovedLaws: true,
        check: false,
        structural: true,
        lawsModule: false,
      });
      const res = await runCli(["prove", out, "--json"]);
      expect(res.code).toBe(0);
      const rep = JSON.parse(res.stdout);
      expect(rep.laws.map((l: { name: string; status: string }) => [l.name, l.status])).toEqual([
        ["Foo.Bar", "proved"],
        ["use", "proved"],
        ["refl", "proved"],
      ]);
    });
  });
});
