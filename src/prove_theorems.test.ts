import { describe, expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { ANTT_LOCK_PATH, resolveAnTT } from "./antt_lock.ts";
import { runBend2Rattle } from "./cli.ts";

const REPO = resolve(import.meta.dir, "..");
const LOCK = join(REPO, "bend-compiler.lock.json");

function withTempDir<T>(fn: (dir: string) => Promise<T> | T): Promise<T> {
  const dir = mkdtempSync(join(tmpdir(), "b2r-theorems-test-"));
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

const TRANSFER_EXISTENTIAL = `-- A theorem Bend's law translator cannot state: an existential witness ("there is a ...").
from Prim.Native.Nat use ℕ, ◌+◌
from std.Path use refl, ◌≡◌
from specs use PairNatNat, TupleNatNat, sum, transfer

-- For every transfer, there is an output account pair whose total equals payer + payee.
pub transfer_has_conserved_pair :
    (amount payer payee : ℕ)
    → (res : PairNatNat) × (res ≡ transfer amount payer payee × sum res ≡ payer + payee)
unfolding transfer sum
transfer_has_conserved_pair amount payer payee =
    (transfer amount payer payee, (refl, grind))
`;

const SPECS_ALIAS_PROOF = `-- Same crate imported via generic \`specs\` alias AND \`<crate>_spec\` alias (definitionally identical types).
from Prim.Native.Nat use ℕ, ◌+◌
from std.Path use refl, ◌≡◌
use specs as S
use transfer_spec as T

pub same_types : (a p q : ℕ) → S.sum (T.transfer a p q) ≡ p + q
unfolding S.transfer S.sum
same_types a p q = grind
`;

const LISTS_CRATE_NAME_PROOF = `-- Import by crate name \`lists\` (like ref/proofs/JournalConvergence.antt) and prove an existential witness.
from Prim.Native.Nat use ℕ, ◌+◌
from std.Path use refl, ◌≡◌
from lists use ConNat, ListNat, NilNat, count, insert, put, sort

pub sort_witness : (xs : ListNat) → (ys : ListNat) × (ys ≡ sort xs × count ys ≡ count xs)
unfolding sort insert put
sort_witness NilNat = (NilNat, (refl, refl))
sort_witness (ConNat x xs) =
    let (ys, pair) = sort_witness xs in
    let (heq, hlen) = pair in
    (insert x (sort xs), (refl, grind (go x (sort xs), heq, hlen)))
  where
    go : (k : ℕ) (zs : ListNat) → count (insert k zs) ≡ count zs + 1
    go k NilNat = refl
    go k (ConNat z zr) = grind (go k zr)
`;

describe("bend2rattle prove with user AnTT theorem files", () => {
  const hasAnTT = Boolean(resolveAnTT(ANTT_LOCK_PATH));

  test("checks user theorem files (existentials, crate-name and specs aliases) via --proof and DIR/theorems/", async () => {
    if (!hasAnTT) return;
    await withTempDir(async (dir) => {
      const out = join(dir, "transfer");
      await runBend2Rattle({
        compilerLock: LOCK,
        kernel: join(REPO, "examples/transfer/kernel.bend"),
        laws: join(REPO, "examples/transfer/LAWS.bend"),
        proof: join(REPO, "examples/transfer/PROOF.bend"),
        out,
        crateName: "transfer",
        allowUnprovedLaws: false,
        check: false,
        structural: true,
        lawsModule: true,
      });

      const userFile = join(dir, "Extra.antt");
      writeFileSync(userFile, TRANSFER_EXISTENTIAL);

      const res = await runCli(["prove", out, "--proof", userFile, "--json"]);
      expect(res.code).toBe(0);
      const rep = JSON.parse(res.stdout);
      expect(rep.theorems.length).toBe(1);
      expect(rep.theorems[0].file).toBe("Extra.antt");
      expect(rep.theorems[0].status).toBe("proved");
      expect(rep.theorems[0].name).toBe("transfer_has_conserved_pair");

      // Also check automatic discovery from DIR/theorems/*.antt using both `specs` and `transfer_spec`.
      mkdirSync(join(out, "theorems"), { recursive: true });
      writeFileSync(join(out, "theorems/Alias.antt"), SPECS_ALIAS_PROOF);
      const autoRes = await runCli(["prove", out, "--json"]);
      expect(autoRes.code).toBe(0);
      const autoRep = JSON.parse(autoRes.stdout);
      expect(autoRep.theorems.some((t: { name: string; status: string }) => t.name === "same_types" && t.status === "proved")).toBe(true);

      // Also check crate-name import (`from lists use ...`) on examples/lists!
      const listsOut = join(dir, "lists");
      await runBend2Rattle({
        compilerLock: LOCK,
        kernel: join(REPO, "examples/lists/kernel.bend"),
        laws: join(REPO, "examples/lists/LAWS.bend"),
        out: listsOut,
        crateName: "lists",
        allowUnprovedLaws: true,
        check: false,
        structural: true,
        lawsModule: true,
      });
      const listProof = join(dir, "ListsExtra.antt");
      writeFileSync(listProof, LISTS_CRATE_NAME_PROOF);
      const listsRes = await runCli(["prove", listsOut, "--proof", listProof, "--json"]);
      expect(listsRes.code).toBe(0);
      const listsRep = JSON.parse(listsRes.stdout);
      expect(listsRep.theorems.some((t: { name: string; status: string }) => t.name === "sort_witness" && t.status === "proved")).toBe(true);
    });
  }, 30_000); // Separate cold CLI invocations for both crates and discovery.

  test.each(["stale", "re-translated"] as const)("rejects old proof when the Bend program changes (%s)", async (mode) => {
    if (!hasAnTT) return;
    await withTempDir(async (dir) => {
      const kernel = join(dir, "kernel.bend");
      const laws = join(dir, "LAWS.bend");
      const out = join(dir, "out");
      const origKernel = readFileSync(join(REPO, "examples/transfer/kernel.bend"), "utf8");
      const origLaws = readFileSync(join(REPO, "examples/transfer/LAWS.bend"), "utf8");
      writeFileSync(kernel, origKernel);
      writeFileSync(laws, origLaws);

      await runBend2Rattle({
        compilerLock: LOCK,
        kernel,
        laws,
        out,
        crateName: "transfer",
        allowUnprovedLaws: true,
        check: false,
        structural: true,
        lawsModule: true,
      });

      const userFile = join(dir, "Extra.antt");
      writeFileSync(userFile, TRANSFER_EXISTENTIAL);

      if (mode === "stale") {
        const ok = await runCli(["prove", out, "--kernel", kernel, "--proof", userFile]);
        expect(ok.code, ok.stderr).toBe(0);
      }
      writeFileSync(kernel, origKernel.replace("Nat.is_le(amount, payer)", "True{}"));
      if (mode === "stale") {
        const stale = await runCli(["prove", out, "--kernel", kernel, "--proof", userFile]);
        expect(stale.code).toBe(1);
        expect(stale.stdout + stale.stderr).toMatch(/stale|changed/i);
        return;
      }

      // Re-translate into the SAME out directory. A stale-file check is no longer enough.
      await runBend2Rattle({
        compilerLock: LOCK,
        kernel,
        laws,
        out,
        crateName: "transfer",
        allowUnprovedLaws: true,
        check: false,
        structural: true,
        lawsModule: true,
      });
      const broken = await runCli(["prove", out, "--kernel", kernel, "--proof", userFile, "--json"]);
      expect(broken.code).toBe(1);
      const rep = JSON.parse(broken.stdout);
      expect(rep.source.checkedSpec).toBe(true);
      expect(rep.spec.ok).toBe(true);
      expect(rep.theorems[0].status).not.toBe("proved");
    });
  });

  test("rejects user theorem files containing axioms or holes", async () => {
    if (!hasAnTT) return;
    await withTempDir(async (dir) => {
      const out = join(dir, "transfer");
      await runBend2Rattle({
        compilerLock: LOCK,
        kernel: join(REPO, "examples/transfer/kernel.bend"),
        out,
        crateName: "transfer",
        allowUnprovedLaws: false,
        check: false,
        structural: true,
      });

      const axFile = join(dir, "WithAxiom.antt");
      writeFileSync(
        axFile,
        [
          "from Prim.Native.Nat use ℕ",
          "from std.Path use ◌≡◌",
          "from specs use sum, transfer",
          "axiom magic : (a p q : ℕ) → sum (transfer a p q) ≡ 0",
          "pub bogus : (a p q : ℕ) → sum (transfer a p q) ≡ 0",
          "bogus a p q = magic a p q",
        ].join("\n") + "\n",
      );
      const axRes = await runCli(["prove", out, "--proof", axFile, "--json"]);
      expect(axRes.code).toBe(1);
      const axRep = JSON.parse(axRes.stdout);
      expect(axRep.theorems.every((t: { status: string }) => t.status !== "proved")).toBe(true);

      const holeFile = join(dir, "WithHole.antt");
      writeFileSync(
        holeFile,
        [
          "from Prim.Native.Nat use ℕ, ◌+◌",
          "from std.Path use ◌≡◌",
          "from specs use sum, transfer",
          "pub unfinished : (a p q : ℕ) → sum (transfer a p q) ≡ p + q",
          "unfinished a p q = ?",
        ].join("\n") + "\n",
      );
      const holeRes = await runCli(["prove", out, "--proof", holeFile, "--json"]);
      expect(holeRes.code).toBe(1);
      const holeRep = JSON.parse(holeRes.stdout);
      expect(holeRep.theorems[0].status).not.toBe("proved");
      expect(holeRep.theorems[0].detail).toContain("hole");
    });
  });
});
