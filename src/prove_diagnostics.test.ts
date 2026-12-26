import { expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT } from "./antt_lock.ts";
import { formatProveResult, proveCrate } from "./prove.ts";

test("custom theorem rejections are neither failed proof searches nor counterexamples", async () => {
  if (!resolveAnTT()) return;
  const dir = mkdtempSync(join(tmpdir(), "theorems-diagnostics-"));
  try {
    mkdirSync(join(dir, "specs"));
    writeFileSync(join(dir, "specs/Lib.antt"), "-- empty spec\n");
    const file = join(dir, "Mixed.antt");
    writeFileSync(file, `from Prim.Native.Nat use ℕ, ◌+◌
from std.Path use refl, ◌≡◌

pub witness : (n : ℕ) → n ≡ (n ≡ n)
witness n = refl

pub witness_extra : (n : ℕ) → n ≡ n
witness_extra n = refl

pub keep : ℕ → ℕ
keep n = n

pub unchanged : (n : ℕ) → keep n ≡ n
unchanged n = grind

pub false_claim : (n : ℕ) → n ≡ n + 1
false_claim n = grind

pub one : ℕ
one = 1

pub zero : ℕ
zero = 0

-- A proof of 1 ≡ 1 has the wrong type, but 0 ≡ 0 is true.
pub b2r_law_copy__part1 : zero ≡ zero
unfolding zero one
b2r_law_copy__part1 = witness_extra one

pub law-copy : zero ≡ zero
law-copy = b2r_law_copy__part1
`);

    const result = await proveCrate({ dir, proofs: [file] });

    expect(result.exitCode).toBe(1);
    const byName = new Map(result.theorems.map((t) => [t.name, t]));
    expect(byName.get("witness")).toMatchObject({ file: "Mixed.antt", declName: "witness", status: "unproved" });
    expect(byName.get("witness")?.diagnostic).toEqual({ kind: "declaration-rejected", anttKind: "TypeMismatch" });
    expect(byName.get("witness")?.detail).toMatch(/declaration rejected.*TypeMismatch.*ℕ.*Type 0/);
    expect(byName.get("witness_extra")?.status).toBe("proved");
    expect(byName.get("witness_extra")?.diagnostic).toBeUndefined();
    expect(byName.get("unchanged")?.status).toBe("not found");
    expect(byName.get("unchanged")?.diagnostic).toEqual({ kind: "proof-not-found" });
    expect(byName.get("unchanged")?.detail).toContain("proof not found");
    expect(byName.get("false_claim")?.status).toBe("refuted");
    expect(byName.get("false_claim")?.diagnostic).toBeUndefined();
    expect(byName.get("b2r_law_copy__part1")?.status).toBe("unproved");
    expect(byName.get("b2r_law_copy__part1")?.detail).toContain("TypeMismatch");
    expect(byName.get("law-copy")?.status).toBe("unproved");
    expect(byName.get("law-copy")?.detail).toContain("rests on unproved");
    expect(formatProveResult(result)).toMatch(/theorem unproved\s+Mixed\.antt:witness — declaration rejected.*TypeMismatch/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
