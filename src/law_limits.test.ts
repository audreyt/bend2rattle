import { describe, expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT, runAnTTBatch, setupAnTTDeps } from "../scripts/antt-lock.ts";
import { extractLawVerify, U32_LAW_SUITES } from "../scripts/law-limits-survey.ts";
import { emitRattleCrate } from "./emit_rattle.ts";
import { extractIrModule } from "./ir.ts";
import { defaultLock, loadVerifiedBendBundle } from "./loader.ts";

const [U32_CHAR_SUITE, WORDS_SUITE, CONTAINERS_SUITE] = U32_LAW_SUITES;

async function compileCase(
  baseDir: string,
  id: string,
  kernelSrc: string,
  lawsSrc: string,
  lawsModule = true,
) {
  const dir = join(baseDir, id);
  mkdirSync(dir, { recursive: true });
  const kPath = join(dir, "kernel.bend");
  const lPath = join(dir, "LAWS.bend");
  writeFileSync(kPath, kernelSrc);
  writeFileSync(lPath, lawsSrc);
  const bundle = await loadVerifiedBendBundle({
    compilerLockPath: defaultLock,
    kernelPath: kPath,
    lawsPath: lPath,
    allowUnprovedLaws: true,
    structural: true,
  });
  const ir = extractIrModule(bundle, { structural: true });
  const emitted = emitRattleCrate(bundle, ir, {
    crateName: id,
    ...(lawsModule ? { lawsSource: lawsSrc } : {}),
  });
  const file = (rel: string) => emitted.files.find((f) => f.relPath === rel)?.content ?? "";
  return {
    id,
    ir,
    spec: file("specs/Lib.antt"),
    lawsRt: file("src/laws.rt"),
    kernelRt: file("src/kernel.rt"),
    proofs: file("proofs/Lib.antt"),
  };
}

describe("automatic law domain limits", () => {
  test("a source function cannot replace the Word length premise with a constant", async () => {
    const base = mkdtempSync(join(tmpdir(), "b2r-limit-name-"));
    try {
      const result = await compileCase(base, "same_name",
        "import Base\ndef b2r_word_len(w: Word(0n)) -> Nat: 7n\n",
        `import Base
import ./kernel.bend as K
law own_length:
  for +w: Word(0n)
  {K.b2r_word_len(w) == 7n : Nat}
`);
      expect(result.lawsRt).toMatch(/\bb2r_word_len w ≡ 0 →\s+k_b2r_word_len w ≡ 7/);
      expect(result.proofs).toContain("specs.b2r_word_len (w)");
      expect(result.proofs).toContain("specs.k_b2r_word_len (w)");
    } finally {
      rmSync(base, { recursive: true, force: true });
    }
  });

  test("unbounded Nat/Bool/List<Nat> laws emit no limits or helper predicates", async () => {
    const base = mkdtempSync(join(tmpdir(), "b2r-limits-none-"));
    try {
      const res = await compileCase(
        base,
        "plain_nat",
        `import Base
type PairNat is Data:
  PN{a: Nat, b: Bool}

def id_nat(n: Nat) -> Nat: n
def id_list(xs: List<&2, Nat>) -> List<&2, Nat>: xs
def id_pn(p: PairNat) -> PairNat: p
`,
        `import Base
import ./kernel.bend as K

law nat_id:
  for +n: Nat
  {K.id_nat(n) == n : Nat}

law list_nat_id:
  for +xs: List<&2, Nat>
  {K.id_list(xs) == xs : List<&2, Nat>}

law pn_id:
  for +p: K.PairNat
  {K.id_pn(p) == p : K.PairNat}
`,
      );
      expect(res.ir.limitDefs).toBeUndefined();
      for (const law of res.ir.laws) expect(law.limits).toBeUndefined();
      expect(res.spec).not.toContain("b2r_in_");
      expect(res.spec).not.toContain("b2r_word_len");
    } finally {
      rmSync(base, { recursive: true, force: true });
    }
  });

  test("emits limits in both --laws-module and witness mode, and AnTT proves U32, Char, Word, containers, and assumptions", async () => {
    const base = mkdtempSync(join(tmpdir(), "b2r-limits-full-"));
    try {
      const u32Case = await compileCase(base, U32_CHAR_SUITE!.id, U32_CHAR_SUITE!.kernelSrc, U32_CHAR_SUITE!.lawsSrc);

      // Witness mode (without --laws-module) carries the same limits in src/lib.rs.
      const witnessCase = await compileCase(
        base,
        "u32_witness",
        U32_CHAR_SUITE!.kernelSrc,
        `import Base
import ./kernel.bend as K

law add_zero:
  for +a: U32
  {U32.add(a, 0) == a : U32}
`,
        false,
      );
      expect(witnessCase.kernelRt).toContain("leb (a) (4294967295)");
      expect(u32Case.lawsRt).toContain("leb a 4294967295 ≡ true");

      const wordCase = await compileCase(base, WORDS_SUITE!.id, WORDS_SUITE!.kernelSrc, WORDS_SUITE!.lawsSrc);
      expect(wordCase.spec).toContain("abbrev pub b2r_word_len : Word → ℕ");

      const containerCase = await compileCase(
        base,
        CONTAINERS_SUITE!.id,
        CONTAINERS_SUITE!.kernelSrc,
        CONTAINERS_SUITE!.lawsSrc,
      );

      // PairU32Char must not duplicate its helper across U32 & Char and +Sigma<U32, _ => Char>.
      expect(containerCase.spec).toContain("b2r_in_PairU32Char");
      expect(containerCase.spec).not.toContain("b2r_in_PairU32Char_2");

      const resolved = resolveAnTT();
      if (!resolved) return;
      setupAnTTDeps(base, resolved);
      const batch = await runAnTTBatch(
        base,
        join(base, "batch"),
        "Suite",
        [u32Case, wordCase, containerCase].map((c) => ({
          id: c.id,
          specContent: c.spec,
          verifyContent: extractLawVerify(c.id, c.id, c.proofs),
        })),
        resolved,
        { jobs: 4, timeoutMs: 60_000 },
      );
      expect(batch.exitCode, batch.rawStderr).toBe(0);
      for (const c of [u32Case, wordCase, containerCase]) {
        const r = batch.results.get(c.id)!;
        expect(r.ok, `${c.id}: ${r.errors.join("; ")}`).toBe(true);
        expect(r.verifyRejected).toBe(0);
        expect(r.verifyAdmitted).toBe(c.ir.laws.length);
      }
    } finally {
      rmSync(base, { recursive: true, force: true });
    }
  }, 60_000);
});
