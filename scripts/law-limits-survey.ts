#!/usr/bin/env bun
// Survey laws that need domain limits across examples/, the 778 probes,
// scripts/packages (or --packages DIR for BendHub), and the U32/Char/Word suite.
//
//   bun scripts/law-limits-survey.ts [--packages DIR] [--trials N] [--skip-probes] [--json]
//   bun scripts/law-limits-survey.ts --emit-rattle OUT_DIR [--packages DIR]
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, dirname, join, relative, resolve } from "node:path";
import { emitRattleCrate } from "../src/emit_rattle.ts";
import { extractIrModule } from "../src/ir.ts";
import { defaultLock, loadVerifiedBendBundle } from "../src/loader.ts";
import { resolveAnTT, runAnTTBatch, setupAnTTDeps, type ResolvedAnTT } from "./antt-lock.ts";
import { allProbes, programProbes } from "./coverage-probes.ts";

const REPO = resolve(import.meta.dir, "..");

export interface LawSuiteFixture {
  readonly id: string;
  readonly kernelSrc: string;
  readonly lawsSrc: string;
}

export const EXAMPLE_LAWS: readonly (readonly [string, string])[] = [
  ["transfer", "kernel.bend"],
  ["laws", "kernel.bend"],
  ["lists", "kernel.bend"],
  ["checkin", "kernel.bend"],
  ["press", "press_kernel.bend"],
  ["brackets", "kernel.bend"],
  ["prefix", "kernel.bend"],
  ["higher", "kernel.bend"],
  ["recursive", "kernel.bend"],
];

export const U32_LAW_SUITES: readonly LawSuiteFixture[] = [
  {
    id: "u32_char",
    kernelSrc: `import Base
type NonZeroU32 is Data:
  NZ{v: U32, -nz: {v != 0 : U32}}

def u32_id(a: U32) -> U32: a
def nz_val(d: NonZeroU32) -> U32:
  match d:
    case NZ{v, _}: v
`,
    lawsSrc: `import Base
import ./kernel.bend as K

law add_zero:
  for +a: U32
  {U32.add(a, 0) == a : U32}

law sub_zero:
  for +a: U32
  {U32.sub(a, 0) == a : U32}

law sub_self:
  for +a: U32
  {U32.sub(a, a) == 0 : U32}

law not_not:
  for +a: U32
  {U32.not(U32.not(a)) == a : U32}

law mul_one:
  for +a: U32
  {U32.mul(a, 1) == a : U32}

law from_to_nat:
  for +a: U32
  {U32.from_nat(U32.to_nat(a)) == a : U32}

law hand_limit_still_works:
  for +a: U32
  for fits: {U32.is_le(a, 4294967295) == True{} : Bool}
  {U32.add(a, 0) == a : U32}

law assumption_only_u32:
  for +a: U32
  for big: {Nat.is_ge(U32.to_nat(a), Succ{4294967295n}) == True{} : Bool}
  {True{} == False{} : Bool}

law assumption_transfers_bound:
  for +n: Nat
  for +a: U32
  for eq: {U32.to_nat(a) == n : Nat}
  {Nat.is_le(n, 4294967295n) == True{} : Bool}

law proof_record_u32:
  for d: K.NonZeroU32
  {U32.add(K.nz_val(d), 0) == K.nz_val(d) : U32}

law char_roundtrip:
  for +c: Char
  {Char.from_u32(Char.to_u32(c)) == c : Char}

law char_add_zero:
  for +c: Char
  {U32.add(Char.to_u32(c), 0) == Char.to_u32(c) : U32}

law char_assumption_only:
  for +c: Char
  for big: {Nat.is_ge(U32.to_nat(Char.to_u32(c)), Succ{4294967295n}) == True{} : Bool}
  {True{} == False{} : Bool}
`,
  },
  {
    id: "words",
    kernelSrc: `import Base
def w0_id(w: Word(0n)) -> Word(0n): w
`,
    lawsSrc: `import Base
import ./kernel.bend as K

law word0_is_nil:
  for +w: Word(0n)
  {w == WNil{} : Word(0n)}

law word3_not_not:
  for +w: Word(3n)
  {Word.not(3n, Word.not(3n, w)) == w : Word(3n)}

law word_n_not_not:
  for +n: Nat
  for +w: Word(n)
  {Word.not(n, Word.not(n, w)) == w : Word(n)}

law word_mn_not_not:
  for +m: Nat
  for +n: Nat
  for +w: Word(Nat.add(m, n))
  {Word.not(Nat.add(m, n), Word.not(Nat.add(m, n), w)) == w : Word(Nat.add(m, n))}
`,
  },
  {
    id: "containers",
    kernelSrc: `import Base

type Pixel is Data:
  Pixel{r: U32, g: U32, b: U32}

type Token is Data:
  TNum{v: U32}
  TChr{c: Char}
  TWord{w: Word(4n)}
  TEnd{}

type UTree is Data:
  ULeaf{}
  UNode{l: UTree, v: U32, r: UTree}

type Sized is Data:
  Sized{n: Nat, bits: Word(n)}

type Expr is Data:
  ELit{x: U32}
  ECall{args: List<&2, Expr>}

type Vec.Nil is Data:
  VNil{}
type Vec.Con<p: Data> is Data:
  VCon{head: U32, tail: p}
def Vec(n: Nat) -> Data:
  match n:
    case 0n: Vec.Nil
    case 1n+m: Vec.Con<Vec(m)>

type BoxU is Data:
  BU{x: U32}
type BoxN is Data:
  BN{x: Nat}
def Choice(b: Bool) -> Data:
  match b:
    case True{}: BoxU
    case False{}: BoxN

def pix_id(p: Pixel) -> Pixel:
  match p:
    case Pixel{r, g, b}: Pixel{U32.add(r, 0), U32.add(g, 0), U32.add(b, 0)}

def tok_id(t: Token) -> Token:
  match t:
    case TNum{v}: TNum{U32.add(v, 0)}
    case TChr{c}: TChr{Char.from_u32(U32.add(Char.to_u32(c), 0))}
    case TWord{w}: TWord{Word.not(4n, Word.not(4n, w))}
    case TEnd{}: TEnd{}

def list_add0(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}: Nil{}
    case h <> t: U32.add(h, 0) <> list_add0(t)

def head_nat(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}: 0n
    case h <> _: U32.to_nat(h)

def tree_add0(t: UTree) -> UTree:
  match t:
    case ULeaf{}: ULeaf{}
    case UNode{l, v, r}: UNode{tree_add0(l), U32.add(v, 0), tree_add0(r)}

def arr_add0(a: Array<U32>) -> Array<U32>:
  match a:
    case ALeaf{v}: ALeaf{U32.add(v, 0)}
    case ANode{xs, ys}: ANode{arr_add0(xs), arr_add0(ys)}

def opt_add0(m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match m:
    case None{}: None{}
    case Some{v}: Some{U32.add(v, 0)}

def pair_add0(p: U32 & Char) -> U32 & Char:
  match p:
    case (u, c): (U32.add(u, 0), Char.from_u32(U32.add(Char.to_u32(c), 0)))

def sigma_add0(p: +Sigma<U32, (_) => Char>) -> +Sigma<U32, (_) => Char>:
  match p:
    case Tuple{u, c}: Tuple{U32.add(u, 0), Char.from_u32(U32.add(Char.to_u32(c), 0))}

def dep_pair_id(p: +Sigma<Nat, (n) => Word(n)>) -> +Sigma<Nat, (n) => Word(n)>:
  match p:
    case Tuple{+n, w}: Tuple{n, Word.not(n, Word.not(n, w))}

def dep_pair_shift_id(+m: Nat, p: +Sigma<Nat, (n) => Word(Nat.add(n, m))>) -> +Sigma<Nat, (n) => Word(Nat.add(n, m))>:
  match p:
    case Tuple{+n, w}: Tuple{n, Word.not(Nat.add(n, m), Word.not(Nat.add(n, m), w))}

def str_add0(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{c, t}: SCon{Char.from_u32(U32.add(Char.to_u32(c), 0)), str_add0(t)}

def deep_add0(xs: List<&2, Maybe<&2, +Sigma<U32, (_) => Char>>>) -> List<&2, Maybe<&2, +Sigma<U32, (_) => Char>>>:
  match xs:
    case Nil{}: Nil{}
    case None{} <> t: None{} <> deep_add0(t)
    case Some{p} <> t: Some{sigma_add0(p)} <> deep_add0(t)

def sized_id(s: Sized) -> Sized:
  match s:
    case Sized{+n, w}: Sized{n, Word.not(n, Word.not(n, w))}

def list_word_id(+n: Nat, xs: List<&2, Word(n)>) -> List<&2, Word(n)>:
  match xs:
    case Nil{}: Nil{}
    case h <> t: Word.not(n, Word.not(n, h)) <> list_word_id(n, t)

def expr_top_add0(e: Expr) -> Expr:
  match e:
    case ELit{x}: ELit{U32.add(x, 0)}
    case ECall{args}:
      match args:
        case Nil{}: ECall{Nil{}}
        case ELit{x} <> t: ECall{ELit{U32.add(x, 0)} <> t}
        case ECall{inner} <> t: ECall{ECall{inner} <> t}

def vec_add0(n: Nat, v: Vec(n)) -> Vec(n):
  match n v:
    case 0n VNil{}: VNil{}
    case 1n+m VCon{h, t}: VCon{U32.add(h, 0), vec_add0(m, t)}

def choice_id(b: Bool, c: Choice(b)) -> Choice(b):
  match b c:
    case True{} BU{x}: BU{U32.add(x, 0)}
    case False{} BN{x}: BN{x}
`,
    lawsSrc: `import Base
import ./kernel.bend as K

law pix_roundtrip:
  for +p: K.Pixel
  {K.pix_id(p) == p : K.Pixel}

law tok_roundtrip:
  for +t: K.Token
  {K.tok_id(t) == t : K.Token}

law list_roundtrip:
  for +xs: List<&2, U32>
  {K.list_add0(xs) == xs : List<&2, U32>}

law list_in_assumption:
  for +n: Nat
  for +xs: List<&2, U32>
  for h: {K.head_nat(xs) == n : Nat}
  {Nat.is_le(n, 4294967295n) == True{} : Bool}

law tree_roundtrip:
  for +t: K.UTree
  {K.tree_add0(t) == t : K.UTree}

law arr_roundtrip:
  for a: Array<U32>
  {K.arr_add0(a) == a : Array<U32>}

law opt_roundtrip:
  for +m: Maybe<&2, U32>
  {K.opt_add0(m) == m : Maybe<&2, U32>}

law pair_roundtrip:
  for p: U32 & Char
  {K.pair_add0(p) == p : U32 & Char}

law str_roundtrip:
  for +s: String
  {K.str_add0(s) == s : String}

law deep_roundtrip:
  for +xs: List<&2, Maybe<&2, +Sigma<U32, (_) => Char>>>
  {K.deep_add0(xs) == xs : List<&2, Maybe<&2, +Sigma<U32, (_) => Char>>>}

law word_not_helper:
  for +n: Nat
  for +w: Word(n)
  {Word.not(n, Word.not(n, w)) == w : Word(n)}

law dep_pair_roundtrip:
  for +p: +Sigma<Nat, (n) => Word(n)>
  {K.dep_pair_id(p) == p : +Sigma<Nat, (n) => Word(n)>}

law dep_pair_shift_roundtrip:
  for +m: Nat
  for +p: +Sigma<Nat, (n) => Word(Nat.add(n, m))>
  {K.dep_pair_shift_id(m, p) == p : +Sigma<Nat, (n) => Word(Nat.add(n, m))>}

law sized_roundtrip:
  for +s: K.Sized
  {K.sized_id(s) == s : K.Sized}

law list_word_roundtrip:
  for +n: Nat
  for +xs: List<&2, Word(n)>
  {K.list_word_id(n, xs) == xs : List<&2, Word(n)>}

law expr_roundtrip:
  for +e: K.Expr
  {K.expr_top_add0(e) == e : K.Expr}

law vec_roundtrip:
  for +n: Nat
  for +v: K.Vec(n)
  {K.vec_add0(n, v) == v : K.Vec(n)}

law choice_roundtrip:
  for +b: Bool
  for +c: K.Choice(b)
  {K.choice_id(b, c) == c : K.Choice(b)}
`,
  },
];

/** Extract the standalone AnTT law lemmas from a generated proofs/Lib.antt. */
export function extractLawVerify(crateName: string, specId: string, proofsText: string, suiteName = "Suite"): string {
  const out: string[] = [`use ${suiteName}.Spec_${specId} as specs`];
  let hasTactic = false;
  let skip = false;
  for (const line of proofsText.split("\n")) {
    if (
      line.startsWith("from RattleGenerated.Prelude use ThisTarget") ||
      line.startsWith("mod proofs ") ||
      line.startsWith("from Rattle.core.specs.Lemmas.Auto") ||
      line.startsWith("pub from Rattle.core.specs.Lemmas.Auto") ||
      line.startsWith(`use Rattle.${crateName}.crate.needs`) ||
      line.startsWith(`use Rattle.${crateName}.specs`)
    ) {
      continue;
    }
    if (line.startsWith("pub ruleset default_tactic")) {
      const cleaned = line.replace("with_elements, ", "").replace("with_elements", "");
      if (!cleaned.endsWith("= ()")) {
        hasTactic = true;
        out.push(cleaned);
      }
      continue;
    }
    if (/^pub (?:kernel-|laws-)/.test(line)) {
      skip = true;
      continue;
    }
    if (skip) {
      if (line.trim() === "") skip = false;
      continue;
    }
    out.push(line);
  }
  let text = `${out.join("\n")}\n`;
  if (!hasTactic) {
    text = text.replaceAll("grind (default_tactic, ", "grind (").replaceAll("grind (default_tactic)", "grind");
  }
  return text;
}

export interface CrateSurveyRow {
  readonly id: string;
  readonly laws: number;
  readonly needLimit: number;
  readonly limitHelpers: number;
  /** Lemmas and definitions in proofs/Lib.antt that serve the laws. AnTT counts them as accepted too. */
  readonly helperLemmas: number;
  readonly anttAccepted: number;
  readonly anttRejected: number;
  readonly anttMedianMs: number;
  readonly error?: string;
}

export interface ProbesSurvey {
  readonly totalProbes: number;
  readonly withSource: number;
  readonly inlineLawProbes: number;
  readonly inlineLawDecls: number;
  readonly inlineBoundedLawDecls: number;
  readonly standaloneLawFiles: number;
}

export interface PackagesSurvey {
  readonly dir: string;
  readonly packages: number;
  readonly bendFiles: number;
  readonly inlineLawDecls: number;
  readonly crates: CrateSurveyRow[];
}

export interface SurveyReport {
  readonly examples: CrateSurveyRow[];
  readonly probes?: ProbesSurvey;
  readonly packages: PackagesSurvey;
  readonly u32Suite: CrateSurveyRow[];
  readonly emittedCrates?: readonly string[];
}

function median(xs: readonly number[]): number {
  if (!xs.length) return 0;
  const s = [...xs].sort((a, b) => a - b);
  const mid = Math.floor(s.length / 2);
  return Math.round((s.length % 2 ? s[mid]! : (s[mid - 1]! + s[mid]!) / 2) * 10) / 10;
}

async function measureCrate(
  id: string,
  crateName: string,
  kernelPath: string,
  lawsPath: string,
  depsBase: string | null,
  resolved: ResolvedAnTT | null,
  trials: number,
  emitDir?: string,
): Promise<CrateSurveyRow> {
  try {
    const lawsSrc = readFileSync(lawsPath, "utf8");
    const bundle = await loadVerifiedBendBundle({
      compilerLockPath: defaultLock,
      kernelPath,
      lawsPath,
      allowUnprovedLaws: true,
      structural: true,
    });
    const ir = extractIrModule(bundle, { structural: true });
    const emitted = emitRattleCrate(bundle, ir, { crateName, lawsSource: lawsSrc });
    if (emitDir) {
      for (const file of emitted.files) {
        const dst = join(emitDir, crateName, file.relPath);
        mkdirSync(dirname(dst), { recursive: true });
        writeFileSync(dst, file.content);
      }
    }
    const needLimit = ir.laws.filter((l) => l.limits?.length).length;
    const limitHelpers = ir.limitDefs?.length ?? 0;
    const proofsContent = emitted.files.find((f) => f.relPath === "proofs/Lib.antt")!.content;
    const helperLemmas = proofsContent.match(/^(?:abbrev )?(?:b2r_|law-(?:in|word)_range-)\S+ : /gm)?.length ?? 0;
    if (!resolved || !depsBase || ir.laws.length === 0) {
      return { id, laws: ir.laws.length, needLimit, limitHelpers, helperLemmas, anttAccepted: 0, anttRejected: 0, anttMedianMs: 0 };
    }
    const specContent = emitted.files.find((f) => f.relPath === "specs/Lib.antt")!.content;
    const times: number[] = [];
    let accepted = 0;
    let rejected = 0;
    for (let t = 0; t < trials; t++) {
      const suite = `S_${crateName}_${t}`;
      const bDir = join(depsBase, suite);
      const batch = await runAnTTBatch(
        depsBase,
        bDir,
        suite,
        [{ id: crateName, specContent, verifyContent: extractLawVerify(crateName, crateName, proofsContent, suite) }],
        resolved,
        { jobs: 4, timeoutMs: 120_000 },
      );
      times.push(batch.elapsedSec * 1000);
      const r = batch.results.get(crateName);
      accepted = r?.verifyAdmitted ?? 0;
      rejected = r?.verifyRejected ?? 0;
    }
    return {
      id,
      laws: ir.laws.length,
      needLimit,
      limitHelpers,
      helperLemmas,
      anttAccepted: accepted,
      anttRejected: rejected,
      anttMedianMs: median(times),
    };
  } catch (err) {
    return {
      id,
      laws: 0,
      needLimit: 0,
      limitHelpers: 0,
      helperLemmas: 0,
      anttAccepted: 0,
      anttRejected: 0,
      anttMedianMs: 0,
      error: err instanceof Error ? err.message.split("\n")[0] : String(err),
    };
  }
}

async function surveyProbes(): Promise<ProbesSurvey> {
  const probes = [...await allProbes(), ...programProbes];
  let inlineLawProbes = 0;
  let inlineLawDecls = 0;
  let inlineBoundedLawDecls = 0;
  const boundedRe = /\b(?:U32|Char|String|Word)\b/;
  for (const p of probes) {
    const texts = [p.source ?? "", ...Object.values(p.files ?? {})];
    let hit = false;
    for (const src of texts) {
      const blocks = src.match(/^law\s+[^\n]+(?:\n(?:[ \t]+[^\n]*|$))*/gm) ?? [];
      if (blocks.length > 0) hit = true;
      inlineLawDecls += blocks.length;
      for (const b of blocks) {
        if (boundedRe.test(b)) inlineBoundedLawDecls++;
      }
    }
    if (hit) inlineLawProbes++;
  }
  return {
    totalProbes: probes.length,
    withSource: probes.filter((p) => p.source !== null).length,
    inlineLawProbes,
    inlineLawDecls,
    inlineBoundedLawDecls,
    standaloneLawFiles: 0,
  };
}

function findPackageKernel(pkgDir: string, lawsPath: string, bendFiles: readonly string[]): string | null {
  const lawsText = readFileSync(lawsPath, "utf8");
  const imp = /^import\s+(\.\/[^\s]+\.bend)\b/m.exec(lawsText);
  if (imp) {
    const candidate = resolve(dirname(lawsPath), imp[1]!);
    if (existsSync(candidate)) return candidate;
  }
  for (const name of ["kernel.bend", "main.bend"]) {
    const p = join(pkgDir, name);
    if (existsSync(p)) return p;
  }
  return bendFiles.find((f) => !/(?:^|\/)(?:LAWS|PROOF)\.bend$/.test(f)) ?? null;
}

async function surveyPackages(
  dir: string,
  depsBase: string | null,
  resolved: ResolvedAnTT | null,
  trials: number,
  emitDir?: string,
): Promise<PackagesSurvey> {
  if (!existsSync(dir)) return { dir, packages: 0, bendFiles: 0, inlineLawDecls: 0, crates: [] };
  const entries = readdirSync(dir).filter((e) => e !== "names" && statSync(join(dir, e)).isDirectory()).sort();
  let bendFiles = 0;
  let inlineLawDecls = 0;
  const crates: CrateSurveyRow[] = [];
  for (let i = 0; i < entries.length; i++) {
    const pkgName = entries[i]!;
    const pkgDir = join(dir, pkgName);
    const files = [...new Bun.Glob("**/*.bend").scanSync(pkgDir)].map((f) => join(pkgDir, f)).sort();
    bendFiles += files.length;
    for (const f of files) {
      if (basename(f) === "LAWS.bend") continue;
      inlineLawDecls += (readFileSync(f, "utf8").match(/^law\s+\S+/gm) ?? []).length;
    }
    const lawsPath = files.find((f) => basename(f) === "LAWS.bend");
    if (!lawsPath) continue;
    const kernelPath = findPackageKernel(pkgDir, lawsPath, files);
    if (!kernelPath) continue;
    crates.push(await measureCrate(pkgName, `pkg_${i}`, kernelPath, lawsPath, depsBase, resolved, trials, emitDir));
  }
  return { dir: relative(REPO, dir) || dir, packages: entries.length, bendFiles, inlineLawDecls, crates };
}

export async function runLawLimitsSurvey(options?: {
  packagesDir?: string;
  trials?: number;
  skipProbes?: boolean;
  emitRattleDir?: string;
}): Promise<SurveyReport> {
  const packagesDir = resolve(options?.packagesDir ?? join(REPO, "scripts/packages"));
  const trials = Math.max(1, options?.trials ?? 1);
  const emitDir = options?.emitRattleDir ? resolve(options.emitRattleDir) : undefined;
  if (emitDir) mkdirSync(emitDir, { recursive: true });

  const resolved = resolveAnTT() ?? null;
  const base = mkdtempSync(join(tmpdir(), "b2r-law-survey-"));
  try {
    let depsBase: string | null = null;
    if (resolved) {
      depsBase = join(base, "antt");
      mkdirSync(depsBase, { recursive: true });
      setupAnTTDeps(depsBase, resolved);
      // Warm stdlib cache once so per-crate timings reflect spec + law proof work.
      await runAnTTBatch(
        depsBase,
        join(depsBase, "Warm"),
        "Warm",
        [{ id: "w", specContent: "from Prim.Native.Nat use ℕ\npub id : ℕ → ℕ\nid x = x\n", verifyContent: "use Warm.Spec_w as specs\nchk : specs.id 0 ≡ 0\nchk = refl\n" }],
        resolved,
        { jobs: 4, timeoutMs: 120_000 },
      );
    }

    const examples: CrateSurveyRow[] = [];
    for (const [name, kfile] of EXAMPLE_LAWS) {
      examples.push(
        await measureCrate(
          name,
          `ex_${name}`,
          join(REPO, "examples", name, kfile),
          join(REPO, "examples", name, "LAWS.bend"),
          depsBase,
          resolved,
          trials,
          emitDir,
        ),
      );
    }

    const probes = options?.skipProbes ? undefined : await surveyProbes();
    const packages = await surveyPackages(packagesDir, depsBase, resolved, trials, emitDir);

    const u32Suite: CrateSurveyRow[] = [];
    for (const suite of U32_LAW_SUITES) {
      const sDir = join(base, "suites", suite.id);
      mkdirSync(sDir, { recursive: true });
      const kPath = join(sDir, "kernel.bend");
      const lPath = join(sDir, "LAWS.bend");
      writeFileSync(kPath, suite.kernelSrc);
      writeFileSync(lPath, suite.lawsSrc);
      u32Suite.push(await measureCrate(suite.id, `lim_${suite.id}`, kPath, lPath, depsBase, resolved, trials, emitDir));
    }

    let emittedCrates: string[] | undefined;
    if (emitDir) {
      emittedCrates = [
        ...examples.filter((r) => !r.error).map((r) => `ex_${r.id}`),
        ...u32Suite.filter((r) => !r.error).map((r) => `lim_${r.id}`),
        ...packages.crates.filter((r) => !r.error).map((_, i) => `pkg_${i}`),
      ];
      writeFileSync(join(emitDir, "index.json"), JSON.stringify({ crates: emittedCrates }, null, 2) + "\n");
    }

    return { examples, probes, packages, u32Suite, emittedCrates };
  } finally {
    rmSync(base, { recursive: true, force: true });
  }
}

function printRows(title: string, rows: readonly CrateSurveyRow[]): void {
  console.log(`\n=== ${title} ===`);
  let totLaws = 0;
  let totLim = 0;
  let totAcc = 0;
  let totRej = 0;
  let totMs = 0;
  for (const r of rows) {
    totLaws += r.laws;
    totLim += r.needLimit;
    totAcc += r.anttAccepted;
    totRej += r.anttRejected;
    totMs += r.anttMedianMs;
    const status = r.error ? `ERROR: ${r.error}` : `laws=${r.laws} need_limit=${r.needLimit} helpers=${r.limitHelpers} antt=${r.anttAccepted}/${r.laws + r.helperLemmas} (rej=${r.anttRejected}) median=${r.anttMedianMs}ms`;
    console.log(`  ${r.id.padEnd(14)} ${status}`);
  }
  console.log(`  ${"TOTAL".padEnd(14)} laws=${totLaws} need_limit=${totLim} antt=${totAcc}/${totLaws} (rej=${totRej}) sum_median=${Math.round(totMs * 10) / 10}ms`);
}

if (import.meta.main) {
  const args = process.argv.slice(2);
  let packagesDir: string | undefined;
  let trials = 1;
  let skipProbes = false;
  let emitRattleDir: string | undefined;
  let json = false;
  for (let i = 0; i < args.length; i++) {
    const a = args[i]!;
    if (a === "--packages") packagesDir = args[++i];
    else if (a === "--trials") trials = Number(args[++i] ?? "1");
    else if (a === "--skip-probes") skipProbes = true;
    else if (a === "--emit-rattle") emitRattleDir = args[++i];
    else if (a === "--json") json = true;
    else throw new TypeError(`unknown option: ${a}`);
  }
  const report = await runLawLimitsSurvey({ packagesDir, trials, skipProbes, emitRattleDir });
  if (json) {
    console.log(JSON.stringify(report, null, 2));
  } else {
    printRows("Examples (examples/*/LAWS.bend)", report.examples);
    if (report.probes) {
      const p = report.probes;
      console.log(`\n=== 778 libraries (scripts/coverage-probes.ts) ===`);
      console.log(`  probes=${p.totalProbes} with_source=${p.withSource} inline_law_probes=${p.inlineLawProbes} inline_law_decls=${p.inlineLawDecls} bounded=${p.inlineBoundedLawDecls} standalone_law_files=${p.standaloneLawFiles}`);
    }
    console.log(`\n=== Packages (${report.packages.dir}) ===`);
    console.log(`  packages=${report.packages.packages} bend_files=${report.packages.bendFiles} inline_law_decls=${report.packages.inlineLawDecls} laws_crates=${report.packages.crates.length}`);
    if (report.packages.crates.length > 0) printRows("Package LAWS.bend crates", report.packages.crates);
    printRows("U32 / Char / Word / container law suite", report.u32Suite);
    if (emitRattleDir && report.emittedCrates) {
      const pkg = basename(resolve(emitRattleDir));
      console.log(`\nEmitted ${report.emittedCrates.length} Rattle crates into ${resolve(emitRattleDir)}.`);
      console.log(`On x86-64 Linux with RATTLE_ROOT set, run:`);
      console.log(`  work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX") && bun scripts/law-limits-survey.ts --emit-rattle "$work" --skip-probes && for c in ${report.emittedCrates.join(" ")}; do bash scripts/prove.sh "$(basename "$work")/$c" "$c"; done`);
      void pkg;
    }
  }
}
