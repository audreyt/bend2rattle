import { describe, expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler } from "../checker/book.ts";
import { roundtrip } from "../checker/roundtrip.ts";
import { resolveAnTT, runAnTTBatch, setupAnTTDeps } from "../scripts/antt-lock.ts";
import { emitRattleCrate } from "./emit_rattle.ts";
import { extractIrModule } from "./ir.ts";
import { defaultLock, loadVerifiedBendBundle, resolveCompilerCache } from "./loader.ts";

/** Extract a single law lemma from generated proofs/Lib.antt so AnTT checks it in isolation. */
function extractSingleLawVerify(specId: string, proofsText: string, lawName: string): string {
  const lines = proofsText.split("\n");
  const header: string[] = [`use Suite.Spec_${specId} as specs`];
  let hasTactic = false;
  let inTarget = false;
  const body: string[] = [];
  for (const line of lines) {
    if (
      line.startsWith("from RattleGenerated.Prelude use ") && !line.includes("ThisTarget") ||
      line.startsWith("from Rattle.core.specs.Traits.Cmp use ") ||
      line.startsWith("from Prim.Native.Nat use ") ||
      line.startsWith("from std.List use ") ||
      line.startsWith("from native.List use ")
    ) {
      header.push(line);
      continue;
    }
    if (line.startsWith("pub ruleset default_tactic")) {
      const cleaned = line.replace("with_elements, ", "").replace("with_elements", "");
      if (!cleaned.endsWith("= ()")) {
        hasTactic = true;
        header.push(cleaned);
      }
      continue;
    }
    if (line.startsWith(`law-${lawName} :`)) {
      inTarget = true;
      body.push(line);
      continue;
    }
    if (inTarget) {
      if (line.trim() === "") break;
      body.push(line);
    }
  }
  if (!body.length) throw new Error(`missing lemma law-${lawName}`);
  let text = `${header.join("\n")}\n\n${body.join("\n")}\n`;
  if (!hasTactic) {
    text = text.replaceAll("grind (default_tactic, ", "grind (").replaceAll("grind (default_tactic)", "grind");
  }
  return text;
}

const KERNEL_SRC = `import Base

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

def word_is_nil(n: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}: True{}
    case 1n+_ WCon{_, _}: False{}

def bool_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}: True{}
    case False{} False{}: True{}
    case _ _: False{}

def word_eq(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  match n a b:
    case 0n WNil{} WNil{}: True{}
    case 1n+m WCon{ab, at} WCon{bb, bt}: Bool.and(bool_eq(ab, bb), word_eq(m, at, bt))

def pix_r(p: Pixel) -> U32:
  match p:
    case Pixel{r, _, _}: r

def tok_lt_max(t: Token) -> Bool:
  match t:
    case TNum{v}: U32.is_lt(v, 4294967295)
    case TChr{_}: True{}
    case TWord{_}: True{}
    case TEnd{}: True{}

def tok_no_surr(t: Token) -> Bool:
  match t:
    case TNum{_}: True{}
    case TChr{c}: Bool.not(U32.is_eq(Char.to_u32(c), 55296))
    case TWord{_}: True{}
    case TEnd{}: True{}

def list_all_lt_max(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}: True{}
    case h <> t: Bool.and(U32.is_lt(h, 4294967295), list_all_lt_max(t))

def tree_all_nz(t: UTree) -> Bool:
  match t:
    case ULeaf{}: True{}
    case UNode{l, v, r}: Bool.and(tree_all_nz(l), Bool.and(Bool.not(U32.is_eq(v, 0)), tree_all_nz(r)))

def arr_all_lt_max(a: Array<U32>) -> Bool:
  match a:
    case ALeaf{v}: U32.is_lt(v, 4294967295)
    case ANode{xs, ys}: Bool.and(arr_all_lt_max(xs), arr_all_lt_max(ys))

def opt_nz(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}: True{}
    case Some{v}: Bool.not(U32.is_eq(v, 0))

def pair_ok(p: U32 & Char) -> Bool:
  match p:
    case (u, c): Bool.and(U32.is_lt(u, 4294967295), Bool.not(U32.is_eq(Char.to_u32(c), 55296)))

def str_no_surr_or_high(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c, t}:
      +u = Char.to_u32(c)
      Bool.and(Bool.and(U32.is_le(u, 1114111), Bool.not(U32.is_eq(u, 55296))), str_no_surr_or_high(t))

def sized_not(s: Sized) -> Sized:
  match s:
    case Sized{+n, w}: Sized{n, Word.not(n, w)}

def list_word_all_nonempty(+n: Nat, xs: List<&2, Word(n)>) -> Bool:
  match xs:
    case Nil{}: True{}
    case h <> t: Bool.and(Bool.not(word_is_nil(n, h)), list_word_all_nonempty(n, t))
`;

interface FalseEdgeLaw {
  readonly name: string;
  readonly edge: string;
  readonly law: string;
  /** Bend Bool expression evaluating the law at the concrete edge counterexample; must return False{}. */
  readonly cex: string;
}

const FALSE_EDGE_LAWS: readonly FalseEdgeLaw[] = [
  // --- 1. U32 upper edge: 4294967295 (2^32 - 1) and 2^31 overflow (10 laws) ---
  {
    name: "u32_lt_max",
    edge: "4294967295",
    law: "  for +a: U32\n  {U32.is_lt(a, 4294967295) == True{} : Bool}",
    cex: "U32.is_lt(4294967295, 4294967295)",
  },
  {
    name: "u32_ne_max",
    edge: "4294967295",
    law: "  for +a: U32\n  {a != 4294967295 : U32}",
    cex: "Bool.not(U32.is_eq(4294967295, 4294967295))",
  },
  {
    name: "u32_inc_gt",
    edge: "4294967295",
    law: "  for +a: U32\n  {U32.is_gt(U32.inc(a), a) == True{} : Bool}",
    cex: "U32.is_gt(U32.inc(4294967295), 4294967295)",
  },
  {
    name: "u32_add1_gt",
    edge: "4294967295",
    law: "  for +a: U32\n  {U32.is_gt(U32.add(a, 1), a) == True{} : Bool}",
    cex: "U32.is_gt(U32.add(4294967295, 1), 4294967295)",
  },
  {
    name: "u32_inc_nz",
    edge: "4294967295",
    law: "  for +a: U32\n  {U32.inc(a) != 0 : U32}",
    cex: "Bool.not(U32.is_eq(U32.inc(4294967295), 0))",
  },
  {
    name: "u32_add1_to_nat",
    edge: "4294967295",
    law: "  for +a: U32\n  {U32.to_nat(U32.add(a, 1)) == Nat.add(U32.to_nat(a), 1n) : Nat}",
    cex: "Nat.is_eq(U32.to_nat(U32.add(4294967295, 1)), Nat.add(U32.to_nat(4294967295), 1n))",
  },
  {
    name: "u32_not_nz",
    edge: "4294967295",
    law: "  for +a: U32\n  {U32.not(a) != 0 : U32}",
    cex: "Bool.not(U32.is_eq(U32.not(4294967295), 0))",
  },
  {
    name: "u32_double_ge",
    edge: "4294967295 / 2^31",
    law: "  for +a: U32\n  {U32.is_ge(U32.add(a, a), a) == True{} : Bool}",
    cex: "U32.is_ge(U32.add(4294967295, 4294967295), 4294967295)",
  },
  {
    name: "u32_mul2_ge",
    edge: "4294967295 / 2^31",
    law: "  for +a: U32\n  {U32.is_ge(U32.mul(a, 2), a) == True{} : Bool}",
    cex: "U32.is_ge(U32.mul(2147483648, 2), 2147483648)",
  },
  {
    name: "u32_shl_ge",
    edge: "2^31",
    law: "  for +a: U32\n  {U32.is_ge(U32.shl(a), a) == True{} : Bool}",
    cex: "U32.is_ge(U32.shl(2147483648), 2147483648)",
  },

  // --- 2. U32 lower edge: 0 (8 laws) ---
  {
    name: "u32_gt_zero",
    edge: "0",
    law: "  for +a: U32\n  {U32.is_gt(a, 0) == True{} : Bool}",
    cex: "U32.is_gt(0, 0)",
  },
  {
    name: "u32_ne_zero",
    edge: "0",
    law: "  for +a: U32\n  {a != 0 : U32}",
    cex: "Bool.not(U32.is_eq(0, 0))",
  },
  {
    name: "u32_sub1_lt",
    edge: "0",
    law: "  for +a: U32\n  {U32.is_lt(U32.sub(a, 1), a) == True{} : Bool}",
    cex: "U32.is_lt(U32.sub(0, 1), 0)",
  },
  {
    name: "u32_sub1_ne_max",
    edge: "0",
    law: "  for +a: U32\n  {U32.sub(a, 1) != 4294967295 : U32}",
    cex: "Bool.not(U32.is_eq(U32.sub(0, 1), 4294967295))",
  },
  {
    name: "u32_div_self_one",
    edge: "0",
    law: "  for +a: U32\n  {U32.div(a, a) == 1 : U32}",
    cex: "U32.is_eq(U32.div(0, 0), 1)",
  },
  {
    name: "u32_mod_lt_div",
    edge: "0",
    law: "  for +a: U32\n  for +b: U32\n  {U32.is_lt(U32.mod(a, b), b) == True{} : Bool}",
    cex: "U32.is_lt(U32.mod(1, 0), 0)",
  },
  {
    name: "u32_not_ne_max",
    edge: "0",
    law: "  for +a: U32\n  {U32.not(a) != 4294967295 : U32}",
    cex: "Bool.not(U32.is_eq(U32.not(0), 4294967295))",
  },
  {
    name: "u32_shr_lt",
    edge: "0",
    law: "  for +a: U32\n  {U32.is_lt(U32.shr(a), a) == True{} : Bool}",
    cex: "U32.is_lt(U32.shr(0), 0)",
  },

  // --- 3. Char edges: 4294967295, 0, 0x10FFFF/0x110000, surrogates 0xD800..0xDFFF (10 laws) ---
  {
    name: "char_ne_max",
    edge: "largest Char (4294967295)",
    law: "  for +c: Char\n  {Char.to_u32(c) != 4294967295 : U32}",
    cex: "Bool.not(U32.is_eq(Char.to_u32(Chr{4294967295}), 4294967295))",
  },
  {
    name: "char_lt_max",
    edge: "largest Char (4294967295)",
    law: "  for +c: Char\n  {U32.is_lt(Char.to_u32(c), 4294967295) == True{} : Bool}",
    cex: "U32.is_lt(Char.to_u32(Chr{4294967295}), 4294967295)",
  },
  {
    name: "char_le_unicode_max",
    edge: "0x110000 / largest Char",
    law: "  for +c: Char\n  {U32.is_le(Char.to_u32(c), 1114111) == True{} : Bool}",
    cex: "U32.is_le(Char.to_u32(Chr{1114112}), 1114111)",
  },
  {
    name: "char_ne_above_unicode",
    edge: "0x110000",
    law: "  for +c: Char\n  {Char.to_u32(c) != 1114112 : U32}",
    cex: "Bool.not(U32.is_eq(Char.to_u32(Chr{1114112}), 1114112))",
  },
  {
    name: "char_ne_zero",
    edge: "Char 0",
    law: "  for +c: Char\n  {Char.to_u32(c) != 0 : U32}",
    cex: "Bool.not(U32.is_eq(Char.to_u32(Chr{0}), 0))",
  },
  {
    name: "char_ne_surrogate_d800",
    edge: "surrogate 0xD800 (55296)",
    law: "  for +c: Char\n  {Char.to_u32(c) != 55296 : U32}",
    cex: "Bool.not(U32.is_eq(Char.to_u32(Chr{55296}), 55296))",
  },
  {
    name: "char_ne_surrogate_dbff",
    edge: "surrogate 0xDBFF (56319)",
    law: "  for +c: Char\n  {Char.to_u32(c) != 56319 : U32}",
    cex: "Bool.not(U32.is_eq(Char.to_u32(Chr{56319}), 56319))",
  },
  {
    name: "char_ne_surrogate_dc00",
    edge: "surrogate 0xDC00 (56320)",
    law: "  for +c: Char\n  {Char.to_u32(c) != 56320 : U32}",
    cex: "Bool.not(U32.is_eq(Char.to_u32(Chr{56320}), 56320))",
  },
  {
    name: "char_ne_surrogate_dfff",
    edge: "surrogate 0xDFFF (57343)",
    law: "  for +c: Char\n  {Char.to_u32(c) != 57343 : U32}",
    cex: "Bool.not(U32.is_eq(Char.to_u32(Chr{57343}), 57343))",
  },
  {
    name: "char_not_in_surrogate_range",
    edge: "surrogate range 0xD800..0xDFFF",
    law: "  for +c: Char\n  {Bool.and(U32.is_ge(Char.to_u32(c), 55296), U32.is_le(Char.to_u32(c), 57343)) == False{} : Bool}",
    cex: "Bool.not(Bool.and(U32.is_ge(Char.to_u32(Chr{55296}), 55296), U32.is_le(Char.to_u32(Chr{55296}), 57343)))",
  },

  // --- 4. Word(0), Word(1), Word(3), Word(n) edges (7 laws) ---
  {
    name: "word0_not_differs",
    edge: "Word(0n)",
    law: "  for +w: Word(0n)\n  {Word.not(0n, w) != w : Word(0n)}",
    cex: "Bool.not(K.word_eq(0n, Word.not(0n, WNil{}), WNil{}))",
  },
  {
    name: "word0_inc_differs",
    edge: "Word(0n)",
    law: "  for +w: Word(0n)\n  {Word.inc(0n, w) != w : Word(0n)}",
    cex: "Bool.not(K.word_eq(0n, Word.inc(0n, WNil{}), WNil{}))",
  },
  {
    name: "word_n_not_differs",
    edge: "Word(n) at n=0",
    law: "  for +n: Nat\n  for +w: Word(n)\n  {Word.not(n, w) != w : Word(n)}",
    cex: "Bool.not(K.word_eq(0n, Word.not(0n, WNil{}), WNil{}))",
  },
  {
    name: "word_n_inc_differs",
    edge: "Word(n) at n=0",
    law: "  for +n: Nat\n  for +w: Word(n)\n  {Word.inc(n, w) != w : Word(n)}",
    cex: "Bool.not(K.word_eq(0n, Word.inc(0n, WNil{}), WNil{}))",
  },
  {
    name: "word1_always_false",
    edge: "Word(1n) = 1",
    law: "  for +w: Word(1n)\n  {w == WCon{False{}, WNil{}} : Word(1n)}",
    cex: "K.word_eq(1n, WCon{True{}, WNil{}}, WCon{False{}, WNil{}})",
  },
  {
    name: "word3_inc_ne_zero",
    edge: "Word(3n) = 7 wraps to 0",
    law: "  for +w: Word(3n)\n  {Word.inc(3n, w) != WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}} : Word(3n)}",
    cex: "Bool.not(K.word_eq(3n, Word.inc(3n, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}), WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}))",
  },
  {
    name: "word_n_is_nil",
    edge: "Word(n) at n=1",
    law: "  for +n: Nat\n  for +w: Word(n)\n  {K.word_is_nil(n, w) == True{} : Bool}",
    cex: "K.word_is_nil(1n, WCon{False{}, WNil{}})",
  },

  // --- 5. Nested containers false only at edges (10 laws) ---
  {
    name: "pixel_r_lt_max",
    edge: "Pixel{4294967295, 0, 0}",
    law: "  for +p: K.Pixel\n  {U32.is_lt(K.pix_r(p), 4294967295) == True{} : Bool}",
    cex: "U32.is_lt(K.pix_r(K.Pixel{4294967295, 0, 0}), 4294967295)",
  },
  {
    name: "token_u32_lt_max",
    edge: "TNum{4294967295}",
    law: "  for +t: K.Token\n  {K.tok_lt_max(t) == True{} : Bool}",
    cex: "K.tok_lt_max(K.TNum{4294967295})",
  },
  {
    name: "token_char_no_surrogate",
    edge: "TChr{Chr{55296}}",
    law: "  for +t: K.Token\n  {K.tok_no_surr(t) == True{} : Bool}",
    cex: "K.tok_no_surr(K.TChr{Chr{55296}})",
  },
  {
    name: "list_u32_all_lt_max",
    edge: "[4294967295]",
    law: "  for +xs: List<&2, U32>\n  {K.list_all_lt_max(xs) == True{} : Bool}",
    cex: "K.list_all_lt_max(4294967295 <> Nil{})",
  },
  {
    name: "tree_u32_all_nz",
    edge: "UNode{ULeaf{}, 0, ULeaf{}}",
    law: "  for +t: K.UTree\n  {K.tree_all_nz(t) == True{} : Bool}",
    cex: "K.tree_all_nz(K.UNode{K.ULeaf{}, 0, K.ULeaf{}})",
  },
  {
    name: "array_u32_all_lt_max",
    edge: "ALeaf{4294967295}",
    law: "  for a: Array<U32>\n  {K.arr_all_lt_max(a) == True{} : Bool}",
    cex: "K.arr_all_lt_max(ALeaf{4294967295})",
  },
  {
    name: "maybe_u32_some_nz",
    edge: "Some{0}",
    law: "  for +m: Maybe<&2, U32>\n  {K.opt_nz(m) == True{} : Bool}",
    cex: "K.opt_nz(Some{0})",
  },
  {
    name: "pair_u32_char_edge",
    edge: "(4294967295, Chr{55296})",
    law: "  for p: U32 & Char\n  {K.pair_ok(p) == True{} : Bool}",
    cex: "K.pair_ok((4294967295, Chr{55296}))",
  },
  {
    name: "string_no_surr_or_high",
    edge: "SCon{Chr{55296}, SNil{}}",
    law: "  for +s: String\n  {K.str_no_surr_or_high(s) == True{} : Bool}",
    cex: "K.str_no_surr_or_high(SCon{Chr{55296}, SNil{}})",
  },
  {
    name: "list_word_nonempty",
    edge: "n=0, [WNil{}]",
    law: "  for +n: Nat\n  for +xs: List<&2, Word(n)>\n  {K.list_word_all_nonempty(n, xs) == True{} : Bool}",
    cex: "K.list_word_all_nonempty(0n, WNil{} <> Nil{})",
  },
  {
    name: "sized_not_differs",
    edge: "Sized{0n, WNil{}}",
    law: "  for +s: K.Sized\n  {K.sized_not(s) != s : K.Sized}",
    cex: "Bool.not(K.word_eq(0n, Word.not(0n, WNil{}), WNil{}))",
  },
];

describe("46 edge-case false laws stay refused", () => {
  test("every false law is falsified by Bend's own runtime, passes --read-back, and is refused by AnTT", async () => {
    expect(FALSE_EDGE_LAWS.length).toBeGreaterThanOrEqual(40);
    const base = mkdtempSync(join(tmpdir(), "b2r-edge-false-"));
    try {
      const kPath = join(base, "kernel.bend");
      const lPath = join(base, "LAWS.bend");
      const cexPath = join(base, "cex.bend");
      writeFileSync(kPath, KERNEL_SRC);
      const lawsSrc = [
        "import Base",
        "import ./kernel.bend as K",
        "",
        ...FALSE_EDGE_LAWS.map((f) => `law ${f.name}:\n${f.law}\n`),
      ].join("\n");
      writeFileSync(lPath, lawsSrc);

      // 1. Typecheck and run all 46 concrete edge counterexamples in Bend's own runtime!
      const cexSrc = [
        "import Base",
        "import ./kernel.bend as K",
        "",
        ...FALSE_EDGE_LAWS.map((f) => `def cex_${f.name}() -> Bool:\n  ${f.cex}\n`),
      ].join("\n");
      writeFileSync(cexPath, cexSrc);
      const { compilerDir } = resolveCompilerCache(defaultLock);
      const oraclePath = join(base, "run_cex.mjs");
      writeFileSync(
        oraclePath,
        [
          `import CEX from ${JSON.stringify(cexPath)};`,
          `const names = ${JSON.stringify(FALSE_EDGE_LAWS.map((f) => f.name))};`,
          `const out = {};`,
          `for (const n of names) {`,
          `  const v = CEX["cex_" + n]();`,
          `  out[n] = typeof v === "boolean" ? v : v && v.$ === "False" ? false : v && v.$ === "True" ? true : String(v);`,
          `}`,
          `console.log(JSON.stringify(out));`,
        ].join("\n"),
      );
      const preload = join(compilerDir, "bend2/main.ts");
      const proc = Bun.spawnSync(["bun", "--preload", process.platform === "win32" ? join(import.meta.dir, "../scripts/bend-preload.ts") : preload, oraclePath], {
        cwd: base,
        env: process.env,
        stdout: "pipe",
        stderr: "pipe",
        timeout: 30_000,
      });
      expect(proc.exitCode, proc.stderr.toString()).toBe(0);
      const runtimeResults: unknown = JSON.parse(proc.stdout.toString().trim());
      if (!runtimeResults || typeof runtimeResults !== "object") throw new Error("Missing Bend runtime results");
      const results = new Map<string, unknown>(Object.entries(runtimeResults));
      for (const f of FALSE_EDGE_LAWS) {
        expect(results.get(f.name), `Bend runtime counterexample for ${f.name} (${f.edge}) must be false`).toBe(false);
      }

      // 2. Translate with bend2rattle, confirm limits are emitted, and confirm --read-back accepts all 46 laws!
      const crateDir = join(base, "crate");
      mkdirSync(crateDir, { recursive: true });
      const bundle = await loadVerifiedBendBundle({
        compilerLockPath: defaultLock,
        kernelPath: kPath,
        lawsPath: lPath,
        allowUnprovedLaws: true,
        structural: true,
      });
      const ir = extractIrModule(bundle, { structural: true });
      expect(ir.laws.length).toBe(FALSE_EDGE_LAWS.length);
      for (const law of ir.laws) {
        expect(law.limits?.length ?? 0, `expected automatic limit on ${law.shortName}`).toBeGreaterThan(0);
      }
      const emitted = emitRattleCrate(bundle, ir, { crateName: "edge_false", lawsSource: lawsSrc });
      for (const file of emitted.files) {
        const dst = join(crateDir, file.relPath);
        mkdirSync(join(dst, ".."), { recursive: true });
        writeFileSync(dst, file.content);
      }
      const specText = readFileSync(join(crateDir, "specs/Lib.antt"), "utf8");
      const proofsText = readFileSync(join(crateDir, "proofs/Lib.antt"), "utf8");

      const report = await roundtrip(await compiler(), kPath, crateDir, { laws: lPath });
      expect(report.unread).toEqual([]);
      expect(report.outside).toEqual([]);
      expect(report.laws).toBe(FALSE_EDGE_LAWS.length);

      // 3. Verify AnTT refuses EVERY SINGLE ONE of the 46 false laws individually!
      const resolved = resolveAnTT();
      if (!resolved) return;
      setupAnTTDeps(base, resolved);
      const batch = await runAnTTBatch(
        base,
        join(base, "antt_batch"),
        "Suite",
        FALSE_EDGE_LAWS.map((f) => ({
          id: f.name,
          specContent: specText,
          verifyContent: extractSingleLawVerify(f.name, proofsText, f.name),
        })),
        resolved,
        { jobs: 4, timeoutMs: 120_000 },
      );
      expect(batch.exitCode).not.toBe(0);
      for (const f of FALSE_EDGE_LAWS) {
        const r = batch.results.get(f.name)!;
        expect(r.ok, `AnTT unexpectedly accepted false law ${f.name} (${f.edge})`).toBe(false);
        expect(r.verifyAdmitted, `false law ${f.name} must have 0 admitted lemmas`).toBe(0);
        expect(r.verifyRejected, `false law ${f.name} must be rejected`).toBeGreaterThanOrEqual(1);
      }
    } finally {
      rmSync(base, { recursive: true, force: true });
    }
  }, 120_000);
});
