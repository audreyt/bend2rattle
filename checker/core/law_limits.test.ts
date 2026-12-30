// not Bend: this test driver mutates generated files and replays them with Bend.
import { afterAll, describe, expect, test } from "bun:test";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { compiler, Source, type Book } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkLawsCore } from "./laws.ts";

const REPO = resolve(dirname(import.meta.path), "../..");
const LOCK = join(REPO, "bend-compiler.lock.json");
const CLI = join(REPO, "src/cli.ts");

const engine = await compiler();
const scratch = mkdtempSync(join(tmpdir(), "b2r-readback-limits-"));
afterAll(() => { rmSync(scratch, { recursive: true, force: true }); });

function forkBook(book: Book): Book {
  return {
    ...book,
    order: [...book.order],
    ctrs: { ...book.ctrs },
    tlds: { ...book.tlds },
    tmps: Object.fromEntries(Object.entries(book.tmps).map(([k, v]) => [k, new Map(v)])),
  };
}

function buildCrate(tag: string, kernelSrc: string, lawsSrc: string, lawsModule = true) {
  const dir = join(scratch, tag);
  mkdirSync(dir, { recursive: true });
  const kernel = join(dir, "kernel.bend");
  const laws = join(dir, "LAWS.bend");
  writeFileSync(kernel, kernelSrc);
  writeFileSync(laws, lawsSrc);
  const args = [
    "bun", CLI,
    "--structural",
    "--compiler-lock", LOCK,
    "--crate-name", tag.replace(/\W/g, "_"),
    "--kernel", kernel,
    "--laws", laws,
    "--allow-unproved-laws",
    "--out", dir,
  ];
  if (lawsModule) args.push("--laws-module");
  const proc = Bun.spawnSync(args, { cwd: REPO, stderr: "pipe", stdout: "pipe", timeout: 15_000 });
  if (proc.exitCode !== 0) {
    throw new Error(`cli.ts failed for ${tag}: ${proc.stderr.toString()}`);
  }
  return { dir, kernel, laws };
}

function cloneAndMutate(
  src: { dir: string; kernel: string; laws: string },
  tag: string,
  relFile: string,
  oldText: string,
  newText: string,
) {
  const dir = join(scratch, tag);
  cpSync(src.dir, dir, { recursive: true });
  const target = join(dir, relFile);
  const orig = readFileSync(target, "utf8");
  expect(orig).toContain(oldText);
  writeFileSync(target, orig.replace(oldText, newText));
  return { dir, kernel: join(dir, "kernel.bend"), laws: join(dir, "LAWS.bend") };
}

const u32Crate = buildCrate(
  "u32_char",
  `import Base

type NonZeroU32 is Data:
  NZ{v: U32, -nz: {U32.is_eq(v, 0) == False{} : Bool}}

def u32_id(a: U32) -> U32: a
def nat_id(n: Nat) -> Nat: n
def nz_val(d: NonZeroU32) -> U32:
  match d:
    case NZ{v, _}: v
`,
  `import Base
import ./kernel.bend as K

law add_zero:
  for +a: U32
  {U32.add(a, 0) == a : U32}

law sub_zero:
  for +a: U32
  {U32.sub(a, 0) == a : U32}

law not_not:
  for +a: U32
  {U32.not(U32.not(a)) == a : U32}

law from_to_nat:
  for +a: U32
  {U32.from_nat(U32.to_nat(a)) == a : U32}

law hand_limit_still_works:
  for +a: U32
  for fits: {U32.is_le(a, 4294967295) == True{} : Bool}
  {U32.add(a, 0) == a : U32}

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

law plain_nat:
  for +n: Nat
  {K.nat_id(n) == n : Nat}
`,
);

const wordCrate = buildCrate(
  "words",
  `import Base
def w0_id(w: Word(0n)) -> Word(0n): w
`,
  `import Base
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
);

const containerCrate = buildCrate(
  "containers",
  `import Base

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

def str_add0(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{c, t}: SCon{Char.from_u32(U32.add(Char.to_u32(c), 0)), str_add0(t)}

def deep_add0(xs: List<&2, Maybe<&2, U32>>) -> List<&2, Maybe<&2, U32>>:
  match xs:
    case Nil{}: Nil{}
    case None{} <> t: None{} <> deep_add0(t)
    case Some{u} <> t: Some{U32.add(u, 0)} <> deep_add0(t)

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
`,
  `import Base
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
  for +xs: List<&2, Maybe<&2, U32>>
  {K.deep_add0(xs) == xs : List<&2, Maybe<&2, U32>>}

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
`,
);

const choiceCrate = buildCrate(
  "choice_fam",
  `import Base
type BoxU is Data:
  BU{x: U32}
type BoxN is Data:
  BN{x: Nat}
def Choice(b: Bool) -> Data:
  match b:
    case True{}: BoxU
    case False{}: BoxN
def choice_id(b: Bool, c: Choice(b)) -> Choice(b):
  match b c:
    case True{} BU{x}: BU{U32.add(x, 0)}
    case False{} BN{x}: BN{x}
`,
  `import Base
import ./kernel.bend as K

law choice_roundtrip:
  for +b: Bool
  for +c: K.Choice(b)
  {K.choice_id(b, c) == c : K.Choice(b)}
`,
);

const deepSigmaCrate = buildCrate(
  "deep_sigma",
  `import Base
def sigma_add0(p: +Sigma<U32, (_) => Char>) -> +Sigma<U32, (_) => Char>:
  match p:
    case Tuple{u, c}: Tuple{U32.add(u, 0), Char.from_u32(U32.add(Char.to_u32(c), 0))}
def deep_sigma(xs: List<&2, Maybe<&2, +Sigma<U32, (_) => Char>>>) -> List<&2, Maybe<&2, +Sigma<U32, (_) => Char>>>:
  match xs:
    case Nil{}: Nil{}
    case None{} <> t: None{} <> deep_sigma(t)
    case Some{p} <> t: Some{sigma_add0(p)} <> deep_sigma(t)
`,
  `import Base
import ./kernel.bend as K

law deep_sigma_roundtrip:
  for +xs: List<&2, Maybe<&2, +Sigma<U32, (_) => Char>>>
  {K.deep_sigma(xs) == xs : List<&2, Maybe<&2, +Sigma<U32, (_) => Char>>>}
`,
);

const vecCrate = buildCrate(
  "vec_fam",
  `import Base
type Vec.Nil is Data:
  VNil{}
type Vec.Con<p: Data> is Data:
  VCon{head: U32, tail: p}
def Vec(n: Nat) -> Data:
  match n:
    case 0n: Vec.Nil
    case 1n+m: Vec.Con<Vec(m)>
def vec_add0(n: Nat, v: Vec(n)) -> Vec(n):
  match n v:
    case 0n VNil{}: VNil{}
    case 1n+m VCon{h, t}: VCon{U32.add(h, 0), vec_add0(m, t)}
`,
  `import Base
import ./kernel.bend as K

law vec_roundtrip:
  for +n: Nat
  for +v: K.Vec(n)
  {K.vec_add0(n, v) == v : K.Vec(n)}
`,
);

const coreStringCrate = buildCrate(
  "core_str",
  `import Base
def keep(s: String) -> String: s
def keep_list(xs: List<&2, String>) -> List<&2, String>: xs
`,
  `import Base
import ./kernel.bend as K

law str_keep:
  for +s: String
  {K.keep(s) == s : String}

law list_str_keep:
  for +xs: List<&2, String>
  {K.keep_list(xs) == xs : List<&2, String>}
`,
);

describe("read-back verifies added law limits in Bend", () => {
  test("U32 identity needs no hypothesis and Bend refuses a domain missing the maximum", async () => {
    const crate = buildCrate(
      "identity",
      "import Base\n\ndef u32_id(a: U32) -> U32: a\n",
      `import Base
import ./kernel.bend as K

law identity:
  for +a: U32
  {K.u32_id(a) == a : U32}
`,
    );
    const honest = await roundtrip(engine, crate.kernel, crate.dir, { laws: crate.laws });
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.lawsCheckedBy).toEqual({ identity: "core" });
    expect(readFileSync(join(crate.dir, "roundtrip/LawsCore.bend"), "utf8")).toContain("x0 => on_word(x0,");

    const changed = cloneAndMutate(crate, "identity_short", "src/laws.rt",
      "leb a 4294967295 ≡ true →", "leb a 4294967294 ≡ true →");
    const refused = await roundtrip(engine, changed.kernel, changed.dir, { laws: changed.laws });
    expect(refused.laws).toBe(0);
    expect(refused.unread.find((p) => p.name === "law identity")?.reason).toMatch(/Location:\s+from_rattle_identity\b/);
  }, 15_000);

  test("nested records keep the U32, Char and Word field domains", async () => {
    const crate = buildCrate(
      "nested",
      `import Base
type Inner is Data:
  Inner{code: Char, bits: Word(3n)}
type Outer is Data:
  Outer{count: U32, inner: Inner}
def keep(x: Outer) -> Outer: x
`,
      `import Base
import ./kernel.bend as K

law nested:
  for +x: K.Outer
  {K.keep(x) == x : K.Outer}
`,
    );
    const report = await roundtrip(engine, crate.kernel, crate.dir, { laws: crate.laws });
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.laws).toBe(1);
    const proof = readFileSync(join(crate.dir, "roundtrip/Back.bend"), "utf8");
    expect(proof).toContain("LL.lim_char_le_max");
    expect(proof).toContain("LL.lim_u32_le_max");
    expect(proof).toContain("dom_b2r_word_len(3n,");
  }, 15_000);

  test("a recursive list limit cannot change the word width for the tail", async () => {
    const crate = buildCrate(
      "word_list",
      "import Base\n\ndef keep(n: Nat, xs: List<&2, Word(n)>) -> List<&2, Word(n)>: xs\n",
      `import Base
import ./kernel.bend as K

law kept:
  for +n: Nat
  for +xs: List<&2, Word(n)>
  {K.keep(n, xs) == xs : List<&2, Word(n)>}
`,
    );
    const honest = await roundtrip(engine, crate.kernel, crate.dir, { laws: crate.laws });
    expect(honest.unread).toEqual([]);
    expect(honest.laws).toBe(1);
    const changed = cloneAndMutate(crate, "word_list_short", "specs/Lib.antt",
      "b2r_in_ListWord (i0) (v1)", "b2r_in_ListWord (0) (v1)");
    const refused = await roundtrip(engine, changed.kernel, changed.dir, { laws: changed.laws });
    expect(refused.laws).toBe(0);
    expect(refused.unread).toContainEqual({ name: "law kept", reason: "recursive law limit b2r_in_ListWord changes its index" });
  }, 15_000);

  test("accepts honest U32, Char, Word, container, and core String crates", async () => {
    for (const [label, crate, lawCount] of [
      ["u32_char", u32Crate, 10],
      ["words", wordCrate, 4],
      ["containers", containerCrate, 12],
      ["deep_sigma", deepSigmaCrate, 1],
      ["core_str", coreStringCrate, 2],
    ] as const) {
      const report = await roundtrip(engine, crate.kernel, crate.dir, { laws: crate.laws });
      expect(report.unread, `${label}: ${JSON.stringify(report.unread)}`).toEqual([]);
      expect(report.outside, `${label}: ${JSON.stringify(report.outside)}`).toEqual([]);
      expect(report.laws).toBe(lawCount);
    }
    // Custom indexed families Vec(n) and Choice(b) verify their law limits in Bend cleanly.
    for (const [label, crate] of [["vec_fam", vecCrate], ["choice_fam", choiceCrate]] as const) {
      const rep = await roundtrip(engine, crate.kernel, crate.dir, { laws: crate.laws });
      expect(rep.laws, label).toBe(1);
      expect(rep.unread.filter((p) => p.name.startsWith("law ") || p.name.startsWith("b2r_")), label).toEqual([]);
    }
    // Core String crate must check 100% in core with zero fallback.
    const coreRes = await checkLawsCore(engine, coreStringCrate.kernel, coreStringCrate.laws, coreStringCrate.dir);
    expect(coreRes.errors).toEqual([]);
    expect(coreRes.fallback).toEqual([]);
    expect(coreRes.checked).toEqual(["str_keep", "list_str_keep"]);
  }, 60_000);

  test("accepts witness-mode crate (limits in src/kernel.rt)", async () => {
    const wit = buildCrate(
      "u32_witness",
      `import Base\ndef u32_id(a: U32) -> U32: a\n`,
      `import Base\nimport ./kernel.bend as K\n\nlaw add_zero:\n  for +a: U32\n  {U32.add(a, 0) == a : U32}\n`,
      false,
    );
    const report = await roundtrip(engine, wit.kernel, wit.dir, { laws: wit.laws });
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.laws).toBe(1);
  }, 30_000);

  const FORGED_LAWS: readonly (readonly [string, typeof u32Crate, string, string])[] = [
    ["U32 tighter cap (4294967294)", u32Crate,
      "pub fn add_zero()\n    ensures {\n        (a : ℕ) →\n        leb a 4294967295 ≡ true →",
      "pub fn add_zero()\n    ensures {\n        (a : ℕ) →\n        leb a 4294967294 ≡ true →"],
    ["U32 strict inequality (ltb a 4294967295)", u32Crate,
      "pub fn add_zero()\n    ensures {\n        (a : ℕ) →\n        leb a 4294967295 ≡ true →",
      "pub fn add_zero()\n    ensures {\n        (a : ℕ) →\n        ltb a 4294967295 ≡ true →"],
    ["U32 extra nonzero exclusion", u32Crate,
      "pub fn add_zero()\n    ensures {\n        (a : ℕ) →\n        leb a 4294967295 ≡ true →",
      "pub fn add_zero()\n    ensures {\n        (a : ℕ) →\n        leb a 4294967295 ≡ true →\n        a ≢ 0 →"],
    ["Char Unicode scalar cap (1114111)", u32Crate,
      "pub fn char_roundtrip()\n    ensures {\n        (c : ℕ) →\n        leb c 4294967295 ≡ true →",
      "pub fn char_roundtrip()\n    ensures {\n        (c : ℕ) →\n        leb c 1114111 ≡ true →"],
    ["Char surrogate exclusion (c ≢ 55296)", u32Crate,
      "pub fn char_roundtrip()\n    ensures {\n        (c : ℕ) →\n        leb c 4294967295 ≡ true →",
      "pub fn char_roundtrip()\n    ensures {\n        (c : ℕ) →\n        leb c 4294967295 ≡ true →\n        c ≢ 55296 →"],
    ["Nat binder given U32 cap", u32Crate,
      "pub fn plain_nat()\n    ensures {\n        (n : ℕ) →\n        nat_id n ≡ n",
      "pub fn plain_nat()\n    ensures {\n        (n : ℕ) →\n        leb n 4294967295 ≡ true →\n        nat_id n ≡ n"],
    ["constant true condition (leb 0 7) as limit", u32Crate,
      "pub fn plain_nat()\n    ensures {\n        (n : ℕ) →\n        nat_id n ≡ n",
      "pub fn plain_nat()\n    ensures {\n        (n : ℕ) →\n        leb 0 7 ≡ true →\n        nat_id n ≡ n"],
    ["kernel function inside limit", u32Crate,
      "pub fn add_zero()\n    ensures {\n        (a : ℕ) →\n        leb a 4294967295 ≡ true →",
      "pub fn add_zero()\n    ensures {\n        (a : ℕ) →\n        leb (u32_id a) 4294967295 ≡ true →"],
    ["Word(3n) wrong length 4", wordCrate,
      "b2r_word_len w ≡ 3 →",
      "b2r_word_len w ≡ 4 →"],
    ["Word(n) shifted length n + 1", wordCrate,
      "b2r_word_len w ≡ n →",
      "b2r_word_len w ≡ n + 1 →"],
    ["core String flipped limit polarity (false)", coreStringCrate,
      "b2r_in_Text s ≡ true →",
      "b2r_in_Text s ≡ false →"],
  ];

  for (const [idx, [label, base, oldText, newText]] of FORGED_LAWS.entries()) {
    test(`refuses forged src/laws.rt: ${label}`, async () => {
      const m = cloneAndMutate(base, `forge-rt-${idx}`, "src/laws.rt", oldText, newText);
      const report = await roundtrip(engine, m.kernel, m.dir, { laws: m.laws });
      expect(report.unread.length).toBeGreaterThan(0);
    }, 30_000);
  }

  const FORGED_SPECS: readonly (readonly [string, typeof u32Crate, string, string])[] = [
    ["core b2r_in_Text cap 4294967294", coreStringCrate,
      "b2r_in_Text (SCon v0 v1) = (((leb (v0) (4294967295))) && ((b2r_in_Text (v1))))",
      "b2r_in_Text (SCon v0 v1) = (((leb (v0) (4294967294))) && ((b2r_in_Text (v1))))"],
    ["core b2r_in_Text Unicode cap 1114111", coreStringCrate,
      "b2r_in_Text (SCon v0 v1) = (((leb (v0) (4294967295))) && ((b2r_in_Text (v1))))",
      "b2r_in_Text (SCon v0 v1) = (((leb (v0) (1114111))) && ((b2r_in_Text (v1))))"],
    ["core b2r_in_Text SNil = false", coreStringCrate,
      "b2r_in_Text SNil = true",
      "b2r_in_Text SNil = false"],
    ["b2r_word_len step + 2", wordCrate,
      "b2r_word_len (WCon v0 v1) = ((1) + ((b2r_word_len (v1))))",
      "b2r_word_len (WCon v0 v1) = ((2) + ((b2r_word_len (v1))))"],
    ["b2r_word_len WNil = 1", wordCrate,
      "b2r_word_len WNil = 0",
      "b2r_word_len WNil = 1"],
    ["b2r_in_ListU32 cap 4294967294", containerCrate,
      "b2r_in_ListU32 (ConU32 v0 v1) = (((leb (v0) (4294967295))) && ((b2r_in_ListU32 (v1))))",
      "b2r_in_ListU32 (ConU32 v0 v1) = (((leb (v0) (4294967294))) && ((b2r_in_ListU32 (v1))))"],
    ["b2r_in_Pixel cap 4294967294", containerCrate,
      "b2r_in_Pixel (MkPixel v0 v1 v2) = (((leb (v0) (4294967295)))",
      "b2r_in_Pixel (MkPixel v0 v1 v2) = (((leb (v0) (4294967294)))"],
    ["b2r_in_ArrayU32 cap 4294967294", containerCrate,
      "b2r_in_ArrayU32 (ALeafU32 v0) = (leb (v0) (4294967295))",
      "b2r_in_ArrayU32 (ALeafU32 v0) = (leb (v0) (4294967294))"],
    ["mutual b2r_in_Expr cap 4294967294", containerCrate,
      "b2r_in_Expr (ELit v0) = (leb (v0) (4294967295))",
      "b2r_in_Expr (ELit v0) = (leb (v0) (4294967294))"],
    ["Nat-family b2r_len_Vec_ConVec2 step + 2", vecCrate,
      "b2r_len_Vec_ConVec2 (VConVec2 v0 v1) = ((1) + ((b2r_len_Vec2 (v1))))",
      "b2r_len_Vec_ConVec2 (VConVec2 v0 v1) = ((2) + ((b2r_len_Vec2 (v1))))"],
    ["Nat-family b2r_in_Vec_ConVec2 cap 4294967294", vecCrate,
      "b2r_in_Vec_ConVec2 (VConVec2 v0 v1) = (((leb (v0) (4294967295))) && ((b2r_in_Vec2 (v1))))",
      "b2r_in_Vec_ConVec2 (VConVec2 v0 v1) = (((leb (v0) (4294967294))) && ((b2r_in_Vec2 (v1))))"],
    ["stray unread b2r_in_fake in specs/Lib.antt", coreStringCrate,
      "b2r_in_Text SNil = true",
      "b2r_in_Text SNil = true\n\nabbrev pub b2r_in_fake : ℕ → Bool\nb2r_in_fake x = true"],
  ];

  for (const [idx, [label, base, oldText, newText]] of FORGED_SPECS.entries()) {
    test(`refuses forged specs/Lib.antt: ${label}`, async () => {
      const m = cloneAndMutate(base, `forge-spec-${idx}`, "specs/Lib.antt", oldText, newText);
      const report = await roundtrip(engine, m.kernel, m.dir, { laws: m.laws });
      expect(report.unread.length).toBeGreaterThan(0);
    }, 30_000);
  }

  test("Bend directly refuses forged LawsCore.bend against trusted laws_core.bend", async () => {
    const res = await checkLawsCore(engine, coreStringCrate.kernel, coreStringCrate.laws, coreStringCrate.dir);
    expect(res.errors).toEqual([]);
    const proofPath = res.proofFile!;
    const honest = readFileSync(proofPath, "utf8");

    // Change the file item and its printed line together, leaving the equation tree intact.
    const line = "b2r_in_Text SNil = true";
    const changed = honest.replaceAll(line, "b2r_in_Text SNil = false");
    expect(changed).not.toBe(honest);
    const changedPath = join(dirname(proofPath), "ChangedSpec.bend");
    writeFileSync(changedPath, changed);
    await expect(new Source(engine, coreStringCrate.kernel, coreStringCrate.laws).checkFile(changedPath))
      .rejects.toThrow(/Location: text_lim_b2r_in_Text_0/);

    const checkTampered = async (label: string, replaceFrom: string, replaceTo: string) => {
      expect(honest, label).toContain(replaceFrom);
      const forgedPath = join(dirname(proofPath), `Forged_${label}.bend`);
      writeFileSync(forgedPath, honest.replace(replaceFrom, replaceTo));
      const book = forkBook(engine.base);
      let rejected = false;
      try {
        await engine.bend.book_load(book, forgedPath, "", new Map(engine.seen));
        engine.bend.book_valid(book, engine.base.order.length);
      } catch {
        rejected = true;
      }
      expect(rejected, `expected Bend to reject forged LawsCore.bend (${label})`).toBe(true);
      return forgedPath;
    };

    // 1. Forge lim_b2r_in_Text to ignore spec bound (returns True{} while spec checks 4294967295): mean_lim fails!
    await checkTampered(
      "fake_true_lim",
      'Bool.and(B.bin_is_le(B.u32_to_bin(v0), B.dec_to_bin("4294967295")), lim_b2r_in_Text(v1))',
      "True{}",
    );
    // 2. Mutate the actual SCon limit, not the earlier Nu pattern that
    // recognizes a character bound in the generic law interpreter.
    const cap = 'Ap{Ap{Nm{"leb"}, Pa{Nm{"v0"}}}, Pa{Nu{"4294967295"}}}';
    expect(honest.split(cap)).toHaveLength(2);
    const forgedLimit = await checkTampered(
      "forged_spec_const",
      cap,
      cap.replace("4294967295", "4294967294"),
    );
    await expect(new Source(engine, coreStringCrate.kernel, coreStringCrate.laws).checkFile(forgedLimit))
      .rejects.toThrow(/Location: text_lim_b2r_in_Text_1\b/);
    // 3. Forge CLimit on a constant-true `leb 0 7 ≡ true` in rt_str_keep: has_bound_var rejects!
    await checkTampered(
      "const_limit",
      'Ap{Nm{"b2r_in_Text"}, Nm{"s"}}',
      'Ap{Ap{Nm{"leb"}, Nu{"0"}}, Nu{"7"}}',
    );
  }, 30_000);
});
