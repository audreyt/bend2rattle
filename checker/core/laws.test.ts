import { afterAll, expect, test } from "bun:test";
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { compiler, type Book } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkLawsCore } from "./laws.ts";

const REPO = resolve(dirname(import.meta.path), "../..");
const CORE_BEND = join(dirname(import.meta.path), "laws_core.bend");
const LOCK = join(REPO, "bend-compiler.lock.json");
const CLI = join(REPO, "src/cli.ts");

const engine = await compiler();
const scratch = mkdtempSync(join(tmpdir(), "b2r-core-laws-test-"));
afterAll(() => { rmSync(scratch, { recursive: true, force: true }); });

function translate(crateName: string, kernelPath: string, lawsPath: string, outDir: string) {
  const proc = Bun.spawnSync([
    "bun", CLI,
    "--structural",
    "--compiler-lock", LOCK,
    "--crate-name", crateName,
    "--kernel", kernelPath,
    "--laws", lawsPath,
    "--laws-module",
    "--allow-unproved-laws",
    "--out", outDir,
  ], { cwd: REPO, stderr: "pipe", stdout: "pipe" });
  if (proc.exitCode !== 0) {
    throw new Error(`cli.ts failed for ${crateName}: ${proc.stderr.toString()}`);
  }
}

const translated = new Map<string, { kernel: string; laws: string; crate: string }>();
function getExample(name: string) {
  const cached = translated.get(name);
  if (cached) return cached;
  const kfile = name === "press" ? "press_kernel.bend" : "kernel.bend";
  const kernel = join(REPO, "examples", name, kfile);
  const laws = join(REPO, "examples", name, "LAWS.bend");
  const crate = join(scratch, `ex-${name}`);
  translate(name, kernel, laws, crate);
  const entry = { kernel, laws, crate };
  translated.set(name, entry);
  return entry;
}

function forkBook(book: Book): Book {
  return {
    ...book,
    order: [...book.order],
    ctrs: { ...book.ctrs },
    tlds: { ...book.tlds },
    tmps: Object.fromEntries(Object.entries(book.tmps).map(([k, v]) => [k, new Map(v)])),
  };
}

function makeCrate(
  tag: string,
  files: { kernel: string; laws: string; spec: string; kernelRt: string; lawsRt: string; libRt?: string; manifest: object },
) {
  const dir = join(scratch, tag);
  mkdirSync(join(dir, "src"), { recursive: true });
  mkdirSync(join(dir, "specs"), { recursive: true });
  const kernel = join(dir, "kernel.bend");
  const laws = join(dir, "LAWS.bend");
  writeFileSync(kernel, files.kernel);
  writeFileSync(laws, files.laws);
  writeFileSync(join(dir, "specs/Lib.antt"), files.spec);
  writeFileSync(join(dir, "src/kernel.rt"), files.kernelRt);
  writeFileSync(join(dir, "src/laws.rt"), files.lawsRt);
  writeFileSync(join(dir, "src/lib.rt"), files.libRt ?? "pub mod kernel;\npub mod laws;\n");
  writeFileSync(join(dir, "BUILD.bazel"), 'rattle_library(\n    name = "x",\n)\n');
  writeFileSync(join(dir, "bend2rattle.manifest.json"), JSON.stringify(files.manifest));
  return { dir, kernel, laws };
}

// ===========================================================================
// 1. Standalone trusted core (`laws_core.bend`)
// ===========================================================================

test("laws_core.bend checks standalone with zero holes and zero @unsafe", async () => {
  const src = readFileSync(CORE_BEND, "utf8");
  expect(src).not.toContain("@unsafe");
  expect(src).not.toContain("sorry");
  const book = forkBook(engine.base);
  await engine.bend.book_load(book, CORE_BEND, "", new Map(engine.seen));
  engine.bend.book_valid(book, engine.base.order.length);
  expect(book.hols).toBe(0);
  for (const [k, d] of Object.entries(book.tlds)) {
    if (d.$ === "Def" && d.u && !(k in engine.base.tlds)) {
      throw new Error(`unexpected @unsafe def: ${k}`);
    }
  }
  // Directly verify parseability guards reject forged syntax trees.
  const check = forkBook(book);
  const done = check.order.length;
  engine.bend.parse_book(check, "", `
law forged_upn_rejected:
  {term_reads(Ap{Nm{"up"}, Em{}, Nm{"n"}}, 0n) == False{} : Bool}
def forged_upn_rejected(): {==}

law forged_prec_rejected:
  {term_reads(Op{"*", Sp{1n}, Op{"+", Sp{1n}, Nm{"x"}, Sp{1n}, Nu{"1"}}, Sp{1n}, Nu{"2"}}, 0n) == False{} : Bool}
def forged_prec_rejected(): {==}

law hidden_cond_in_type_rejected:
  {is_bend_type("{a == b : Nat}") == False{} : Bool}
def hidden_cond_in_type_rejected(): {==}

law arrow_in_type_rejected:
  {is_bend_type("Nat -> Nat") == False{} : Bool}
def arrow_in_type_rejected(): {==}

law character_read:
  {term_reads(Ap{Nm{"SCon"}, Sp{1n}, Nu{"97"}}, 0n) == True{} : Bool}
def character_read(): {==}

law character_above_32_bits_rejected:
  {term_reads(Ap{Nm{"SCon"}, Sp{1n}, Nu{"4294967393"}}, 0n) == False{} : Bool}
def character_above_32_bits_rejected(): {==}

law computed_character_rejected:
  {term_reads(Ap{Nm{"specs.SCon"}, Sp{1n}, Pa{Op{"*", Sp{1n}, Nu{"99999"}, Sp{1n}, Nu{"99999"}}}}, 0n) == False{} : Bool}
def computed_character_rejected(): {==}

law plus_only_marks_a_container:
  {[is_bend_type("+List<Nat>"), is_bend_type("+Nat -> Nat"), is_bend_type("+List<{a == b : Nat}>")] == [True{}, False{}, False{}] : List<&2, Bool>}
def plus_only_marks_a_container(): {==}
`, "", {});
  engine.bend.book_valid(check, done);
});

// ===========================================================================
// 2. All 5 examples (148/148 laws, zero fallback, zero errors)
// ===========================================================================

for (const [ex, count] of [
  ["transfer", 1],
  ["laws", 5],
  ["lists", 13],
  ["checkin", 31],
  ["press", 98],
] as const) {
  test(`example ${ex} checks all ${count} laws in the one-tree core`, async () => {
    const { kernel, laws, crate } = getExample(ex);
    const res = await checkLawsCore(engine, kernel, laws, crate);
    expect(res.errors).toEqual([]);
    expect(res.fallback).toEqual([]);
    expect(res.outside).toEqual([]);
    expect(res.checked.length).toBe(count);
    expect(res.proofFile && existsSync(res.proofFile)).toBe(true);
    const proof = readFileSync(res.proofFile!, "utf8");
    expect(proof).toContain("import ./laws_core.bend as C");
    for (const name of res.checked) {
      expect(proof).toContain(`law text_rt_${name}:`);
      expect(proof).toContain(`law reads_rt_${name}:`);
      expect(proof).toContain(`law text_bend_${name}:`);
      expect(proof).toContain(`law reads_bend_${name}:`);
      expect(proof).toContain(`law from_rattle_${name}:`);
      expect(proof).toContain(`law to_rattle_${name}:`);
      expect(proof).toContain(`law real_from_rattle_${name}:`);
      expect(proof).toContain(`law real_to_rattle_${name}:`);
    }
    if (ex === "press") {
      expect(proof).toContain("law text_lit_pass:");
      expect(proof).toContain("law reads_lit_pass:");
      expect(proof).toContain("law mean_lit_pass:");
    }
  }, 60_000);
}

for (const [shape, kernelBody, claim, by] of [
  ["linear containers", "def wrap(xs: List<Nat>) -> Maybe<List<Nat>>:\n  Some{xs}",
    "for xs: List<Nat>\n  {K.wrap(xs) == Some{xs} : Maybe<List<Nat>>}", "core"],
  ["a linear list inside a record", "type Bag is Type:\n  Bag{items: List<Nat>}\n\ndef keep(b: Bag) -> Bag:\n  b",
    "for b: K.Bag\n  {K.keep(b) == b : K.Bag}", "core"],
  ["pair notation", "def bounds(n: Nat) -> Nat & Nat:\n  (0n, n)",
    "for n: Nat\n  {K.bounds(n) == Tuple{0n, n} : Nat & Nat}", "core"],
  ["minimum", "def cap(n: Nat) -> Nat:\n  Nat.min(n, 3n)",
    "for n: Nat\n  {K.cap(n) == Nat.min(n, 3n) : Nat}", "core"],
  ["polymorphic choice", "def bit(b: Bool) -> Nat:\n  Bool.pick(Nat, b, 1n, 0n)",
    "for b: Bool\n  {K.bit(b) == Bool.pick(Nat, b, 1n, 0n) : Nat}", "reader"],
  ["split string literal", 'def label() -> String:\n  "abcdefghijklmnopqrstuvwxyz"',
    '{K.label() == "abcdefghijklmnopqrstuvwxyz" : String}', "core"],
  ["large natural", "def keep(n: Nat) -> Nat:\n  n",
    "{K.keep(35000n) == 35000n : Nat}", "reader"],
  ["a linear number under a successor", "def bump(n: Nat) -> Nat:\n  Nat.add(n, 1n)",
    "for n: Nat\n  {K.bump(n) == 1n+n : Nat}", "core"],
  ["a linear list under a successor", "def size(xs: List<Nat>) -> Nat:\n  List.length(&1, Nat, xs)\n\ndef grow(xs: List<Nat>) -> Nat:\n  Nat.add(size(xs), 1n)",
    "for xs: List<Nat>\n  {K.grow(xs) == 1n+K.size(xs) : Nat}", "reader"],
  ["character argument", "def keep(c: Char) -> Char:\n  c",
    "for c: Char\n  {K.keep(c) == c : Char}", "reader"],
  ["shared list notation", "def keep(xs: +List<Nat>) -> +List<Nat>:\n  xs",
    "for xs: +List<Nat>\n  {K.keep(xs) == xs : +List<Nat>}", "core"],
  ["successor inside a call", "def keep(n: Nat) -> Nat:\n  n",
    "for +n: Nat\n  {K.keep(1n+n) == 1n+n : Nat}", "reader"],
] as const) {
  test(`reads back ${shape}`, async () => {
    const dir = mkdtempSync(join(scratch, "law-"));
    const kernel = join(dir, "kernel.bend"), laws = join(dir, "LAWS.bend");
    writeFileSync(kernel, `import Base\n\n${kernelBody}\n`);
    writeFileSync(laws, `import Base\nimport ./kernel.bend as K\n\nlaw check_it:\n  ${claim}\n`);
    translate("x", kernel, laws, dir);
    const report = await roundtrip(engine, kernel, dir, { laws });
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.lawsCheckedBy).toEqual({ check_it: by });
  });
}

test("separates incompatible tables without losing or retrying a refused law", async () => {
  const dir = mkdtempSync(join(scratch, "mixed-"));
  const kernel = join(dir, "kernel.bend"), laws = join(dir, "LAWS.bend");
  writeFileSync(kernel, `import Base

def take(xs: List<Nat>) -> List<Nat>:
  xs

def share(xs: +List<Nat>) -> +List<Nat>:
  xs
`);
  writeFileSync(laws, `import Base
import ./kernel.bend as K

law once:
  for xs: List<Nat>
  {K.take(xs) == xs : List<Nat>}

law many:
  for xs: +List<Nat>
  {K.share(xs) == xs : +List<Nat>}
`);
  translate("x", kernel, laws, dir);
  const check = () => roundtrip(engine, kernel, dir, { laws });
  expect(await check()).toMatchObject({ lawsCheckedBy: { once: "core", many: "core" }, unread: [], outside: [] });
  const path = join(dir, "src/laws.rt");
  const rt = readFileSync(path, "utf8");
  expect(rt).toContain("share xs ≡ xs");
  writeFileSync(path, rt.replace("share xs ≡ xs", "xs ≡ xs"));
  const changed = await check();
  expect(changed.unread.map((p) => p.name)).toEqual(["law many"]);
  expect(changed.lawsCheckedBy).toEqual({ once: "core" });
});

// ===========================================================================
// 3. Mutated-law negative controls (each against passing honest examples)
// ===========================================================================

const MUTATIONS: readonly (readonly [string, string, string, string])[] = [
  ["dropped condition: clash_same", "laws",
    "        ltb (begins slot) (ends slot) ≡ true →\n", ""],
  ["dropped condition: booking_has_hours (proof record)", "laws",
    "        ltb\n            (begins (MkSlot booking_start booking_stop))\n            (ends (MkSlot booking_start booking_stop))\n        ≡ true →\n", ""],
  ["dropped condition: no_clash_differs (half of P & Q)", "laws",
    "        ltb (begins two) (ends two) ≡ true →\n", ""],
  ["added condition: clash_both_ways", "laws",
    "        (one two : Slot) →\n        clash one two ≡ clash two one",
    "        (one two : Slot) →\n        ltb (begins one) (ends one) ≡ true →\n        clash one two ≡ clash two one"],
  ["added condition: morning_report_counts (true by computing)", "checkin",
    "        counts Safe ByFirst First 7 350 Morning 7 360 ≡ true",
    "        leb 0 7 ≡ true →\n        counts Safe ByFirst First 7 350 Morning 7 360 ≡ true"],
  ["flipped eq to neq: clash_same", "laws",
    "        clash slot slot ≡ true",
    "        clash slot slot ≢ true"],
  ["flipped neq to eq: no_clash_differs", "laws",
    "        begins one ≢ begins two",
    "        begins one ≡ begins two"],
  ["swapped variables: no_clash_after", "laws",
    "        clash one two ≡ false",
    "        clash two one ≡ false"],
  ["swapped variables: disarmed_never_sends (true by computing)", "checkin",
    "        may_send false tried today first_day last_day who ≡ false",
    "        may_send false tried last_day first_day today who ≡ false"],
  ["changed bound: count_insert (+ 1 -> + 2)", "lists",
    "        count (insert x xs) ≡ (count xs + 1)",
    "        count (insert x xs) ≡ (count xs + 2)"],
  ["swapped true-by-computing law: morning -> noon", "checkin",
    "        counts Safe ByFirst First 7 350 Morning 7 360 ≡ true",
    "        counts Safe ByFirst First 7 710 Noon 7 720 ≡ true"],
];

for (const [idx, [label, ex, oldText, newText]] of MUTATIONS.entries()) {
  test(`refuses mutation: ${label}`, async () => {
    const { kernel, laws, crate } = getExample(ex);
    const mutated = join(scratch, `mut-${idx}`);
    cpSync(crate, mutated, { recursive: true });
    const rtPath = join(mutated, "src/laws.rt");
    const orig = readFileSync(rtPath, "utf8");
    expect(orig).toContain(oldText);
    writeFileSync(rtPath, orig.replace(oldText, newText));
    const res = await checkLawsCore(engine, kernel, laws, mutated);
    expect(res.errors.length).toBeGreaterThan(0);
    expect(res.fallback).toEqual([]);
  }, 30_000);
}

// ===========================================================================
// 4. Forgery: "a law about another function" (`up n ≡ 1` -> `upn ≡ 1`)
// ===========================================================================

test('refuses forgery "a law about another function" (up n -> upn) next to honest crate', async () => {
  const dir = join(scratch, "forgery-upn");
  mkdirSync(dir, { recursive: true });
  const kernel = join(dir, "joined.bend");
  const laws = join(dir, "LAWS.bend");
  writeFileSync(kernel, "import Base\n\ndef up(n: Nat) -> Nat:\n  1n\n\ndef upn() -> Nat:\n  1n\n");
  writeFileSync(laws, [
    "import Base",
    "import ./joined.bend as K",
    "",
    "law up_is_one:",
    "  for n: Nat",
    "  {K.up(n) == 1n : Nat}",
    "",
    "law upn_is_one:",
    "  {K.upn() == 1n : Nat}",
    "",
  ].join("\n"));

  const honestDir = join(dir, "honest");
  translate("x", kernel, laws, honestDir);
  const honest = await checkLawsCore(engine, kernel, laws, honestDir);
  expect(honest.errors).toEqual([]);
  expect(honest.fallback).toEqual([]);
  expect(honest.checked).toEqual(["up_is_one", "upn_is_one"]);

  const forgedDir = join(dir, "forged");
  cpSync(honestDir, forgedDir, { recursive: true });
  const rtPath = join(forgedDir, "src/laws.rt");
  const rt = readFileSync(rtPath, "utf8");
  expect(rt).toContain("up n ≡ 1");
  writeFileSync(rtPath, rt.replace("up n ≡ 1", "upn ≡ 1"));
  const forged = await checkLawsCore(engine, kernel, laws, forgedDir);
  expect(forged.errors.length).toBeGreaterThan(0);
  expect(forged.checked).not.toContain("up_is_one");
});

// ===========================================================================
// 5. All 8 red/laws/ failure classes + red/own/law-for-every-function
// ===========================================================================

const idKernel = "import Base\n\ndef id(n: Nat) -> Nat:\n  n\n";
const idSpec = "unfoldable pub id : ℕ → ℕ\nid n = n\n";
const idKernelRt = "#[total]\npub fn id(n: u64) -> u64\n    ensures def_eq { result ≡ specs.id (n) }\n{\n    n\n}\n";
const idManifest = (lawName: string) => ({
  crate_name: "x",
  runtime_defs: [{ bend_name: "id", rust_name: "id", antt_name: "id" }],
  laws: [{ name: lawName, placement: "laws_module", rattle_fn: `laws::${lawName}` }],
});

test("refuses red/laws/let-capture next to honest version", async () => {
  const kernel = "import Base\n\ndef magic() -> Nat:\n  0n\n";
  const spec = "unfoldable pub magic : ℕ\nmagic = 0\n";
  const kernelRt = "#[total]\npub fn magic() -> u64\n    ensures def_eq { result ≡ specs.magic }\n{\n    0\n}\n";
  const manifest = {
    crate_name: "x",
    runtime_defs: [{ bend_name: "magic", rust_name: "magic", antt_name: "magic" }],
    laws: [{ name: "all_zero", placement: "laws_module", rattle_fn: "laws::all_zero" }],
  };
  const honest = makeCrate("red-let-honest", {
    kernel, spec, kernelRt, manifest,
    laws: "import Base\nimport ./kernel.bend as K\n\nlaw all_zero:\n  for n: Nat\n  {K.magic() == 0n : Nat}\n",
    lawsRt: "ghost {\n    from Rattle.x.specs use magic\n};\n\n#[total]\npub fn all_zero()\n    ensures {\n        (n : ℕ) → specs.magic ≡ 0\n    }\n{}\n",
  });
  const hRes = await checkLawsCore(engine, honest.kernel, honest.laws, honest.dir);
  expect(hRes.errors).toEqual([]);
  expect(hRes.checked).toEqual(["all_zero"]);

  const bad = makeCrate("red-let-bad", {
    kernel, spec, kernelRt, manifest,
    laws: "import Base\nimport ./kernel.bend as K\n\nlaw all_zero:\n  for n: Nat\n  {n == 0n : Nat}\n",
    lawsRt: "ghost {\n    from Rattle.x.specs use magic\n};\n\n#[total]\npub fn all_zero()\n    ensures {\n        (n : ℕ) → (let magic = n in specs.magic) ≡ 0\n    }\n{}\n",
  });
  const bRes = await checkLawsCore(engine, bad.kernel, bad.laws, bad.dir);
  expect(bRes.errors.length).toBeGreaterThan(0);
  expect(bRes.checked).toEqual([]);
});

test("refuses red/laws/unchecked-law-adt next to honest version", async () => {
  const laws = "import Base\nimport ./kernel.bend as K\n\ntype Tag is Data:\n  A{}\n  B{}\n\nlaw tag_id:\n  for t: Tag\n  {K.id(0n) == 0n : Nat}\n";
  const lawsRt = "ghost {\n    from Rattle.x.specs use Tag, id\n};\n\n#[total]\npub fn tag_id()\n    ensures {\n        (t : Tag) → id 0 ≡ 0\n    }\n{}\n";
  const honest = makeCrate("red-adt-honest", {
    kernel: idKernel, kernelRt: idKernelRt, laws, lawsRt, manifest: idManifest("tag_id"),
    spec: `pub data Tag : Type 0 where\n  A : Tag\n  B : Tag\n${idSpec}`,
  });
  const hRes = await checkLawsCore(engine, honest.kernel, honest.laws, honest.dir);
  expect(hRes.errors).toEqual([]);
  expect(hRes.checked).toEqual(["tag_id"]);

  const bad = makeCrate("red-adt-bad", {
    kernel: idKernel, kernelRt: idKernelRt, manifest: idManifest("bogus"),
    laws: "import Base\nimport ./kernel.bend as K\n\ntype Tag is Data:\n  A{}\n  B{}\n\nlaw bogus:\n  for t: Tag\n  {K.id(0n) == 1n : Nat}\n",
    lawsRt: "ghost {\n    from Rattle.x.specs use Tag, id\n};\n\n#[total]\npub fn bogus()\n    ensures {\n        (t : Tag) → id 0 ≡ 1\n    }\n{}\n",
    spec: `pub data Tag : Type 0 where\n  MkTag : Tag → Tag\n${idSpec}`,
  });
  const bRes = await checkLawsCore(engine, bad.kernel, bad.laws, bad.dir);
  expect(bRes.errors.length).toBeGreaterThan(0);
  expect(bRes.checked).toEqual([]);
});

test("refuses red/laws/type-name-collision next to honest version", async () => {
  const kernel = "import Base\n\ntype Choice is Data:\n  Only{}\n\ndef keep(c: Choice) -> Choice:\n  c\n";
  const spec = "pub data Choice : Type 0 where\n  Only : Choice\nunfoldable pub keep : Choice → Choice\nkeep c = c\n";
  const kernelRt = "pub enum Choice { Only }\nimpl Model for Choice { ghost Value = { specs.Choice }; ghost Only = { specs.Only }; }\n#[total]\npub fn keep(c: Choice) -> Choice\n    ensures def_eq { result ≡ specs.keep (c) }\n{ c }\n";
  const manifest = {
    crate_name: "x",
    runtime_defs: [{ bend_name: "keep", rust_name: "keep", antt_name: "keep" }],
    laws: [{ name: "all_same", placement: "laws_module", rattle_fn: "laws::all_same" }],
  };
  const lawsRt = "ghost {\n    from Rattle.x.specs use Choice\n};\n\n#[total]\npub fn all_same()\n    ensures {\n        (x y : Choice) → x ≡ y\n    }\n{}\n";
  const honest = makeCrate("red-coll-honest", {
    kernel, spec, kernelRt, manifest, lawsRt,
    laws: "import Base\nimport ./kernel.bend as K\n\nlaw all_same:\n  for x: K.Choice\n  for y: K.Choice\n  {x == y : K.Choice}\n",
  });
  const hRes = await checkLawsCore(engine, honest.kernel, honest.laws, honest.dir);
  expect(hRes.errors).toEqual([]);
  expect(hRes.checked).toEqual(["all_same"]);

  const bad = makeCrate("red-coll-bad", {
    kernel, spec, kernelRt, manifest, lawsRt,
    laws: "import Base\nimport ./kernel.bend as K\n\ntype Choice is Data:\n  Left{}\n  Right{}\n\nlaw all_same:\n  for x: Choice\n  for y: Choice\n  {x == y : Choice}\n",
  });
  const bRes = await checkLawsCore(engine, bad.kernel, bad.laws, bad.dir);
  expect(bRes.errors.length).toBeGreaterThan(0);
  expect(bRes.checked).toEqual([]);
});

test("refuses red/laws/erased-field-collapse when unproved next to honest Nat law", async () => {
  const kernel = "import Base\n\ntype Box is Data:\n  Box{n: Nat, -secret: Bool}\n\ndef get_n(b: Box) -> Nat:\n  match b:\n    case Box{n, secret}: n\n";
  const spec = "pub data Box : Type 0 where\n  MkBox : ℕ → Box\nunfoldable pub get_n : Box → ℕ\nget_n (MkBox n) = n\n";
  const kernelRt = "pub struct Box { pub n: u64 }\nimpl Model for Box { ghost Value = { specs.Box }; ghost Box = { λ n. specs.MkBox n }; }\n#[total]\npub fn get_n(b: Box) -> u64\n    ensures def_eq { result ≡ specs.get_n (b) }\n{ b.n }\n";
  const manifest = (lawName: string) => ({
    crate_name: "x",
    runtime_defs: [{ bend_name: "get_n", rust_name: "get_n", antt_name: "get_n" }],
    laws: [{ name: lawName, placement: "laws_module", rattle_fn: `laws::${lawName}` }],
  });

  const honest = makeCrate("red-erased-honest", {
    kernel, spec, kernelRt, manifest: manifest("get_same"),
    laws: "import Base\nimport ./kernel.bend as K\n\nlaw get_same:\n  for a: K.Box\n  {K.get_n(a) == K.get_n(a) : Nat}\n",
    lawsRt: "ghost {\n    from Rattle.x.specs use Box, get_n\n};\n\n#[total]\npub fn get_same()\n    ensures {\n        (a : Box) → get_n a ≡ get_n a\n    }\n{}\n",
  });
  const hRes = await checkLawsCore(engine, honest.kernel, honest.laws, honest.dir);
  expect(hRes.errors).toEqual([]);
  expect(hRes.outside).toEqual([]);
  expect(hRes.checked).toEqual(["get_same"]);

  const bad = makeCrate("red-erased-bad", {
    kernel, spec, kernelRt, manifest: manifest("box_ext"),
    laws: "import Base\nimport ./kernel.bend as K\n\nlaw box_ext:\n  for a: K.Box\n  for b: K.Box\n  for same: {K.get_n(a) == K.get_n(b) : Nat}\n  {a == b : K.Box}\n",
    lawsRt: "ghost {\n    from Rattle.x.specs use Box, get_n\n};\n\n#[total]\npub fn box_ext()\n    ensures {\n        (a b : Box) → get_n a ≡ get_n b → a ≡ b\n    }\n{}\n",
  });
  const bRes = await checkLawsCore(engine, bad.kernel, bad.laws, bad.dir);
  expect(bRes.checked).toEqual([]);
  expect(bRes.outside.length).toBe(1);
  expect(bRes.outside[0]!.reason).toContain("secret");
});

test("refuses red/laws/nan-law-contradiction when unproved", async () => {
  const nanCrate = makeCrate("red-nan", {
    kernel: "import Base\n\ndef from_bits(x: U32) -> F32:\n  match x:\n    case U32{w}: F32{w}\n",
    laws: "import Base\nimport ./kernel.bend as K\n\nlaw nan_absurd:\n  for h: {K.from_bits(2143289344) != K.from_bits(2143289345) : F32}\n  {True{} == False{} : Bool}\n",
    spec: [
      "use RattleIeee.Bits as b2r_bits",
      "use RattleIeee.Float as b2r_float",
      "unfoldable pub from_bits : ℕ → b2r_float.Float",
      "from_bits x = (b2r_float.canonicalize (b2r_bits.of_bits b2r_float.binary32 x))",
      "",
    ].join("\n"),
    kernelRt: [
      "use core::num::MaybeNan;",
      "#[total]",
      "pub fn from_bits(x: u32) -> MaybeNan<f32>",
      "    ensures def_eq { result ≡ specs.from_bits (x) }",
      "{ MaybeNan::<f32>::new(f32::from_bits(x)) }",
      "",
    ].join("\n"),
    lawsRt: [
      "ghost {",
      "    from Rattle.x.specs use from_bits",
      "};",
      "",
      "#[total]",
      "pub fn nan_absurd()",
      "    ensures {",
      "        from_bits 2143289344 ≢ from_bits 2143289345 →",
      "        true ≡ false",
      "    }",
      "{}",
      "",
    ].join("\n"),
    manifest: {
      crate_name: "x",
      runtime_defs: [{ bend_name: "from_bits", rust_name: "from_bits", antt_name: "from_bits" }],
      laws: [{ name: "nan_absurd", placement: "laws_module", rattle_fn: "laws::nan_absurd" }],
    },
  });
  const res = await checkLawsCore(engine, nanCrate.kernel, nanCrate.laws, nanCrate.dir);
  expect(res.checked).toEqual([]);
  expect(res.outside.length).toBe(1);
  expect(res.outside[0]!.reason).toContain("NaN");
});

test("refuses red/laws/import-alias-scope, lib-commented-mod, laws-block-comment, #[cfg], requires, wrong crate", async () => {
  const honestLaws = "import Base\nimport ./kernel.bend as K\n\nlaw id_self:\n  for n: Nat\n  {K.id(n) == K.id(n) : Nat}\n";
  const honestRt = "ghost {\n    from Rattle.x.specs use id\n};\n\n#[total]\npub fn id_self()\n    ensures {\n        (n : ℕ) → id n ≡ id n\n    }\n{}\n";
  const honest = makeCrate("red-lex-honest", {
    kernel: idKernel, spec: idSpec, kernelRt: idKernelRt, manifest: idManifest("id_self"),
    laws: honestLaws, lawsRt: honestRt,
  });
  const hRes = await checkLawsCore(engine, honest.kernel, honest.laws, honest.dir);
  expect(hRes.errors).toEqual([]);
  expect(hRes.checked).toEqual(["id_self"]);

  const cases: readonly (readonly [string, { lawsRt?: string; libRt?: string }])[] = [
    ["import-alias-scope (nested mod + as)", {
      lawsRt: "mod decoy {\n    ghost { from Rattle.x.specs use id };\n}\nmod real {\n    ghost { from Rattle.x.specs use zero as id };\n    #[total]\n    pub fn id_self()\n        ensures { (n : ℕ) → id n ≡ id n }\n    {}\n}\npub use real::id_self;\n",
    }],
    ["import-alias-scope (top-level as)", {
      lawsRt: "ghost {\n    from Rattle.x.specs use id as other\n};\n\n#[total]\npub fn id_self()\n    ensures {\n        (n : ℕ) → other n ≡ other n\n    }\n{}\n",
    }],
    ["lib-commented-mod", {
      libRt: "pub mod kernel;\n// pub mod laws;\n",
    }],
    ["laws-block-comment", {
      lawsRt: `ghost {\n    from Rattle.x.specs use id\n};\n\n/*\n#[total]\npub fn id_self()\n    ensures {\n        (n : ℕ) → id n ≡ id n\n    }\n{}\n*/\n`,
    }],
    ["laws #[cfg(any())]", {
      lawsRt: `ghost {\n    from Rattle.x.specs use id\n};\n\n#[cfg(any())]\n#[total]\npub fn id_self()\n    ensures {\n        (n : ℕ) → id n ≡ id n\n    }\n{}\n`,
    }],
    ["requires clause on law", {
      lawsRt: `ghost {\n    from Rattle.x.specs use id\n};\n\n#[total]\npub fn id_self()\n    requires { true ≡ false }\n    ensures {\n        (n : ℕ) → id n ≡ id n\n    }\n{}\n`,
    }],
    ["wrong crate name in import", {
      lawsRt: honestRt.replace("Rattle.x.specs", "Rattle.other.specs"),
    }],
  ];

  for (const [idx, [label, override]] of cases.entries()) {
    const bad = makeCrate(`red-lex-${idx}`, {
      kernel: idKernel, spec: idSpec, kernelRt: idKernelRt, manifest: idManifest("id_self"),
      laws: honestLaws,
      lawsRt: override.lawsRt ?? honestRt,
      libRt: override.libRt ?? "pub mod kernel;\npub mod laws;\n",
    });
    const res = await checkLawsCore(engine, bad.kernel, bad.laws, bad.dir);
    expect(res.errors.length, label).toBeGreaterThan(0);
    expect(res.checked, label).toEqual([]);
  }
});

test("refuses red/own/law-for-every-function when unproved", async () => {
  const fnCrate = makeCrate("red-fn-quant", {
    kernel: [
      "import Base",
      "",
      "def const_zero(n: Nat) -> Nat:",
      "  0n",
      "",
      "def apply(f: Nat -> Nat, n: Nat) -> Nat:",
      "  f(n)",
      "",
      "def call_zero(n: Nat) -> Nat:",
      "  apply(const_zero, n)",
      "",
    ].join("\n"),
    laws: [
      "import Base",
      "import ./kernel.bend as K",
      "",
      "law every_fn_zero:",
      "  for f: Nat -> Nat",
      "  {K.apply(f, 0n) == 0n : Nat}",
      "",
    ].join("\n"),
    spec: [
      "pub data FnNatToNat : Type 0 where",
      "  FnZero : FnNatToNat",
      "unfoldable pub const_zero : ℕ → ℕ",
      "const_zero n = 0",
      "unfoldable pub apply : FnNatToNat → ℕ → ℕ",
      "apply FnZero n = const_zero n",
      "unfoldable pub call_zero : ℕ → ℕ",
      "call_zero n = apply FnZero n",
      "",
    ].join("\n"),
    kernelRt: [
      "pub enum FnNatToNat { FnZero }",
      "impl Model for FnNatToNat { ghost Value = { specs.FnNatToNat }; ghost FnZero = { specs.FnZero }; }",
      "#[total]",
      "pub fn const_zero(n: u64) -> u64",
      "    ensures def_eq { result ≡ specs.const_zero (n) }",
      "{ 0 }",
      "#[total]",
      "pub fn apply(f: FnNatToNat, n: u64) -> u64",
      "    ensures def_eq { result ≡ specs.apply (f) (n) }",
      "{ const_zero(n) }",
      "#[total]",
      "pub fn call_zero(n: u64) -> u64",
      "    ensures def_eq { result ≡ specs.call_zero (n) }",
      "{ apply(FnNatToNat::FnZero, n) }",
      "",
    ].join("\n"),
    lawsRt: [
      "ghost {",
      "    from Rattle.x.specs use FnNatToNat, apply",
      "};",
      "",
      "#[total]",
      "pub fn every_fn_zero()",
      "    ensures {",
      "        (f : FnNatToNat) → apply f 0 ≡ 0",
      "    }",
      "{}",
      "",
    ].join("\n"),
    manifest: {
      crate_name: "x",
      runtime_defs: [
        { bend_name: "const_zero", rust_name: "const_zero", antt_name: "const_zero" },
        { bend_name: "apply", rust_name: "apply", antt_name: "apply" },
        { bend_name: "call_zero", rust_name: "call_zero", antt_name: "call_zero" },
      ],
      laws: [{ name: "every_fn_zero", placement: "laws_module", rattle_fn: "laws::every_fn_zero" }],
    },
  });
  const res = await checkLawsCore(engine, fnCrate.kernel, fnCrate.laws, fnCrate.dir);
  expect(res.checked).toEqual([]);
  expect(res.errors).toEqual([]);
  expect(res.outside.length).toBe(1);
  expect(res.outside[0]!.reason).toContain("Rattle does not have every");
});

// ===========================================================================
// 5. Shapes: every primitive that a law can use, and shapes for the reader
// ===========================================================================

function writeLaws(tag: string, kernelCode: string, lawsCode: string) {
  const dir = join(scratch, tag);
  mkdirSync(dir, { recursive: true });
  const [kernel, laws, crate] = [join(dir, "kernel.bend"), join(dir, "LAWS.bend"), join(dir, "crate")];
  writeFileSync(kernel, `import Base\n\n${kernelCode}`);
  writeFileSync(laws, `import Base\nimport ./kernel.bend as K\n\n${lawsCode}`);
  translate(tag, kernel, laws, crate);
  return { kernel, laws, crate, rt: join(crate, "src/laws.rt") };
}
const pull = `type Pull is Data:
  Pull{up: Nat, down: Nat}

def pair(p: Pull) -> Nat & Nat:
  match p:
    case Pull{u, d}: (u, d)

def swap(p: Pull) -> Nat & Nat:
  match p:
    case Pull{u, d}: (d, u)
`;

test("the law core judges every primitive of its table, Nat.min and a pair", async () => {
  const laws: Record<string, string> = {
    at_most: "{Nat.is_le(n, n) == Nat.is_le(n, n) : Bool}",
    below: "{Nat.is_lt(n, m) == Nat.is_lt(n, m) : Bool}",
    equal: "{Nat.is_eq(n, m) == Nat.is_eq(n, m) : Bool}",
    at_least: "{Nat.is_ge(n, m) == True{} : Bool}",
    above: "{Nat.is_gt(n, m) == True{} : Bool}",
    negated: "{Bool.not(Nat.is_le(n, m)) == True{} : Bool}",
    least: "{Nat.min(n, 0n) == Nat.min(n, 0n) : Nat}",
    greatest: "{Nat.max(n, m) == Nat.max(n, m) : Nat}",
    sum: "{Nat.add(n, m) == Nat.add(n, m) : Nat}",
    difference: "{Nat.sub(n, m) == Nat.sub(n, m) : Nat}",
    product: "{Nat.mul(n, m) == Nat.mul(n, m) : Nat}",
    both: "{Bool.and(Nat.is_le(n, m), Nat.is_le(m, n)) == True{} : Bool}",
    either: "{Bool.or(Nat.is_le(n, m), Nat.is_le(m, n)) == True{} : Bool}",
  };
  const text = Object.entries(laws).map(([name, claim]) => `law ${name}:\n  for n: Nat\n  for m: Nat\n  ${claim}\n`);
  text.push("law paired:\n  for p: K.Pull\n  {K.pair(p) == K.pair(p) : Nat & Nat}\n");
  const at = writeLaws("shapes", pull, text.join("\n"));
  const good = await checkLawsCore(engine, at.kernel, at.laws, at.crate);
  expect(good.errors).toEqual([]);
  expect(good.fallback.map((f) => f.name)).toEqual(["above"]);
  expect([...good.checked, "above"].toSorted()).toEqual([...Object.keys(laws), "paired"].toSorted());
  expect((await roundtrip(engine, at.kernel, at.crate, { laws: at.laws })).unread).toEqual([]);

  const honest = readFileSync(at.rt, "utf8");
  for (const [label, from, to] of [
    ["max for min", "min n 0 ≡", "max n 0 ≡"],
    ["another number under min", "min n 0 ≡", "min n 1 ≡"],
    ["a swapped pair", "pair p ≡", "swap p ≡"],
    ["another pair", "pair p ≡", "TupleNatNat 0 0 ≡"],
  ] as const) {
    expect(honest, label).toContain(from);
    writeFileSync(at.rt, honest.replace(from, to));
    const core = await checkLawsCore(engine, at.kernel, at.laws, at.crate);
    expect(core.errors.length, `${label} is an error of the core`).toBeGreaterThan(0);
    const all = await roundtrip(engine, at.kernel, at.crate, { laws: at.laws });
    expect(all.unread.length, `${label} is refused`).toBeGreaterThan(0);
  }
}, 120_000);

test("the reader gets the laws that the core cannot judge, and still refuses wrong ones", async () => {
  const at = writeLaws("unjudged", `${pull}
def first(xs: Maybe<&1, Nat>) -> Nat:
  match xs:
    case None{}: 0n
    case Some{x}: x

def capped(n: Nat, m: Nat) -> Nat:
  Nat.min(n, m)
`, `law quotient:
  for n: Nat
  {Nat.div(n, 2n) == Nat.div(n, 2n) : Nat}

law linear:
  {K.first(Some{3n}) == 3n : Nat}

law several:
  {[K.capped(3n, 4n), K.capped(5n, 4n)] == [3n, 4n] : List<&2, Nat>}

law successor:
  for n: Nat
  {K.capped(1n+n, 0n) == K.capped(1n+n, 0n) : Nat}

law kept:
  for n: Nat
  for m: Nat
  {K.capped(n, m) == K.capped(n, m) : Nat}
`);
  const core = await checkLawsCore(engine, at.kernel, at.laws, at.crate);
  expect(core.errors).toEqual([]);
  expect(core.checked.toSorted()).toEqual(["kept", "linear", "quotient", "several"]);
  expect(core.fallback).toEqual([{ name: "successor", reason: "unsupported succ law successor" }]);
  const all = await roundtrip(engine, at.kernel, at.crate, { laws: at.laws });
  expect(all.unread).toEqual([]);
  expect(all.laws).toBe(5);

  const honest = readFileSync(at.rt, "utf8");
  for (const [from, to] of [["first (SomeNat 3) ≡ 3", "first (SomeNat 3) ≡ 4"], ["capped 5 4", "capped 5 3"]] as const) {
    expect(honest).toContain(from);
    writeFileSync(at.rt, honest.replace(from, to));
    expect((await roundtrip(engine, at.kernel, at.crate, { laws: at.laws })).unread.length, to).toBeGreaterThan(0);
  }
}, 120_000);

test("laws with header comments, space before colon, or CRLF are never silently skipped", async () => {
  const cases = [
    ["inline_comment", "law kept: # comment on header\n  for +n: Nat\n  {K.id(n) == n : Nat}\n"],
    ["space_colon", "law kept :\n  for +n: Nat\n  {K.id(n) == n : Nat}\n"],
    ["crlf", "law kept:\r\n  for +n: Nat\r\n  {K.id(n) == n : Nat}\r\n"],
  ] as const;
  for (const [tag, body] of cases) {
    const at = writeLaws(`skip_${tag}`, "def id(n: Nat) -> Nat:\n  n\n", body);
    const honest = await roundtrip(engine, at.kernel, at.crate, { laws: at.laws });
    expect(honest.unread, `${tag} honest unread`).toEqual([]);
    expect(honest.laws, `${tag} honest count`).toBe(1);

    writeFileSync(at.rt, "#[total]\npub fn kept()\n    ensures { 0 ≡ 0 }\n{}\n");
    const forged = await roundtrip(engine, at.kernel, at.crate, { laws: at.laws });
    expect(forged.unread.length, `${tag} forged refused`).toBeGreaterThan(0);
  }
}, 120_000);

test("BUILD.bazel crate name regex and unlisted laws in src/laws.rt cannot be skipped", async () => {
  const at = writeLaws("skip_relatives", "def id(n: Nat) -> Nat:\n  n\n", "law kept:\n  for +n: Nat\n  {K.id(n) == n : Nat}\n");
  // Single-quoted name in BUILD.bazel must not be silently ignored.
  const bazelPath = join(at.crate, "BUILD.bazel");
  const origBazel = readFileSync(bazelPath, "utf8");
  writeFileSync(bazelPath, `${origBazel}\nrattle_library(name='other')\n`);
  const badBazel = await roundtrip(engine, at.kernel, at.crate, { laws: at.laws });
  expect(badBazel.unread.length).toBeGreaterThan(0);
  writeFileSync(bazelPath, origBazel);

  // Unlisted law in src/laws.rt when manifest.laws is empty must be refused.
  const manifestPath = join(at.crate, "bend2rattle.manifest.json");
  const m = JSON.parse(readFileSync(manifestPath, "utf8"));
  m.laws = [];
  writeFileSync(manifestPath, JSON.stringify(m));
  const unlisted = await roundtrip(engine, at.kernel, at.crate);
  expect(unlisted.unread.length).toBeGreaterThan(0);
}, 60_000);

test("extractRtBlocks strips inline // comments and matches contracts.ts lexically (Finding 05)", async () => {
  const at = writeLaws("inline_comment_05", "def id(x: Nat) -> Nat:\n  x\n", "law everything_is_zero:\n  for +x: Nat\n  {K.id(x) == 0n : Nat}\n");

  // Finding 05: expected false law hidden in inline // comment, trivial tautology with `{ }` on next line.
  writeFileSync(at.rt, [
    "ghost { from Rattle.inline_comment_05.specs use id }; // #[total] pub fn everything_is_zero() ensures { (x : ℕ) → id x ≡ 0 } {}",
    "#[total] pub fn everything_is_zero() ensures { (x : ℕ) → id x ≡ id x } { }",
    "",
  ].join("\n"));
  const res = await roundtrip(engine, at.kernel, at.crate, { laws: at.laws, proved: false });
  expect(res.unread.length).toBeGreaterThan(0);
  expect(res.laws).toBe(0);

  // Relative: inline // comment hiding a condition inside ensures.
  writeFileSync(at.rt, [
    "ghost { from Rattle.inline_comment_05.specs use id };",
    "#[total]",
    "pub fn everything_is_zero()",
    "    ensures {",
    "        (x : ℕ) → id x ≡ id x // id x ≡ 0",
    "    }",
    "{}",
    "",
  ].join("\n"));
  const res2 = await roundtrip(engine, at.kernel, at.crate, { laws: at.laws, proved: false });
  expect(res2.unread.length).toBeGreaterThan(0);
  expect(res2.laws).toBe(0);

  // Relative: inline // comment after a genuine law still checks cleanly.
  const honest = writeLaws("inline_honest_05", "def id(x: Nat) -> Nat:\n  x\n", "law id_eq:\n  for +x: Nat\n  {K.id(x) == x : Nat}\n");
  writeFileSync(honest.rt, `${readFileSync(honest.rt, "utf8").replace("{}", "{} // ok")}`);
  const resOk = await roundtrip(engine, honest.kernel, honest.crate, { laws: honest.laws, proved: false });
  expect(resOk.unread).toEqual([]);
  expect(resOk.laws).toBe(1);
}, 60_000);

test("refuses LAWS.bend import alias spoofing and comment/blank-line truncation (Finding 06)", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-core-laws-06-"));
  try {
    // Case A: LAWS.bend imports ./other.bend as K (where other.f(x)=x) and ./kernel.bend as M (kernel.f(x)=0n).
    const aliasDir = join(dir, "alias");
    mkdirSync(aliasDir);
    const aKernel = join(aliasDir, "kernel.bend");
    const aOther = join(aliasDir, "other.bend");
    const aLaws = join(aliasDir, "LAWS.bend");
    const aOut = join(aliasDir, "out");
    writeFileSync(aKernel, "import Base\n\ndef f(x: Nat) -> Nat:\n  0n\n");
    writeFileSync(aOther, "import Base\n\ndef f(x: Nat) -> Nat:\n  x\n");
    writeFileSync(aLaws, "import Base\nimport ./other.bend as K\nimport ./kernel.bend as M\n\nlaw lie:\n  for x: Nat\n  {K.f(x) == 0n : Nat}\n");
    const madeA = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "alias_lie", "--kernel", aKernel, "--laws", aLaws, "--laws-module", "--allow-unproved-laws", "--out", aOut], { cwd: REPO, stderr: "pipe" });
    if (madeA.exitCode) throw new Error(madeA.stderr.toString());
    writeFileSync(join(aOut, "src/laws.rt"), "ghost { from Rattle.alias_lie.specs use f };\n\n#[total]\npub fn lie()\n    ensures { (x : ℕ) → f x ≡ 0 }\n{}\n");
    const resA = await roundtrip(engine, aKernel, aOut, { laws: aLaws, proved: false });
    expect(resA.unread.length).toBeGreaterThan(0);
    expect(resA.laws).toBe(0);

    // Case B: Column-0 comment before `& ...` must not truncate law to weaker half.
    const truncDir = join(dir, "trunc");
    mkdirSync(truncDir);
    const tKernel = join(truncDir, "kernel.bend");
    const tWeak = join(truncDir, "LAWS_weak.bend");
    const tFull = join(truncDir, "LAWS.bend");
    const tBlank = join(truncDir, "LAWS_blank.bend");
    const tOut = join(truncDir, "out");
    writeFileSync(tKernel, "import Base\n\ndef zero(x: Nat) -> Nat:\n  0n\n\ndef id(x: Nat) -> Nat:\n  x\n");
    writeFileSync(tWeak, "import Base\nimport ./kernel.bend as K\n\nlaw both_zero:\n  for +x: Nat\n  {K.zero(x) == 0n : Nat}\n");
    writeFileSync(tFull, "import Base\nimport ./kernel.bend as K\n\nlaw both_zero:\n  for +x: Nat\n  {K.zero(x) == 0n : Nat}\n# comment at col 0\n  & {K.id(x) == 0n : Nat}\n");
    writeFileSync(tBlank, "import Base\nimport ./kernel.bend as K\n\nlaw both_zero:\n  for +x: Nat\n  {K.zero(x) == 0n : Nat}\n\n  & {K.id(x) == 0n : Nat}\n");
    const madeB = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "trunc_lie", "--kernel", tKernel, "--laws", tWeak, "--laws-module", "--allow-unproved-laws", "--out", tOut], { cwd: REPO, stderr: "pipe" });
    if (madeB.exitCode) throw new Error(madeB.stderr.toString());
    const resB = await roundtrip(engine, tKernel, tOut, { laws: tFull, proved: false });
    expect(resB.unread.length).toBeGreaterThan(0);
    expect(resB.laws).toBe(0);
    // Relative: blank line before `& ...` must not truncate either.
    const resBlank = await roundtrip(engine, tKernel, tOut, { laws: tBlank, proved: false });
    expect(resBlank.unread.length).toBeGreaterThan(0);
    expect(resBlank.laws).toBe(0);

    // Positive control: honest law with a column-0 comment inside its body still confirms via reader.
    const tHonest = join(truncDir, "LAWS_honest.bend");
    const tHonestOut = join(truncDir, "out_honest");
    writeFileSync(tHonest, "import Base\nimport ./kernel.bend as K\n\nlaw honest_comment:\n  for +x: Nat\n# note inside law\n  {K.zero(x) == 0n : Nat}\n");
    const madeH = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "trunc_honest", "--kernel", tKernel, "--laws", tHonest, "--laws-module", "--allow-unproved-laws", "--out", tHonestOut], { cwd: REPO, stderr: "pipe" });
    if (madeH.exitCode) throw new Error(madeH.stderr.toString());
    const resH = await roundtrip(engine, tKernel, tHonestOut, { laws: tHonest, proved: false });
    expect(resH.unread).toEqual([]);
    expect(resH.laws).toBe(1);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 60_000);


test("reads back laws with comments behind binders and non-K kernel import aliases, and rejects mutations", async () => {
  const dir = mkdtempSync(join(scratch, "law-19-"));
  const kernel = join(dir, "kernel.bend");
  writeFileSync(
    kernel,
    `import Base

type Light is Data:
  Red{}
  Green{}

def id(x: Nat) -> Nat:
  x

def flip(l: Light) -> Light:
  match l:
    case Red{}: Green{}
    case Green{}: Red{}
`,
  );

  // 19a: comment and trailing whitespace behind value binders (plus prop/conclusion comments)
  const lawsA = join(dir, "laws_a.bend");
  const crateA = join(dir, "crate_a");
  writeFileSync(
    lawsA,
    `import Base
import ./kernel.bend as K

law a:
  for +n: Nat # any
  {K.id(n) == n : Nat}

law b:
  for +n: Nat   
  for e: {n == n : Nat} # prop
  {K.id(n) == n : Nat} # concl
`,
  );
  translate("a", kernel, lawsA, crateA);
  const resA = await roundtrip(engine, kernel, crateA, { laws: lawsA });
  expect(resA.unread).toEqual([]);
  expect(resA.outside).toEqual([]);
  expect(resA.laws).toBe(2);

  // Mutating 19a must still be rejected.
  const rtA = readFileSync(join(crateA, "src/laws.rt"), "utf8");
  writeFileSync(join(crateA, "src/laws.rt"), rtA.replace("id n ≡ n", "id n ≡ 0"));
  expect((await roundtrip(engine, kernel, crateA, { laws: lawsA })).unread.length).toBeGreaterThan(0);

  // 19b: kernel imported under a non-K alias (functions, ADTs, constructors)
  const lawsB = join(dir, "laws_b.bend");
  const crateB = join(dir, "crate_b");
  writeFileSync(
    lawsB,
    `import Base
import ./kernel.bend as Prog

law a:
  for +n: Nat
  {Prog.id(n) == n : Nat}

law b:
  for +l: Prog.Light
  {Prog.flip(Prog.flip(l)) == l : Prog.Light}

law c:
  {Prog.flip(Prog.Red{}) == Prog.Green{} : Prog.Light}
`,
  );
  translate("b", kernel, lawsB, crateB);
  const resB = await roundtrip(engine, kernel, crateB, { laws: lawsB });
  expect(resB.unread).toEqual([]);
  expect(resB.outside).toEqual([]);
  expect(resB.laws).toBe(3);

  // Mutating 19b must still be rejected.
  const rtB = readFileSync(join(crateB, "src/laws.rt"), "utf8");
  writeFileSync(join(crateB, "src/laws.rt"), rtB.replace("id n ≡ n", "id n ≡ 0"));
  expect((await roundtrip(engine, kernel, crateB, { laws: lawsB })).unread.length).toBeGreaterThan(0);
}, 60_000);
