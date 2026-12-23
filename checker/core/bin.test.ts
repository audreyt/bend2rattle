import { expect, test } from "bun:test";
import { realpathSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { type Book, compiler } from "../book.ts";

const engine = await compiler();
const coreDir = dirname(fileURLToPath(import.meta.url));

function fork(book: Book): Book {
  return {
    ...book,
    order: [...book.order],
    ctrs: { ...book.ctrs },
    tlds: { ...book.tlds },
    tmps: Object.fromEntries(Object.entries(book.tmps).map(([k, v]) => [k, new Map(v)])),
  };
}

async function loadCore(filename: string) {
  const book = fork(engine.base);
  const seen = new Map(engine.seen);
  const path = realpathSync(join(coreDir, filename));
  const t0 = performance.now();
  await engine.bend.book_load(book, path, "", seen);
  engine.bend.book_valid(book, engine.base.order.length);
  const ms = performance.now() - t0;
  const added = book.order.slice(engine.base.order.length);
  return { book, seen, added, ms };
}

function assertCleanBook(book: Book, added: readonly string[]) {
  expect(book.hols).toBe(0);
  for (const key of added) {
    const decl = book.tlds[key];
    expect(decl).toBeDefined();
    if (decl?.$ === "Def") {
      expect(decl.u).toBeFalsy();
      expect(decl.i).toBeUndefined();
      expect(decl.v).not.toBeNull();
      expect(Boolean(decl.e)).toBe(true);
    }
  }
}

const binBook = await loadCore("bin.bend");
const binLemmasBook = await loadCore("bin_lemmas.bend");
const wordLemmasBook = await loadCore("word_lemmas.bend");
const u32LemmasBook = await loadCore("u32_lemmas.bend");

test("all four core Bend modules validate with zero holes, zero @unsafe, and zero axioms", () => {
  for (const loaded of [binBook, binLemmasBook, wordLemmasBook, u32LemmasBook]) {
    assertCleanBook(loaded.book, loaded.added);
    expect(loaded.added.length).toBeGreaterThan(0);
  }
});

test("bin.bend exports the binary arithmetic operations and conversions", () => {
  const expected = [
    "Bin", "bin_zero", "bin_one", "bin_two", "bin_cons", "bin_canon", "bin_is_canon",
    "bin_is_zero", "bin_inc", "bin_add", "bin_sub", "bin_mul", "bin_divmod", "bin_div",
    "bin_mod", "bin_pow", "bin_pow_nat", "bin_pow2", "bin_ones", "bin_cmp", "bin_is_eq",
    "bin_is_lt", "bin_is_le", "bin_is_gt", "bin_is_ge", "bin_min", "bin_max", "bin_and",
    "bin_or", "bin_xor", "bin_shl1", "bin_shr1", "bin_shl", "bin_shr", "bin_to_nat",
    "nat_to_bin", "dec_to_bin", "word_to_bin", "word_from_bin", "u32_to_bin", "u32_from_bin",
    "char_to_bin", "char_from_bin", "fits_u64_bin", "fits_u64",
  ];
  for (const name of expected) {
    expect(binBook.book.tlds[name]).toBeDefined();
  }
});

test("bin_lemmas.bend proves roundtrips, exact decimal constants, Nat ops, and fits_u64 lemmas", () => {
  const expected = [
    "bin_to_nat_nat_to_bin", "nat_to_bin_bin_to_nat_canon", "nat_to_bin_bin_to_nat",
    "dec_pow2_32", "dec_ones_32", "dec_pow2_64",
    "bin_add_nat", "bin_sub_nat", "bin_mul_nat", "bin_div_nat", "bin_mod_nat",
    "bin_cmp_nat", "bin_is_eq_nat", "bin_is_lt_nat", "bin_is_le_nat", "bin_is_gt_nat",
    "bin_is_ge_nat", "bin_min_nat", "bin_max_nat", "bin_and_nat", "bin_or_nat", "bin_xor_nat",
    "fits_u64_zero", "fits_u64_bin_zero", "fits_u64_bin_mono_le", "fits_u64_mono_le",
    "fits_u64_bin_step", "fits_u64_step", "fits_u64_add_l", "fits_u64_add_r",
  ];
  for (const name of expected) {
    const decl = binLemmasBook.book.tlds[name];
    expect(decl?.$ === "Def" && decl.l === true && decl.v !== null).toBe(true);
  }
});

test("word_lemmas.bend proves width-n Word(n) bridges and U32_to_word / U32_of_word bridges", () => {
  const expected = [
    "word_from_to_bin", "word_to_nat_eq_bin_to_nat", "word_cmp_bin",
    "word_adc_bin", "word_add_bin", "word_sub_bin", "word_mul_bin",
    "word_not_bin", "word_and_bin", "word_or_bin", "word_xor_bin",
    "word_shl_bin", "word_shr_bin",
    "spec_u32_to_word_eq_word_from_bin", "spec_u32_to_word_mod_eq_word_from_bin",
    "spec_u32_to_word_u32", "spec_u32_of_word_eq_mod32", "spec_u32_of_word_32",
    "spec_u32_of_to_word", "spec_u32_to_of_word",
  ];
  for (const name of expected) {
    const decl = wordLemmasBook.book.tlds[name];
    expect(decl?.$ === "Def" && decl.l === true && decl.v !== null).toBe(true);
  }
});

test("u32_lemmas.bend proves bridges for all 22 U32 operations and Char operations", () => {
  const expected = [
    "u32_add_bin", "u32_sub_bin", "u32_mul_bin", "u32_div_bin", "u32_div_bin_total",
    "u32_mod_bin", "u32_mod_bin_total", "u32_inc_bin", "u32_not_bin", "u32_and_bin",
    "u32_or_bin", "u32_xor_bin", "u32_shl_bin", "u32_shr_bin", "u32_shln_bin", "u32_shrn_bin",
    "u32_cmp_bin", "u32_is_eq_bin", "u32_is_lt_bin", "u32_is_le_bin", "u32_is_gt_bin",
    "u32_is_ge_bin", "u32_to_nat_bin", "u32_from_nat_bin", "u32_fits_u64",
    "char_from_to_bin", "char_from_u32_bin", "char_to_u32_bin", "char_is_eq_bin",
  ];
  for (const name of expected) {
    const decl = u32LemmasBook.book.tlds[name];
    expect(decl?.$ === "Def" && decl.l === true && decl.v !== null).toBe(true);
  }
});

const probeAliases: Record<string, string> = {
  B: u32LemmasBook.seen.get(realpathSync(join(coreDir, "bin.bend")))!,
  BL: u32LemmasBook.seen.get(realpathSync(join(coreDir, "bin_lemmas.bend")))!,
  WL: u32LemmasBook.seen.get(realpathSync(join(coreDir, "word_lemmas.bend")))!,
};

function checkProbe(snippet: string): { ok: true; hols: number } | { ok: false; error: string } {
  const book = fork(u32LemmasBook.book);
  const done = book.order.length;
  try {
    engine.bend.parse_book(book, "", snippet, "", probeAliases);
    engine.bend.book_valid(book, done);
    return { ok: true, hols: book.hols };
  } catch (e) {
    return { ok: false, error: e instanceof Error ? e.message : engine.bend.err_show(e) };
  }
}

test("positive controls confirm valid U32 and decimal constant probes check", () => {
  expect(checkProbe(`
law ok_dec_2_32:
  {B.dec_to_bin("4294967296") == B.bin_pow2(32n) : B.Bin}
def ok_dec_2_32():
  {==}
`)).toEqual({ ok: true, hols: 0 });

  expect(checkProbe(`
law ok_u32_lt:
  for +a: U32
  for +b: U32
  {U32.is_lt(a, b) == B.bin_is_lt(B.u32_to_bin(a), B.u32_to_bin(b)) : Bool}
def ok_u32_lt(a, b):
  u32_is_lt_bin(a, b)
`)).toEqual({ ok: true, hols: 0 });
});

test("negative controls confirm Bend rejects false U32 and decimal constant lemmas", () => {
  const badLt = checkProbe(`
law bad_u32_lt_le:
  for +a: U32
  for +b: U32
  {U32.is_lt(a, b) == B.bin_is_le(B.u32_to_bin(a), B.u32_to_bin(b)) : Bool}
def bad_u32_lt_le(a, b):
  u32_is_lt_bin(a, b)
`);
  expect(badLt.ok).toBe(false);

  const badDec = checkProbe(`
law bad_dec_2_32:
  {B.dec_to_bin("4294967296") == B.bin_ones(32n) : B.Bin}
def bad_dec_2_32():
  {==}
`);
  expect(badDec.ok).toBe(false);

  const badAddMod = checkProbe(`
law bad_u32_add_mod:
  for +a: U32
  for +b: U32
  {B.u32_to_bin(U32.add(a, b)) == B.bin_mod(B.bin_add(B.u32_to_bin(a), B.u32_to_bin(b)), B.bin_pow2(31n)) : B.Bin}
def bad_u32_add_mod(a, b):
  u32_add_bin(a, b)
`);
  expect(badAddMod.ok).toBe(false);

  const badDivMod = checkProbe(`
law bad_u32_div_as_mod:
  for +a: U32
  for +b: U32
  {B.u32_to_bin(U32.div(a, b)) == B.bin_mod(B.u32_to_bin(a), B.u32_to_bin(b)) : B.Bin}
def bad_u32_div_as_mod(a, b):
  u32_div_bin_total(a, b)
`);
  expect(badDivMod.ok).toBe(false);
});
