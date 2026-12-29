import { afterAll, expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, type Book } from "../book.ts";
import { emitTrieHelper, stripLeadingImportBase } from "./spec_common.ts";

const engine = await compiler();
const scratch = mkdtempSync(join(tmpdir(), "b2r-str-eq-"));
afterAll(() => { rmSync(scratch, { recursive: true, force: true }); });

const syntax = stripLeadingImportBase(readFileSync(join(import.meta.dir, "syntax.bend"), "utf8"));
const definitions = /^def bits_eq.*?(?=^def str_in\()/ms.exec(syntax)?.[0] ?? "";

async function check(name: string, text: string): Promise<Book> {
  const path = join(scratch, `${name}.bend`);
  writeFileSync(path, `import Base\n${text}`);
  const { base, bend, seen } = engine;
  const book: Book = { ...base, order: [...base.order], ctrs: { ...base.ctrs }, tlds: { ...base.tlds }, tmps: {} };
  try {
    await bend.book_load(book, path, "", new Map(seen));
    bend.book_valid(book, base.order.length);
  } catch (error) {
    throw new Error(error instanceof Error ? error.message : bend.err_show(error));
  }
  expect(book.hols).toBe(0);
  return book;
}

/** What Bend unfolds to compare the two sides of each `claim_` of a checked file. */
function unfolded(book: Book): Set<string> {
  const { bend } = engine;
  const read = new Set<string>();
  const tlds = new Proxy(book.tlds, { get: (target, key: string) => { read.add(key); return target[key]; } });
  const claims = Object.keys(book.tlds).filter(key => key.startsWith("claim_"));
  expect(claims.length).toBeGreaterThan(0);
  for (const key of claims) {
    const claim = bend.term_wnf(book, book.tlds[key]!.T) as { $: string; a: unknown; b: unknown };
    expect(claim.$).toBe("Eql");
    expect(bend.term_compare("EQ", { ...book, tlds }, claim.a, claim.b)).toBe(true);
  }
  return read;
}

const LAWS = `
law same_bit:
  for c: Bool
  for t: Cmp
  {Cmp.is_eq(Word.cmp.fin(c, c, t)) == Cmp.is_eq(t) : Bool}
def same_bit(c, t):
  match c t:
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}
law other_bit:
  for c: Bool
  for t: Cmp
  {Cmp.is_eq(Word.cmp.fin(c, Bool.not(c), t)) == False{} : Bool}
def other_bit(c, t):
  match c t:
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}
law bits_eq_base:
  for n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {Cmp.is_eq(Word.cmp(n, a, b)) == bits_eq(n, a, b) : Bool}
def bits_eq_base(n, a, b):
  match n:
    case 0n: {==}
    case 1n++p:
      match a b:
        case WCon{False{}, +r} WCon{False{}, +q}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, r, q))), Cmp.is_eq(Word.cmp(p, r, q)),
            bits_eq(p, r, q), same_bit(False{}, Word.cmp(p, r, q)), bits_eq_base(p, r, q))
        case WCon{True{}, +r} WCon{True{}, +q}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, r, q))), Cmp.is_eq(Word.cmp(p, r, q)),
            bits_eq(p, r, q), same_bit(True{}, Word.cmp(p, r, q)), bits_eq_base(p, r, q))
        case WCon{False{}, r} WCon{True{}, q}: other_bit(False{}, Word.cmp(p, r, q))
        case WCon{True{}, r} WCon{False{}, q}: other_bit(True{}, Word.cmp(p, r, q))
law code_eq_base:
  for a: U32
  for b: U32
  {U32.is_eq(a, b) == code_eq(a, b) : Bool}
def code_eq_base(a, b):
  match a b:
    case U32{+x} U32{+y}: bits_eq_base(32n, x, y)
law str_eq_step:
  for h: Bool
  for +a: String
  for +b: String
  for e: {String.eq(a, b) == str_eq(a, b) : Bool}
  {String.eq.go(a, b, h) == Bool.and(h, str_eq(a, b)) : Bool}
def str_eq_step(h, a, b, e):
  match h:
    case False{}: {==}
    case True{}: e
law str_eq_base:
  for a: String
  for b: String
  {String.eq(a, b) == str_eq(a, b) : Bool}
def str_eq_base(a, b):
  match a b:
    case SNil{} SNil{}: {==}
    case SNil{} SCon{_, _}: {==}
    case SCon{_, _} SNil{}: {==}
    case SCon{Chr{+x}, +r} SCon{Chr{+y}, +q}:
      %code_eq_base(x, y) : {String.eq.go(r, q, U32.is_eq(x, y)) == Bool.and(_, str_eq(r, q)) : Bool}
      str_eq_step(U32.is_eq(x, y), r, q, str_eq_base(r, q))
`;

test("Bend proves that the core's comparison of names is String.eq", async () => {
  expect(definitions).toContain("def str_eq(");
  await check("laws", definitions + LAWS);
  // Each of these gives a wrong answer for some pair of strings.
  for (const [i, [from, to]] of ([
    ["WCon{_, _} WCon{_, _}: False{}", "WCon{_, _} WCon{_, _}: True{}"],
    ["bits_eq(32n, x, y)", "Bool.not(bits_eq(32n, x, y))"],
    ["case _ _: False{}", "case _ _: True{}"],
    ["Bool.and(code_eq(x, y), str_eq(r, q))", "code_eq(x, y)"],
  ] as const).entries()) {
    expect(definitions.split(from)).toHaveLength(2);
    await expect(check(`wrong_${i}`, definitions.replace(from, to) + LAWS)).rejects.toThrow(/Location: \w+_(?:base|step)\b/);
  }
});

// The evaluator looks names up tens of thousands of times in one proof. To
// order two characters takes about a hundred steps, even if the first bit
// differs. This looks at what Bend unfolds, and not at how long it takes.
test("the core finds a name without putting characters in order", async () => {
  const names = ["AfterUnitInNat0", "AfterUnitInNat1", "AfterNatInNat0", "FramesNatInNat0", "EmitNat", "HaltNat", "IOPrintNat", "Hook"];
  const table = [`def lazy_bool(b: Bool, t: Unit -> Bool, f: Unit -> Bool) -> Bool:
  match b:
    case True{}: t(Unit{})
    case False{}: f(Unit{})
`];
  emitTrieHelper(table, "known", "Bool", "lazy_bool", "", "", "False{}", names.map((n): [string, string] => [n, "True{}"]));
  const claims = [...names, ...names.map(n => `${n}x`), "", "Zero", "AfterUnitInNat"].flatMap((name, i) => {
    const answer = names.includes(name) ? "True{}" : "False{}";
    const text = JSON.stringify(name);
    return [`def claim_table_${i}() -> {known(${text}) == ${answer} : Bool}:\n  {==}\n`,
      `def claim_list_${i}() -> {str_in(${text}, [${names.map(n => JSON.stringify(n)).join(", ")}]) == ${answer} : Bool}:\n  {==}\n`];
  });
  const list = /^def str_in\(.*?(?=^def )/ms.exec(syntax)?.[0];
  const ordered = (read: Set<string>) => [...read].filter(key => /^(?:Word|U32|Char)\.(?:cmp|is_)/.test(key));
  const read = unfolded(await check("lookup", [definitions, list, ...table, ...claims].join("\n")));
  expect(read).toContain("bits_eq");
  expect(ordered(read)).toEqual([]);

  // The same count has to see Base's comparison.
  const base = unfolded(await check("control", `def claim_base() -> {String.eq("ab", "ac") == False{} : Bool}:\n  {==}\n`));
  expect(ordered(base)).toEqual(expect.arrayContaining(["Char.is_eq", "U32.is_eq", "U32.cmp", "Word.cmp"]));
});
