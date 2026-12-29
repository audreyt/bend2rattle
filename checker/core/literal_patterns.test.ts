import { afterAll, expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, type Book } from "../book.ts";
import { stripLeadingImportBase } from "./spec_common.ts";

const engine = await compiler();
const scratch = mkdtempSync(join(tmpdir(), "b2r-literal-patterns-"));
afterAll(() => { rmSync(scratch, { recursive: true, force: true }); });

const core = (name: string) => stripLeadingImportBase(readFileSync(join(import.meta.dir, name), "utf8"));

async function load(name: string, text: string): Promise<{ book: Book; added: Set<string> }> {
  const dir = join(scratch, name);
  mkdirSync(dir);
  const path = join(dir, "Trees.bend");
  writeFileSync(path, `import Base\n${text}`);
  const { base, bend, seen } = engine;
  const book: Book = { ...base, order: [...base.order], ctrs: { ...base.ctrs }, tlds: { ...base.tlds }, tmps: {} };
  await bend.book_load(book, path, "", new Map(seen));
  return { book, added: new Set(book.order.slice(base.order.length)) };
}

/** Terms in a loaded body, and the most characters that one path through its matches looks at. */
function shape(root: object) {
  let terms = 0;
  let chars = 0;
  const stack: [object, number][] = [[root, 0]];
  for (let top = stack.pop(); top; top = stack.pop()) {
    const [node, above] = top;
    let depth = above;
    if ("$" in node) {
      terms++;
      if (node.$ === "Mat" && "k" in node && node.k === "Chr") depth++;
      chars = Math.max(chars, depth);
    }
    for (const [key, child] of Object.entries(node)) {
      if (key !== "s" && child && typeof child === "object") stack.push([child, depth]);
    }
  }
  return { terms, chars };
}

async function oversized(name: string, text: string) {
  const { book, added } = await load(name, text);
  return [...added].flatMap(key => {
    const d = book.tlds[key];
    if (d?.$ !== "Def" || !d.v) return [];
    const { terms, chars } = shape(engine.bend.term_lower(d.v));
    return chars > 4 || terms > 40_000 ? [{ key, terms, chars }] : [];
  });
}

// Every read-back loads these files again. Bend splits a literal pattern on
// each bit of each character and copies the default row into every branch, so
// one long name costs more than hundreds of ordinary definitions. This counts
// what Bend builds, so the answer is the same on a slow machine.
test("no definition of the trusted core matches on a long literal", async () => {
  const text = [core("syntax.bend"), core("contracts.bend").split("# --- An item and the specification ---")[0],
    core("laws_core.bend").split("# --- What src/laws.rt says ---")[0]].join("\n");
  expect(await oversized("trusted", text)).toEqual([]);

  const table = /^def data_is_text_go.*?(?=^def data_is_text\()/ms.exec(core("laws_core.bend"))?.[0];
  expect(table).toBeDefined();
  expect(await oversized("table", `${core("syntax.bend")}\n${table}`)).toEqual([]);

  // The count itself has to see such a pattern.
  const [found] = await oversized("control", `def found(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: False{}
    case "RattleIeee.Float" <> _: True{}
    case _ <> r: found(r)
`);
  expect(found).toMatchObject({ key: "found", chars: 16 });
});

test("names compared in the trusted core keep their exact answers", async () => {
  const quote = (s: string) => JSON.stringify(s);
  const claims: string[] = [];
  const claim = (call: string, answer: string, type: string) => {
    claims.push(`def claim_${claims.length}() -> {${call} == ${answer} : ${type}}:\n  {==}\n`);
  };
  /** A name, and what is one character away from it at either end. */
  const near = (s: string) => [s.slice(0, -1), `${s}x`, `x${s}`, s.slice(1), `${s[0]!.toUpperCase()}${s.slice(1)}`].filter(t => t !== s);

  const operations = ["bit_and", "bit_or", "bit_xor", "zero", "suc", "text_eq"];
  for (const s of [...operations, ...operations.flatMap(near), ""]) {
    claim(`needs_import(${quote(s)})`, operations.includes(s) ? "True{}" : "False{}", "Bool");
  }
  const aliases = ["b2r_arith", "b2r_bits", "b2r_compare", "b2r_convert", "b2r_float", "b2r_integer", "b2r_numbers", "b2r_core"];
  for (const s of [...aliases, ...aliases.flatMap(near), ""]) claim(`ghost_rank(${quote(s)})`, `${aliases.indexOf(s) + 1}n`, "Nat");
  for (const s of ["", "let", "in", "elim", "9a", "_a", "a-", "a--b"]) claim(`is_name(${quote(s)})`, "False{}", "Bool");
  for (const s of ["a", "le", "lets", "Let", "i", "int", "eli", "elims", "a-b", "x_1", "law-keep"]) claim(`is_name(${quote(s)})`, "True{}", "Bool");

  const [mod, alias] = ["RattleIeee.Float", "b2r_float"];
  const imports = [[mod, alias], ...near(mod).map(m => [m, alias]), ...near(alias).map(a => [mod, a]), [alias, mod]] as const;
  for (const [m, a] of imports) {
    const answer = m === mod && a === alias ? "True{}" : "False{}";
    for (const [fn, row, other] of [
      ["float_spec_import", (x: string) => `SImp{ImpUse{${x}}}`, "SMut{Nil{}}"],
      ["float_law_import", (x: string) => `Uses{ImpUse{${x}}}`, `Uses{ImpFrom{${quote(mod)}, Nil{}}}`],
      ["float_kernel_import", (x: string) => `KGhost{${x}}`, `KLine{${quote(mod)}}`],
    ] as const) {
      const item = row(`${quote(m)}, ${quote(a)}`);
      claim(`${fn}([${item}])`, answer, "Bool");
      // Neither an earlier near miss nor another kind of item may hide the import.
      claim(`${fn}([${other}, ${item}, ${row(`${quote(mod)}, ${quote(alias)}`)}])`, "True{}", "Bool");
      claim(`${fn}([${other}])`, "False{}", "Bool");
    }
  }
  const bound = (f: string, n: string) => `bound_args(Ap{Nm{${quote(f)}}, Pa{Nm{"x"}}}, Nu{${quote(n)}})`;
  claim(bound("leb", "4294967295"), '"x"', "String");
  for (const f of near("leb")) claim(bound(f, "4294967295"), '""', "String");
  for (const n of near("4294967295")) claim(bound("leb", n), '""', "String");

  const text = [core("syntax.bend"), core("contracts.bend").split("# --- An item and the specification ---")[0],
    core("laws_core.bend").split("# --- What src/laws.rt says ---")[0], ...claims].join("\n");
  const { book } = await load("names", text);
  try {
    engine.bend.book_valid(book, engine.base.order.length);
  } catch (error) {
    throw new Error(error instanceof Error ? error.message : engine.bend.err_show(error));
  }
  expect(book.hols).toBe(0);
});
