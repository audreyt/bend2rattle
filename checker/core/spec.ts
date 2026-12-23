import { existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { expr, parseSpecs, type Clause, type Expr, type Specs } from "../antt.ts";
import { Source, subst, type Engine } from "../book.ts";
import { Catalog, message, type Function as CatalogFn } from "../catalog.ts";
import { file } from "../check.ts";
import { arms, bind, cases, obligation, possible, select } from "../clauses.ts";
import { crateName, links } from "../contracts.ts";
import { checkGuards } from "../guards.ts";
import { infer } from "../primitives.ts";
import { Reader } from "../reader.ts";
import { reject } from "../source.ts";
import { NaNPayload, table } from "../tables.ts";
import { args as typeArgs, root as typeRoot } from "../types.ts";

export interface CoreSpecResult {
  readonly wholeFileChecked: boolean;
  readonly checked: string[];
  readonly fallback: { name: string; reason: string }[];
  readonly outside: { name: string; reason: string }[];
  readonly errors: { name: string; reason: string }[];
  readonly equations?: number;
  readonly proofFile?: string;
}

export interface CoreSpecPreloaded {
  readonly read: (p: string) => string;
  readonly manifest: string;
  readonly rows: ReturnType<typeof links>;
  readonly specText: string;
  readonly spec: Specs;
  readonly source: Source;
  readonly catalog: Catalog;
}

const CORE_DIR = import.meta.dir;
const RULE = "# " + "-".repeat(75);
const CHUNK_THRESHOLD = 10_000;
const CHUNK_TARGET = 8_000;
const U64_LIMIT = "18446744073709551616";

const quote = (s: string) =>
  '"' + s.replace(/\\/g, "\\\\").replace(/"/g, '\\"').replace(/\n/g, "\\n") + '"';
const bendList = (xs: string[]) => `[${xs.join(", ")}]`;

// ---------------------------------------------------------------------------
// Whole-file SpecFile AST matching checker/core/syntax.bend exactly.
// ---------------------------------------------------------------------------

type Tree =
  | { k: "Nm"; s: string }
  | { k: "Nu"; s: string }
  | { k: "Ap"; f: Tree; x: Tree }
  | { k: "ApNl"; f: Tree; x: Tree }
  | { k: "Pa"; t: Tree }
  | { k: "Op"; o: string; x: Tree; y: Tree }
  | { k: "Le"; v: string; ty: string | null; x: Tree; t: Tree }
  | { k: "El"; x: Tree; arms: { c: string; vs: string[]; body: Tree }[] };

type ImpAst =
  | { k: "ImpFrom"; mod: string; items: string[] }
  | { k: "ImpUse"; mod: string; alias: string };

type CtorAst = { name: string; fields: string[]; result: string };
type DataAst = { name: string; ctors: CtorAst[] };
type DefKindAst = "abbrev pub" | "unfoldable pub" | "pub";
type EqAst = { l: Tree; r: Tree; rawL: string; rawR: string };
type DefAst = { kind: DefKindAst; name: string; sig: string[]; eqs: EqAst[] };
type StepAst = { name: string; params: [string, string][]; lhs: Tree; rhs: Tree; unf: string | null; eqs: { l: Tree; r: Tree }[] };
type ItemAst =
  | { k: "IData"; d: DataAst }
  | { k: "IMutData"; ds: DataAst[] }
  | { k: "IDef"; d: DefAst }
  | { k: "IMutDef"; ds: DefAst[] }
  | { k: "IStep"; s: StepAst };
type SpecFileAst = { imports: ImpAst[]; items: ItemAst[] };

const OP_LEVELS: Record<string, number> = {
  "||": 1, "&&": 2, "+": 3, "-": 3, "∷": 4, "*": 5, "/": 5, "%": 5, "^": 6,
};
const RIGHT_ASSOC = new Set(["∷", "^"]);

const OPERATORS: Record<string, [string, string, string]> = {
  "+": ["Nat.add", "Num", "Num"],
  "-": ["Nat.sub", "Num", "Num"],
  "*": ["Nat.mul", "Num", "Num"],
  "/": ["Nat.div", "Num", "Num"],
  "%": ["Nat.mod", "Num", "Num"],
  "^": ["Nat.pow", "Num", "Num"],
  "&&": ["Bool.and", "Boo", "Boo"],
  "||": ["Bool.or", "Boo", "Boo"],
};

const PRIM_FUNCTIONS: Record<string, [string, string[], string]> = {
  leb: ["Nat.is_le", ["Num", "Num"], "Boo"],
  eqb: ["Nat.is_eq", ["Num", "Num"], "Boo"],
  not: ["Bool.not", ["Boo"], "Boo"],
  min: ["Nat.min", ["Num", "Num"], "Num"],
  max: ["Nat.max", ["Num", "Num"], "Num"],
  bit_and: ["bit_and", ["Num", "Num"], "Num"],
  bit_or: ["bit_or", ["Num", "Num"], "Num"],
  bit_xor: ["bit_xor", ["Num", "Num"], "Num"],
};

function parseExprTree(text: string): Tree {
  if (/[{}\t]|--/.test(text)) reject("a comment or brace in AnTT expression");
  const raw = text.match(/\n[ ]*|[()\[\]]|\|\||\||[^\s()\[\]|]+/g) ?? [];
  const tokens: string[] = [];
  for (let i = 0; i < raw.length; i++) {
    if (raw[i] === "[" && raw[i + 1] === "]") {
      tokens.push("[]");
      i++;
    } else {
      tokens.push(raw[i]!);
    }
  }
  let at = 0;
  const take = () => {
    if (at >= tokens.length) reject(`unexpected end of expression: ${text.slice(0, 80)}`);
    return tokens[at++]!;
  };

  function atom(x: string | Tree): Tree {
    if (typeof x !== "string") return x;
    if (/^\d+$/.test(x)) return { k: "Nu", s: x };
    return { k: "Nm", s: x };
  }

  function build(items: (string | Tree)[]): Tree {
    if (!items.length) reject(`empty expression in: ${text.slice(0, 80)}`);
    let loosest = Infinity;
    for (const x of items) {
      if (typeof x === "string" && x in OP_LEVELS) {
        loosest = Math.min(loosest, OP_LEVELS[x]!);
      }
    }
    if (loosest < Infinity) {
      let split = -1;
      for (let k = 0; k < items.length; k++) {
        const tok = items[k];
        if (typeof tok === "string" && OP_LEVELS[tok] === loosest) {
          if (RIGHT_ASSOC.has(tok)) { split = k; break; }
          split = k;
        }
      }
      if (split <= 0 || split >= items.length - 1) reject(`dangling operator in: ${text.slice(0, 80)}`);
      return { k: "Op", o: items[split] as string, x: build(items.slice(0, split)), y: build(items.slice(split + 1)) };
    }
    let tree = atom(items[0]!);
    let i = 1;
    while (i < items.length) {
      if (items[i] === "\n  ") {
        i++;
        if (i >= items.length) reject("dangling line continuation");
        tree = { k: "ApNl", f: tree, x: atom(items[i++]!) };
      } else {
        tree = { k: "Ap", f: tree, x: atom(items[i++]!) };
      }
    }
    return tree;
  }

  function group(stop: Set<string>): Tree {
    const items: (string | Tree)[] = [];
    while (at < tokens.length && !stop.has(tokens[at]!)) {
      const t = take();
      if (t.startsWith("\n")) {
        if (t !== "\n  ") reject(`unexpected continuation indent: ${JSON.stringify(t)}`);
        items.push("\n  ");
      } else if (t === "(") {
        items.push({ k: "Pa", t: group(new Set([")"])) });
        if (take() !== ")") reject("expected )");
      } else if (t === "elim") {
        let val: Tree;
        if (tokens[at] === "(") {
          take();
          val = { k: "Pa", t: group(new Set([")"])) };
          if (take() !== ")") reject("expected ) after elim scrutinee");
        } else {
          val = atom(take());
        }
        if (take() !== "[") reject("expected [ in elim");
        const armList: { c: string; vs: string[]; body: Tree }[] = [];
        let end = "|";
        while (end === "|") {
          const c = take();
          const vs: string[] = [];
          while (at < tokens.length && tokens[at] !== "↦") vs.push(take());
          if (take() !== "↦") reject("expected ↦ in elim arm");
          const body = group(new Set(["|", "]"]));
          armList.push({ c, vs, body });
          end = take();
        }
        if (end !== "]") reject("expected ] after elim");
        items.push({ k: "El", x: val, arms: armList });
      } else if (t === "let") {
        const v = take();
        let ty: string | null = null;
        if (tokens[at] === ":") {
          take();
          const parts: string[] = [];
          while (at < tokens.length && tokens[at] !== "=") parts.push(take());
          ty = parts.join(" ");
        }
        if (take() !== "=") reject(`expected = after let ${v}`);
        const x = group(new Set(["in"]));
        if (take() !== "in") reject("expected in");
        items.push({ k: "Le", v, ty, x, t: group(stop) });
      } else {
        items.push(t);
      }
    }
    return build(items);
  }

  const tree = group(new Set());
  if (at !== tokens.length) reject(`trailing tokens in: ${text.slice(0, 80)}`);
  return tree;
}

function parseDataBlock(lines: string[], indent = ""): DataAst {
  const m = new RegExp(`^${indent}pub data (\\S+) : Type 0 where$`).exec(lines[0] ?? "");
  if (!m) reject(`bad data header: ${lines[0]}`);
  const ctors: CtorAst[] = [];
  for (const l of lines.slice(1)) {
    const mc = new RegExp(`^${indent}  (\\S+) : (.+)$`).exec(l);
    if (!mc) reject(`bad constructor line: ${l}`);
    const parts = mc[2]!.split(" → ");
    ctors.push({ name: mc[1]!, fields: parts.slice(0, -1), result: parts.at(-1)! });
  }
  return { name: m[1]!, ctors };
}

function joinContinuations(lines: string[], indent = ""): string[] {
  const out: string[] = [];
  for (const l of lines) {
    if (!l.startsWith(indent)) reject(`bad indent: ${l}`);
    const body = l.slice(indent.length);
    if (body.startsWith("  ") && out.length) out[out.length - 1] += "\n" + body;
    else out.push(body);
  }
  return out;
}

function parseDefBlock(lines: string[], indent = ""): DefAst {
  const m = new RegExp(`^${indent}(abbrev pub|unfoldable pub|pub) (\\S+) : (.+)$`).exec(lines[0] ?? "");
  if (!m) reject(`bad def header: ${lines[0]}`);
  const kind = m[1]! as DefKindAst;
  const name = m[2]!;
  const sig = m[3]!.split(" → ");
  const eqs: EqAst[] = [];
  for (const body of joinContinuations(lines.slice(1), indent)) {
    const idx = body.indexOf(" = ");
    if (idx < 0) reject(`malformed equation in ${name}: ${body}`);
    const rawL = body.slice(0, idx);
    const rawR = body.slice(idx + 3);
    eqs.push({ l: parseExprTree(rawL), r: parseExprTree(rawR), rawL, rawR });
  }
  return { kind, name, sig, eqs };
}

function parseStepBlock(lines: string[]): StepAst {
  const m = /^pub (\S+) : (.+?) → (.+?) ≡ (.+)$/.exec(lines[0] ?? "");
  if (!m) reject(`bad step header: ${lines[0]}`);
  const [, name, paramsStr, lhsStr, rhsStr] = m;
  const params: [string, string][] = [...paramsStr!.matchAll(/\((\S+) : ([^)]+)\)/g)].map((x) => [x[1]!, x[2]!]);
  let idx = 1;
  let unf: string | null = null;
  if (idx < lines.length && lines[idx]!.startsWith("unfolding ")) {
    unf = lines[idx]!.slice("unfolding ".length);
    idx++;
  }
  const eqs: { l: Tree; r: Tree }[] = [];
  for (const l of lines.slice(idx)) {
    const eq = l.indexOf(" = ");
    if (eq < 0) reject(`malformed step equation: ${l}`);
    eqs.push({ l: parseExprTree(l.slice(0, eq)), r: parseExprTree(l.slice(eq + 3)) });
  }
  return { name: name!, params, lhs: parseExprTree(lhsStr!), rhs: parseExprTree(rhsStr!), unf, eqs };
}

function parseSpecFile(text: string): SpecFileAst {
  if (/[{}\t]|--/.test(text)) reject("comment, tab, or brace in specs/Lib.antt");
  const lines = text.split("\n");
  if (lines.at(-1) === "") lines.pop();
  let i = 0;
  const imports: ImpAst[] = [];
  while (i < lines.length && lines[i] !== "") {
    const l = lines[i]!;
    if (l.startsWith("from ")) {
      const m = /^from (\S+) use (.+)$/.exec(l);
      if (!m) reject(`bad import line: ${l}`);
      imports.push({ k: "ImpFrom", mod: m[1]!, items: m[2]!.split(", ").map((s) => s.trim()) });
    } else if (l.startsWith("use ")) {
      const m = /^use (\S+) as (\S+)$/.exec(l);
      if (!m) reject(`bad use line: ${l}`);
      imports.push({ k: "ImpUse", mod: m[1]!, alias: m[2]! });
    } else {
      reject(`unexpected header line before first blank line: ${l}`);
    }
    i++;
  }
  if (i >= lines.length || lines[i] !== "") reject("missing blank line after imports");
  i++;
  const items: ItemAst[] = [];
  while (i < lines.length) {
    if (lines[i] === "mutual") {
      i++;
      const ds: DataAst[] = [];
      while (i < lines.length && lines[i]!.startsWith("  pub data ")) {
        const blk: string[] = [];
        while (i < lines.length && lines[i] !== "") blk.push(lines[i++]!);
        ds.push(parseDataBlock(blk, "  "));
        if (i < lines.length && lines[i] === "") i++;
      }
      items.push({ k: "IMutData", ds });
    } else if (lines[i] === "abbrev mutual") {
      i++;
      const ds: DefAst[] = [];
      while (i < lines.length && lines[i]!.startsWith("  pub ")) {
        const blk: string[] = [];
        while (i < lines.length && lines[i] !== "") blk.push(lines[i++]!);
        ds.push(parseDefBlock(blk, "  "));
        if (i < lines.length && lines[i] === "") i++;
      }
      items.push({ k: "IMutDef", ds });
    } else {
      const blk: string[] = [];
      while (i < lines.length && lines[i] !== "") blk.push(lines[i++]!);
      if (i < lines.length && lines[i] === "") i++;
      if (!blk.length) continue;
      const head = blk[0]!;
      if (head.startsWith("pub data ")) items.push({ k: "IData", d: parseDataBlock(blk) });
      else if (head.startsWith("abbrev pub ") || head.startsWith("unfoldable pub ")) items.push({ k: "IDef", d: parseDefBlock(blk) });
      else if (head.startsWith("pub ")) items.push({ k: "IStep", s: parseStepBlock(blk) });
      else reject(`unexpected declaration: ${head}`);
    }
  }
  return { imports, items };
}

function expectedFileEntries(rawText: string): string[] {
  const lines = rawText.split("\n");
  if (lines.at(-1) === "") lines.pop();
  const out: string[] = [];
  for (const l of lines) {
    if (l.startsWith("  ") && out.length && !l.startsWith("  pub ") && !l.includes(" : ") && !l.includes(" = ")) {
      out[out.length - 1] += "\n" + l;
    } else {
      out.push(l);
    }
  }
  return out;
}

function renderTree(t: Tree): string {
  switch (t.k) {
    case "Nm":
    case "Nu":
      return `${t.k}{${quote(t.s)}}`;
    case "Ap":
    case "ApNl":
      return `${t.k}{${renderTree(t.f)}, ${renderTree(t.x)}}`;
    case "Pa":
      return `Pa{${renderTree(t.t)}}`;
    case "Op":
      return `Op{${quote(t.o)}, ${renderTree(t.x)}, ${renderTree(t.y)}}`;
    case "Le": {
      const ty = t.ty === null ? "None{}" : `Some{${quote(t.ty)}}`;
      return `Le{${quote(t.v)}, ${ty}, ${renderTree(t.x)}, ${renderTree(t.t)}}`;
    }
    case "El": {
      let armsStr = "No{}";
      for (let i = t.arms.length - 1; i >= 0; i--) {
        const a = t.arms[i]!;
        armsStr = `Ar{${quote(a.c)}, ${bendList(a.vs.map(quote))}, ${renderTree(a.body)}, ${armsStr}}`;
      }
      return `El{${renderTree(t.x)}, ${armsStr}}`;
    }
  }
}

function renderSpecFile(sf: SpecFileAst, eqRefs?: ReadonlySet<string>): string {
  const imps = sf.imports.map((im) =>
    im.k === "ImpFrom"
      ? `ImpFrom{${quote(im.mod)}, ${bendList(im.items.map(quote))}}`
      : `ImpUse{${quote(im.mod)}, ${quote(im.alias)}}`,
  );
  const rData = (d: DataAst) =>
    `DataDecl{${quote(d.name)}, ${bendList(d.ctors.map((c) => `CtorDecl{${quote(c.name)}, ${bendList(c.fields.map(quote))}, ${quote(c.result)}}`))}}`;
  const kindMap: Record<DefKindAst, string> = { "abbrev pub": "KAbbrev{}", "unfoldable pub": "KUnfoldable{}", pub: "KPub{}" };
  const rDef = (d: DefAst) => {
    const eqsExpr = eqRefs?.has(d.name)
      ? `d_${d.name}()`
      : bendList(d.eqs.map((e) => `Eq{${renderTree(e.l)}, ${renderTree(e.r)}}`));
    return `DefDecl{${kindMap[d.kind]}, ${quote(d.name)}, ${bendList(d.sig.map(quote))}, ${eqsExpr}}`;
  };
  const rStep = (s: StepAst) =>
    `StepDecl{${quote(s.name)}, ${bendList(s.params.map(([v, t]) => `Param{${quote(v)}, ${quote(t)}}`))}, ${renderTree(s.lhs)}, ${renderTree(s.rhs)}, ${s.unf === null ? "None{}" : `Some{${quote(s.unf)}}`}, ${bendList(s.eqs.map((e) => `Eq{${renderTree(e.l)}, ${renderTree(e.r)}}`))}}`;
  const its = sf.items.map((it) => {
    switch (it.k) {
      case "IData": return `IData{${rData(it.d)}}`;
      case "IMutData": return `IMutData{${bendList(it.ds.map(rData))}}`;
      case "IDef": return `IDef{${rDef(it.d)}}`;
      case "IMutDef": return `IMutDef{${bendList(it.ds.map(rDef))}}`;
      case "IStep": return `IStep{${rStep(it.s)}}`;
    }
  });
  return `SpecFile{\n  ${bendList(imps)},\n  [\n    ${its.join(",\n    ")}\n  ]\n}`;
}

function collectDefs(sf: SpecFileAst): DefAst[] {
  const out: DefAst[] = [];
  for (const it of sf.items) {
    if (it.k === "IDef") out.push(it.d);
    else if (it.k === "IMutDef") out.push(...it.ds);
  }
  return out;
}

function collectDatas(sf: SpecFileAst): DataAst[] {
  const out: DataAst[] = [];
  for (const it of sf.items) {
    if (it.k === "IData") out.push(it.d);
    else if (it.k === "IMutData") out.push(...it.ds);
  }
  return out;
}

function isStrHelperDef(d: DefAst): boolean {
  if (d.kind !== "abbrev pub") return false;
  if (d.sig.join(",") === "List ℕ,List ℕ,Bool" && d.eqs.length === 1 &&
      d.eqs[0]!.rawL === `${d.name} a b` && d.eqs[0]!.rawR === "text_eq a b") return true;
  if (d.sig.join(",") === "List ℕ,Bool" && d.eqs.length === 2 &&
      d.eqs[0]!.rawL === `${d.name} []` && d.eqs[0]!.rawR === "true" &&
      d.eqs[1]!.rawL === `${d.name} (_ ∷ _)` && d.eqs[1]!.rawR === "false") return true;
  return false;
}

function collectTreeNames(t: Tree, acc: Set<string>): void {
  switch (t.k) {
    case "Nm": acc.add(t.s); break;
    case "Nu": break;
    case "Ap":
    case "ApNl": collectTreeNames(t.f, acc); collectTreeNames(t.x, acc); break;
    case "Pa": collectTreeNames(t.t, acc); break;
    case "Op": collectTreeNames(t.x, acc); collectTreeNames(t.y, acc); break;
    case "Le": collectTreeNames(t.x, acc); collectTreeNames(t.t, acc); break;
    case "El":
      collectTreeNames(t.x, acc);
      for (const a of t.arms) collectTreeNames(a.body, acc);
      break;
  }
}

function collectElimScrutineeNames(t: Tree, acc: Set<string>): void {
  switch (t.k) {
    case "Nm":
    case "Nu": break;
    case "Ap":
    case "ApNl": collectElimScrutineeNames(t.f, acc); collectElimScrutineeNames(t.x, acc); break;
    case "Pa": collectElimScrutineeNames(t.t, acc); break;
    case "Op": collectElimScrutineeNames(t.x, acc); collectElimScrutineeNames(t.y, acc); break;
    case "Le": collectElimScrutineeNames(t.x, acc); collectElimScrutineeNames(t.t, acc); break;
    case "El": {
      let x = t.x;
      while (x.k === "Pa") x = x.t;
      if (x.k === "Nm") acc.add(x.s);
      collectElimScrutineeNames(t.x, acc);
      for (const a of t.arms) collectElimScrutineeNames(a.body, acc);
      break;
    }
  }
}

function findLargeNumeral(t: Tree, limit: bigint): string | null {
  switch (t.k) {
    case "Nu": return BigInt(t.s) > limit ? t.s : null;
    case "Nm": return null;
    case "Ap":
    case "ApNl": return findLargeNumeral(t.f, limit) ?? findLargeNumeral(t.x, limit);
    case "Pa": return findLargeNumeral(t.t, limit);
    case "Op": return findLargeNumeral(t.x, limit) ?? findLargeNumeral(t.y, limit);
    case "Le": return findLargeNumeral(t.x, limit) ?? findLargeNumeral(t.t, limit);
    case "El": return findLargeNumeral(t.x, limit) ?? t.arms.reduce<string | null>((acc, a) => acc ?? findLargeNumeral(a.body, limit), null);
  }
}

function treeHasSucApp(t: Tree): boolean {
  switch (t.k) {
    case "Nm":
    case "Nu": return false;
    case "Ap":
    case "ApNl": return (t.f.k === "Nm" && t.f.s === "suc") || treeHasSucApp(t.f) || treeHasSucApp(t.x);
    case "Pa": return treeHasSucApp(t.t);
    case "Op": return treeHasSucApp(t.x) || treeHasSucApp(t.y);
    case "Le": return treeHasSucApp(t.x) || treeHasSucApp(t.t);
    case "El": return treeHasSucApp(t.x) || t.arms.some((a) => treeHasSucApp(a.body));
  }
}

// ---------------------------------------------------------------------------
// Whole-file text & chunked proof emission (supports files up to 40+ KB).
// ---------------------------------------------------------------------------

const CHUNK_SOUND_LEMMAS = `law str_app_assoc:
  for a: String
  for b: String
  for c: String
  {String.append(a, String.append(b, c)) == String.append(String.append(a, b), c) : String}
def str_app_assoc(a, b, c):
  match a:
    case SNil{}: {==}
    case SCon{ch, r}:
      %str_app_assoc(r, b, c) : {SCon{ch, String.append(r, String.append(b, c))} == SCon{ch, _} : String}
      {==}

law unlines_append:
  for a: List<&2, String>
  for +b: List<&2, String>
  {unlines(List.append(&2, String, a, b)) == String.append(unlines(a), unlines(b)) : String}
def unlines_append(a, b):
  match a:
    case Nil{}: {==}
    case +l <> +r:
      %str_app_assoc(l, String.append("\\n", unlines(r)), unlines(b)) : {String.append(l, String.append("\\n", unlines(List.append(&2, String, r, b)))) == _ : String}
      %unlines_append(r, b) : {String.append(l, String.append("\\n", unlines(List.append(&2, String, r, b)))) == String.append(l, String.append("\\n", _)) : String}
      {==}

law unlines_flatten:
  for cs: List<&2, List<&2, String>>
  {unlines(List.concat(&2, String, cs)) == String.concat(map_unlines(cs)) : String}
def unlines_flatten(cs):
  match cs:
    case Nil{}: {==}
    case +c <> +r:
      %unlines_flatten(r) : {unlines(List.append(&2, String, c, List.concat(&2, String, r))) == String.append(unlines(c), _) : String}
      unlines_append(c, List.concat(&2, String, r))
`;

function emitWholeFileProofs(sf: SpecFileAst, specText: string, eqRefs?: ReadonlySet<string>): string[] {
  const entries = expectedFileEntries(specText);
  const rejoined = entries.map((e) => e + "\n").join("");
  if (rejoined !== specText) reject("specs/Lib.antt line normalization mismatch");
  const out: string[] = [
    RULE,
    "# Single syntax tree for the whole specs/Lib.antt file.",
    RULE,
  ];
  if (eqRefs?.size) {
    for (const d of collectDefs(sf)) {
      if (!eqRefs.has(d.name)) continue;
      const eqsExpr = bendList(d.eqs.map((e) => `Eq{${renderTree(e.l)}, ${renderTree(e.r)}}`));
      out.push(`def d_${d.name}() -> List<&2, Eq>:\n  ${eqsExpr}\n`);
    }
  }
  out.push(`def spec() -> SpecFile:\n  ${renderSpecFile(sf, eqRefs)}\n`);

  if (specText.length <= CHUNK_THRESHOLD) {
    out.push(
      `def file_text() -> {show_file(spec()) == [\n    ${entries.map(quote).join(",\n    ")}\n  ] : List<&2, String>}:\n  {==}\n`,
      `def file_text_exact() -> {unlines(show_file(spec())) == ${quote(specText)} : String}:\n  {==}\n`,
    );
  } else {
    const chunks: string[][] = [];
    let cur: string[] = [];
    let curBytes = 0;
    for (const entry of entries) {
      const len = entry.length + 1;
      if (cur.length && curBytes + len > CHUNK_TARGET) {
        chunks.push(cur);
        cur = [];
        curBytes = 0;
      }
      cur.push(entry);
      curBytes += len;
    }
    if (cur.length) chunks.push(cur);
    const chunkStrings = chunks.map((c) => c.map((e) => e + "\n").join(""));
    if (chunkStrings.join("") !== specText) reject("chunked spec reassembly mismatch");
    out.push(
      CHUNK_SOUND_LEMMAS,
      `def file_chunks() -> List<&2, List<&2, String>>:\n  [\n    ${chunks.map((c) => `[${c.map(quote).join(", ")}]`).join(",\n    ")}\n  ]\n`,
      `def file_text() -> {show_file(spec()) == List.concat(&2, String, file_chunks()) : List<&2, String>}:\n  {==}\n`,
      `def file_text_chunks() -> {map_unlines(file_chunks()) == [\n    ${chunkStrings.map(quote).join(",\n    ")}\n  ] : List<&2, String>}:\n  {==}\n`,
    );
  }

  out.push(
    "def file_imports_ok() -> {imports_ok(spec()) == True{} : Bool}:\n  {==}\n",
    "def file_datas_ok() -> {datas_ok(spec()) == True{} : Bool}:\n  {==}\n",
    "def file_heads_ok() -> {eq_heads_ok(spec()) == True{} : Bool}:\n  {==}\n",
    "def file_reads_ok() -> {file_reads(spec()) == True{} : Bool}:\n  {==}\n",
    "def file_str_helpers_ok() -> {str_helpers_ok(spec()) == True{} : Bool}:\n  {==}\n",
  );
  return out;
}

// ---------------------------------------------------------------------------
// In-memory Bend equation discovery (untrusted hints; Bend checks everything).
// ---------------------------------------------------------------------------

interface BackLaw {
  law: string;
  anttName: string;
  suffix: string;
  variables: string[];
  binders: { name: string; type: string; erased: boolean }[];
  callee: string;
  patterns: string[];
  right: string;
  left: string;
  resultType: string;
  body: string;
  rawText: string;
}

function splitCommas(s: string): string[] {
  const out: string[] = [];
  let depth = 0;
  let now = "";
  for (let i = 0; i < s.length; i++) {
    const ch = s[i]!;
    if ("({[<".includes(ch)) depth++;
    else if (")}]>".includes(ch) && !(ch === ">" && (s[i - 1] === "-" || s[i - 1] === "="))) depth--;
    if (ch === "," && depth === 0) {
      out.push(now.trim());
      now = "";
    } else {
      now += ch;
    }
  }
  if (now.trim()) out.push(now.trim());
  return out;
}

function parseEmittedLaws(text: string, anttName: string): BackLaw[] {
  const out: BackLaw[] = [];
  for (const block of text.split(/\n(?=law )/)) {
    const trimmed = block.trim();
    if (!trimmed.startsWith("law back_")) continue;
    const lines = trimmed.split("\n");
    const hm = /^law (back_\w+):$/.exec(lines[0]!.trim());
    if (!hm) continue;
    const law = hm[1]!;
    const suffix = law.slice(5 + anttName.length + 1);
    const binders: { name: string; type: string; erased: boolean }[] = [];
    let claimLine = "";
    let defStart = -1;
    for (let i = 1; i < lines.length; i++) {
      const l = lines[i]!;
      const fm = /^  for ([-+]?)(\w+): (.*)$/.exec(l);
      if (fm) binders.push({ name: fm[2]!, type: fm[3]!.trim(), erased: fm[1] === "-" });
      else if (l.startsWith("  {") && !claimLine) claimLine = l.trim();
      else if (l.startsWith("def ")) { defStart = i + 1; break; }
    }
    const body = defStart >= 0 ? lines.slice(defStart).join("\n").trim() : "";
    const cm = /^\{([A-Za-z0-9_.]+)\((.*)\) == (.*) : (.*)\}$/.exec(claimLine);
    if (!cm) {
      if (claimLine === "{True{} == False{} : Bool}") {
        out.push({
          law, anttName, suffix, variables: binders.map((b) => b.name), binders,
          callee: "", patterns: [], right: "EmptyNever", left: "", resultType: "Empty", body, rawText: trimmed,
        });
      }
      continue;
    }
    const [, callee, rawArgs, right, resultType] = cm;
    out.push({
      law, anttName, suffix, variables: binders.map((b) => b.name), binders,
      callee: callee!, patterns: rawArgs!.trim() ? splitCommas(rawArgs!) : [],
      right: right!, left: `${callee}(${rawArgs})`, resultType: resultType!, body, rawText: trimmed,
    });
  }
  return out;
}

function discoverDirect(c: Catalog, goal: ReturnType<typeof obligation>, row: Clause, name: string, depth = 0): string {
  if (depth > 48) reject("continuation expansion limit");
  if (/\.then(?: |$)/.test(c.generated.get(row.body.head) ?? "")) {
    const def = c.specs.defs.get(row.body.head) ?? reject("missing continuation");
    const body = select(c, def, row.body.args);
    if (body.head === "elim") return discoverDirect(c, goal, { ...row, body }, name, depth + 1);
  }
  if (row.body.head === "elim") {
    const x = row.body.args[0]!;
    const { type } = arms(c.specs, row.body);
    const domain = infer(c, x, goal.scope) ?? c.byTarget.get(type);
    if (domain) {
      for (const context of c.source.stuck(goal.law(name, "0n"))) {
        const reader = new Reader(c, 0);
        const link = goal.law(name, context(reader.read(x, domain, goal.scope)));
        if (!c.source.tryLaw(link)) {
          const v = expr("back_case");
          const parts = cases(c, { patterns: [v], body: expr("elim", v, ...row.body.args.slice(1)) });
          const proofs = [link];
          for (const [i, part] of parts.entries()) {
            const scope = new Map(goal.scope);
            const a = possible(() => bind(c, part.patterns[0]!, domain, scope));
            if (a === undefined) continue;
            const left = context(a);
            proofs.push(discoverDirect(
              c,
              { ...goal, scope, law: (n, rhs, lhs = left, env = scope) => goal.law(n, rhs, lhs, env) },
              part,
              `${name}_case${i}`,
              depth + 1,
            ));
          }
          return proofs.join("\n");
        }
      }
    }
  }
  let why = "no reading";
  let count = 1;
  let failure: unknown;
  for (let n = 0; n < count; n++) {
    const reader = new Reader(c, n === 32 ? -1 : n);
    let rhs: string;
    try {
      rhs = reader.read(row.body, goal.type, goal.scope);
    } catch (e) {
      if (!n) failure = e;
      continue;
    } finally {
      count = Math.max(count, Math.min(33, 2 ** reader.choices));
    }
    const text = goal.law(name, rhs);
    const err = c.source.tryLaw(text);
    if (!err) return text;
    if (!n) why = err;
  }
  if (failure) throw failure;
  return reject(`Bend rejected ${name}: ${why}`);
}

function discoverFnLaws(c: Catalog, name: string, fn: CatalogFn): BackLaw[] {
  const blocks: string[] = [];
  let n = 0;
  for (const clause of fn.def.clauses) {
    const parts = cases(c, clause);
    for (const row of parts) {
      const goal = possible(() => obligation(c, fn, row));
      if (!goal) continue;
      const lawName = `back_${name}_${++n}`;
      try {
        blocks.push(discoverDirect(c, goal, row, lawName));
      } catch (err) {
        const tbl = table(c, goal, row.body, lawName);
        if (!tbl) throw err;
        blocks.push(tbl.text);
      }
    }
  }
  return parseEmittedLaws(blocks.join("\n"), name);
}

// ---------------------------------------------------------------------------
// Type table, mirror generation, and rewrite engine.
// ---------------------------------------------------------------------------

function normBendType(t: string): string {
  return t.replace(/&2\s*<&>\s*&2/g, "&2").replace(/&1\s*<&>\s*&[12]|&2\s*<&>\s*&1/g, "&1");
}

function isBendData(catalog: Catalog, rawType: string): boolean {
  const t = normBendType(rawType).trim();
  if (["Nat", "Bool", "Unit", "Empty", "Cmp", "U32", "Char", "F32", "String", "Set", "Image"].includes(t)) return true;
  if (t.startsWith("Pair(") || t.startsWith("Sigma<") || t.startsWith("Or(") || t.startsWith("Array<") ||
      t.startsWith("IO(") || t.startsWith("IO.OP<") || t.startsWith("@") || t.startsWith("&") || t.startsWith("{")) {
    return false;
  }
  if (t.startsWith("Word(")) return true;
  const base = typeRoot(t);
  const key = catalog.byName.get(base);
  if (!key) return false;
  const decl = catalog.source.book.tlds[key];
  if (!decl || decl.$ !== "ADT") return false;
  const sig = catalog.source.signature(decl.T);
  if (sig.result === "Data") return true;
  if (sig.result === "Type") return false;
  const tArgs = typeArgs(t);
  if (tArgs.length !== decl.n) return false;
  for (let i = 0; i < decl.n; i++) {
    if (sig.params[i]?.type === "Quant" && tArgs[i] !== "&2") return false;
  }
  return sig.result.startsWith("Kind(");
}

function mentionsExcludedType(t: string): string | null {
  if (/\bF32\b/.test(t)) return "F32 float";
  if (t.startsWith("IO(") || t.startsWith("IO.OP<")) return "IO effect";
  if (t.startsWith("@")) return "closure / higher-order function";
  if (t.startsWith("Word(")) return "Word(n) type";
  return null;
}

class FallbackReason extends Error {
  constructor(reason: string) { super(reason); }
}

interface TypeInfo {
  code: string;
  antt: string;
  bend: string;
  elType: string;
  mirrored: boolean;
  canReify: boolean;
  encName: string | null;
  decName: string | null;
  decEncName: string | null;
  isData: boolean;
  isEmpty: boolean;
  variants: {
    antt: string;
    bend: string;
    liveFieldAnTTs: string[];
    liveFieldBends: string[];
    allFields: { name: string; type: string; erased?: boolean; proof?: boolean }[];
  }[];
}

interface CtorEntry {
  antt: string;
  bend: string;
  elCtor: string;
  args: string[];
  result: string;
}

interface FnEntry {
  antt: string;
  bend: string;
  prefix: string[];
  fixed: Map<string, string>;
  params: { name: string; type: string; erased: boolean; proof: boolean }[];
  liveParamTypes: string[];
  argCodes: string[];
  resultBend: string;
  resultCode: string;
}

interface LitEntry {
  antt: string;
  resAnTT: string;
  resCode: string;
  valExpr: string;
}

interface SizeEntry {
  antt: string;
  dataName: string;
  dataCode: string;
  def: DefAst;
}

interface GuardEntry {
  antt: string;
  target: string;
  argCodes: string[];
  def: DefAst;
}

function encFor(bendType: string, anttType: string, typeByAnTT: Map<string, TypeInfo>): string | null {
  if (bendType === "U32") return "U32.to_nat";
  if (bendType === "Char") return "char_to_nat";
  return typeByAnTT.get(anttType)?.encName ?? null;
}

function decFor(bendType: string, anttType: string, typeByAnTT: Map<string, TypeInfo>): string | null {
  if (bendType === "U32") return "U32.from_nat";
  if (bendType === "Char") return "char_from_nat";
  return typeByAnTT.get(anttType)?.decName ?? null;
}

function decEncFor(bendType: string, anttType: string, typeByAnTT: Map<string, TypeInfo>): string | null {
  if (bendType === "U32") return "u32_from_to";
  if (bendType === "Char") return "char_from_to";
  return typeByAnTT.get(anttType)?.decEncName ?? null;
}

function renderLitValue(t: Tree, ctorByAnTT: Map<string, CtorEntry>, litVals: Map<string, string>): string {
  if (t.k === "Pa") return renderLitValue(t.t, ctorByAnTT, litVals);
  if (t.k === "Nu") {
    if (t.s.length > 5) throw new FallbackReason(`large numeral (${t.s}) in literal`);
    return `${t.s}n`;
  }
  if (t.k === "Nm") {
    const c = ctorByAnTT.get(t.s);
    if (c && c.args.length === 0) return `${c.elCtor}{}`;
    const prev = litVals.get(t.s);
    if (prev !== undefined) return prev;
    throw new FallbackReason(`unsupported literal leaf ${t.s}`);
  }
  if (t.k === "Ap") {
    const xs: Tree[] = [];
    let cur: Tree = t;
    while (cur.k === "Ap") { xs.unshift(cur.x); cur = cur.f; }
    if (cur.k === "Pa") cur = cur.t;
    if (cur.k !== "Nm") throw new FallbackReason("non-name head in literal");
    const c = ctorByAnTT.get(cur.s);
    if (!c || c.args.length !== xs.length) throw new FallbackReason(`unknown constructor ${cur.s} in literal`);
    return `${c.elCtor}{${xs.map((a) => renderLitValue(a, ctorByAnTT, litVals)).join(", ")}}`;
  }
  throw new FallbackReason(`unsupported literal kind ${t.k}`);
}

function findCall(s: string, head: string): [string, string[], string] | null {
  const needle = head + "(";
  let pos = 0;
  while (true) {
    const i = s.indexOf(needle, pos);
    if (i < 0) return null;
    if (i > 0 && /[\w.]/.test(s[i - 1]!)) { pos = i + 1; continue; }
    let depth = 0;
    let end = -1;
    for (let j = i + head.length; j < s.length; j++) {
      if (s[j] === "(") depth++;
      else if (s[j] === ")") { depth--; if (depth === 0) { end = j; break; } }
    }
    if (end < 0) return null;
    return [s.slice(0, i), splitCommas(s.slice(i + needle.length, end)), s.slice(end + 1)];
  }
}

function findSucc(s: string): [string, string, string] | null {
  const i = s.indexOf("(1n+");
  if (i < 0) return null;
  let depth = 0;
  for (let j = i; j < s.length; j++) {
    if (s[j] === "(") depth++;
    else if (s[j] === ")") depth--;
    if (depth === 0) return [s.slice(0, i), s.slice(i + 4, j), s.slice(j + 1)];
  }
  return null;
}

function findAddNatPat(s: string): [string, number, string, string] | null {
  const m = /\((\d+)n\+/.exec(s);
  if (!m || m.index === undefined) return null;
  const i = m.index;
  const k = Number(m[1]!);
  let depth = 0;
  for (let j = i; j < s.length; j++) {
    if (s[j] === "(") depth++;
    else if (s[j] === ")") depth--;
    if (depth === 0) return [s.slice(0, i), k, s.slice(i + m[0]!.length, j), s.slice(j + 1)];
  }
  return null;
}

function stripTupleSecondPlus(s: string): string {
  let out = "";
  let i = 0;
  while (i < s.length) {
    if (s.startsWith("Tuple{", i) && (i === 0 || !/[\w.]/.test(s[i - 1]!))) {
      let depth = 0;
      let end = -1;
      for (let j = i + 5; j < s.length; j++) {
        if (s[j] === "{") depth++;
        else if (s[j] === "}") { depth--; if (depth === 0) { end = j; break; } }
      }
      if (end > 0) {
        const parts = splitCommas(s.slice(i + 6, end));
        if (parts.length === 2) {
          const p0 = stripTupleSecondPlus(parts[0]!);
          let p1 = stripTupleSecondPlus(parts[1]!);
          if (/^\+\w+$/.test(p1.trim())) p1 = p1.trim().slice(1);
          out += `Tuple{${p0}, ${p1}}`;
          i = end + 1;
          continue;
        }
      }
    }
    out += s[i++];
  }
  return out;
}

function convertPattern(pat: string, dataVars: Set<string>): string {
  let s = pat.trim();
  while (true) {
    const hit = findAddNatPat(s);
    if (!hit) break;
    const [before, k, inner, after] = hit;
    if (k > 500) throw new FallbackReason(`numeric pattern too deep: ${k}n`);
    s = `${before}${"Succ{".repeat(k)}${inner}${"}".repeat(k)}${after}`;
  }
  s = s.replace(/\b(\d+)n\b/g, (_, d) => {
    const k = Number(d);
    if (k > 500) throw new FallbackReason(`numeric pattern too deep: ${k}n`);
    return `${"Succ{".repeat(k)}Zero{}${"}".repeat(k)}`;
  });
  if (!dataVars.size) return s;
  const escaped = [...dataVars].map((v) => v.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")).join("|");
  s = s.replace(new RegExp(`\\b(${escaped})\\b(?!\\{)`, "g"), "+$1");
  return stripTupleSecondPlus(s);
}

function substVar(exprStr: string, name: string, rep: string): string {
  const esc = name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  return exprStr.replace(new RegExp(`\\b${esc}\\b(?!\\{)`, "g"), rep);
}

// ---------------------------------------------------------------------------
// Generic Bend synthesis for `_fits` guards (uses exact `fits_u64` = < 2^64).
// ---------------------------------------------------------------------------

function renderGuardPat(
  p: Tree,
  code: string,
  ctorByAnTT: Map<string, CtorEntry>,
  typeByCode: Map<string, TypeInfo>,
  varTypes: Map<string, string>,
): string {
  if (p.k === "Pa") return renderGuardPat(p.t, code, ctorByAnTT, typeByCode, varTypes);
  if (p.k === "Nm") {
    const c = ctorByAnTT.get(p.s);
    if (c) return `${c.elCtor}{}`;
    if (p.s === "_") return "_";
    varTypes.set(p.s, typeByCode.get(code)!.elType);
    return `+${p.s}`;
  }
  if (p.k === "Ap") {
    const xs: Tree[] = [];
    let cur: Tree = p;
    while (cur.k === "Ap" || cur.k === "Pa") {
      if (cur.k === "Pa") cur = cur.t;
      else { xs.unshift(cur.x); cur = cur.f; }
    }
    if (cur.k !== "Nm") throw new FallbackReason("bad pattern head in guard");
    const c = ctorByAnTT.get(cur.s);
    if (!c || c.args.length !== xs.length) throw new FallbackReason(`bad pattern ctor ${cur.s} in guard`);
    return `${c.elCtor}{${xs.map((a, i) => renderGuardPat(a, c.args[i]!, ctorByAnTT, typeByCode, varTypes)).join(", ")}}`;
  }
  throw new FallbackReason(`unsupported pattern in guard: ${p.k}`);
}

function replaceVarInPat(p: Tree, vName: string, rep: Tree): [Tree, boolean] {
  if (p.k === "Pa") {
    const [nt, hit] = replaceVarInPat(p.t, vName, rep);
    return [{ k: "Pa", t: nt }, hit];
  }
  if (p.k === "Nm") {
    return p.s === vName ? [rep, true] : [p, false];
  }
  if (p.k === "Ap") {
    const [nf, hf] = replaceVarInPat(p.f, vName, rep);
    if (hf) return [{ k: "Ap", f: nf, x: p.x }, true];
    const [nx, hx] = replaceVarInPat(p.x, vName, rep);
    return [{ k: "Ap", f: p.f, x: nx }, hx];
  }
  return [p, false];
}

function peelPa(t: Tree): Tree {
  let cur = t;
  while (cur.k === "Pa") cur = cur.t;
  return cur;
}

function hasEl(t: Tree): boolean {
  switch (t.k) {
    case "El": return true;
    case "Pa": return hasEl(t.t);
    case "Ap": case "ApNl": return hasEl(t.f) || hasEl(t.x);
    case "Op": return hasEl(t.x) || hasEl(t.y);
    case "Le": return hasEl(t.x) || hasEl(t.t);
    default: return false;
  }
}

function renderArmsAst(arms: { c: string; vs: string[]; body: Tree }[]): string {
  let s = "No{}";
  for (let i = arms.length - 1; i >= 0; i--) {
    const a = arms[i]!;
    s = `Ar{${quote(a.c)}, ${bendList(a.vs.map(quote))}, ${renderTree(a.body)}, ${s}}`;
  }
  return s;
}

function renderGuardExpr(
  t: Tree,
  varTypes: Map<string, string>,
  letSubst: Map<string, string>,
  ctorByAnTT: Map<string, CtorEntry>,
  typeByCode: Map<string, TypeInfo>,
  fnCallMap: Map<string, string>,
  guardSet: Set<string>,
): string {
  switch (t.k) {
    case "Pa": return renderGuardExpr(t.t, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
    case "Nu": return `${t.s}n`;
    case "Nm": {
      const sub = letSubst.get(t.s);
      if (sub !== undefined) return sub;
      if (varTypes.has(t.s)) return t.s;
      if (t.s === "true") return "True{}";
      if (t.s === "false") return "False{}";
      const c = ctorByAnTT.get(t.s);
      if (c && c.args.length === 0) return `${c.elCtor}{}`;
      const f = fnCallMap.get(t.s);
      if (f) return f;
      throw new FallbackReason(`unsupported guard leaf ${t.s}`);
    }
    case "Op": {
      const opInfo = OPERATORS[t.o];
      if (!opInfo) throw new FallbackReason(`unsupported guard operator ${t.o}`);
      return `${opInfo[0]}(${renderGuardExpr(t.x, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet)}, ${renderGuardExpr(t.y, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet)})`;
    }
    case "Ap":
    case "ApNl": {
      const xs: Tree[] = [];
      let cur: Tree = t;
      while (cur.k === "Ap" || cur.k === "ApNl" || cur.k === "Pa") {
        if (cur.k === "Pa") cur = cur.t;
        else { xs.unshift(cur.x); cur = cur.f; }
      }
      if (cur.k !== "Nm") throw new FallbackReason("non-name call in guard");
      const h = cur.s;
      if (h === "ltb" && xs.length === 2) {
        const rhs = peelPa(xs[1]!);
        if (rhs.k === "Nu" && rhs.s === U64_LIMIT) {
          return `fits_u64(${renderGuardExpr(xs[0]!, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet)})`;
        }
        return `Nat.is_lt(${renderGuardExpr(xs[0]!, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet)}, ${renderGuardExpr(xs[1]!, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet)})`;
      }
      if (h === "cond" && xs.length === 3) {
        return `Bool.pick(Bool, ${renderGuardExpr(xs[0]!, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet)}, ${renderGuardExpr(xs[1]!, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet)}, ${renderGuardExpr(xs[2]!, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet)})`;
      }
      if (guardSet.has(h)) {
        return `fits_${h}(${xs.map((a) => renderGuardExpr(a, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet)).join(", ")})`;
      }
      if (h in PRIM_FUNCTIONS) {
        return `${PRIM_FUNCTIONS[h]![0]}(${xs.map((a) => renderGuardExpr(a, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet)).join(", ")})`;
      }
      const c = ctorByAnTT.get(h);
      if (c && c.args.length === xs.length) {
        return `${c.elCtor}{${xs.map((a) => renderGuardExpr(a, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet)).join(", ")}}`;
      }
      const fnTpl = fnCallMap.get(h);
      if (fnTpl) {
        const renderedArgs = xs.map((a) => renderGuardExpr(a, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet));
        return fnTpl.replace(/\$(\d+)/g, (_, i) => renderedArgs[Number(i)]!);
      }
      throw new FallbackReason(`unsupported guard call ${h}`);
    }
    case "Le": {
      const val = renderGuardExpr(t.x, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
      const nextSubst = new Map(letSubst);
      nextSubst.set(t.v, val);
      return renderGuardExpr(t.t, varTypes, nextSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
    }
    case "El": {
      const firstCtor = t.arms[0] && ctorByAnTT.get(t.arms[0].c);
      if (!firstCtor) throw new FallbackReason("unknown ctor in guard elim");
      const domCode = firstCtor.result;
      const domTy = typeByCode.get(domCode)!.elType;
      const scrutCode = renderGuardExpr(t.x, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
      if (domCode === "Boo" && t.arms.length === 2) {
        const ta = t.arms.find((a) => a.c === "true" && a.vs.length === 0);
        const fa = t.arms.find((a) => a.c === "false" && a.vs.length === 0);
        if (ta && fa) {
          const tb = renderGuardExpr(ta.body, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
          const fb = renderGuardExpr(fa.body, varTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
          return `Bool.pick(Bool, ${scrutCode}, ${tb}, ${fb})`;
        }
      }
      const armStrs = t.arms.map((a) => {
        const c = ctorByAnTT.get(a.c);
        if (!c || c.args.length !== a.vs.length) throw new FallbackReason(`unknown ctor ${a.c} in guard elim`);
        const nextTypes = new Map(varTypes);
        const nextSubst = new Map(letSubst);
        const lamParts: string[] = [];
        for (let i = 0; i < a.vs.length; i++) {
          const v = a.vs[i]!;
          if (v === "_") {
            lamParts.push("_");
          } else {
            nextTypes.set(v, typeByCode.get(c.args[i]!)!.elType);
            nextSubst.delete(v);
            lamParts.push(`+${v}`);
          }
        }
        const body = renderGuardExpr(a.body, nextTypes, nextSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
        const tag = c.elCtor.split(".").at(-1)!;
        return lamParts.length === 0 ? `${tag}: ${body}` : `${tag}: ${lamParts.join(" => ")} => ${body}`;
      });
      return `app_el(${domTy}, Bool, ${scrutCode}, \\{${armStrs.join("; ")}})`;
    }
  }
}

function unwindLhs(l: Tree): Tree[] {
  const xs: Tree[] = [];
  let cur = l;
  while (cur.k === "Ap" || cur.k === "Pa") {
    if (cur.k === "Pa") cur = cur.t;
    else { xs.unshift(cur.x); cur = cur.f; }
  }
  return xs;
}

/** Expand guard clauses into Bend match cases, lifting nested `elim`s over pattern variables into flat patterns. */
function emitGuardDefAndProof(
  g: GuardEntry,
  typeByCode: Map<string, TypeInfo>,
  ctorByAnTT: Map<string, CtorEntry>,
  fnCallMap: Map<string, string>,
  guardSet: Set<string>,
): { defCode: string; proofCode: string } {
  const params = g.argCodes.map((c, i) => `+a${i}: ${typeByCode.get(c)!.elType}`);
  const pNames = g.argCodes.map((_, i) => `a${i}`);

  interface GuardBranch {
    pats: string[];
    varTypes: Map<string, string>;
    body: Tree;
    bodyCode: string;
  }

  function expandClause(patTrees: Tree[], body: Tree): { pats: string[]; varTypes: Map<string, string>; body: Tree }[] {
    const cur = peelPa(body);
    if (cur.k === "El") {
      const sx = peelPa(cur.x);
      if (sx.k === "Nm") {
        let hitIdx = -1;
        for (let i = 0; i < patTrees.length; i++) {
          const [, hit] = replaceVarInPat(patTrees[i]!, sx.s, { k: "Nm", s: sx.s });
          if (hit) { hitIdx = i; break; }
        }
        if (hitIdx >= 0) {
          const out: { pats: string[]; varTypes: Map<string, string>; body: Tree }[] = [];
          for (const arm of cur.arms) {
            let armPat: Tree = { k: "Nm", s: arm.c };
            for (const v of arm.vs) armPat = { k: "Ap", f: armPat, x: { k: "Nm", s: v } };
            const [newPat] = replaceVarInPat(patTrees[hitIdx]!, sx.s, armPat);
            out.push(...expandClause(patTrees.with(hitIdx, newPat), arm.body));
          }
          return out;
        }
      }
    }
    const varTypes = new Map<string, string>();
    const pats = patTrees.map((p, i) => renderGuardPat(p, g.argCodes[i]!, ctorByAnTT, typeByCode, varTypes));
    return [{ pats, varTypes, body }];
  }

  const branches: GuardBranch[] = [];
  for (const eq of g.def.eqs) {
    for (const raw of expandClause(unwindLhs(eq.l), eq.r)) {
      const bodyCode = renderGuardExpr(raw.body, raw.varTypes, new Map(), ctorByAnTT, typeByCode, fnCallMap, guardSet);
      branches.push({ ...raw, bodyCode });
    }
  }

  const defLines: string[] = [];
  const proofLines: string[] = [];

  if (pNames.length === 0) {
    defLines.push(`def fits_${g.antt}() -> Bool:\n  ${branches[0]!.bodyCode}\n`);
  } else {
    defLines.push(`def fits_${g.antt}(${params.join(", ")}) -> Bool:\n  match ${pNames.join(" ")}:`);
    for (const br of branches) {
      defLines.push(`    case ${br.pats.join(" ")}:\n      ${br.bodyCode}`);
    }
    defLines.push("");
  }

  const proofHelpers: string[] = [];
  const sigArgs = bendList(g.argCodes.map((c) => `${c}{}`));
  const revVals = g.argCodes.map((c, i) => `Ok{${c}{}, a${i}}`).reverse().join(", ");
  const binders = g.argCodes.map((c, i) => `  for +a${i}: ${typeByCode.get(c)!.elType}\n`).join("");
  let elSerial = 0;

  type ScopeVar = { bend: string; code: string; elType: string };
  const indentBlock = (s: string, spaces: number) => {
    const pad = " ".repeat(spaces);
    return s.split("\n").map((l, i) => (i === 0 ? l : pad + l)).join("\n");
  };
  const scopeVarTypes = (scope: ScopeVar[]) => new Map(scope.map((v) => [v.bend, v.elType]));

  const proveNode = (
    rawNode: Tree,
    scope: ScopeVar[],
    letSubst: Map<string, string>,
    envItems: string[],
    inTail: boolean,
  ): string => {
    const node = peelPa(rawNode);
    if (!hasEl(node)) return "{==}";

    const vTypes = scopeVarTypes(scope);

    if (node.k === "Le") {
      if (hasEl(node.x)) throw new FallbackReason(`elim in let scrutinee inside guard ${g.antt}`);
      const inner = peelPa(node.t);
      if (inner.k === "El") {
        const sx = peelPa(inner.x);
        if (sx.k === "Nm" && sx.s === node.v) {
          return proveComputedEl(node.x, node.v, inner.arms, scope, letSubst, envItems);
        }
      }
      const valCode = renderGuardExpr(node.x, vTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
      const nextSubst = new Map(letSubst);
      nextSubst.set(node.v, valCode);
      const nextEnv = [`Bind{${quote(node.v)}, eval(${renderTree(node.x)}, [${envItems.join(", ")}], Nil{})}`, ...envItems];
      return proveNode(node.t, scope, nextSubst, nextEnv, inTail);
    }

    if (node.k === "Op" && (node.o === "&&" || node.o === "||")) {
      const cong = node.o === "&&" ? "guard_and_cong" : "guard_or_cong";
      const lCode = renderGuardExpr(node.x, vTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
      const rCode = renderGuardExpr(node.y, vTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
      const pL = hasEl(node.x) ? proveNode(node.x, scope, letSubst, envItems, false) : "{==}";
      const pR = hasEl(node.y) ? proveNode(node.y, scope, letSubst, envItems, false) : "{==}";
      const lVal = `eval(${renderTree(node.x)}, [${envItems.join(", ")}], Nil{})`;
      const rVal = `eval(${renderTree(node.y)}, [${envItems.join(", ")}], Nil{})`;
      return `${cong}(${lVal}, ${rVal}, ${lCode}, ${rCode}, ${pL}, ${pR})`;
    }

    if (node.k === "El") {
      const sx = peelPa(node.x);
      if (sx.k === "Nm" && inTail) {
        const bendName = letSubst.get(sx.s) ?? sx.s;
        if (scope.some((v) => v.bend === bendName)) {
          return emitArmMatch(bendName, node.arms, scope, letSubst, envItems);
        }
      }
      return proveComputedEl(node.x, null, node.arms, scope, letSubst, envItems);
    }

    throw new FallbackReason(`complex elim inside guard ${g.antt}`);
  };

  const emitArmMatch = (
    scrutBend: string,
    arms: { c: string; vs: string[]; body: Tree }[],
    scope: ScopeVar[],
    letSubst: Map<string, string>,
    envItems: string[],
  ): string => {
    const cases = arms.map((a) => {
      const c = ctorByAnTT.get(a.c);
      if (!c || c.args.length !== a.vs.length) throw new FallbackReason(`unknown ctor ${a.c} in guard ${g.antt}`);
      const nextScope = [...scope];
      const nextSubst = new Map(letSubst);
      const armBinds: string[] = [];
      const patVars = a.vs.map((v, i) => {
        if (v === "_") return "_";
        const gf = `b2r_gf_${++elSerial}`;
        const argCode = c.args[i]!;
        const argTy = typeByCode.get(argCode)!.elType;
        nextScope.push({ bend: gf, code: argCode, elType: argTy });
        nextSubst.set(v, gf);
        armBinds.push(`Bind{${quote(v)}, Ok{${argCode}{}, ${gf}}}`);
        return `+${gf}`;
      });
      const nextEnv = [...armBinds, ...envItems];
      const armProof = proveNode(a.body, nextScope, nextSubst, nextEnv, true);
      return `  case ${c.elCtor}{${patVars.join(", ")}}:\n    ${indentBlock(armProof, 4)}`;
    });
    return `match ${scrutBend}:\n${cases.join("\n")}`;
  };

  const proveComputedEl = (
    scrutTree: Tree,
    letVar: string | null,
    arms: { c: string; vs: string[]; body: Tree }[],
    scope: ScopeVar[],
    letSubst: Map<string, string>,
    envItems: string[],
  ): string => {
    if (hasEl(scrutTree)) throw new FallbackReason(`nested elim in scrutinee of guard ${g.antt}`);
    const firstCtor = arms[0] && ctorByAnTT.get(arms[0].c);
    if (!firstCtor) throw new FallbackReason(`unknown ctor in guard ${g.antt}`);
    const domCode = firstCtor.result;
    const domTy = typeByCode.get(domCode)!.elType;
    const vTypes = scopeVarTypes(scope);
    const scrutCode = renderGuardExpr(scrutTree, vTypes, letSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
    const id = ++elSerial;
    const pName = `mean_el_${g.antt}_${id}`;
    const gsVar = `b2r_gs_${id}`;
    const sWrap = `Ok{${domCode}{}, ${gsVar}}`;
    const helperEnv = letVar ? [`Bind{${quote(letVar)}, ${sWrap}}`, ...envItems] : envItems;
    const helperScope: ScopeVar[] = [...scope, { bend: gsVar, code: domCode, elType: domTy }];
    const helperVTypes = scopeVarTypes(helperScope);
    const helperSubst = new Map(letSubst);
    if (letVar) helperSubst.set(letVar, gsVar);
    const rhsEl = renderGuardExpr({ k: "El", x: { k: "Nm", s: gsVar }, arms }, helperVTypes, helperSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
    const pParams = helperScope.map((v) => `+${v.bend}: ${v.elType}`).join(", ");
    const pLhs = `eval_m(${renderArmsAst(arms)}, [${helperEnv.join(", ")}], EvArms{open(${sWrap})})`;
    const pRhs = `Ok{Boo{}, ${rhsEl}}`;
    const body = emitArmMatch(gsVar, arms, helperScope, helperSubst, helperEnv);
    proofHelpers.push(`def ${pName}(${pParams}) -> {${pLhs} == ${pRhs} : Val}:\n  ${indentBlock(body, 2)}\n`);
    return `${pName}(${[...scope.map((v) => v.bend), scrutCode].join(", ")})`;
  };

  const renderBranchProof = (br: GuardBranch): string => {
    const scope: ScopeVar[] = [...br.varTypes.entries()].map(([n, ty]) => {
      const code = [...typeByCode.values()].find((ti) => ti.elType === ty)!.code;
      return { bend: n, code, elType: ty };
    });
    const envItems = scope.map((v) => `Bind{${quote(v.bend)}, Ok{${v.code}{}, ${v.bend}}}`);
    return proveNode(br.body, scope, new Map(), envItems, true);
  };

  if (pNames.length === 0) {
    const bp = renderBranchProof(branches[0]!);
    proofLines.push(...proofHelpers);
    proofLines.push(
      `law sig_match_${g.antt}:\n  {def_sig(spec(), ${quote(g.antt)}) == Some{antt_sig(SigTy{${sigArgs}, Boo{}})} : Maybe<&2, List<&2, String>>}\ndef sig_match_${g.antt}():\n  {==}\n`,
      `law def_eqs_${g.antt}:\n  {def_eqs(spec(), ${quote(g.antt)}) == d_${g.antt}() : List<&2, Eq>}\ndef def_eqs_${g.antt}():\n  {==}\n`,
      `law mean_${g.antt}:\n  {run(d_${g.antt}(), ${quote(g.antt)}, []) == Ok{Boo{}, fits_${g.antt}()} : Val}\ndef mean_${g.antt}():\n  ${indentBlock(bp, 2)}\n`,
    );
  } else {
    const bodyCases = branches.map((br) => `    case ${br.pats.join(" ")}:\n      ${indentBlock(renderBranchProof(br), 6)}`);
    proofLines.push(...proofHelpers);
    proofLines.push(
      `law sig_match_${g.antt}:\n  {def_sig(spec(), ${quote(g.antt)}) == Some{antt_sig(SigTy{${sigArgs}, Boo{}})} : Maybe<&2, List<&2, String>>}\ndef sig_match_${g.antt}():\n  {==}\n`,
      `law def_eqs_${g.antt}:\n  {def_eqs(spec(), ${quote(g.antt)}) == d_${g.antt}() : List<&2, Eq>}\ndef def_eqs_${g.antt}():\n  {==}\n`,
      `law mean_${g.antt}:\n${binders}  {run(d_${g.antt}(), ${quote(g.antt)}, [${revVals}]) == Ok{Boo{}, fits_${g.antt}(${pNames.join(", ")})} : Val}`,
      `def mean_${g.antt}(${pNames.join(", ")}):\n  match ${pNames.join(" ")}:\n${bodyCases.join("\n")}\n`,
    );
  }

  return { defCode: defLines.join("\n"), proofCode: proofLines.join("\n") };
}

// ---------------------------------------------------------------------------
// Proved untrusted lemma libraries (checked by Bend, zero axioms).
// ---------------------------------------------------------------------------

const CORE_LEMMAS = `def bool_absurd(-A: Type, h: {False{} == True{} : Bool}) -> A:
  %h : Bool.pick(Type, _, A, Unit)
  Unit{}

def run_fast(es: List<&2, Eq>, +c: String, +fs: List<&2, Val>) -> Val:
  match es:
    case Nil{}: Bad{}
    case Eq{l, r} <> rest: run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run_fast(rest, c, fs))

def all_decided(es: List<&2, Eq>) -> Bool:
  match es:
    case Nil{}: True{}
    case Eq{l, _} <> rest: Bool.and(decided(l), all_decided(rest))

def run_go_cong(env: Maybe<&2, List<&2, Bind>>, r: T, f: Unit -> Val, g: Unit -> Val, eq: {f(Unit{}) == g(Unit{}) : Val}) -> {run_go(env, r, f) == run_go(env, r, g) : Val}:
  match env:
    case None{}: eq
    case Some{_}: {==}

def run_of_decided_step(d: Bool, +l: T, r: T, +rest: List<&2, Eq>, +c: String, +fs: List<&2, Val>,
  h: {Bool.and(d, all_decided(rest)) == True{} : Bool},
  ih: {all_decided(rest) == True{} : Bool} -> {run(rest, c, fs) == run_fast(rest, c, fs) : Val}) -> {run_chk(d, _ => run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run(rest, c, fs))) == run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run_fast(rest, c, fs)) : Val}:
  match d:
    case True{}: run_go_cong(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run(rest, c, fs), _ => run_fast(rest, c, fs), ih(h))
    case False{}: bool_absurd({Bad{} == run_go(fit(l, Many{c, fs}, Some{Nil{}}), r, _ => run_fast(rest, c, fs)) : Val}, h)

def run_of_decided(es: List<&2, Eq>, +c: String, +fs: List<&2, Val>, h: {all_decided(es) == True{} : Bool}) -> {run(es, c, fs) == run_fast(es, c, fs) : Val}:
  match es:
    case Nil{}: {==}
    case Eq{+l, r} <> +rest:
      run_of_decided_step(decided(l), l, r, rest, c, fs, h, hr => run_of_decided(rest, c, fs, hr))

def use_reify(-A: Type, -M: Data, -dec: M -> A, -P: A -> Type, -x: A,
              p: Sigma<&2, &1, M, m => {dec(m) == x : A}>,
              k: @+m: M -> P(dec(m))) -> P(x):
  match p:
    case Tuple{+m, e}:
      %e : P(_)
      k(m)

law sym:
  for -A: Type
  for -a: A
  for -b: A
  for e: {a == b : A}
  {b == a : A}
def sym(A, a, b, e):
  %e : {_ == a : A}
  {==}

law trans:
  for -A: Type
  for -a: A
  for -b: A
  for -c: A
  for p: {a == b : A}
  for q: {b == c : A}
  {a == c : A}
def trans(A, a, b, c, p, q):
  %q : {a == _ : A}
  p

law pick:
  for -A: Type
  for -B: Type
  for b: Bool
  for -f: A -> B
  for -x: A
  for -y: A
  {Bool.pick(B, b, f(x), f(y)) == f(Bool.pick(A, b, x, y)) : B}
def pick(A, B, b, f, x, y):
  match b:
    case True{}: {==}
    case False{}: {==}

law succ:
  for n: Nat
  {Nat.add(n, 1n) == 1n+n : Nat}
def succ(n):
  match n:
    case 0n: {==}
    case 1n+p:
      %succ(p) : {1n+Nat.add(p, 1n) == 1n+_ : Nat}
      {==}

law nat_double:
  for n: Nat
  {Nat.mul(n, 2n) == Nat.double(n) : Nat}
def nat_double(n):
  match n:
    case 0n: {==}
    case 1n+p:
      %nat_double(p) : {2n+Nat.mul(p, 2n) == 2n+_ : Nat}
      {==}

law nat_gt:
  for a: Nat
  for b: Nat
  {Nat.is_lt(b, a) == Nat.is_gt(a, b) : Bool}
def nat_gt(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: nat_gt(ap, bp)

law nat_ge:
  for a: Nat
  for b: Nat
  {Nat.is_le(b, a) == Nat.is_ge(a, b) : Bool}
def nat_ge(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: nat_ge(ap, bp)

law nat_cmp_cond:
  for +a: Nat
  for +b: Nat
  {Bool.pick(Cmp, Nat.is_lt(a, b), LT{}, Bool.pick(Cmp, Nat.is_eq(a, b), EQ{}, GT{})) == Nat.cmp(a, b) : Cmp}
def nat_cmp_cond(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: nat_cmp_cond(ap, bp)

law pair_divmod_eta:
  for p: Pair(Nat, Nat)
  {Tuple{Nat.div.go(p), Nat.mod.go(p)} == p : Pair(Nat, Nat)}
def pair_divmod_eta(p):
  match p:
    case Tuple{q, r}: {==}

law nat_divmod_eq:
  for +a: Nat
  for +b: Nat
  {Bool.pick(Pair(Nat, Nat), Nat.is_eq(b, 0n), Tuple{0n, a}, Tuple{Nat.div(a, b), Nat.mod(a, b)}) == Nat.divmod(a, b) : Pair(Nat, Nat)}
def nat_divmod_eq(a, b):
  match b:
    case 0n: {==}
    case 1n+bp: pair_divmod_eta(Nat.divmod.go(a, bp, 0n, 0n))
`;

const U32_BASIC_LEMMAS = `law nat_cmp_double:
  for a: Nat
  for b: Nat
  {Nat.cmp(a, b) == Nat.cmp(Nat.double(a), Nat.double(b)) : Cmp}
def nat_cmp_double(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: nat_cmp_double(ap, bp)

law nat_cmp_d01:
  for a: Nat
  for b: Nat
  {Word.cmp.fin(False{}, True{}, Nat.cmp(a, b)) == Nat.cmp(Nat.double(a), 1n+Nat.double(b)) : Cmp}
def nat_cmp_d01(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: nat_cmp_d01(ap, bp)

law nat_cmp_d10:
  for a: Nat
  for b: Nat
  {Word.cmp.fin(True{}, False{}, Nat.cmp(a, b)) == Nat.cmp(1n+Nat.double(a), Nat.double(b)) : Cmp}
def nat_cmp_d10(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: nat_cmp_d10(ap, bp)

law word_cmp_fin_same:
  for b: Bool
  for c: Cmp
  {c == Word.cmp.fin(b, b, c) : Cmp}
def word_cmp_fin_same(b, c):
  match b c:
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

law word_cmp_nat:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)) == Word.cmp(n, a, b) : Cmp}
def word_cmp_nat(n, a, b):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n+p:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          %nat_cmp_double(Word.to_nat(p, at), Word.to_nat(p, bt)) : {_ == Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt)) : Cmp}
          %word_cmp_nat(p, at, bt) : {Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)) == Word.cmp.fin(False{}, False{}, _) : Cmp}
          %word_cmp_fin_same(False{}, Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))) : {Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)) == _ : Cmp}
          {==}
        case WCon{False{}, +at} WCon{True{}, +bt}:
          %nat_cmp_d01(Word.to_nat(p, at), Word.to_nat(p, bt)) : {_ == Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt)) : Cmp}
          %word_cmp_nat(p, at, bt) : {Word.cmp.fin(False{}, True{}, Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))) == Word.cmp.fin(False{}, True{}, _) : Cmp}
          {==}
        case WCon{True{}, +at} WCon{False{}, +bt}:
          %nat_cmp_d10(Word.to_nat(p, at), Word.to_nat(p, bt)) : {_ == Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt)) : Cmp}
          %word_cmp_nat(p, at, bt) : {Word.cmp.fin(True{}, False{}, Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))) == Word.cmp.fin(True{}, False{}, _) : Cmp}
          {==}
        case WCon{True{}, +at} WCon{True{}, +bt}:
          %nat_cmp_double(Word.to_nat(p, at), Word.to_nat(p, bt)) : {_ == Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt)) : Cmp}
          %word_cmp_nat(p, at, bt) : {Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)) == Word.cmp.fin(True{}, True{}, _) : Cmp}
          %word_cmp_fin_same(True{}, Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt))) : {Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)) == _ : Cmp}
          {==}

law u32_cmp_nat:
  for +a: U32
  for +b: U32
  {Nat.cmp(U32.to_nat(a), U32.to_nat(b)) == U32.cmp(a, b) : Cmp}
def u32_cmp_nat(a, b):
  match a b:
    case U32{+aw} U32{+bw}: word_cmp_nat(32n, aw, bw)

law u32_is_eq_nat:
  for +a: U32
  for +b: U32
  {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == U32.is_eq(a, b) : Bool}
def u32_is_eq_nat(a, b):
  %u32_cmp_nat(a, b) : {Cmp.is_eq(Nat.cmp(U32.to_nat(a), U32.to_nat(b))) == Cmp.is_eq(_) : Bool}
  {==}

law u32_is_lt_nat:
  for +a: U32
  for +b: U32
  {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == U32.is_lt(a, b) : Bool}
def u32_is_lt_nat(a, b):
  %u32_cmp_nat(a, b) : {Cmp.is_lt(Nat.cmp(U32.to_nat(a), U32.to_nat(b))) == Cmp.is_lt(_) : Bool}
  {==}

law u32_is_le_nat:
  for +a: U32
  for +b: U32
  {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == U32.is_le(a, b) : Bool}
def u32_is_le_nat(a, b):
  %u32_cmp_nat(a, b) : {Cmp.is_le(Nat.cmp(U32.to_nat(a), U32.to_nat(b))) == Cmp.is_le(_) : Bool}
  {==}

law u32_is_gt_nat:
  for +a: U32
  for +b: U32
  {Nat.is_lt(U32.to_nat(b), U32.to_nat(a)) == U32.is_gt(a, b) : Bool}
def u32_is_gt_nat(a, b):
  %u32_cmp_nat(a, b) : {Nat.is_lt(U32.to_nat(b), U32.to_nat(a)) == Cmp.is_gt(_) : Bool}
  nat_gt(U32.to_nat(a), U32.to_nat(b))

law u32_is_ge_nat:
  for +a: U32
  for +b: U32
  {Nat.is_le(U32.to_nat(b), U32.to_nat(a)) == U32.is_ge(a, b) : Bool}
def u32_is_ge_nat(a, b):
  %u32_cmp_nat(a, b) : {Nat.is_le(U32.to_nat(b), U32.to_nat(a)) == Cmp.is_ge(_) : Bool}
  nat_ge(U32.to_nat(a), U32.to_nat(b))

law u32_cmp_cond:
  for +a: U32
  for +b: U32
  {Bool.pick(Cmp, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), LT{}, Bool.pick(Cmp, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), EQ{}, GT{})) == U32.cmp(a, b) : Cmp}
def u32_cmp_cond(a, b):
  %u32_cmp_nat(a, b) : {Bool.pick(Cmp, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), LT{}, Bool.pick(Cmp, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), EQ{}, GT{})) == _ : Cmp}
  nat_cmp_cond(U32.to_nat(a), U32.to_nat(b))

def word_from_nat(+n: Nat, k: Nat) -> Word(n):
  match k:
    case 0n: Word.zero(n)
    case 1n+p: Word.inc(n, word_from_nat(n, p))

law word_from_double:
  for +p: Nat
  for k: Nat
  {WCon{False{}, word_from_nat(p, k)} == word_from_nat(1n+p, Nat.double(k)) : Word(1n+p)}
def word_from_double(p, k):
  match k:
    case 0n: {==}
    case 1n+kp:
      %word_from_double(p, kp) : {WCon{False{}, Word.inc(p, word_from_nat(p, kp))} == Word.inc(1n+p, Word.inc(1n+p, _)) : Word(1n+p)}
      {==}

law word_from_to:
  for +n: Nat
  for +w: Word(n)
  {word_from_nat(n, Word.to_nat(n, w)) == w : Word(n)}
def word_from_to(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          %word_from_double(p, Word.to_nat(p, t)) : {_ == WCon{False{}, t} : Word(1n+p)}
          %word_from_to(p, t) : {WCon{False{}, word_from_nat(p, Word.to_nat(p, t))} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, +t}:
          %word_from_double(p, Word.to_nat(p, t)) : {Word.inc(1n+p, _) == WCon{True{}, t} : Word(1n+p)}
          %word_from_to(p, t) : {WCon{True{}, word_from_nat(p, Word.to_nat(p, t))} == WCon{True{}, _} : Word(1n+p)}
          {==}

law u32_from_nat_eq:
  for k: Nat
  {U32{word_from_nat(32n, k)} == U32.from_nat(k) : U32}
def u32_from_nat_eq(k):
  match k:
    case 0n: {==}
    case 1n+p:
      %u32_from_nat_eq(p) : {U32{Word.inc(32n, word_from_nat(32n, p))} == U32.inc(_) : U32}
      {==}

law u32_from_to:
  for +a: U32
  {U32.from_nat(U32.to_nat(a)) == a : U32}
def u32_from_to(a):
  match a:
    case U32{+w}:
      %u32_from_nat_eq(Word.to_nat(32n, w)) : {_ == U32{w} : U32}
      %word_from_to(32n, w) : {U32{word_from_nat(32n, Word.to_nat(32n, w))} == U32{_} : U32}
      {==}

law char_from_to:
  for +c: Char
  {char_from_nat(char_to_nat(c)) == c : Char}
def char_from_to(c):
  match c:
    case Chr{+u}:
      %u32_from_to(u) : {Chr{U32.from_nat(U32.to_nat(u))} == Chr{_} : Char}
      {==}

law char_is_eq_nat:
  for +a: Char
  for +b: Char
  {Nat.is_eq(char_to_nat(a), char_to_nat(b)) == Char.is_eq(a, b) : Bool}
def char_is_eq_nat(a, b):
  match a b:
    case Chr{+u} Chr{+v}: u32_is_eq_nat(u, v)
`;

const U32_SHIFT_BIT_LEMMAS = `law div2_go_shift:
  for n: Nat
  for d: Nat
  {1n+Nat.div.go(Nat.divmod.go(n, 1n, d, 0n)) == Nat.div.go(Nat.divmod.go(n, 1n, 1n+d, 0n)) : Nat}
def div2_go_shift(n, d):
  match n:
    case 0n: {==}
    case 1n+0n: {==}
    case 2n+np: div2_go_shift(np, 1n+d)

law div2_double:
  for +k: Nat
  {Nat.div(Nat.double(k), 2n) == k : Nat}
def div2_double(k):
  match k:
    case 0n: {==}
    case Succ{+kp}:
      %div2_go_shift(Nat.double(kp), 0n) : {_ == 1n+kp : Nat}
      %div2_double(kp) : {1n+Nat.div(Nat.double(kp), 2n) == 1n+_ : Nat}
      {==}

law div2_double_s:
  for +k: Nat
  {Nat.div(1n+Nat.double(k), 2n) == k : Nat}
def div2_double_s(k):
  match k:
    case 0n: {==}
    case Succ{+kp}:
      %div2_go_shift(1n+Nat.double(kp), 0n) : {_ == 1n+kp : Nat}
      %div2_double_s(kp) : {1n+Nat.div(1n+Nat.double(kp), 2n) == 1n+_ : Nat}
      {==}

law word_shr_pad_nat:
  for +n: Nat
  for +w: Word(n)
  {Word.to_nat(n, w) == Word.to_nat(1n+n, Word.shr.pad(n, w)) : Nat}
def word_shr_pad_nat(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case Succ{+p}:
      match w:
        case WCon{False{}, +t}:
          %word_shr_pad_nat(p, t) : {Nat.double(Word.to_nat(p, t)) == Nat.double(_) : Nat}
          {==}
        case WCon{True{}, +t}:
          %word_shr_pad_nat(p, t) : {1n+Nat.double(Word.to_nat(p, t)) == 1n+Nat.double(_) : Nat}
          {==}

law u32_shr_nat:
  for +a: U32
  {Nat.div(U32.to_nat(a), 2n) == U32.to_nat(U32.shr(a)) : Nat}
def u32_shr_nat(a):
  match a:
    case U32{+w}:
      match w:
        case WCon{False{}, +t}:
          %word_shr_pad_nat(31n, t) : {Nat.div(Nat.double(Word.to_nat(31n, t)), 2n) == _ : Nat}
          div2_double(Word.to_nat(31n, t))
        case WCon{True{}, +t}:
          %word_shr_pad_nat(31n, t) : {Nat.div(1n+Nat.double(Word.to_nat(31n, t)), 2n) == _ : Nat}
          div2_double_s(Word.to_nat(31n, t))

def word_bit(+op: BitOp, n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  match op:
    case BAnd{}: Word.and(n, a, b)
    case BOr{}: Word.or(n, a, b)
    case BXor{}: Word.xor(n, a, b)

law bit_apply_ff:
  for op: BitOp
  {False{} == bit_apply(op, False{}, False{}) : Bool}
def bit_apply_ff(op):
  match op:
    case BAnd{}: {==}
    case BOr{}: {==}
    case BXor{}: {==}

law bit_go_zero:
  for k: Nat
  for +op: BitOp
  {0n == bit_go(k, op, 0n, 0n) : Nat}
def bit_go_zero(k, op):
  match k:
    case 0n: {==}
    case 1n+kp:
      %bit_apply_ff(op) : {0n == bit_cons(_, bit_go(kp, op, 0n, 0n)) : Nat}
      %bit_go_zero(kp, op) : {0n == Nat.double(_) : Nat}
      {==}

law odd_double:
  for x: Nat
  {False{} == odd(Nat.double(x)) : Bool}
def odd_double(x):
  match x:
    case 0n: {==}
    case 1n+p: odd_double(p)

law odd_double_s:
  for x: Nat
  {True{} == odd(1n+Nat.double(x)) : Bool}
def odd_double_s(x):
  match x:
    case 0n: {==}
    case 1n+p: odd_double_s(p)

law half_double:
  for x: Nat
  {x == half(Nat.double(x)) : Nat}
def half_double(x):
  match x:
    case 0n: {==}
    case 1n+p:
      %half_double(p) : {1n+p == 1n+_ : Nat}
      {==}

law half_double_s:
  for x: Nat
  {x == half(1n+Nat.double(x)) : Nat}
def half_double_s(x):
  match x:
    case 0n: {==}
    case 1n+p:
      %half_double_s(p) : {1n+p == 1n+_ : Nat}
      {==}

law odd_bit:
  for b: Bool
  for x: Nat
  {b == odd(bit_cons(b, x)) : Bool}
def odd_bit(b, x):
  match b:
    case False{}: odd_double(x)
    case True{}: odd_double_s(x)

law half_bit:
  for b: Bool
  for x: Nat
  {x == half(bit_cons(b, x)) : Nat}
def half_bit(b, x):
  match b:
    case False{}: half_double(x)
    case True{}: half_double_s(x)

law word_to_nat_con:
  for +p: Nat
  for b: Bool
  for t: Word(p)
  {bit_cons(b, Word.to_nat(p, t)) == Word.to_nat(1n+p, WCon{b, t}) : Nat}
def word_to_nat_con(p, b, t):
  match b:
    case False{}: {==}
    case True{}: {==}

law word_bit_con:
  for op: BitOp
  for +p: Nat
  for ab: Bool
  for at: Word(p)
  for bb: Bool
  for bt: Word(p)
  {WCon{bit_apply(op, ab, bb), word_bit(op, p, at, bt)} == word_bit(op, 1n+p, WCon{ab, at}, WCon{bb, bt}) : Word(1n+p)}
def word_bit_con(op, p, ab, at, bb, bt):
  match op:
    case BAnd{}: {==}
    case BOr{}: {==}
    case BXor{}: {==}

law le_suc_r:
  for a: Nat
  for b: Nat
  for h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(a, 1n+b) == True{} : Bool}
def le_suc_r(a, b, h):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: bool_absurd({Nat.is_le(1n+ap, 1n) == True{} : Bool}, h)
    case 1n+ap 1n+bp: le_suc_r(ap, bp, h)

law le_of_double_le_suc:
  for +x: Nat
  for +k: Nat
  for h: {Nat.is_le(Nat.double(x), 1n+k) == True{} : Bool}
  {Nat.is_le(x, k) == True{} : Bool}
def le_of_double_le_suc(x, k, h):
  match x k:
    case 0n 0n: {==}
    case 0n 1n+kp: {==}
    case Succ{+xp} 0n: bool_absurd({Nat.is_le(1n+xp, 0n) == True{} : Bool}, h)
    case Succ{+xp} Succ{+kp}: le_of_double_le_suc(xp, kp, le_suc_r(Nat.double(xp), kp, h))

law le_of_word_con:
  for +p: Nat
  for b: Bool
  for +t: Word(p)
  for +kp: Nat
  for h: {Nat.is_le(Word.to_nat(1n+p, WCon{b, t}), 1n+kp) == True{} : Bool}
  {Nat.is_le(Word.to_nat(p, t), kp) == True{} : Bool}
def le_of_word_con(p, b, t, kp, h):
  match b:
    case False{}: le_of_double_le_suc(Word.to_nat(p, t), kp, h)
    case True{}: le_of_double_le_suc(Word.to_nat(p, t), kp, le_suc_r(Nat.double(Word.to_nat(p, t)), kp, h))

law le_refl:
  for a: Nat
  {Nat.is_le(a, a) == True{} : Bool}
def le_refl(a):
  match a:
    case 0n: {==}
    case 1n+p: le_refl(p)

law le_max_l:
  for a: Nat
  for b: Nat
  {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}
def le_max_l(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: le_refl(ap)
    case 1n+ap 1n+bp: le_max_l(ap, bp)

law le_max_r:
  for a: Nat
  for b: Nat
  {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}
def le_max_r(a, b):
  match a b:
    case 0n 0n: {==}
    case 0n Succ{+bp}: le_refl(bp)
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: le_max_r(ap, bp)

law word_bit_zero:
  for +n: Nat
  for +op: BitOp
  for +a: Word(n)
  for +b: Word(n)
  for ha: {Nat.is_le(Word.to_nat(n, a), 0n) == True{} : Bool}
  for hb: {Nat.is_le(Word.to_nat(n, b), 0n) == True{} : Bool}
  {0n == Word.to_nat(n, word_bit(op, n, a, b)) : Nat}
def word_bit_zero(n, op, a, b, ha, hb):
  match n:
    case 0n:
      match op a b:
        case BAnd{} WNil{} WNil{}: {==}
        case BOr{} WNil{} WNil{}: {==}
        case BXor{} WNil{} WNil{}: {==}
    case Succ{+p}:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          %word_bit_con(op, p, False{}, at, False{}, bt) : {0n == Word.to_nat(1n+p, _) : Nat}
          %word_to_nat_con(p, bit_apply(op, False{}, False{}), word_bit(op, p, at, bt)) : {0n == _ : Nat}
          %bit_apply_ff(op) : {0n == bit_cons(_, Word.to_nat(p, word_bit(op, p, at, bt))) : Nat}
          %word_bit_zero(p, op, at, bt, le_of_double_le_suc(Word.to_nat(p, at), 0n, le_suc_r(Nat.double(Word.to_nat(p, at)), 0n, ha)), le_of_double_le_suc(Word.to_nat(p, bt), 0n, le_suc_r(Nat.double(Word.to_nat(p, bt)), 0n, hb))) : {0n == Nat.double(_) : Nat}
          {==}
        case WCon{True{}, at} b: bool_absurd({0n == Word.to_nat(1n+p, word_bit(op, 1n+p, WCon{True{}, at}, b)) : Nat}, ha)
        case WCon{False{}, at} WCon{True{}, bt}: bool_absurd({0n == Word.to_nat(1n+p, word_bit(op, 1n+p, WCon{False{}, at}, WCon{True{}, bt})) : Nat}, hb)

law word_bit_step:
  for +n: Nat
  for +k: Nat
  for +op: BitOp
  for +a: Word(n)
  for +b: Word(n)
  for ha: {Nat.is_le(Word.to_nat(n, a), k) == True{} : Bool}
  for hb: {Nat.is_le(Word.to_nat(n, b), k) == True{} : Bool}
  {bit_go(k, op, Word.to_nat(n, a), Word.to_nat(n, b)) == Word.to_nat(n, word_bit(op, n, a, b)) : Nat}
def word_bit_step(n, k, op, a, b, ha, hb):
  match n:
    case 0n:
      match op a b:
        case BAnd{} WNil{} WNil{}:
          %bit_go_zero(k, BAnd{}) : {_ == 0n : Nat}
          {==}
        case BOr{} WNil{} WNil{}:
          %bit_go_zero(k, BOr{}) : {_ == 0n : Nat}
          {==}
        case BXor{} WNil{} WNil{}:
          %bit_go_zero(k, BXor{}) : {_ == 0n : Nat}
          {==}
    case Succ{+p}:
      match k:
        case 0n: word_bit_zero(1n+p, op, a, b, ha, hb)
        case Succ{+kp}:
          match a b:
            case WCon{+ab, +at} WCon{+bb, +bt}:
              %word_to_nat_con(p, ab, at) : {bit_cons(bit_apply(op, odd(_), odd(Word.to_nat(1n+p, WCon{bb, bt}))), bit_go(kp, op, half(_), half(Word.to_nat(1n+p, WCon{bb, bt})))) == Word.to_nat(1n+p, word_bit(op, 1n+p, WCon{ab, at}, WCon{bb, bt})) : Nat}
              %word_to_nat_con(p, bb, bt) : {bit_cons(bit_apply(op, odd(bit_cons(ab, Word.to_nat(p, at))), odd(_)), bit_go(kp, op, half(bit_cons(ab, Word.to_nat(p, at))), half(_))) == Word.to_nat(1n+p, word_bit(op, 1n+p, WCon{ab, at}, WCon{bb, bt})) : Nat}
              %odd_bit(ab, Word.to_nat(p, at)) : {bit_cons(bit_apply(op, _, odd(bit_cons(bb, Word.to_nat(p, bt)))), bit_go(kp, op, half(bit_cons(ab, Word.to_nat(p, at))), half(bit_cons(bb, Word.to_nat(p, bt))))) == Word.to_nat(1n+p, word_bit(op, 1n+p, WCon{ab, at}, WCon{bb, bt})) : Nat}
              %odd_bit(bb, Word.to_nat(p, bt)) : {bit_cons(bit_apply(op, ab, _), bit_go(kp, op, half(bit_cons(ab, Word.to_nat(p, at))), half(bit_cons(bb, Word.to_nat(p, bt))))) == Word.to_nat(1n+p, word_bit(op, 1n+p, WCon{ab, at}, WCon{bb, bt})) : Nat}
              %half_bit(ab, Word.to_nat(p, at)) : {bit_cons(bit_apply(op, ab, bb), bit_go(kp, op, _, half(bit_cons(bb, Word.to_nat(p, bt))))) == Word.to_nat(1n+p, word_bit(op, 1n+p, WCon{ab, at}, WCon{bb, bt})) : Nat}
              %half_bit(bb, Word.to_nat(p, bt)) : {bit_cons(bit_apply(op, ab, bb), bit_go(kp, op, Word.to_nat(p, at), _)) == Word.to_nat(1n+p, word_bit(op, 1n+p, WCon{ab, at}, WCon{bb, bt})) : Nat}
              %word_bit_con(op, p, ab, at, bb, bt) : {bit_cons(bit_apply(op, ab, bb), bit_go(kp, op, Word.to_nat(p, at), Word.to_nat(p, bt))) == Word.to_nat(1n+p, _) : Nat}
              %word_to_nat_con(p, bit_apply(op, ab, bb), word_bit(op, p, at, bt)) : {bit_cons(bit_apply(op, ab, bb), bit_go(kp, op, Word.to_nat(p, at), Word.to_nat(p, bt))) == _ : Nat}
              %word_bit_step(p, kp, op, at, bt, le_of_word_con(p, ab, at, kp, ha), le_of_word_con(p, bb, bt, kp, hb)) : {bit_cons(bit_apply(op, ab, bb), bit_go(kp, op, Word.to_nat(p, at), Word.to_nat(p, bt))) == bit_cons(bit_apply(op, ab, bb), _) : Nat}
              {==}

law u32_and_nat:
  for +a: U32
  for +b: U32
  {bit_and(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(U32.and(a, b)) : Nat}
def u32_and_nat(a, b):
  match a b:
    case U32{+aw} U32{+bw}:
      word_bit_step(32n, Nat.max(Word.to_nat(32n, aw), Word.to_nat(32n, bw)), BAnd{}, aw, bw, le_max_l(Word.to_nat(32n, aw), Word.to_nat(32n, bw)), le_max_r(Word.to_nat(32n, aw), Word.to_nat(32n, bw)))

law u32_or_nat:
  for +a: U32
  for +b: U32
  {bit_or(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(U32.or(a, b)) : Nat}
def u32_or_nat(a, b):
  match a b:
    case U32{+aw} U32{+bw}:
      word_bit_step(32n, Nat.max(Word.to_nat(32n, aw), Word.to_nat(32n, bw)), BOr{}, aw, bw, le_max_l(Word.to_nat(32n, aw), Word.to_nat(32n, bw)), le_max_r(Word.to_nat(32n, aw), Word.to_nat(32n, bw)))

law u32_xor_nat:
  for +a: U32
  for +b: U32
  {bit_xor(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(U32.xor(a, b)) : Nat}
def u32_xor_nat(a, b):
  match a b:
    case U32{+aw} U32{+bw}:
      word_bit_step(32n, Nat.max(Word.to_nat(32n, aw), Word.to_nat(32n, bw)), BXor{}, aw, bw, le_max_l(Word.to_nat(32n, aw), Word.to_nat(32n, bw)), le_max_r(Word.to_nat(32n, aw), Word.to_nat(32n, bw)))

law add_zero_r:
  for a: Nat
  {a == Nat.add(a, 0n) : Nat}
def add_zero_r(a):
  match a:
    case 0n: {==}
    case 1n+p:
      %add_zero_r(p) : {1n+p == 1n+_ : Nat}
      {==}

law add_suc_r:
  for a: Nat
  for b: Nat
  {1n+Nat.add(a, b) == Nat.add(a, 1n+b) : Nat}
def add_suc_r(a, b):
  match a:
    case 0n: {==}
    case 1n+p:
      %add_suc_r(p, b) : {2n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

law divmod_go_shift_d:
  for n: Nat
  for m: Nat
  for d: Nat
  for r: Nat
  {1n+Nat.div.go(Nat.divmod.go(n, m, d, r)) == Nat.div.go(Nat.divmod.go(n, m, 1n+d, r)) : Nat}
def divmod_go_shift_d(n, m, d, r):
  match n:
    case 0n: {==}
    case 1n+np:
      match m:
        case 0n: divmod_go_shift_d(np, r, 1n+d, 0n)
        case 1n+mp: divmod_go_shift_d(np, mp, d, 1n+r)

law div_by_1:
  for +a: Nat
  {Nat.div(a, 1n) == a : Nat}
def div_by_1(a):
  match a:
    case 0n: {==}
    case Succ{+ap}:
      %divmod_go_shift_d(ap, 0n, 0n, 0n) : {_ == 1n+ap : Nat}
      %div_by_1(ap) : {1n+Nat.div(ap, 1n) == 1n+_ : Nat}
      {==}

def div2_lhs(n: Nat, b: Bool, +m: Nat, +r: Nat, q2: Nat) -> Nat:
  match b:
    case False{}: Nat.div.go(Nat.divmod.go(n, Nat.add(m, 1n+Nat.add(m, r)), q2, r))
    case True{}: Nat.div.go(Nat.divmod.go(n, m, q2, Nat.add(1n+Nat.add(m, r), r)))

def div2_rhs(n: Nat, b: Bool, m: Nat, r: Nat, q2: Nat) -> Nat:
  match b:
    case False{}: Nat.div(Nat.div.go(Nat.divmod.go(n, m, Nat.double(q2), r)), 2n)
    case True{}: Nat.div(Nat.div.go(Nat.divmod.go(n, m, 1n+Nat.double(q2), r)), 2n)

law div2_divmod_go:
  for n: Nat
  for b: Bool
  for +m: Nat
  for +r: Nat
  for +q2: Nat
  {div2_lhs(n, b, m, r, q2) == div2_rhs(n, b, m, r, q2) : Nat}
def div2_divmod_go(n, b, m, r, q2):
  match n:
    case 0n:
      match b:
        case False{}:
          %div2_double(q2) : {_ == Nat.div(Nat.double(q2), 2n) : Nat}
          {==}
        case True{}:
          %div2_double_s(q2) : {_ == Nat.div(1n+Nat.double(q2), 2n) : Nat}
          {==}
    case 1n+np:
      match b:
        case False{}:
          match m:
            case 0n:
              %sym(Nat, r, Nat.add(r, 0n), add_zero_r(r)) : {Nat.div.go(Nat.divmod.go(np, r, q2, 1n+_)) == div2_rhs(np, True{}, r, 0n, q2) : Nat}
              %sym(Nat, 1n+Nat.add(r, 0n), Nat.add(1n+Nat.add(r, 0n), 0n), add_zero_r(1n+Nat.add(r, 0n))) : {Nat.div.go(Nat.divmod.go(np, r, q2, _)) == div2_rhs(np, True{}, r, 0n, q2) : Nat}
              div2_divmod_go(np, True{}, r, 0n, q2)
            case Succ{+mp}:
              %sym(Nat, 1n+Nat.add(mp, r), Nat.add(mp, 1n+r), add_suc_r(mp, r)) : {Nat.div.go(Nat.divmod.go(np, Nat.add(mp, 1n+_), q2, 1n+r)) == div2_rhs(np, False{}, mp, 1n+r, q2) : Nat}
              div2_divmod_go(np, False{}, mp, 1n+r, q2)
        case True{}:
          match m:
            case 0n:
              %sym(Nat, 1n+Nat.add(r, r), Nat.add(r, 1n+r), add_suc_r(r, r)) : {Nat.div.go(Nat.divmod.go(np, _, 1n+q2, 0n)) == div2_rhs(np, False{}, r, 0n, 1n+q2) : Nat}
              %sym(Nat, r, Nat.add(r, 0n), add_zero_r(r)) : {Nat.div.go(Nat.divmod.go(np, Nat.add(r, 1n+_), 1n+q2, 0n)) == div2_rhs(np, False{}, r, 0n, 1n+q2) : Nat}
              div2_divmod_go(np, False{}, r, 0n, 1n+q2)
            case Succ{+mp}:
              %sym(Nat, 1n+Nat.add(1n+Nat.add(1n+mp, r), r), Nat.add(1n+Nat.add(1n+mp, r), 1n+r), add_suc_r(1n+Nat.add(1n+mp, r), r)) : {Nat.div.go(Nat.divmod.go(np, mp, q2, _)) == div2_rhs(np, True{}, mp, 1n+r, q2) : Nat}
              %sym(Nat, 1n+Nat.add(mp, r), Nat.add(mp, 1n+r), add_suc_r(mp, r)) : {Nat.div.go(Nat.divmod.go(np, mp, q2, Nat.add(1n+_, 1n+r))) == div2_rhs(np, True{}, mp, 1n+r, q2) : Nat}
              div2_divmod_go(np, True{}, mp, 1n+r, q2)

law div_2mul:
  for x: Nat
  for +d: Nat
  {Nat.div(Nat.div(x, d), 2n) == Nat.div(x, Nat.mul(2n, d)) : Nat}
def div_2mul(x, d):
  match d:
    case 0n: {==}
    case Succ{+dp}: sym(Nat, Nat.div(x, Nat.mul(2n, 1n+dp)), Nat.div(Nat.div(x, 1n+dp), 2n), div2_divmod_go(x, False{}, dp, 0n, 0n))

law u32_shrn_div:
  for +a: U32
  for +n: Nat
  {Nat.div(U32.to_nat(a), Nat.pow(2n, n)) == U32.to_nat(U32.shrn(a, n)) : Nat}
def u32_shrn_div(a, n):
  match n:
    case 0n: div_by_1(U32.to_nat(a))
    case Succ{+p}:
      %div_2mul(U32.to_nat(a), Nat.pow(2n, p)) : {_ == U32.to_nat(U32.shr(U32.shrn(a, p))) : Nat}
      %sym(Nat, Nat.div(U32.to_nat(a), Nat.pow(2n, p)), U32.to_nat(U32.shrn(a, p)), u32_shrn_div(a, p)) : {Nat.div(_, 2n) == U32.to_nat(U32.shr(U32.shrn(a, p))) : Nat}
      u32_shr_nat(U32.shrn(a, p))

def word_shrn(+k: Nat, n: Nat, w: Word(k)) -> Word(k):
  match n:
    case 0n: w
    case 1n+p: Word.shr(k, word_shrn(k, p, w))

law u32_shrn_word:
  for +w: Word(32n)
  for +n: Nat
  {U32{word_shrn(32n, n, w)} == U32.shrn(U32{w}, n) : U32}
def u32_shrn_word(w, n):
  match n:
    case 0n: {==}
    case Succ{+p}:
      %u32_shrn_word(w, p) : {U32{Word.shr(32n, word_shrn(32n, p, w))} == U32.shr(_) : U32}
      {==}

law word_shr_pad_comm:
  for +k: Nat
  for w: Word(k)
  {Word.shr.pad(k, Word.shr(k, w)) == Word.shr(1n+k, Word.shr.pad(k, w)) : Word(1n+k)}
def word_shr_pad_comm(k, w):
  match k:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}: {==}

law word_shrn_pad_comm:
  for +k: Nat
  for +n: Nat
  for +w: Word(k)
  {Word.shr.pad(k, word_shrn(k, n, w)) == word_shrn(1n+k, n, Word.shr.pad(k, w)) : Word(1n+k)}
def word_shrn_pad_comm(k, n, w):
  match n:
    case 0n: {==}
    case Succ{+p}:
      %word_shrn_pad_comm(k, p, w) : {Word.shr.pad(k, Word.shr(k, word_shrn(k, p, w))) == Word.shr(1n+k, _) : Word(1n+k)}
      word_shr_pad_comm(k, word_shrn(k, p, w))

law word_shrn_step:
  for +k: Nat
  for +n: Nat
  for +w: Word(k)
  {word_shrn(k, n, Word.shr(k, w)) == word_shrn(k, 1n+n, w) : Word(k)}
def word_shrn_step(k, n, w):
  match n:
    case 0n: {==}
    case Succ{+p}:
      %word_shrn_step(k, p, w) : {Word.shr(k, word_shrn(k, p, Word.shr(k, w))) == Word.shr(k, _) : Word(k)}
      {==}

law word_shrn_zero:
  for +k: Nat
  for +w: Word(k)
  {0n == Word.to_nat(k, word_shrn(k, k, w)) : Nat}
def word_shrn_zero(k, w):
  match k:
    case 0n:
      match w:
        case WNil{}: {==}
    case Succ{+p}:
      match w:
        case WCon{+b, +t}:
          %word_shrn_step(1n+p, p, WCon{b, t}) : {0n == Word.to_nat(1n+p, _) : Nat}
          %word_shrn_pad_comm(p, p, t) : {0n == Word.to_nat(1n+p, _) : Nat}
          %word_shr_pad_nat(p, word_shrn(p, p, t)) : {0n == _ : Nat}
          word_shrn_zero(p, t)

law u32_shrn_32:
  for +a: U32
  {0n == U32.to_nat(U32.shrn(a, 32n)) : Nat}
def u32_shrn_32(a):
  match a:
    case U32{+w}:
      %u32_shrn_word(w, 32n) : {0n == U32.to_nat(_) : Nat}
      word_shrn_zero(32n, w)

law u32_shrn_ge32:
  for +a: U32
  for +r: Nat
  {0n == U32.to_nat(U32.shrn(a, Nat.add(r, 32n))) : Nat}
def u32_shrn_ge32(a, r):
  match r:
    case 0n: u32_shrn_32(a)
    case Succ{+rp}:
      %u32_shr_nat(U32.shrn(a, Nat.add(rp, 32n))) : {0n == _ : Nat}
      %u32_shrn_ge32(a, rp) : {0n == Nat.div(_, 2n) : Nat}
      {==}

type NatSplit<n: Nat, k: Nat> is Type:
  IsLt{h: {True{} == Nat.is_lt(n, k) : Bool}}
  IsGe{r: Nat, h: {False{} == Nat.is_lt(n, k) : Bool}, eq: {Nat.add(r, k) == n : Nat}}

def split_nat_step(-np: Nat, +kp: Nat, sp: NatSplit<np, kp>) -> NatSplit<1n+np, 1n+kp>:
  match sp:
    case IsLt{h}: IsLt{h}
    case IsGe{+r, h, eq}: IsGe{r, h, (%add_suc_r(r, kp) : {_ == 1n+np : Nat}; %eq : {1n+Nat.add(r, kp) == 1n+_ : Nat}; {==})}

def split_nat(+n: Nat, +k: Nat) -> NatSplit<n, k>:
  match n k:
    case 0n 0n: IsGe{0n, {==}, {==}}
    case 0n 1n+kp: IsLt{{==}}
    case Succ{+np} 0n: IsGe{1n+np, {==}, sym(Nat, 1n+np, Nat.add(1n+np, 0n), add_zero_r(1n+np))}
    case Succ{+np} Succ{+kp}: split_nat_step(np, kp, split_nat(np, kp))

def u32_shrn_use(+a: U32, +n: Nat, sp: NatSplit<n, 32n>) -> {Bool.pick(Nat, Nat.is_lt(n, 32n), Nat.div(U32.to_nat(a), Nat.pow(2n, n)), 0n) == U32.to_nat(U32.shrn(a, n)) : Nat}:
  match sp:
    case IsLt{h}:
      %h : {Bool.pick(Nat, _, Nat.div(U32.to_nat(a), Nat.pow(2n, n)), 0n) == U32.to_nat(U32.shrn(a, n)) : Nat}
      u32_shrn_div(a, n)
    case IsGe{r, h, eq}:
      %h : {Bool.pick(Nat, _, Nat.div(U32.to_nat(a), Nat.pow(2n, n)), 0n) == U32.to_nat(U32.shrn(a, n)) : Nat}
      %eq : {0n == U32.to_nat(U32.shrn(a, _)) : Nat}
      u32_shrn_ge32(a, r)

law u32_shrn_nat:
  for +a: U32
  for +n: Nat
  {Bool.pick(Nat, Nat.is_lt(n, 32n), Nat.div(U32.to_nat(a), Nat.pow(2n, n)), 0n) == U32.to_nat(U32.shrn(a, n)) : Nat}
def u32_shrn_nat(a, n):
  u32_shrn_use(a, n, split_nat(n, 32n))
`;

// ---------------------------------------------------------------------------
// Table construction, rendering, and meaning proof synthesis.
// ---------------------------------------------------------------------------

function buildTable(catalog: Catalog, sf: SpecFileAst, calledNames: Set<string>): {
  types: TypeInfo[];
  typeByAnTT: Map<string, TypeInfo>;
  typeByCode: Map<string, TypeInfo>;
  ctors: CtorEntry[];
  fns: FnEntry[];
  lits: LitEntry[];
  sizes: SizeEntry[];
  guards: GuardEntry[];
  defsByName: Map<string, DefAst>;
} {
  if (catalog.generated.size > 0) {
    const first = [...catalog.generated.keys()][0]!;
    if (first.startsWith("resume_") || first.startsWith("start_")) throw new FallbackReason(`IO continuation (${first})`);
    if (first.startsWith("apply_")) throw new FallbackReason(`closure dispatch (${first})`);
    throw new FallbackReason(`generated helper (${first})`);
  }

  const allDefs = collectDefs(sf);
  const defsByName = new Map(allDefs.map((d) => [d.name, d]));

  const litDefNames: string[] = [];
  const sizeDefs: DefAst[] = [];
  const guardDefs: DefAst[] = [];
  for (const d of allDefs) {
    if (isStrHelperDef(d)) continue;
    if (catalog.functions.has(d.name)) continue;
    if (catalog.specs.guards.has(d.name)) {
      guardDefs.push(d);
      continue;
    }
    if (d.name.startsWith("b2r_size_") && d.sig.length === 2 && d.sig[1] === "ℕ") {
      sizeDefs.push(d);
      continue;
    }
    if (d.name.startsWith("lit_") && d.sig.length === 1 && d.eqs.length === 1) {
      litDefNames.push(d.name);
      continue;
    }
    if (d.name.includes("f32")) throw new FallbackReason(`F32 float helper (${d.name})`);
    if (d.name.startsWith("U32_") && (d.name.includes("word") || d.name.includes("Word"))) {
      throw new FallbackReason(`Word helper (${d.name})`);
    }
    if (d.name.startsWith("b2r_any_")) throw new FallbackReason(`any helper (${d.name})`);
    throw new FallbackReason(`auxiliary spec definition (${d.name})`);
  }

  if (catalog.specs.data.has("Text") && !catalog.byTarget.has("Text")) {
    catalog.byTarget.set("Text", "String");
  }

  let discovered = true;
  while (discovered) {
    discovered = false;
    for (const [anttType, rawBend] of [...catalog.byTarget.entries()]) {
      const bend = normBendType(rawBend);
      if (mentionsExcludedType(bend) || bend === "Empty" || bend.startsWith("&")) continue;
      const base = typeRoot(bend);
      const key = catalog.byName.get(base);
      const adt = key ? catalog.source.book.tlds[key] : undefined;
      if (adt?.$ === "Def" && !["Pair", "Or", "Set"].includes(base)) continue;
      if (adt?.$ === "ADT" && adt.c.length === 0) continue;
      let vs;
      try { vs = catalog.variants(bend, anttType); } catch { continue; }
      const schema = catalog.data.get(anttType);
      if (!schema) continue;
      for (const v of vs) {
        const liveAnTTs = schema.get(v.tag);
        if (!liveAnTTs) continue;
        let idx = 0;
        for (const f of v.fields) {
          if (f.erased || f.proof) continue;
          const ft = liveAnTTs[idx++]!;
          if (ft && ft !== "ℕ" && ft !== "Bool" && !catalog.byTarget.has(ft) && catalog.specs.data.has(ft)) {
            catalog.byTarget.set(ft, normBendType(f.type));
            discovered = true;
          }
        }
      }
    }
  }

  for (const [anttType] of catalog.specs.data.entries()) {
    if (anttType === "Bool" || anttType === "ℕ") continue;
    if (catalog.isStep(anttType) || anttType.startsWith("After") || anttType.startsWith("Frames")) {
      throw new FallbackReason(`IO datatype (${anttType})`);
    }
    if (/^Fn\w+To/.test(anttType)) throw new FallbackReason(`closure datatype (${anttType})`);
    if (anttType === "Word") throw new FallbackReason("Word(n) datatype");
    if (anttType === "Hidden") throw new FallbackReason("opaque Hidden datatype");
    if (!catalog.byTarget.has(anttType)) {
      if (anttType === "Empty") catalog.byTarget.set("Empty", "Empty");
      else throw new FallbackReason(`unregistered spec datatype (${anttType})`);
    }
  }

  const numInfo: TypeInfo = {
    code: "Num", antt: "ℕ", bend: "Nat", elType: "Nat",
    mirrored: false, canReify: false, encName: null, decName: null, decEncName: null,
    isData: true, isEmpty: false, variants: [],
  };
  const booInfo: TypeInfo = {
    code: "Boo", antt: "Bool", bend: "Bool", elType: "Bool",
    mirrored: false, canReify: false, encName: null, decName: null, decEncName: null,
    isData: true, isEmpty: false, variants: [],
  };
  const types: TypeInfo[] = [numInfo, booInfo];
  const typeByAnTT = new Map<string, TypeInfo>([["ℕ", numInfo], ["Bool", booInfo]]);

  const specTypes = [...catalog.specs.data.keys()].filter((t) => t !== "Bool" && t !== "ℕ");
  const rawMeta = new Map<string, {
    bend: string;
    isData: boolean;
    isEmpty: boolean;
    hasHiddenOrProof: boolean;
    hasLossyField: boolean;
    variants: TypeInfo["variants"];
    deps: Set<string>;
  }>();

  for (const anttType of specTypes) {
    const bend = normBendType(catalog.byTarget.get(anttType)!);
    const ex = mentionsExcludedType(bend);
    if (ex) throw new FallbackReason(`${ex} in datatype ${anttType}`);
    const schema = catalog.data.get(anttType)!;
    const deps = new Set<string>();
    for (const fields of schema.values()) {
      for (const f of fields) if (f !== anttType && f !== "ℕ" && f !== "Bool") deps.add(f);
    }

    const base = typeRoot(bend);
    const key = catalog.byName.get(base);
    const adt = key ? catalog.source.book.tlds[key] : undefined;
    if (bend === "Empty" || (adt?.$ === "ADT" && adt.c.length === 0)) {
      rawMeta.set(anttType, {
        bend, isData: isBendData(catalog, bend), isEmpty: true,
        hasHiddenOrProof: true, hasLossyField: false, variants: [], deps,
      });
      continue;
    }

    const nonDepExists = /^&_:(.+?) -> (.+)$/.exec(bend);
    if ((bend.startsWith("&") && (!nonDepExists || nonDepExists[2]!.startsWith("{"))) ||
        (adt?.$ === "Def" && !["Pair", "Or", "Set"].includes(base))) {
      throw new FallbackReason(`dependent/indexed datatype ${anttType} (${bend})`);
    }
    let bendVariants;
    try { bendVariants = catalog.variants(bend, anttType); }
    catch (e) { throw new FallbackReason(`unsupported datatype ${anttType} (${message(e)})`); }

    let hasHiddenOrProof = false;
    let hasLossyField = false;
    const variants: TypeInfo["variants"] = [];
    for (const v of bendVariants) {
      const liveAnTTs = schema.get(v.tag)!;
      const liveBends: string[] = [];
      for (const f of v.fields) {
        if (f.erased || f.proof) { hasHiddenOrProof = true; continue; }
        const ft = normBendType(f.type);
        const fex = mentionsExcludedType(ft);
        if (fex) throw new FallbackReason(`${fex} in ${anttType}.${v.tag}`);
        if (ft === "U32" || ft === "Char") hasLossyField = true;
        liveBends.push(ft);
      }
      variants.push({ antt: v.tag, bend: v.key, liveFieldAnTTs: liveAnTTs, liveFieldBends: liveBends, allFields: v.fields });
    }
    if (bend.includes("<")) {
      for (const arg of typeArgs(bend)) {
        if (/^[a-z]\w*$/.test(arg)) throw new FallbackReason(`indexed datatype ${anttType} (${bend})`);
      }
    }
    rawMeta.set(anttType, {
      bend, isData: isBendData(catalog, bend), isEmpty: false,
      hasHiddenOrProof, hasLossyField, variants, deps,
    });
  }

  const ordered: string[] = [];
  const visiting = new Set<string>();
  const visited = new Set<string>();
  function visit(t: string) {
    if (visited.has(t)) return;
    if (visiting.has(t)) throw new FallbackReason(`mutually recursive datatypes (${t})`);
    visiting.add(t);
    for (const d of rawMeta.get(t)!.deps) if (rawMeta.has(d)) visit(d);
    visiting.delete(t);
    visited.add(t);
    ordered.push(t);
  }
  for (const t of specTypes) visit(t);

  const lossyMap = new Map<string, boolean>();
  const mirroredMap = new Map<string, boolean>();
  for (const t of ordered) {
    const m = rawMeta.get(t)!;
    let lossy = m.hasLossyField;
    for (const d of m.deps) if (lossyMap.get(d)) lossy = true;
    lossyMap.set(t, lossy);
    let mirror = !m.isData || m.isEmpty || m.hasHiddenOrProof || lossy || m.bend === "Set" || m.bend.includes("<&>");
    for (const d of m.deps) if (mirroredMap.get(d)) mirror = true;
    mirroredMap.set(t, mirror);
  }
  let changed = true;
  while (changed) {
    changed = false;
    for (const t of ordered) {
      for (const d of rawMeta.get(t)!.deps) {
        if (lossyMap.get(d) && !lossyMap.get(t)) { lossyMap.set(t, true); mirroredMap.set(t, true); changed = true; }
        if (mirroredMap.get(d) && !mirroredMap.get(t)) { mirroredMap.set(t, true); changed = true; }
      }
    }
  }

  for (const anttType of ordered) {
    const m = rawMeta.get(anttType)!;
    const mirrored = mirroredMap.get(anttType)!;
    const lossy = lossyMap.get(anttType)!;
    const code = "T_" + anttType;
    const elType = mirrored ? "M_" + anttType : m.bend;
    let canDec = mirrored && !m.isEmpty && !m.hasHiddenOrProof;
    if (canDec) {
      for (const d of m.deps) {
        const depInfo = typeByAnTT.get(d);
        if (depInfo && depInfo.mirrored && !depInfo.decName) canDec = false;
      }
    }
    if (mirrored && !m.isData && lossy && m.bend.includes("&1")) {
      throw new FallbackReason(`lossy linear datatype (${anttType})`);
    }
    const nonDepEx = /^&_:(.+?) -> (.+)$/.exec(m.bend);
    const bendStr = nonDepEx && !nonDepEx[2]!.startsWith("{") ? `Pair(${nonDepEx[1]!.trim()}, ${nonDepEx[2]!.trim()})` : m.bend;
    const info: TypeInfo = {
      code, antt: anttType, bend: bendStr, elType, mirrored,
      canReify: canDec && !lossy,
      encName: mirrored ? "enc_" + anttType : null,
      decName: canDec ? "dec_" + anttType : null,
      decEncName: canDec ? "dec_enc_" + anttType : null,
      isData: m.isData, isEmpty: m.isEmpty, variants: m.variants,
    };
    types.push(info);
    typeByAnTT.set(anttType, info);
  }

  const typeByCode = new Map(types.map((t) => [t.code, t]));

  const ctors: CtorEntry[] = [
    { antt: "true", bend: "True", elCtor: "True", args: [], result: "Boo" },
    { antt: "false", bend: "False", elCtor: "False", args: [], result: "Boo" },
    { antt: "zero", bend: "Zero", elCtor: "Zero", args: [], result: "Num" },
    { antt: "suc", bend: "Succ", elCtor: "Succ", args: ["Num"], result: "Num" },
  ];
  for (const info of types) {
    if (info.code === "Num" || info.code === "Boo") continue;
    const schema = catalog.data.get(info.antt)!;
    if (info.isEmpty) {
      for (const [tag] of schema.entries()) {
        ctors.push({ antt: tag, bend: tag, elCtor: "M_" + tag, args: [], result: info.code });
      }
      continue;
    }
    for (const v of info.variants) {
      const argCodes = v.liveFieldAnTTs.map((ft) => {
        const ti = typeByAnTT.get(ft);
        if (!ti) throw new FallbackReason(`unknown field type ${ft} in ${v.antt}`);
        return ti.code;
      });
      ctors.push({
        antt: v.antt, bend: v.bend, elCtor: info.mirrored ? "M_" + v.antt : v.bend,
        args: argCodes, result: info.code,
      });
    }
  }

  const fns: FnEntry[] = [];
  for (const [anttName, fn] of catalog.functions.entries()) {
    const liveParams = fn.params.filter((p) => !p.erased && !p.proof && !fn.fixed.has(p.name));
    const liveParamTypes: string[] = [];
    for (const p of liveParams) {
      const pt = normBendType(p.type);
      const ex = mentionsExcludedType(pt);
      if (ex) throw new FallbackReason(`${ex} parameter in ${anttName}`);
      liveParamTypes.push(pt);
    }
    const resBend = normBendType(fn.result);
    const rex = mentionsExcludedType(resBend);
    if (rex) throw new FallbackReason(`${rex} result in ${anttName}`);
    const argCodes = fn.def.types.slice(0, -1).map((t) => {
      const ti = typeByAnTT.get(t);
      if (!ti) throw new FallbackReason(`unknown arg type ${t} in ${anttName}`);
      return ti.code;
    });
    const resInfo = typeByAnTT.get(fn.def.types.at(-1)!);
    if (!resInfo) throw new FallbackReason(`unknown result type ${fn.def.types.at(-1)} in ${anttName}`);
    if (fn.params.some((p) => !p.erased && !p.proof && new RegExp(`\\b${p.name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}\\b`).test(resBend))) {
      throw new FallbackReason(`dependent result type (${resBend}) in ${anttName}`);
    }
    if (calledNames.has(anttName)) {
      for (const ac of argCodes) {
        const ti = typeByCode.get(ac)!;
        if (ti.mirrored && !ti.decName) throw new FallbackReason(`called fn ${anttName} takes non-invertible mirror ${ti.antt}`);
      }
      if (fn.params.some((p) => (p.erased || p.proof) && !fn.fixed.has(p.name))) {
        throw new FallbackReason(`called fn ${anttName} has free erased/proof param`);
      }
    }
    fns.push({
      antt: anttName, bend: fn.callee, prefix: fn.prefix, fixed: fn.fixed,
      params: fn.params.map((p) => ({ ...p, type: normBendType(p.type) })),
      liveParamTypes, argCodes, resultBend: resBend, resultCode: resInfo.code,
    });
  }

  const ctorByAnTT = new Map(ctors.map((c) => [c.antt, c]));
  const litVals = new Map<string, string>();
  const lits: LitEntry[] = [];
  for (const name of litDefNames) {
    const d = defsByName.get(name)!;
    const resAnTT = d.sig[0]!;
    const resInfo = typeByAnTT.get(resAnTT);
    if (!resInfo) throw new FallbackReason(`unknown lit type ${resAnTT}`);
    const valExpr = renderLitValue(d.eqs[0]!.r, ctorByAnTT, litVals);
    litVals.set(name, valExpr);
    lits.push({ antt: name, resAnTT, resCode: resInfo.code, valExpr });
  }

  const sizes: SizeEntry[] = [];
  for (const d of sizeDefs) {
    const dataName = d.name.slice("b2r_size_".length);
    const ti = typeByAnTT.get(dataName);
    if (!ti) throw new FallbackReason(`unknown b2r_size target ${dataName}`);
    sizes.push({ antt: d.name, dataName, dataCode: ti.code, def: d });
  }

  const fnByAnTT = new Map(fns.map((f) => [f.antt, f]));
  const guards: GuardEntry[] = [];
  for (const d of guardDefs) {
    const m = /^(.+?)_fits(?:_here)*$/.exec(d.name);
    const target = m?.[1];
    if (!target || !fnByAnTT.has(target)) throw new FallbackReason(`guard ${d.name} target not in core`);
    const fn = fnByAnTT.get(target)!;
    guards.push({ antt: d.name, target, argCodes: fn.argCodes, def: d });
  }

  return { types, typeByAnTT, typeByCode, ctors, fns, lits, sizes, guards, defsByName };
}

function renderTable(
  types: TypeInfo[],
  typeByAnTT: Map<string, TypeInfo>,
  typeByCode: Map<string, TypeInfo>,
  ctors: CtorEntry[],
  fns: FnEntry[],
  lits: LitEntry[],
  sizes: SizeEntry[],
  guards: GuardEntry[],
  calledNames: Set<string>,
  schemaMap: Map<string, Map<string, string[]>>,
  usesCharOrU32: boolean,
): { tableText: string; mirrorLemmasText: string; guardProofsText: string; sizeProofsText: string } {
  const out: string[] = ["", RULE, "# Crate table (constructors, signatures, and bijections proved against spec()).", RULE];
  const mirrorLemmas: string[] = [];

  if (usesCharOrU32) {
    out.push(
      "def char_to_nat(c: Char) -> Nat:\n  match c:\n    case Chr{u}: U32.to_nat(u)\n",
      "def char_from_nat(n: Nat) -> Char:\n  Chr{U32.from_nat(n)}\n",
    );
  }

  for (const info of types) {
    if (!info.mirrored) continue;
    const schema = schemaMap.get(info.antt)!;
    out.push(`type ${info.elType} is Data:`);
    for (const [tag, fieldAnTTs] of schema.entries()) {
      const flds = fieldAnTTs.map((ft, i) => `f${i}: ${typeByAnTT.get(ft)!.elType}`).join(", ");
      out.push(`  M_${tag}{${flds}}`);
    }
    out.push("");

    out.push(`def ${info.encName}(x: ${info.bend}) -> ${info.elType}:\n  match x:`);
    if (!info.isEmpty) {
      for (const v of info.variants) {
        const patVars = v.allFields.map((_, i) => `a${i}`).join(", ");
        const liveExprs: string[] = [];
        let liveIdx = 0;
        for (let i = 0; i < v.allFields.length; i++) {
          const f = v.allFields[i]!;
          if (f.erased || f.proof) continue;
          const ft = v.liveFieldAnTTs[liveIdx]!;
          const fb = v.liveFieldBends[liveIdx]!;
          liveIdx++;
          const enc = encFor(fb, ft, typeByAnTT);
          liveExprs.push(enc ? `${enc}(a${i})` : `a${i}`);
        }
        out.push(`    case ${v.bend}{${patVars}}:\n      M_${v.antt}{${liveExprs.join(", ")}}`);
      }
    }
    out.push("");

    if (info.decName) {
      out.push(`def ${info.decName}(x: ${info.elType}) -> ${info.bend}:\n  match x:`);
      for (const v of info.variants) {
        const patVars = v.liveFieldAnTTs.map((_, i) => `a${i}`).join(", ");
        const bendExprs = v.liveFieldAnTTs.map((ft, i) => {
          const dec = decFor(v.liveFieldBends[i]!, ft, typeByAnTT);
          return dec ? `${dec}(a${i})` : `a${i}`;
        });
        out.push(`    case M_${v.antt}{${patVars}}:\n      ${v.bend}{${bendExprs.join(", ")}}`);
      }
      out.push("");

      const lem: string[] = [];
      if (info.canReify) {
        lem.push(`def reify_${info.antt}(x: ${info.bend}) -> Sigma<&2, &1, ${info.elType}, m => {${info.decName}(m) == x : ${info.bend}}>:\n  match x:`);
        for (const v of info.variants) {
          const patVars = v.liveFieldAnTTs.map((ft, i) => (typeByAnTT.get(ft)!.isData ? `+a${i}` : `a${i}`)).join(", ");
          lem.push(`    case ${v.bend}{${patVars}}:`);
          const fieldRefs = v.liveFieldAnTTs.map((ft, i) => {
            const fInfo = typeByAnTT.get(ft)!;
            return { idx: i, fInfo, mirrored: fInfo.canReify };
          });
          const mirroredFields = fieldRefs.filter((r) => r.mirrored);
          const buildReify = (pos: number, curArgs: string[], mirArgs: string[]): string => {
            if (pos === mirroredFields.length) return `Tuple{M_${v.antt}{${mirArgs.join(", ")}}, {==}}`;
            const { idx, fInfo } = mirroredFields[pos]!;
            const yVar = `ry${idx}`;
            const mVar = `rm${idx}`;
            const motiveArgs = curArgs.map((a, j) => (j === idx ? yVar : a));
            const nextArgs = curArgs.map((a, j) => (j === idx ? `${fInfo.decName}(${mVar})` : a));
            const nextMir = mirArgs.map((a, j) => (j === idx ? mVar : a));
            const motive = `${yVar} => Sigma<&2, &1, ${info.elType}, m => {${info.decName}(m) == ${v.bend}{${motiveArgs.join(", ")}} : ${info.bend}}>`;
            return `use_reify(${fInfo.bend}, ${fInfo.elType}, ${fInfo.decName}, ${motive}, a${idx}, reify_${fInfo.antt}(a${idx}), ${mVar} => ${buildReify(pos + 1, nextArgs, nextMir)})`;
          };
          const init = v.liveFieldAnTTs.map((_, i) => `a${i}`);
          lem.push(`      ${buildReify(0, init, [...init])}`);
        }
        lem.push("");

        lem.push(`law enc_dec_${info.antt}:\n  for +m: ${info.elType}\n  {m == ${info.encName}(${info.decName}(m)) : ${info.elType}}\ndef enc_dec_${info.antt}(m):\n  match m:`);
        for (const v of info.variants) {
          const patVars = v.liveFieldAnTTs.map((_, i) => `+a${i}`).join(", ");
          const plainVars = v.liveFieldAnTTs.map((_, i) => `a${i}`).join(", ");
          lem.push(`    case M_${v.antt}{${patVars}}:`);
          const fieldExprs = v.liveFieldAnTTs.map((ft, i) => {
            const fInfo = typeByAnTT.get(ft)!;
            return fInfo.canReify ? `${fInfo.encName}(${fInfo.decName}(a${i}))` : `a${i}`;
          });
          for (let i = 0; i < v.liveFieldAnTTs.length; i++) {
            const fInfo = typeByAnTT.get(v.liveFieldAnTTs[i]!)!;
            if (!fInfo.canReify) continue;
            const motiveArgs = fieldExprs.map((e, j) => (j === i ? "_" : e)).join(", ");
            lem.push(`      %enc_dec_${fInfo.antt}(a${i}) : {M_${v.antt}{${plainVars}} == M_${v.antt}{${motiveArgs}} : ${info.elType}}`);
            fieldExprs[i] = `a${i}`;
          }
          lem.push("      {==}");
        }
        lem.push("");

        lem.push(
          `law ${info.decEncName}:\n  for x: ${info.bend}\n  {${info.decName}(${info.encName}(x)) == x : ${info.bend}}\ndef ${info.decEncName}(x):\n  use_reify(${info.bend}, ${info.elType}, ${info.decName}, y => {${info.decName}(${info.encName}(y)) == y : ${info.bend}}, x, reify_${info.antt}(x), m => (%enc_dec_${info.antt}(m) : {${info.decName}(_) == ${info.decName}(m) : ${info.bend}}; {==}))\n`,
        );
      } else {
        const mod = info.isData ? "+" : "";
        lem.push(`law ${info.decEncName}:\n  for ${mod}x: ${info.bend}\n  {${info.decName}(${info.encName}(x)) == x : ${info.bend}}\ndef ${info.decEncName}(x):\n  match x:`);
        for (const v of info.variants) {
          const patVars = v.liveFieldBends.map((fb, i) => {
            const fInfo = typeByAnTT.get(v.liveFieldAnTTs[i]!)!;
            return fb === "U32" || fb === "Char" || fInfo.isData ? `+a${i}` : `a${i}`;
          }).join(", ");
          lem.push(`    case ${v.bend}{${patVars}}:`);
          const lhsFields = v.liveFieldAnTTs.map((ft, i) => {
            const fb = v.liveFieldBends[i]!;
            const enc = encFor(fb, ft, typeByAnTT);
            const dec = decFor(fb, ft, typeByAnTT);
            return enc && dec ? `${dec}(${enc}(a${i}))` : `a${i}`;
          });
          const rhsFields = v.liveFieldAnTTs.map((_, i) => `a${i}`);
          for (let i = 0; i < v.liveFieldAnTTs.length; i++) {
            const de = decEncFor(v.liveFieldBends[i]!, v.liveFieldAnTTs[i]!, typeByAnTT);
            if (!de) continue;
            const motiveRhs = rhsFields.map((e, j) => (j === i ? "_" : e)).join(", ");
            lem.push(`      %${de}(a${i}) : {${v.bend}{${lhsFields.join(", ")}} == ${v.bend}{${motiveRhs}} : ${info.bend}}`);
            rhsFields[i] = lhsFields[i]!;
          }
          lem.push("      {==}");
        }
        lem.push("");
      }
      mirrorLemmas.push(lem.join("\n"));
    }
  }

  // `Bad` is strictly disjoint from `Ty`: `type Val is Data: Ok{t: Ty, v: El(t)} | Bad{}`.
  const origScalarExtra = usesCharOrU32 ? ["U32T", "ChrT"] : [];
  out.push("type Ty is Data:", "  Big{}", ...types.map((t) => `  ${t.code}{}`), ...origScalarExtra.map((c) => `  ${c}{}`), "");
  out.push(
    "def El(t: Ty) -> Data:\n  match t:\n    case Big{}: Bits",
    ...types.map((t) => `    case ${t.code}{}: ${t.elType}`),
    ...(usesCharOrU32 ? ["    case U32T{}: Nat", "    case ChrT{}: Nat"] : []),
    "",
  );
  out.push(
    "def OrigTy(t: Ty) -> Type:\n  match t:\n    case Big{}: Bits",
    ...types.map((t) => `    case ${t.code}{}: ${t.bend}`),
    ...(usesCharOrU32 ? ["    case U32T{}: U32", "    case ChrT{}: Char"] : []),
    "",
  );
  out.push(
    'def antt_type(t: Ty) -> String:\n  match t:\n    case Big{}: "ℕ"',
    ...types.map((t) => `    case ${t.code}{}: ${quote(t.antt)}`),
    ...(usesCharOrU32 ? ['    case U32T{}: "ℕ"', '    case ChrT{}: "ℕ"'] : []),
    "",
  );
  out.push(`type SigTy is Data:
  SigTy{args: List<&2, Ty>, ret: Ty}

def map_antt(ts: List<&2, Ty>) -> List<&2, String>:
  match ts:
    case Nil{}: Nil{}
    case t <> r: antt_type(t) <> map_antt(r)

def antt_sig(s: SigTy) -> List<&2, String>:
  SigTy{args, ret} = s
  List.append(&2, String, map_antt(args), [antt_type(ret)])

def fn_type_go(args: List<&2, Ty>, ret: Ty) -> Type:
  match args:
    case Nil{}: OrigTy(ret)
    case t <> r: OrigTy(t) -> fn_type_go(r, ret)

def fn_type(s: SigTy) -> Type:
  SigTy{args, ret} = s
  fn_type_go(args, ret)

type Val is Data:
  Ok{t: Ty, v: El(t)}
  Bad{}
`);

  // Structural size helpers for `b2r_size_*`.
  const sizeProofs: string[] = [];
  const ctorByAnTT = new Map(ctors.map((c) => [c.antt, c]));
  for (const s of sizes) {
    const ti = typeByCode.get(s.dataCode)!;
    const schema = schemaMap.get(s.dataName)!;
    const clauses: string[] = [];
    for (const [cname, ftypes] of schema.entries()) {
      const c = ctorByAnTT.get(cname)!;
      const fnames = ftypes.map((_, i) => `f${i}`);
      const recs = ftypes.flatMap((ft, i) => (ft === s.dataName ? [`size_${s.dataName}(${fnames[i]})`] : []));
      let body = "1n";
      for (const rt of recs) body = `Nat.add(${body}, ${rt})`;
      clauses.push(`    case ${c.elCtor}{${fnames.join(", ")}}: ${body}`);
    }
    out.push(`def size_${s.dataName}(x: ${ti.elType}) -> Nat:\n  match x:\n${clauses.join("\n")}\n`);
    const patCases = [...schema.entries()].map(([cname, ftypes]) => {
      const c = ctorByAnTT.get(cname)!;
      const fnames = ftypes.map((_, i) => `a${i}`);
      return `    case ${c.elCtor}{${fnames.join(", ")}}: {==}`;
    }).join("\n");
    sizeProofs.push(
      `law sig_match_${s.antt}:\n  {def_sig(spec(), ${quote(s.antt)}) == Some{[antt_type(${s.dataCode}{}), antt_type(Num{})]} : Maybe<&2, List<&2, String>>}\ndef sig_match_${s.antt}():\n  {==}\n`,
      `law def_eqs_${s.antt}:\n  {def_eqs(spec(), ${quote(s.antt)}) == d_${s.antt}() : List<&2, Eq>}\ndef def_eqs_${s.antt}():\n  {==}\n`,
      `law mean_${s.antt}:\n  for +x: ${ti.elType}\n  {run(d_${s.antt}(), ${quote(s.antt)}, [Ok{${s.dataCode}{}, x}]) == Ok{Num{}, size_${s.dataName}(x)} : Val}\ndef mean_${s.antt}(x):\n  match x:\n${patCases}\n`,
      `law size_${s.dataName}_pos:\n  for +x: ${ti.elType}\n  {Nat.is_lt(0n, size_${s.dataName}(x)) == True{} : Bool}\ndef size_${s.dataName}_pos(x):\n  match x:\n${patCases}\n`,
    );
  }

  // Build call templates for program functions (used both in table `f_*` and in `fits_*`).
  const fnCallTemplates = new Map<string, string>();
  const fnEmitInfo: { f: FnEntry; canEmit: boolean; body: string }[] = [];
  for (const f of fns) {
    const canEmit =
      f.argCodes.every((ac) => {
        const ti = typeByCode.get(ac)!;
        return !ti.mirrored || ti.decName !== null;
      }) && !f.params.some((p) => (p.erased || p.proof) && !f.fixed.has(p.name));
    if (!canEmit && !calledNames.has(f.antt)) {
      fnEmitInfo.push({ f, canEmit: false, body: "" });
      continue;
    }
    const callArgs: string[] = [...f.prefix];
    const tplArgs: string[] = [...f.prefix];
    let liveIdx = 0;
    for (const p of f.params) {
      if (f.fixed.has(p.name)) {
        callArgs.push(f.fixed.get(p.name)!);
        tplArgs.push(f.fixed.get(p.name)!);
      } else if (!p.erased && !p.proof) {
        const ac = f.argCodes[liveIdx]!;
        const ti = typeByCode.get(ac)!;
        const dec = decFor(f.liveParamTypes[liveIdx]!, ti.antt, typeByAnTT);
        callArgs.push(dec ? `${dec}(a${liveIdx})` : `a${liveIdx}`);
        tplArgs.push(dec ? `${dec}($${liveIdx})` : `$${liveIdx}`);
        liveIdx++;
      }
    }
    const resInfo = typeByCode.get(f.resultCode)!;
    const rawCall = `${f.bend}(${callArgs.join(", ")})`;
    const rawTpl = `${f.bend}(${tplArgs.join(", ")})`;
    const resEnc = encFor(f.resultBend, resInfo.antt, typeByAnTT);
    const body = resEnc ? `${resEnc}(${rawCall})` : rawCall;
    fnCallTemplates.set(f.antt, resEnc ? `${resEnc}(${rawTpl})` : rawTpl);
    fnEmitInfo.push({ f, canEmit: true, body });
  }

  // Synthesize generic `fits_*` functions before `name` (topological order matches file order).
  const guardSet = new Set(guards.map((g) => g.antt));
  if (guards.length > 0) {
    out.push("def app_el(-A: Data, -B: Type, x: A, f: A -> B) -> B:\n  f(x)\n");
  }
  const guardProofs: string[] = [];
  if (guards.length) {
    guardProofs.push(
      `law u64_limit_exact:\n  {dec_to_bits(${quote(U64_LIMIT)}) == Some{pow2_bits(64n)} : Maybe<&2, Bits>}\ndef u64_limit_exact():\n  {==}\n`,
      "law fits_u64_zero:\n  {fits_u64(0n) == True{} : Bool}\ndef fits_u64_zero():\n  {==}\n",
    );
  }
  for (const g of guards) {
    const { defCode, proofCode } = emitGuardDefAndProof(g, typeByCode, ctorByAnTT, fnCallTemplates, guardSet);
    out.push(defCode);
    guardProofs.push(proofCode);
  }

  const names: [string, string][] = [];
  const entry = (name: string, prefix: string, argCodes: string[], result: string, body: string) => {
    let pattern = "Nil{}";
    for (let i = argCodes.length - 1; i >= 0; i--) {
      pattern = `Con{Ok{${argCodes[i]}{}, a${i}}, ${pattern}}`;
    }
    out.push(
      `def ${prefix}_${name}(xs: List<&2, Val>) -> Val:\n  match xs:\n    case ${pattern}: Ok{${result}{}, ${body}}\n    case _: Bad{}\n`,
    );
    names.push([name, `${prefix}_${name}`]);
  };
  const fields = (n: number) => Array.from({ length: n }, (_, i) => `a${i}`).join(", ");

  for (const c of ctors) entry(c.antt, "c", c.args, c.result, `${c.elCtor}{${fields(c.args.length)}}`);
  for (const lit of lits) entry(lit.antt, "l", [], lit.resCode, lit.valExpr);
  for (const s of sizes) entry(s.antt, "s", [s.dataCode], "Num", `size_${s.dataName}(a0)`);
  for (const g of guards) entry(g.antt, "g", g.argCodes, "Boo", `fits_${g.antt}(${fields(g.argCodes.length)})`);
  for (const { f, canEmit, body } of fnEmitInfo) {
    if (canEmit) entry(f.antt, "f", f.argCodes, f.resultCode, body);
  }
  for (const [name, [bend, argCodes, result]] of Object.entries(PRIM_FUNCTIONS)) {
    entry(name, "p", argCodes, result, `${bend}(${fields(argCodes.length)})`);
  }

  out.push(`def p_ltb(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, a0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Boo{}, Nat.is_lt(a0, a1)}
    case Con{Ok{Num{}, a0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Boo{}, bits_lt(nat_to_bits(a0), b1)}
    case Con{Ok{Big{}, b0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Boo{}, bits_lt(b0, nat_to_bits(a1))}
    case Con{Ok{Big{}, b0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Boo{}, bits_lt(b0, b1)}
    case _: Bad{}
`);
  names.push(["ltb", "p_ltb"]);

  out.push(
    "def p_cond(xs: List<&2, Val>) -> Val:\n  match xs:" +
      types
        .map((t) => `\n    case Con{Ok{Boo{}, c}, Con{Ok{${t.code}{}, x}, Con{Ok{${t.code}{}, y}, Nil{}}}}: Ok{${t.code}{}, Bool.pick(${t.elType}, c, x, y)}`)
        .join("") +
      "\n    case _: Bad{}\n",
  );
  names.push(["cond", "p_cond"]);

  out.push(
    "def lazy_val(b: Bool, t: Unit -> Val, f: Unit -> Val) -> Val:\n  match b:\n    case True{}: t(Unit{})\n    case False{}: f(Unit{})\n",
    "def lazy_bool(b: Bool, t: Unit -> Bool, f: Unit -> Bool) -> Bool:\n  match b:\n    case True{}: t(Unit{})\n    case False{}: f(Unit{})\n",
  );
  const emitTrie = (
    prefix: string,
    retTy: string,
    lazyFn: string,
    extraParams: string,
    extraArgs: string,
    fallbackExpr: string,
    entries: readonly [string, string][],
  ) => {
    let seq = 0;
    const fresh = (tag: string) => `${prefix}_${tag}_${++seq}`;
    const charSearch = (
      buckets: readonly [number, readonly [string, string][]][],
      emitBucket: (es: readonly [string, string][]) => string,
    ): string => {
      if (!buckets.length) return fallbackExpr;
      if (buckets.length === 1) {
        const [code, es] = buckets[0]!;
        return `${lazyFn}(U32.is_eq(c, ${code}), _ => ${emitBucket(es)}, _ => ${fallbackExpr})`;
      }
      const mid = Math.floor(buckets.length / 2);
      const pivot = buckets[mid]![0];
      return `${lazyFn}(U32.is_lt(c, ${pivot}), _ => ${charSearch(buckets.slice(0, mid), emitBucket)}, _ => ${charSearch(buckets.slice(mid), emitBucket)})`;
    };
    const emitNode = (fnName: string, es: readonly [string, string][]): string => {
      if (es.length <= 3) {
        let chain = fallbackExpr;
        for (let i = es.length - 1; i >= 0; i--) {
          const [k, expr] = es[i]!;
          chain = `${lazyFn}(String.eq(s, ${quote(k)}), _ => ${expr}, _ => ${chain})`;
        }
        out.push(`def ${fnName}(${extraParams ? extraParams + ", " : ""}+s: String) -> ${retTy}:\n  ${chain}\n`);
        return fnName;
      }
      let nilExpr = fallbackExpr;
      const byChar = new Map<number, [string, string][]>();
      for (const [k, expr] of es) {
        if (k === "") { nilExpr = expr; continue; }
        const code = k.codePointAt(0) ?? 0;
        const list = byChar.get(code) ?? [];
        list.push([k.slice(1), expr]);
        byChar.set(code, list);
      }
      const sorted = [...byChar.entries()].sort((a, b) => a[0] - b[0]);
      const goName = fresh("go");
      const body = charSearch(sorted, (bucket) => {
        if (bucket.length === 1) {
          const [rest, expr] = bucket[0]!;
          return `${lazyFn}(String.eq(r, ${quote(rest)}), _ => ${expr}, _ => ${fallbackExpr})`;
        }
        const child = emitNode(fresh("n"), bucket);
        return `${child}(${extraArgs ? extraArgs + ", " : ""}r)`;
      });
      out.push(`def ${goName}(${extraParams ? extraParams + ", " : ""}+c: U32, +r: String) -> ${retTy}:\n  ${body}\n`);
      out.push(`def ${fnName}(${extraParams ? extraParams + ", " : ""}+s: String) -> ${retTy}:\n  match s:\n    case SNil{}: ${nilExpr}\n    case SCon{Chr{c}, r}: ${goName}(${extraArgs ? extraArgs + ", " : ""}c, r)\n`);
      return fnName;
    };
    return emitNode(prefix, entries);
  };

  emitTrie("name_t", "Val", "lazy_val", "+xs: List<&2, Val>", "xs", "Bad{}", names.map(([n, fn]): [string, string] => [n, `${fn}(xs)`]));
  out.push("def name(+s: String, +xs: List<&2, Val>) -> Val:\n  name_t(xs, s)\n");

  for (const [bend, arg, result] of Object.values(OPERATORS)) {
    out.push(
      `def o_${bend.replace(/\./g, "_")}(x: Val, y: Val) -> Val:\n  match x y:\n    case Ok{${arg}{}, a0} Ok{${arg}{}, a1}: Ok{${result}{}, ${bend}(a0, a1)}\n    case _ _: Bad{}\n`,
    );
  }
  let opChain = "Bad{}";
  for (const [sign, [bend]] of Object.entries(OPERATORS).reverse()) {
    opChain = `Bool.pick(Val, String.eq(o, ${quote(sign)}), o_${bend.replace(/\./g, "_")}(x, y), ${opChain})`;
  }
  out.push(`def op(+o: String, +x: Val, +y: Val) -> Val:\n  ${opChain}\n`);

  out.push("type Open is Data:\n  Open{c: String, fs: List<&2, Val>}\n\ndef open(v: Val) -> Maybe<&2, Open>:\n  match v:");
  for (const c of ctors) {
    const vals = c.args.map((a, i) => `Ok{${a}{}, a${i}}`).join(", ");
    out.push(`    case Ok{${c.result}{}, ${c.elCtor}{${fields(c.args.length)}}}: Some{Open{${quote(c.antt)}, [${vals}]}}`);
  }
  out.push("    case _: None{}\n");

  emitTrie("is_constructor", "Bool", "lazy_bool", "", "", "False{}", ctors.map((c): [string, string] => [c.antt, "True{}"]));

  return {
    tableText: out.join("\n"),
    mirrorLemmasText: mirrorLemmas.join("\n"),
    guardProofsText: guardProofs.join("\n"),
    sizeProofsText: sizeProofs.join("\n"),
  };
}

function expandEncPattern(
  bendType: string,
  code: string,
  pat: string,
  typeByCode: Map<string, TypeInfo>,
  typeByAnTT: Map<string, TypeInfo>,
): string {
  const trimmed = pat.trim();
  if (bendType === "U32") return `U32.to_nat(${trimmed})`;
  if (bendType === "Char") {
    if (trimmed.startsWith("Chr{") && trimmed.endsWith("}")) return `U32.to_nat(${trimmed.slice(4, -1).trim()})`;
    return `char_to_nat(${trimmed})`;
  }
  const ti = typeByCode.get(code)!;
  if (!ti.encName) return trimmed;
  for (const v of ti.variants) {
    if (trimmed.startsWith(v.bend + "{") && trimmed.endsWith("}")) {
      const inner = trimmed.slice(v.bend.length + 1, -1).trim();
      const rawFields = inner ? splitCommas(inner) : [];
      if (rawFields.length !== v.allFields.length) continue;
      const outFields: string[] = [];
      let liveIdx = 0;
      for (let i = 0; i < v.allFields.length; i++) {
        if (v.allFields[i]!.erased || v.allFields[i]!.proof) continue;
        const ft = v.liveFieldAnTTs[liveIdx]!;
        const fb = v.liveFieldBends[liveIdx]!;
        liveIdx++;
        outFields.push(expandEncPattern(fb, typeByAnTT.get(ft)!.code, rawFields[i]!, typeByCode, typeByAnTT));
      }
      return `M_${v.antt}{${outFields.join(", ")}}`;
    }
  }
  return `${ti.encName}(${trimmed})`;
}

function fitClauseEnv(
  lTree: Tree,
  fnName: string,
  livePats: string[],
  argCodes: string[],
  liveParamTypes: string[],
  ctorByAnTT: Map<string, CtorEntry>,
  typeByCode: Map<string, TypeInfo>,
  typeByAnTT: Map<string, TypeInfo>,
): { name: string; valExpr: string; bendPat: string; code: string; bendType: string }[] | null {
  const spine: Tree[] = [];
  let cur: Tree = lTree;
  while (cur.k === "Pa" || cur.k === "Ap") {
    if (cur.k === "Pa") cur = cur.t;
    else { spine.unshift(cur.x); cur = cur.f; }
  }
  if (cur.k !== "Nm" || cur.s !== fnName || spine.length !== livePats.length) return null;

  const binds: { name: string; valExpr: string; bendPat: string; code: string; bendType: string }[] = [];
  function fitOne(patTree: Tree, bendPat: string, bendType: string, code: string): boolean {
    if (patTree.k === "Pa") return fitOne(patTree.t, bendPat, bendType, code);
    if (patTree.k === "Nm") {
      const c = ctorByAnTT.get(patTree.s);
      if (c) {
        if (c.args.length !== 0) return false;
        const trimmed = bendPat.trim();
        return trimmed === `${c.bend}{}` || (c.bend === "Zero" && trimmed === "0n");
      }
      if (patTree.s !== "_") {
        const val = expandEncPattern(bendType, code, bendPat, typeByCode, typeByAnTT);
        binds.push({ name: patTree.s, valExpr: `Ok{${code}{}, ${val}}`, bendPat: bendPat.trim(), code, bendType });
      }
      return true;
    }
    if (patTree.k === "Ap") {
      const subPats: Tree[] = [];
      let h: Tree = patTree;
      while (h.k === "Pa" || h.k === "Ap") {
        if (h.k === "Pa") h = h.t;
        else { subPats.unshift(h.x); h = h.f; }
      }
      if (h.k !== "Nm") return false;
      const c = ctorByAnTT.get(h.s);
      if (!c || c.args.length !== subPats.length) return false;
      const trimmed = bendPat.trim();
      if (c.antt === "suc" && subPats.length === 1) {
        const sucHit = findSucc(trimmed);
        if (sucHit && !sucHit[0] && !sucHit[2]) return fitOne(subPats[0]!, sucHit[1], "Nat", "Num");
        return false;
      }
      const ti = typeByCode.get(code)!;
      const v = ti.variants.find((x) => x.antt === c.antt);
      if (!v) return false;
      if (!trimmed.startsWith(v.bend + "{") || !trimmed.endsWith("}")) return false;
      const inner = trimmed.slice(v.bend.length + 1, -1).trim();
      const rawFields = inner ? splitCommas(inner) : [];
      if (rawFields.length !== v.allFields.length) return false;
      let liveIdx = 0;
      const liveFields: { raw: string; fb: string; fc: string }[] = [];
      for (let i = 0; i < v.allFields.length; i++) {
        if (v.allFields[i]!.erased || v.allFields[i]!.proof) continue;
        const ft = v.liveFieldAnTTs[liveIdx]!;
        const fb = v.liveFieldBends[liveIdx]!;
        liveIdx++;
        liveFields.push({ raw: rawFields[i]!, fb, fc: typeByAnTT.get(ft)!.code });
      }
      for (let i = subPats.length - 1; i >= 0; i--) {
        if (!fitOne(subPats[i]!, liveFields[i]!.raw, liveFields[i]!.fb, liveFields[i]!.fc)) return false;
      }
      return true;
    }
    return false;
  }

  for (let i = spine.length - 1; i >= 0; i--) {
    if (!fitOne(spine[i]!, livePats[i]!, liveParamTypes[i]!, argCodes[i]!)) return null;
  }
  return binds;
}

function findContextSlot(parentRight: string, subs: BackLaw[]): { prefix: string; scrut: string; suffix: string; pats: string[] } | null {
  if (!subs.length) return null;
  let pre = 0;
  const minLen = Math.min(parentRight.length, ...subs.map((s) => s.left.length));
  while (pre < minLen && subs.every((s) => s.left[pre] === parentRight[pre])) pre++;
  let suf = 0;
  while (
    suf < minLen - pre &&
    subs.every((s) => s.left[s.left.length - 1 - suf] === parentRight[parentRight.length - 1 - suf])
  ) suf++;
  const prefix = parentRight.slice(0, pre);
  const suffix = suf > 0 ? parentRight.slice(parentRight.length - suf) : "";
  const scrut = parentRight.slice(pre, parentRight.length - suf);
  const pats = subs.map((s) => s.left.slice(pre, s.left.length - suf));
  if (!scrut || pats.some((p) => !p)) return null;
  return { prefix, scrut, suffix, pats };
}

/**
 * Recursively rewrite an argument expression `arg` passed to a mirrored/U32/Char parameter
 * of a called function: if `arg` is a direct constructor like `MLeaf{v1, v2}` or
 * `MNode{v0, MTip{}, MLeaf{v1, v2}}`, recurse into its fields so nested `String`/`U32`/`Char`
 * values get rewritten via `%dec_enc_Text` / `%u32_from_to` / `%char_from_to`.
 */
function rewriteNestedDecArg(
  arg: string,
  bt: string,
  ti: TypeInfo,
  prefix: string,
  suffix: string,
  makeMotive: (mid: string) => string,
  typeByAnTT: Map<string, TypeInfo>,
  steps: string[],
): string | null {
  const trimmed = arg.trim();
  const isLiteral =
    /^\d+$/.test(trimmed) ||
    (bt === "Char" && /^Chr\{\d+\}$/.test(trimmed)) ||
    (bt === "String" && (/^".*"$/.test(trimmed) || trimmed === "SNil{}"));
  if (isLiteral) return null;

  const dec = decFor(bt, ti.antt, typeByAnTT);
  const enc = encFor(bt, ti.antt, typeByAnTT);
  const de = decEncFor(bt, ti.antt, typeByAnTT);
  if (dec && trimmed.startsWith(`${dec}(`)) return null;

  if (bt !== "Char" && bt !== "String") {
    for (const v of ti.variants) {
      if (trimmed.startsWith(v.bend + "{") && trimmed.endsWith("}")) {
        const inner = trimmed.slice(v.bend.length + 1, -1).trim();
        const rawFields = inner ? splitCommas(inner) : [];
        if (rawFields.length !== v.allFields.length) continue;
        let liveIdx = 0;
        for (let i = 0; i < v.allFields.length; i++) {
          if (v.allFields[i]!.erased || v.allFields[i]!.proof) continue;
          const ft = v.liveFieldAnTTs[liveIdx]!;
          const fb = v.liveFieldBends[liveIdx]!;
          liveIdx++;
          const fTi = typeByAnTT.get(ft)!;
          const beforeF = rawFields.slice(0, i).join(", ");
          const afterF = rawFields.slice(i + 1).join(", ");
          const fPre = `${prefix}${v.bend}{${beforeF}${beforeF ? ", " : ""}`;
          const fSuf = `${afterF ? ", " : ""}${afterF}}${suffix}`;
          const rewritten = rewriteNestedDecArg(rawFields[i]!, fb, fTi, fPre, fSuf, makeMotive, typeByAnTT, steps);
          if (rewritten !== null) return rewritten;
        }
        return null;
      }
    }
  }

  if (dec && enc && de) {
    steps.push(`%${de}(${trimmed}) : ${makeMotive(`${prefix}_${suffix}`)}`);
    return `${prefix}${dec}(${enc}(${trimmed}))${suffix}`;
  }
  return null;
}

function rewriteRhsSteps(
  rhsStart: string,
  makeMotive: (mid: string) => string,
  toReify: { binder: BackLaw["binders"][number]; ti: TypeInfo; mVar: string; yVar: string }[],
  fnSpecNames: Set<string>,
  fnHasSucApp: boolean,
  typeByCode: Map<string, TypeInfo>,
  typeByAnTT: Map<string, TypeInfo>,
  fnByBend: Map<string, FnEntry[]>,
  steps: string[],
): string {
  let rhs = rhsStart;
  const isCalledCrateFn = (bendOp: string) => {
    const entries = fnByBend.get(bendOp);
    return entries !== undefined && entries.some((e) => fnSpecNames.has(e.antt));
  };

  if (!isCalledCrateFn("Nat.divmod")) {
    while (true) {
      const hit = findCall(rhs, "Nat.divmod");
      if (!hit || hit[1].length !== 2) break;
      const [before, [a, bArg], after] = hit;
      const expanded = `Bool.pick(Pair(Nat, Nat), Nat.is_eq(${bArg}, 0n), Tuple{0n, ${a}}, Tuple{Nat.div(${a}, ${bArg}), Nat.mod(${a}, ${bArg})})`;
      steps.push(`%nat_divmod_eq(${a}, ${bArg}) : ${makeMotive(`${before}_${after}`)}`);
      rhs = `${before}${expanded}${after}`;
    }
  }

  const liftEncs: [string, string, string, string | null][] = [];
  for (const ti of typeByCode.values()) {
    if (ti.encName) liftEncs.push([ti.encName, ti.bend, ti.elType, ti.code]);
  }
  liftEncs.push(["U32.to_nat", "U32", "Nat", null]);
  liftEncs.push(["char_to_nat", "Char", "Nat", null]);

  const u32OpRules: [string, number, string, (args: string[]) => string][] = [
    ["U32.shr", 1, "u32_shr_nat", ([a]) => `Nat.div(U32.to_nat(${a}), 2n)`],
    ["U32.shrn", 2, "u32_shrn_nat", ([a, n]) => `Bool.pick(Nat, Nat.is_lt(${n}, 32n), Nat.div(U32.to_nat(${a}), Nat.pow(2n, ${n})), 0n)`],
    ["U32.and", 2, "u32_and_nat", ([a, bArg]) => `bit_and(U32.to_nat(${a}), U32.to_nat(${bArg}))`],
    ["U32.or", 2, "u32_or_nat", ([a, bArg]) => `bit_or(U32.to_nat(${a}), U32.to_nat(${bArg}))`],
    ["U32.xor", 2, "u32_xor_nat", ([a, bArg]) => `bit_xor(U32.to_nat(${a}), U32.to_nat(${bArg}))`],
  ];

  const u32CmpRules: [string, string, (a: string, b: string) => string][] = [
    ["U32.is_eq", "u32_is_eq_nat", (a, b) => `Nat.is_eq(U32.to_nat(${a}), U32.to_nat(${b}))`],
    ["U32.is_lt", "u32_is_lt_nat", (a, b) => `Nat.is_lt(U32.to_nat(${a}), U32.to_nat(${b}))`],
    ["U32.is_le", "u32_is_le_nat", (a, b) => `Nat.is_le(U32.to_nat(${a}), U32.to_nat(${b}))`],
    ["U32.is_gt", "u32_is_gt_nat", (a, b) => `Nat.is_lt(U32.to_nat(${b}), U32.to_nat(${a}))`],
    ["U32.is_ge", "u32_is_ge_nat", (a, b) => `Nat.is_le(U32.to_nat(${b}), U32.to_nat(${a}))`],
    ["U32.cmp", "u32_cmp_cond", (a, b) => `Bool.pick(Cmp, Nat.is_lt(U32.to_nat(${a}), U32.to_nat(${b})), LT{}, Bool.pick(Cmp, Nat.is_eq(U32.to_nat(${a}), U32.to_nat(${b})), EQ{}, GT{}))`],
    ["Char.is_eq", "char_is_eq_nat", (a, b) => `Nat.is_eq(char_to_nat(${a}), char_to_nat(${b}))`],
  ];

  let outerChanged = true;
  let outerGuard = 0;
  while (outerChanged && outerGuard++ < 16) {
    outerChanged = false;
    const prevRhs = rhs;

    let pickGuard = 0;
    let pickMoved = true;
    while (pickMoved && pickGuard++ < 16) {
      pickMoved = false;
      for (const [encFn, bendTy, elTy, tyCode] of liftEncs) {
        const idx = rhs.indexOf(`${encFn}(Bool.pick(`);
        if (idx < 0) continue;
        const before = rhs.slice(0, idx);
        const pickCall = findCall(rhs.slice(idx + encFn.length + 1), "Bool.pick");
        if (!pickCall || pickCall[1].length !== 4 || !pickCall[2].startsWith(")")) continue;
        const [, [pickA, pickC, pickT, pickF], afterPick] = pickCall;
        const after = afterPick.slice(1);
        steps.push(`%pick(${pickA}, ${elTy}, ${pickC}, ${encFn}, ${pickT}, ${pickF}) : ${makeMotive(`${before}_${after}`)}`);
        const tExp = tyCode ? expandEncPattern(bendTy, tyCode, pickT!, typeByCode, typeByAnTT) : `${encFn}(${pickT})`;
        const fExp = tyCode ? expandEncPattern(bendTy, tyCode, pickF!, typeByCode, typeByAnTT) : `${encFn}(${pickF})`;
        rhs = `${before}Bool.pick(${elTy}, ${pickC}, ${tExp}, ${fExp})${after}`;
        pickMoved = true;
        break;
      }
    }

    for (const r of toReify) {
      const needle = `${r.ti.encName}(${r.ti.decName}(${r.mVar}))`;
      while (rhs.includes(needle)) {
        const idx = rhs.indexOf(needle);
        steps.push(`%enc_dec_${r.ti.antt}(${r.mVar}) : ${makeMotive(`${rhs.slice(0, idx)}_${rhs.slice(idx + needle.length)}`)}`);
        rhs = `${rhs.slice(0, idx)}${r.mVar}${rhs.slice(idx + needle.length)}`;
      }
    }

    let u32OpChanged = true;
    let u32OpGuard = 0;
    while (u32OpChanged && u32OpGuard++ < 32) {
      u32OpChanged = false;
      for (const [opName, arity, lemName, expand] of u32OpRules) {
        if (isCalledCrateFn(opName)) continue;
        const idx = rhs.indexOf(`U32.to_nat(${opName}(`);
        if (idx < 0) continue;
        const before = rhs.slice(0, idx);
        const innerCall = findCall(rhs.slice(idx + "U32.to_nat(".length), opName);
        if (!innerCall || innerCall[1].length !== arity || !innerCall[2].startsWith(")")) continue;
        const [, callArgs, afterInner] = innerCall;
        const after = afterInner.slice(1);
        steps.push(`%${lemName}(${callArgs.join(", ")}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}${expand(callArgs)}${after}`;
        u32OpChanged = true;
        break;
      }
    }

    if (!fnHasSucApp) {
      while (true) {
        const hit = findSucc(rhs);
        if (!hit) break;
        const [before, x, after] = hit;
        steps.push(`%succ(${x}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Nat.add(${x}, 1n)${after}`;
      }
    }
    if (!isCalledCrateFn("Nat.double")) {
      while (true) {
        const hit = findCall(rhs, "Nat.double");
        if (!hit || hit[1].length !== 1) break;
        const [before, [x], after] = hit;
        steps.push(`%nat_double(${x}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Nat.mul(${x}, 2n)${after}`;
      }
    }
    if (!isCalledCrateFn("Nat.is_gt")) {
      while (true) {
        const hit = findCall(rhs, "Nat.is_gt");
        if (!hit || hit[1].length !== 2) break;
        const [before, [a, bArg], after] = hit;
        steps.push(`%nat_gt(${a}, ${bArg}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Nat.is_lt(${bArg}, ${a})${after}`;
      }
    }
    if (!isCalledCrateFn("Nat.is_ge")) {
      while (true) {
        const hit = findCall(rhs, "Nat.is_ge");
        if (!hit || hit[1].length !== 2) break;
        const [before, [a, bArg], after] = hit;
        steps.push(`%nat_ge(${a}, ${bArg}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Nat.is_le(${bArg}, ${a})${after}`;
      }
    }
    if (!isCalledCrateFn("Nat.cmp")) {
      while (true) {
        const hit = findCall(rhs, "Nat.cmp");
        if (!hit || hit[1].length !== 2) break;
        const [before, [a, bArg], after] = hit;
        const expanded = `Bool.pick(Cmp, Nat.is_lt(${a}, ${bArg}), LT{}, Bool.pick(Cmp, Nat.is_eq(${a}, ${bArg}), EQ{}, GT{}))`;
        steps.push(`%nat_cmp_cond(${a}, ${bArg}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}${expanded}${after}`;
      }
    }
    for (const [opName, lemName, expand] of u32CmpRules) {
      if (isCalledCrateFn(opName)) continue;
      while (true) {
        const hit = findCall(rhs, opName);
        if (!hit || hit[1].length !== 2) break;
        const [before, [a, bArg], after] = hit;
        steps.push(`%${lemName}(${a}, ${bArg}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}${expand(a!, bArg!)}${after}`;
      }
    }

    // Rewrite arguments of called functions (including nested inside constructor args like MLeaf{v1, v2}!).
    let changedDec = true;
    let decGuard = 0;
    while (changedDec && decGuard++ < 64) {
      changedDec = false;
      for (const [calleeName, entries] of fnByBend.entries()) {
        const entry = entries[0]!;
        let searchPos = 0;
        while (true) {
          const hit = findCall(rhs.slice(searchPos), calleeName);
          if (!hit) break;
          const [relBefore, callArgs, after] = hit;
          const absBefore = rhs.slice(0, searchPos) + relBefore;
          let argIdx = entry.prefix.length;
          let liveIdx = 0;
          let wrappedOne = false;
          for (const p of entry.params) {
            if (entry.fixed.has(p.name) || p.erased || p.proof) { argIdx++; continue; }
            const ac = entry.argCodes[liveIdx]!;
            const bt = entry.liveParamTypes[liveIdx]!;
            liveIdx++;
            const ti = typeByCode.get(ac)!;
            const arg = callArgs[argIdx];
            if (arg) {
              const beforeArgs = callArgs.slice(0, argIdx).join(", ");
              const afterArgs = callArgs.slice(argIdx + 1).join(", ");
              const midPrefix = `${absBefore}${calleeName}(${beforeArgs}${beforeArgs ? ", " : ""}`;
              const midSuffix = `${afterArgs ? ", " : ""}${afterArgs})${after}`;
              const rewritten = rewriteNestedDecArg(arg, bt, ti, midPrefix, midSuffix, makeMotive, typeByAnTT, steps);
              if (rewritten !== null) {
                rhs = rewritten;
                changedDec = true;
                wrappedOne = true;
                break;
              }
            }
            argIdx++;
          }
          if (wrappedOne) break;
          searchPos = absBefore.length + calleeName.length + 1;
        }
        if (changedDec) break;
      }
    }

    if (rhs !== prevRhs) outerChanged = true;
  }

  return rhs;
}

function extractLivePatterns(f: FnEntry, allPats: string[]): string[] {
  const out: string[] = [];
  let idx = f.prefix.length;
  for (const p of f.params) {
    if (f.fixed.has(p.name) || p.erased || p.proof) idx++;
    else {
      const pat = allPats[idx++];
      if (pat === undefined) reject(`missing pattern at arg ${idx - 1} for ${f.antt}`);
      out.push(pat);
    }
  }
  return out;
}

function buildCaseProof(
  catalog: Catalog,
  f: FnEntry,
  resInfo: TypeInfo,
  b: BackLaw,
  subLawsByBase: Map<string, BackLaw[]>,
  eqTrees: { l: Tree; r: Tree }[],
  ctorByAnTT: Map<string, CtorEntry>,
  fnSpecNames: Set<string>,
  typeByCode: Map<string, TypeInfo>,
  typeByBend: Map<string, TypeInfo>,
  fnByBend: Map<string, FnEntry[]>,
  livePats: string[],
  runExpr: (xs: string[]) => string,
  meanParams: { name: string; type: string; erased: boolean; proof: boolean; liveIdx: number; code: string | null }[],
  splitHelpers: string[],
): string {
  const typeByAnTT = new Map<string, TypeInfo>();
  for (const ti of typeByCode.values()) typeByAnTT.set(ti.antt, ti);

  let initLeft = b.left;
  let initRight = b.right;
  let initVars = [...b.variables];
  {
    let idx = f.prefix.length;
    let mpIdx = 0;
    for (const p of f.params) {
      if (f.fixed.has(p.name)) { idx++; continue; }
      const mp = meanParams[mpIdx++]!;
      const pat = b.patterns[idx++];
      if ((mp.erased || mp.proof) && pat && pat !== mp.name) {
        initLeft = substVar(initLeft, pat, mp.name);
        initRight = substVar(initRight, pat, mp.name);
        initVars = initVars.map((v) => (v === pat ? mp.name : v));
      }
    }
  }

  const toReify: { binder: BackLaw["binders"][number]; ti: TypeInfo; mVar: string; yVar: string }[] = [];
  for (const binder of b.binders) {
    if (binder.erased) continue;
    const rawBt = normBendType(binder.type);
    const nonDepEx = /^&_:(.+?) -> (.+)$/.exec(rawBt);
    const bt = nonDepEx && !nonDepEx[2]!.startsWith("{") ? `Pair(${nonDepEx[1]!.trim()}, ${nonDepEx[2]!.trim()})` : rawBt;
    const ti = typeByBend.get(bt);
    if (ti && ti.canReify) {
      toReify.push({ binder, ti, mVar: `rm_${binder.name}`, yVar: `ry_${binder.name}` });
    }
  }

  const runFn = runExpr(f.argCodes.map(() => "x")).startsWith("run_fast(") ? "run_fast" : "run";
  const makeExpandedRun = (pats: string[]) => {
    const revArgs = f.argCodes
      .map((c, i) => `Ok{${c}{}, ${expandEncPattern(f.liveParamTypes[i]!, c, pats[i]!, typeByCode, typeByAnTT)}}`)
      .reverse()
      .join(", ");
    return `${runFn}(d_${f.antt}(), ${quote(f.antt)}, [${revArgs}])`;
  };

  const resEnc = encFor(f.resultBend, resInfo.antt, typeByAnTT);
  const wrapRes = (e: string) => (resEnc ? `${resEnc}(${e})` : e);

  const buildInner = (curPats: string[], curLeft: string, curRight: string, curVars: string[], indent = "      "): string => {
    let matchedEnv: ReturnType<typeof fitClauseEnv> = null;
    let matchedR: Tree | null = null;
    for (const { l, r } of eqTrees) {
      const env = fitClauseEnv(l, f.antt, curPats, f.argCodes, f.liveParamTypes, ctorByAnTT, typeByCode, typeByAnTT);
      if (env) { matchedEnv = env; matchedR = r; break; }
    }
    const topSubs = subLawsByBase.get(b.suffix) ?? [];

    // Strict-eval support for `Map_get_skip`-style untaken `elim (s) [...]` branches:
    // if `matchedR` contains an `elim` over an unsplit variable `v` whose Bend type is a
    // Data/String ADT, split on `v` here so `open(v)` reduces even in untaken `cond` branches!
    if (topSubs.length === 0 && matchedEnv && matchedR) {
      const elimNames = new Set<string>();
      collectElimScrutineeNames(matchedR, elimNames);
      const unsplit = matchedEnv.find(
        (e) =>
          elimNames.has(e.name) &&
          /^\w+$/.test(e.bendPat) &&
          typeByCode.get(e.code)!.variants.length > 0 &&
          !toReify.some((r) => r.binder.name === e.bendPat),
      );
      if (unsplit) {
        const ti = typeByCode.get(unsplit.code)!;
        const vName = unsplit.bendPat;
        const branches: string[] = [];
        for (const v of ti.variants) {
          const fNames = v.allFields.map((_, i) => `es_${vName}_${i}`);
          const patF = v.allFields.map((fld, i) => (fld.erased || fld.proof ? fNames[i]! : isBendData(catalog, fld.type) ? `+${fNames[i]}` : fNames[i]!));
          const bendCtor = `${v.bend}{${fNames.join(", ")}}`;
          const bendPat = `${v.bend}{${patF.join(", ")}}`;
          const subPats = curPats.map((p) => substVar(p, vName, bendCtor));
          const subLeft = substVar(curLeft, vName, bendCtor);
          const subRight = substVar(curRight, vName, bendCtor);
          const subVars = curVars.map((x) => substVar(x, vName, bendCtor));
          const body = buildInner(subPats, subLeft, subRight, subVars, indent + "    ");
          branches.push(`${indent}  case ${bendPat}:\n${indent}    ${body}`);
        }
        return `match ${vName}:\n${branches.join("\n")}`;
      }
    }

    const steps: string[] = [];
    let lhsRun = makeExpandedRun(curPats);
    const rhsOrig = `Ok{${f.resultCode}{}, ${wrapRes(curLeft)}}`;
    const clauseHasSucApp = matchedR ? treeHasSucApp(matchedR) : eqTrees.some(({ r }) => treeHasSucApp(r));

    for (const r of toReify) {
      const needle = `${r.ti.encName}(${r.ti.decName}(${r.mVar}))`;
      while (lhsRun.includes(needle)) {
        const idx = lhsRun.indexOf(needle);
        steps.push(`%enc_dec_${r.ti.antt}(${r.mVar}) : {${lhsRun.slice(0, idx)}_${lhsRun.slice(idx + needle.length)} == ${rhsOrig} : Val}`);
        lhsRun = `${lhsRun.slice(0, idx)}${r.mVar}${lhsRun.slice(idx + needle.length)}`;
      }
    }

    const hasUnreifiedLinear = b.binders.some(
      (v) => !v.erased && !isBendData(catalog, v.type) && !toReify.some((r) => r.binder.name === v.name),
    );
    const rhsSteps: string[] = [];
    if (curLeft && (b.body !== "{==}" || !hasUnreifiedLinear)) {
      rhsSteps.push(
        `%sym(${f.resultBend}, ${curLeft}, ${curRight}, ${b.law}(${curVars.join(", ")})) : {__LHS__ == Ok{${f.resultCode}{}, ${wrapRes("_")}} : Val}`,
      );
    }

    const emitSplit = (
      parentSuffix: string,
      parentRight: string,
      parentLhs: string,
      treeNode: Tree,
      curEnvEntries: string[],
      outerParams: { name: string; type: string; mod: string }[],
      outerCallArgs: string[],
      outSteps: string[],
    ): void => {
      const curSubs = subLawsByBase.get(parentSuffix) ?? [];
      let node: Tree = treeNode;
      const letVars: { v: string; x: Tree }[] = [];
      while (node.k === "Pa" || node.k === "Le") {
        if (node.k === "Pa") node = node.t;
        else { letVars.push({ v: node.v, x: node.x }); node = node.t; }
      }
      if (node.k !== "El" || !node.arms.length) throw new FallbackReason(`stuck elim in ${f.antt} (${parentSuffix})`);
      const firstArmCtor = ctorByAnTT.get(node.arms[0]!.c);
      if (!firstArmCtor) throw new FallbackReason(`unknown arm ctor ${node.arms[0]!.c}`);
      const domCode = firstArmCtor.result;
      const domInfo = typeByCode.get(domCode)!;
      const domBend = domInfo.bend;
      const domEnc = encFor(domBend, domInfo.antt, typeByAnTT);
      const wrapDom = (s: string) => (domEnc ? `${domEnc}(${s})` : s);

      const mappedSubs = curSubs.map((s) => {
        let sl = s.left;
        let sr = s.right;
        let sv = [...s.variables];
        for (const r of toReify) {
          const decExpr = `${r.ti.decName}(${r.mVar})`;
          sl = substVar(sl, r.binder.name, decExpr);
          sr = substVar(sr, r.binder.name, decExpr);
          sv = sv.map((v) => (v === r.binder.name ? decExpr : v));
        }
        return { orig: s, left: sl, right: sr, vars: sv };
      });
      const slot = findContextSlot(parentRight, mappedSubs.map((x) => ({ ...x.orig, left: x.left })));
      if (!slot) throw new FallbackReason(`cannot isolate scrutinee in ${f.antt} (${parentSuffix})`);

      let armsStr = "No{}";
      for (let i = node.arms.length - 1; i >= 0; i--) {
        const a = node.arms[i]!;
        armsStr = `Ar{${quote(a.c)}, ${bendList(a.vs.map(quote))}, ${renderTree(a.body)}, ${armsStr}}`;
      }
      const scrutName = node.x.k === "Pa" && node.x.t.k === "Nm" ? node.x.t.s : node.x.k === "Nm" ? node.x.s : null;
      const makeEnvExpr = (sVal: string) => {
        let envList = [...curEnvEntries];
        for (const lv of letVars) {
          if (lv.v === scrutName) envList = [`Bind{${quote(lv.v)}, ${sVal}}`, ...envList];
          else envList = [`Bind{${quote(lv.v)}, eval(${renderTree(lv.x)}, [${envList.join(", ")}], Nil{})}`, ...envList];
        }
        return `[${envList.join(", ")}]`;
      };

      const scrutSteps: string[] = [];
      const newScrut = rewriteRhsSteps(
        slot.scrut,
        (mid) => `{${parentLhs} == Ok{${f.resultCode}{}, ${wrapRes(`${slot.prefix}${mid}${slot.suffix}`)}} : Val}`,
        toReify,
        fnSpecNames,
        clauseHasSucApp,
        typeByCode,
        typeByAnTT,
        fnByBend,
        scrutSteps,
      );
      outSteps.push(...scrutSteps);

      const helperName = `split_${f.antt}_${parentSuffix}`;
      const sMod = isBendData(catalog, domBend) ? "+" : "";
      const helperParamList = [...outerParams.map((p) => `${p.mod}${p.name}: ${p.type}`), `${sMod}b2r_s: ${domBend}`].join(", ");
      const sWrap = `Ok{${domCode}{}, ${wrapDom("b2r_s")}}`;
      const helperLhs = `eval_m(${armsStr}, ${makeEnvExpr(sWrap)}, EvArms{open(${sWrap})})`;
      const helperRhs = `Ok{${f.resultCode}{}, ${wrapRes(`${slot.prefix}b2r_s${slot.suffix}`)}}`;

      const helperCases: string[] = [];
      for (let i = 0; i < mappedSubs.length; i++) {
        const ms = mappedSubs[i]!;
        const pat = slot.pats[i]!;
        const subDataVars = new Set(ms.orig.binders.filter((v) => !v.erased && isBendData(catalog, v.type)).map((v) => v.name));
        const patStr = convertPattern(pat, subDataVars);
        const sVal = `Ok{${domCode}{}, ${expandEncPattern(domBend, domCode, pat, typeByCode, typeByAnTT)}}`;
        const caseLhs = `eval_m(${armsStr}, ${makeEnvExpr(sVal)}, EvArms{open(${sVal})})`;
        const cSteps: string[] = [];
        cSteps.push(
          `%sym(${f.resultBend}, ${ms.left}, ${ms.right}, ${ms.orig.law}(${ms.vars.join(", ")})) : {${caseLhs} == Ok{${f.resultCode}{}, ${wrapRes("_")}} : Val}`,
        );
        const nestedSubs = subLawsByBase.get(ms.orig.suffix);
        if (nestedSubs && nestedSubs.length > 0) {
          const arm = node.arms.find((a) => {
            const c = ctorByAnTT.get(a.c);
            return c && (pat.trim() === `${c.bend}{}` || pat.trim().startsWith(`${c.bend}{`));
          });
          if (!arm) throw new FallbackReason(`nested elim arm mismatch in ${f.antt} (${ms.orig.suffix})`);
          const armEnv = makeEnvExpr(sVal).slice(1, -1);
          const armEnvArr = armEnv ? splitCommas(armEnv) : [];
          const nextOuterParams = [...outerParams];
          const nextOuterCallArgs = [...outerCallArgs];
          for (const sb of ms.orig.binders) {
            if (!nextOuterParams.some((p) => p.name === sb.name) && !toReify.some((r) => r.binder.name === sb.name)) {
              const mod = sb.erased ? "-" : isBendData(catalog, sb.type) ? "+" : "";
              nextOuterParams.push({ name: sb.name, type: normBendType(sb.type), mod });
              nextOuterCallArgs.push(sb.name);
            }
          }
          emitSplit(ms.orig.suffix, ms.right, caseLhs, arm.body, armEnvArr, nextOuterParams, nextOuterCallArgs, cSteps);
        } else {
          const subRhsExp = expandEncPattern(f.resultBend, f.resultCode, ms.right, typeByCode, typeByAnTT);
          rewriteRhsSteps(
            subRhsExp,
            (mid) => `{${caseLhs} == Ok{${f.resultCode}{}, ${mid}} : Val}`,
            toReify,
            fnSpecNames,
            clauseHasSucApp,
            typeByCode,
            typeByAnTT,
            fnByBend,
            cSteps,
          );
          cSteps.push("{==}");
        }
        helperCases.push(`    case ${patStr}:\n      ${cSteps.join("\n      ")}`);
      }

      splitHelpers.push(`def ${helperName}(${helperParamList}) -> {${helperLhs} == ${helperRhs} : Val}:\n  match b2r_s:\n${helperCases.join("\n")}\n`);
      outSteps.push(`${helperName}(${[...outerCallArgs, newScrut].join(", ")})`);
    };

    if (topSubs.length > 0) {
      for (const rs of rhsSteps) steps.push(rs.replaceAll("__LHS__", lhsRun));
      if (!matchedEnv || !matchedR) throw new FallbackReason(`stuck elim clause mismatch in ${f.antt} (${b.law})`);
      const envEntries = matchedEnv.map((e) => {
        let ve = e.valExpr;
        for (const r of toReify) ve = ve.replaceAll(`${r.ti.encName}(${r.ti.decName}(${r.mVar}))`, r.mVar);
        return `Bind{${quote(e.name)}, ${ve}}`;
      }).reverse();
      const outerParams: { name: string; type: string; mod: string }[] = [];
      const outerCallArgs: string[] = [];
      for (const binder of b.binders) {
        const reif = toReify.find((r) => r.binder.name === binder.name);
        if (reif) {
          outerParams.push({ name: reif.mVar, type: reif.ti.elType, mod: "+" });
          outerCallArgs.push(reif.mVar);
        } else {
          const mod = binder.erased ? "-" : isBendData(catalog, binder.type) ? "+" : "";
          outerParams.push({ name: binder.name, type: normBendType(binder.type), mod });
          outerCallArgs.push(binder.name);
        }
      }
      emitSplit(b.suffix, curRight, lhsRun, matchedR, envEntries, outerParams, outerCallArgs, steps);
      return steps.join("; ");
    }

    const rhsStart = expandEncPattern(f.resultBend, f.resultCode, curRight, typeByCode, typeByAnTT);
    const rhsFinal = rewriteRhsSteps(
      rhsStart,
      (mid) => `{__LHS__ == Ok{${f.resultCode}{}, ${mid}} : Val}`,
      toReify,
      fnSpecNames,
      clauseHasSucApp,
      typeByCode,
      typeByAnTT,
      fnByBend,
      rhsSteps,
    );
    if (rhsSteps.length > 0) {
      const rhsFinalVal = `Ok{${f.resultCode}{}, ${rhsFinal}}`;
      const rhsProof = [...rhsSteps.map((s) => s.replaceAll("__LHS__", rhsFinalVal)), "{==}"].join("; ");
      steps.push(`trans(Val, ${lhsRun}, ${rhsFinalVal}, ${rhsOrig}, {==}, (${rhsProof}))`);
      return steps.join("; ");
    }
    steps.push("{==}");
    return steps.join("; ");
  };

  const wrapReify = (pos: number, curPats: string[], curLeft: string, curRight: string, curVars: string[]): string => {
    if (pos === toReify.length) return buildInner(curPats, curLeft, curRight, curVars);
    const r = toReify[pos]!;
    const vName = r.binder.name;
    const motivePats = curPats.map((p) => substVar(p, vName, r.yVar));
    const motiveLeft = substVar(curLeft, vName, r.yVar);
    const motive = `${r.yVar} => {${runExpr(motivePats)} == Ok{${f.resultCode}{}, ${wrapRes(motiveLeft)}} : Val}`;
    const decExpr = `${r.ti.decName}(${r.mVar})`;
    const nextPats = curPats.map((p) => substVar(p, vName, decExpr));
    const nextLeft = substVar(curLeft, vName, decExpr);
    const nextRight = substVar(curRight, vName, decExpr);
    const nextVars = curVars.map((v) => (v === vName ? decExpr : v));
    return `use_reify(${r.ti.bend}, ${r.ti.elType}, ${r.ti.decName}, ${motive}, ${vName}, reify_${r.ti.antt}(${vName}), ${r.mVar} => (${wrapReify(pos + 1, nextPats, nextLeft, nextRight, nextVars)}))`;
  };

  return wrapReify(0, livePats, initLeft, initRight, initVars);
}

// ---------------------------------------------------------------------------
// Public entry point: checkSpecCore
// ---------------------------------------------------------------------------

function stripLeadingImportBase(text: string): string {
  return text.replace(/^import Base\r?\n/, "");
}

function checkAccountOmitted(catalog: Catalog, checkedKeys: Set<string>): { name: string; reason: string }[] {
  const errs: { name: string; reason: string }[] = [];
  const translated = new Set([...catalog.functions.values()].map((fn) => fn.key));
  for (const [key, generic] of catalog.omitted) {
    const name = catalog.source.name(key);
    const seen = new Set([key]);
    const roots = new Set<string>();
    for (const k of seen) {
      for (const caller of catalog.callers.get(k) ?? []) {
        if (catalog.omitted.has(caller)) seen.add(caller);
        else if (caller.startsWith("K:") || translated.has(caller)) roots.add(caller);
      }
    }
    const callers = [...roots];
    if ((!generic && !callers.length) || callers.some((k) => !checkedKeys.has(k))) {
      errs.push({ name, reason: "no matching definition or complete caller proof" });
    }
  }
  return errs;
}

export async function checkSpecCore(
  engine: Engine,
  kernelPath: string,
  crateDir: string,
  opts?: { lawsPath?: string; workDir?: string; preloaded?: CoreSpecPreloaded },
): Promise<CoreSpecResult> {
  const checked: string[] = [];
  const fallback: { name: string; reason: string }[] = [];
  const outside: { name: string; reason: string }[] = [];
  const errors: { name: string; reason: string }[] = [];

  const ownedTmp = !opts?.workDir;
  const workDir = opts?.workDir
    ? (mkdirSync(opts.workDir, { recursive: true }), realpathSync(opts.workDir))
    : realpathSync(mkdtempSync(join(tmpdir(), "b2r-core-spec-")));
  const proofFile = join(workDir, "CoreSpec.bend");

  const cleanup = () => {
    if (ownedTmp) rmSync(workDir, { recursive: true, force: true });
  };

  try {
    let rows: ReturnType<typeof links>;
    let specText: string;
    let spec: Specs;
    let source: Source;
    let catalog: Catalog;
    if (opts?.preloaded) {
      ({ rows, specText, spec, source, catalog } = opts.preloaded);
    } else {
      const absCrate = realpathSync(crateDir);
      const read = (p: string) => file(join(absCrate, p)).toString("utf8");
      const manifest = read("bend2rattle.manifest.json");
      crateName(manifest, read);
      rows = links(manifest, read("src/kernel.rt"));
      specText = read("specs/Lib.antt");
      if (specText.length > 5_000_000) reject("specification exceeds core limit");
      spec = parseSpecs(specText, new Set(rows.rows.map((r) => r.antt_name)));
      rows.check(spec.data);
      source = new Source(engine, kernelPath, opts?.lawsPath);
      await source.load(proofFile);
      catalog = new Catalog(source, spec, rows);
    }

    // 1. Parse whole specs/Lib.antt into the SpecFile AST.
    const sf = parseSpecFile(specText);

    if (catalog.errors.length) {
      errors.push(...catalog.errors);
      return { wholeFileChecked: false, checked, fallback, outside, errors };
    }

    const syntaxSrc = readFileSync(join(CORE_DIR, "syntax.bend"), "utf8");
    const meaningSrc = readFileSync(join(CORE_DIR, "meaning.bend"), "utf8");
    const markerIdx = meaningSrc.indexOf("# --- TABLE ---");
    if (markerIdx < 0) reject("internal error: missing TABLE marker in meaning.bend");
    const meaningTop = meaningSrc.slice(0, markerIdx);
    const meaningBot = meaningSrc.slice(markerIdx);

    const runWholeFileOnly = async (reason?: string): Promise<CoreSpecResult> => {
      const textOnly = [
        "import Base\n",
        stripLeadingImportBase(syntaxSrc),
        ...emitWholeFileProofs(sf, specText),
      ].join("\n");
      writeFileSync(proofFile, textOnly, "utf8");
      try {
        await source.checkFile(proofFile);
      } catch (e) {
        errors.push({ name: "whole-file", reason: message(e) });
        return { wholeFileChecked: false, checked, fallback, outside, errors, proofFile: ownedTmp ? undefined : proofFile };
      }
      if (reason) {
        for (const r of rows.rows) fallback.push({ name: r.antt_name, reason });
      }
      return { wholeFileChecked: true, checked, fallback, outside, errors, proofFile: ownedTmp ? undefined : proofFile };
    };

    if (catalog.outside.length) {
      outside.push(...catalog.outside);
      return await runWholeFileOnly();
    }

    const guardErrors = checkGuards(catalog, rows.guarded.values());
    if (guardErrors.length) {
      errors.push(...guardErrors);
      return { wholeFileChecked: false, checked, fallback, outside, errors };
    }

    // 3. Collect names referenced in equations and check semantic eligibility.
    const allDefs = collectDefs(sf);
    const calledNames = new Set<string>();
    for (const d of allDefs) {
      if (isStrHelperDef(d)) continue;
      for (const eq of d.eqs) collectTreeNames(eq.r, calledNames);
    }

    let tableData: ReturnType<typeof buildTable>;
    try {
      tableData = buildTable(catalog, sf, calledNames);
    } catch (e) {
      if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
      throw e;
    }

    const { types, typeByAnTT, typeByCode, ctors, fns, lits, sizes, guards, defsByName } = tableData;

    // Check for large numerals (> 40,000) in non-guard definitions before invoking Bend.
    for (const f of fns) {
      const def = defsByName.get(f.antt);
      if (!def) reject(`missing definition ${f.antt} in SpecFile`);
      for (const eq of def.eqs) {
        const big = findLargeNumeral(eq.r, 40_000n);
        if (big !== null) {
          const reason =
            big === "4294967296" || big === "4294967295"
              ? `U32 wrap arithmetic (${big} in ${f.antt})`
              : `large numeral (${big} in ${f.antt})`;
          return await runWholeFileOnly(reason);
        }
      }
    }

    // 4. Discover Bend equations in-memory for each function.
    const known = new Map<string, BackLaw[]>();
    for (const f of fns) {
      const catFn = catalog.functions.get(f.antt)!;
      try {
        const laws = discoverFnLaws(catalog, f.antt, catFn);
        if (!laws.length) {
          errors.push({ name: f.antt, reason: "no reachable equation proved" });
          return { wholeFileChecked: false, checked, fallback, outside, errors };
        }
        // Check for Word bit-splitting patterns before accepting into core.
        for (const bl of laws) {
          if (bl.binders.some((v) => v.type.startsWith("Word("))) {
            return await runWholeFileOnly(`Word bit-splitting pattern in ${f.antt}`);
          }
        }
        known.set(f.antt, laws);
      } catch (e) {
        if (e instanceof NaNPayload) {
          outside.push({ name: f.antt, reason: e.message });
          return await runWholeFileOnly();
        }
        errors.push({ name: f.antt, reason: source.explain(e) });
        return { wholeFileChecked: false, checked, fallback, outside, errors };
      }
    }

    // Account for omitted kernel functions.
    const checkedKeys = new Set([...catalog.functions.values()].map((fn) => fn.key));
    const omitErrors = checkAccountOmitted(catalog, checkedKeys);
    if (omitErrors.length) {
      errors.push(...omitErrors);
      return { wholeFileChecked: false, checked, fallback, outside, errors };
    }

    // 5. Assemble the unified single-tree proof file (All.bend / CoreSpec.bend).
    const allBackLawText = [...known.values()].flat().map((b) => b.rawText).join("\n\n");
    if (/\bU32\.(?:div|mod)\(/.test(allBackLawText)) {
      return await runWholeFileOnly("U32.div/U32.mod (needs binary division lemma)");
    }
    const usesU32 =
      fns.some((f) => f.resultBend === "U32" || f.liveParamTypes.includes("U32")) ||
      types.some((t) => t.variants.some((v) => v.liveFieldBends.includes("U32"))) ||
      /\bU32\b/.test(allBackLawText);
    const usesChar =
      fns.some((f) => f.resultBend === "Char" || f.liveParamTypes.includes("Char") || f.resultBend === "String" || f.liveParamTypes.includes("String")) ||
      types.some((t) => t.bend === "String" || t.variants.some((v) => v.liveFieldBends.includes("Char"))) ||
      /\bChar\b|\bChr\{|\bString\b/.test(allBackLawText);
    const usesU32ShiftOrBit = /\bU32\.(?:shr|shrn|and|or|xor)\b/.test(allBackLawText);

    let tableRendered: ReturnType<typeof renderTable>;
    try {
      tableRendered = renderTable(
        types, typeByAnTT, typeByCode, ctors, fns, lits, sizes, guards, calledNames, catalog.data, usesU32 || usesChar,
      );
    } catch (e) {
      if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
      throw e;
    }
    const { tableText, mirrorLemmasText, guardProofsText, sizeProofsText } = tableRendered;

    const eqRefs = new Set<string>([
      ...fns.map((f) => f.antt),
      ...lits.map((l) => l.antt),
      ...sizes.map((s) => s.antt),
      ...guards.map((g) => g.antt),
    ]);
    const imports = source.imports.includes("import Base") ? [...source.imports] : ["import Base", ...source.imports];
    const out: string[] = [
      imports.join("\n") + "\n",
      stripLeadingImportBase(syntaxSrc),
      meaningTop,
      tableText,
      meaningBot,
      RULE,
      "# Proved untrusted lemmas (checked by Bend, zero axioms).",
      RULE,
      CORE_LEMMAS,
      usesU32 || usesChar ? U32_BASIC_LEMMAS : "",
      usesU32ShiftOrBit ? U32_SHIFT_BIT_LEMMAS : "",
      mirrorLemmasText,
      allBackLawText,
      ...emitWholeFileProofs(sf, specText, eqRefs),
      `def file_constructors_ok() -> {constructors_known(List.append(&2, String, ["true", "false", "zero", "suc"], all_ctor_names(file_datas(spec())))) == True{} : Bool}:\n  {==}\n`,
    ];

    // Datatype bijection & exhaustiveness proofs for every `pub data`.
    const datas = collectDatas(sf);
    if (datas.length) out.push(RULE, "# Datatype & constructor bijections against spec().", RULE);
    const ctorByAnTT = new Map(ctors.map((c) => [c.antt, c]));
    for (const d of datas) {
      const ti = typeByAnTT.get(d.name)!;
      out.push(
        `law data_count_${d.name}:\n  {data_ctor_count(spec(), ${quote(d.name)}) == Some{${d.ctors.length}n} : Maybe<&2, Nat>}\ndef data_count_${d.name}():\n  {==}\n`,
      );
      for (const c of d.ctors) {
        const ce = ctorByAnTT.get(c.name)!;
        const fcodeList = bendList(ce.args.map((a) => `${a}{}`));
        out.push(
          `law ctor_sig_${c.name}:\n  {find_ctor(spec(), ${quote(d.name)}, ${quote(c.name)}) == Some{CtorDecl{${quote(c.name)}, map_antt(${fcodeList}), antt_type(${ti.code}{})}} : Maybe<&2, CtorDecl>}\ndef ctor_sig_${c.name}():\n  {==}\n`,
        );
        const fvars = ce.args.map((_, i) => `a${i}`);
        const binders = ce.args.map((a, i) => `  for +a${i}: ${typeByCode.get(a)!.elType}\n`).join("");
        const valList = bendList(ce.args.map((a, i) => `Ok{${a}{}, a${i}}`));
        out.push(
          `law ctor_open_${c.name}:\n${binders}  {open(name(${quote(c.name)}, ${valList})) == Some{Open{${quote(c.name)}, ${valList}}} : Maybe<&2, Open>}\ndef ctor_open_${c.name}(${fvars.join(", ")}):\n  {==}\n`,
        );
      }
      const matchCases = d.ctors.map((c) => {
        const ce = ctorByAnTT.get(c.name)!;
        const fvars = ce.args.map((_, i) => `a${i}`);
        return `    case ${ce.elCtor}{${fvars.join(", ")}}: {==}`;
      }).join("\n");
      out.push(
        `law data_roundtrip_${d.name}:\n  for +x: ${ti.elType}\n  {apply_open(open(Ok{${ti.code}{}, x})) == Ok{${ti.code}{}, x} : Val}\ndef data_roundtrip_${d.name}(x):\n  match x:\n${matchCases}\n`,
        `law data_closed_${d.name}:\n  for +x: ${ti.elType}\n  {ctor_in_data(spec(), ${quote(d.name)}, open_name(open(Ok{${ti.code}{}, x}))) == True{} : Bool}\ndef data_closed_${d.name}(x):\n  match x:\n${matchCases}\n`,
      );
    }

    // Helper proofs: `lit_*` and `b2r_size_*`.
    for (const lit of lits) {
      out.push(
        `law sig_match_${lit.antt}:\n  {def_sig(spec(), ${quote(lit.antt)}) == Some{[antt_type(${lit.resCode}{})]} : Maybe<&2, List<&2, String>>}\ndef sig_match_${lit.antt}():\n  {==}\n`,
        `law def_eqs_${lit.antt}:\n  {def_eqs(spec(), ${quote(lit.antt)}) == d_${lit.antt}() : List<&2, Eq>}\ndef def_eqs_${lit.antt}():\n  {==}\n`,
        `law mean_${lit.antt}:\n  {run(d_${lit.antt}(), ${quote(lit.antt)}, Nil{}) == Ok{${lit.resCode}{}, ${lit.valExpr}} : Val}\ndef mean_${lit.antt}():\n  {==}\n`,
      );
      checked.push(lit.antt);
    }
    if (sizeProofsText) {
      out.push(sizeProofsText);
      for (const s of sizes) checked.push(s.antt);
    }

    // Signature & meaning proofs for every program function.
    const typeByBend = new Map(types.map((t) => [t.bend, t]));
    const fnByBend = new Map<string, FnEntry[]>();
    for (const fn of fns) {
      const list = fnByBend.get(fn.bend) ?? [];
      list.push(fn);
      fnByBend.set(fn.bend, list);
    }

    out.push(RULE, "# Signature ties and meaning proofs for every function, read from spec().", RULE);
    for (const f of fns) {
      const def = defsByName.get(f.antt)!;
      const eqTrees = def.eqs.map((e) => ({ l: e.l, r: e.r }));

      // Signature tie against `spec()` (and against `K.f`/`L.f` when no free erased/proof params).
      const origCode = (bt: string, ac: string) => (bt === "U32" ? "U32T" : bt === "Char" ? "ChrT" : ac);
      const sigArgCodes = f.argCodes.map((ac, i) => origCode(f.liveParamTypes[i]!, ac));
      const sigRetCode = origCode(f.resultBend, f.resultCode);
      out.push(
        `def sig_${f.antt}() -> SigTy:\n  SigTy{${bendList(sigArgCodes.map((c) => `${c}{}`))}, ${sigRetCode}{}}\n`,
        `law sig_match_${f.antt}:\n  {def_sig(spec(), ${quote(f.antt)}) == Some{antt_sig(sig_${f.antt}())} : Maybe<&2, List<&2, String>>}\ndef sig_match_${f.antt}():\n  {==}\n`,
        `law def_eqs_${f.antt}:\n  {def_eqs(spec(), ${quote(f.antt)}) == d_${f.antt}() : List<&2, Eq>}\ndef def_eqs_${f.antt}():\n  {==}\n`,
      );
      const hasFreeHidden = f.params.some((p) => (p.erased || p.proof) && !f.fixed.has(p.name));
      if (!hasFreeHidden) {
        const pnames = f.argCodes.map((_, i) => `a${i}`);
        const lamHead = pnames.map((p) => `${p} => `).join("");
        const callAll: string[] = [...f.prefix];
        let li = 0;
        for (const p of f.params) {
          if (f.fixed.has(p.name)) callAll.push(f.fixed.get(p.name)!);
          else if (!p.erased && !p.proof) callAll.push(pnames[li++]!);
        }
        out.push(`def sig_type_${f.antt}() -> fn_type(sig_${f.antt}()):\n  ${lamHead}${f.bend}(${callAll.join(", ")})\n`);
      }

      // Meaning proof for `f`.
      const meanParams: { name: string; type: string; erased: boolean; proof: boolean; liveIdx: number; code: string | null }[] = [];
      const paramSubst = new Map<string, string>();
      let liveIdx = 0;
      for (let i = 0; i < f.params.length; i++) {
        const p = f.params[i]!;
        if (f.fixed.has(p.name)) continue;
        if (!p.erased && !p.proof) {
          const pName = `a${liveIdx}`;
          meanParams.push({ name: pName, type: subst(f.liveParamTypes[liveIdx]!, paramSubst), erased: false, proof: false, liveIdx, code: f.argCodes[liveIdx]! });
          paramSubst.set(p.name, pName);
          liveIdx++;
        } else {
          const pName = `e${i}`;
          meanParams.push({ name: pName, type: subst(p.type, paramSubst), erased: p.erased, proof: p.proof, liveIdx: -1, code: null });
          paramSubst.set(p.name, pName);
        }
      }
      const liveMeanParams = meanParams.filter((p) => p.liveIdx >= 0);

      const wrapArg = (idx: number, e: string) => {
        const enc = encFor(f.liveParamTypes[idx]!, typeByCode.get(f.argCodes[idx]!)!.antt, typeByAnTT);
        return enc ? `${enc}(${e})` : e;
      };
      const nonDataLive = liveMeanParams.filter((p) => !isBendData(catalog, p.type));
      const canUnpackSingleCtor = (ti: TypeInfo) =>
        ti.variants.length === 1 &&
        ti.variants[0]!.allFields.every((fld) => !fld.erased && !fld.proof) &&
        ti.variants[0]!.liveFieldBends.every((fb) => isBendData(catalog, fb));
      const canFastRun =
        eqTrees.length >= 4 &&
        liveMeanParams.length > 0 &&
        nonDataLive.every((p) => {
          const ti = typeByCode.get(p.code!)!;
          return ti.canReify || canUnpackSingleCtor(ti);
        });
      const useFastRun = canFastRun;
      const revArgsExpr = (xs: string[]) =>
        f.argCodes.map((c, i) => `Ok{${c}{}, ${wrapArg(i, xs[i]!)}}`).reverse().join(", ");
      const runExpr = (xs: string[]) => `run(d_${f.antt}(), ${quote(f.antt)}, [${revArgsExpr(xs)}])`;
      const runFastExpr = (xs: string[]) => `run_fast(d_${f.antt}(), ${quote(f.antt)}, [${revArgsExpr(xs)}])`;
      const caseRunExpr = useFastRun ? runFastExpr : runExpr;

      const fullCallArgs: string[] = [...f.prefix];
      let mpIdx = 0;
      for (const p of f.params) {
        if (f.fixed.has(p.name)) fullCallArgs.push(f.fixed.get(p.name)!);
        else fullCallArgs.push(meanParams[mpIdx++]!.name);
      }

      const resInfo = typeByCode.get(f.resultCode)!;
      const resEnc = encFor(f.resultBend, resInfo.antt, typeByAnTT);
      const wrapRes = (e: string) => (resEnc ? `${resEnc}(${e})` : e);

      const binderLines = meanParams
        .map((p) => `  for ${p.erased ? "-" : !p.proof && isBendData(catalog, p.type) ? "+" : ""}${p.name}: ${p.type}\n`)
        .join("");
      const rhsValExpr = `Ok{${f.resultCode}{}, ${wrapRes(`${f.bend}(${fullCallArgs.join(", ")})`)}}`;
      const meanHeader = `law mean_${f.antt}:\n${binderLines}  {${runExpr(liveMeanParams.map((p) => p.name))} == ${rhsValExpr} : Val}`;

      const allLaws = known.get(f.antt)!;
      const topLaws = allLaws.filter((b) => /^\d+(?:_row\d+)?$/.test(b.suffix));
      const subLawsByBase = new Map<string, BackLaw[]>();
      for (const b of allLaws) {
        const m = /^(.+)_case\d+$/.exec(b.suffix);
        if (m) {
          const list = subLawsByBase.get(m[1]!) ?? [];
          list.push(b);
          subLawsByBase.set(m[1]!, list);
        }
      }

      const splitHelpers: string[] = [];
      const fnSpecNames = new Set<string>();
      for (const { r } of eqTrees) collectTreeNames(r, fnSpecNames);

      try {
        if (liveMeanParams.length === 0) {
          const proof = buildCaseProof(catalog, f, resInfo, topLaws[0]!, subLawsByBase, eqTrees, ctorByAnTT, fnSpecNames, typeByCode, typeByBend, fnByBend, [], runExpr, meanParams, splitHelpers);
          if (splitHelpers.length) out.push(splitHelpers.join("\n"));
          out.push(meanHeader, `def mean_${f.antt}(${meanParams.map((p) => p.name).join(", ")}):\n  ${proof}\n`);
        } else {
          const scrutinees = meanParams.filter((p) => !p.erased && !p.proof);
          const caseLines: string[] = [];
          for (const b of topLaws) {
            const livePats = extractLivePatterns(f, b.patterns);
            const dataVars = new Set(b.binders.filter((v) => !v.erased && isBendData(catalog, v.type)).map((v) => v.name));
            const casePats = livePats.map((p) => convertPattern(p, dataVars)).join(" ");
            const emptyVar = b.binders.find((v) => {
              const k = catalog.byName.get(typeRoot(v.type));
              const d = k ? catalog.source.book.tlds[k] : null;
              return v.type === "Empty" || (d?.$ === "ADT" && d.c.length === 0);
            });
            if (emptyVar) {
              caseLines.push(`    case ${casePats}:\n      match ${emptyVar.name}:`);
              continue;
            }
            const proof = buildCaseProof(catalog, f, resInfo, b, subLawsByBase, eqTrees, ctorByAnTT, fnSpecNames, typeByCode, typeByBend, fnByBend, livePats, caseRunExpr, meanParams, splitHelpers);
            caseLines.push(`    case ${casePats}:\n      ${proof}`);
          }
          if (splitHelpers.length) out.push(splitHelpers.join("\n"));
          if (useFastRun) {
            const liveNames = liveMeanParams.map((p) => p.name);
            const allNames = meanParams.map((p) => p.name);
            const wrapBridge = (idx: number, curLive: string[], curFull: string[], curAll: string[], indent: number): string => {
              const pad = " ".repeat(indent);
              if (idx === nonDataLive.length) {
                const curRhs = `Ok{${f.resultCode}{}, ${wrapRes(`${f.bend}(${curFull.join(", ")})`)}}`;
                return `${pad}trans(Val, ${runExpr(curLive)}, ${runFastExpr(curLive)}, ${curRhs}, run_of_decided(d_${f.antt}(), ${quote(f.antt)}, [${revArgsExpr(curLive)}], decided_${f.antt}()), mean_fast_${f.antt}(${curAll.join(", ")}))`;
              }
              const p = nonDataLive[idx]!;
              const ti = typeByCode.get(p.code!)!;
              const subList = (arr: string[], rep: string) => arr.map((x) => (x === p.name ? rep : x));
              if (canUnpackSingleCtor(ti)) {
                const v = ti.variants[0]!;
                const fvs = v.liveFieldBends.map((_, fi) => `b2r_uf_${idx}_${fi}`);
                const rebuilt = `${v.bend}{${fvs.join(", ")}}`;
                const pat = `${v.bend}{${fvs.map((fv) => `+${fv}`).join(", ")}}`;
                const inner = wrapBridge(idx + 1, subList(curLive, rebuilt), subList(curFull, rebuilt), subList(curAll, rebuilt), indent + 4);
                return `${pad}match ${p.name}:\n${pad}  case ${pat}:\n${inner}`;
              }
              const mVar = `b2r_fm_${idx}`;
              const yVar = `b2r_fy_${idx}`;
              const decM = `${ti.decName}(${mVar})`;
              const mLive = subList(curLive, yVar);
              const mFull = subList(curFull, yVar);
              const mRhs = `Ok{${f.resultCode}{}, ${wrapRes(`${f.bend}(${mFull.join(", ")})`)}}`;
              const motive = `${yVar} => {${runExpr(mLive)} == ${mRhs} : Val}`;
              const inner = wrapBridge(idx + 1, subList(curLive, decM), subList(curFull, decM), subList(curAll, decM), 0).trim();
              return `${pad}use_reify(${ti.bend}, ${ti.elType}, ${ti.decName}, ${motive}, ${p.name}, reify_${ti.antt}(${p.name}), ${mVar} => (${inner}))`;
            };
            const bridgeBody = wrapBridge(0, liveNames, fullCallArgs, allNames, 2);
            out.push(
              `def decided_${f.antt}() -> {all_decided(d_${f.antt}()) == True{} : Bool}:\n  {==}\n`,
              `law mean_fast_${f.antt}:\n${binderLines}  {${runFastExpr(liveNames)} == ${rhsValExpr} : Val}`,
              `def mean_fast_${f.antt}(${allNames.join(", ")}):\n  match ${scrutinees.map((p) => p.name).join(" ")}:\n${caseLines.join("\n")}\n`,
              meanHeader,
              `def mean_${f.antt}(${allNames.join(", ")}):\n${bridgeBody}\n`,
            );
          } else {
            out.push(meanHeader, `def mean_${f.antt}(${meanParams.map((p) => p.name).join(", ")}):\n  match ${scrutinees.map((p) => p.name).join(" ")}:\n${caseLines.join("\n")}\n`);
          }
        }
      } catch (e) {
        if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
        throw e;
      }
      checked.push(f.antt);
    }

    if (guardProofsText) {
      const guardCong = `law guard_and_cong:
  for -a: Val
  for -b: Val
  for -c: Bool
  for -d: Bool
  for pa: {a == Ok{Boo{}, c} : Val}
  for pb: {b == Ok{Boo{}, d} : Val}
  {op("&&", a, b) == Ok{Boo{}, Bool.and(c, d)} : Val}
def guard_and_cong(a, b, c, d, pa, pb):
  %sym(Val, a, Ok{Boo{}, c}, pa) : {op("&&", _, b) == Ok{Boo{}, Bool.and(c, d)} : Val}
  %sym(Val, b, Ok{Boo{}, d}, pb) : {op("&&", Ok{Boo{}, c}, _) == Ok{Boo{}, Bool.and(c, d)} : Val}
  {==}

law guard_or_cong:
  for -a: Val
  for -b: Val
  for -c: Bool
  for -d: Bool
  for pa: {a == Ok{Boo{}, c} : Val}
  for pb: {b == Ok{Boo{}, d} : Val}
  {op("||", a, b) == Ok{Boo{}, Bool.or(c, d)} : Val}
def guard_or_cong(a, b, c, d, pa, pb):
  %sym(Val, a, Ok{Boo{}, c}, pa) : {op("||", _, b) == Ok{Boo{}, Bool.or(c, d)} : Val}
  %sym(Val, b, Ok{Boo{}, d}, pb) : {op("||", Ok{Boo{}, c}, _) == Ok{Boo{}, Bool.or(c, d)} : Val}
  {==}
`;
      out.push(RULE, "# `_fits` guard proofs read directly from spec() using exact fits_u64.", RULE, guardCong, guardProofsText);
      for (const g of guards) checked.push(g.antt);
    }

    writeFileSync(proofFile, out.join("\n"), "utf8");
    await source.checkFile(proofFile);
    const equations = [...known.values()].reduce((n, ls) => n + ls.length, 0);
    return { wholeFileChecked: true, checked, fallback, outside, errors, equations, proofFile: ownedTmp ? undefined : proofFile };
  } catch (e) {
    errors.push({ name: "core", reason: message(e) });
    return { wholeFileChecked: false, checked: [], fallback, outside, errors };
  } finally {
    cleanup();
  }
}
