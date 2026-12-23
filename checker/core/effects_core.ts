import { mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { expr, parseSpecs, type Clause, type Definition, type Expr, type Specs } from "../antt.ts";
import { Source, subst, type Engine, type Term } from "../book.ts";
import { Catalog, message, type Function as CatalogFn } from "../catalog.ts";
import { file } from "../check.ts";
import { arms, bind, cases, obligation, possible, reduce, select, type Scope } from "../clauses.ts";
import { crateName, links } from "../contracts.ts";
import { action as resolveEffectAction } from "../effects.ts";
import { checkGuards } from "../guards.ts";
import { infer } from "../primitives.ts";
import { Reader } from "../reader.ts";
import { reject } from "../source.ts";
import { NaNPayload, table } from "../tables.ts";
import { args as typeArgs, arrow, io, label, live, root as typeRoot, specialize } from "../types.ts";
import type { CoreSpecPreloaded, CoreSpecResult } from "./spec.ts";

export type EffectsCoreResult = CoreSpecResult & {
  used?: string[];
};

const CORE_DIR = import.meta.dir;
const RULE = "# " + "-".repeat(75);
const CHUNK_THRESHOLD = 10_000;
const CHUNK_TARGET = 8_000;
const U64_LIMIT = "18446744073709551616";

const quote = (s: string) =>
  '"' + s.replace(/\\/g, "\\\\").replace(/"/g, '\\"').replace(/\n/g, "\\n") + '"';
const bendList = (xs: string[]) => `[${xs.join(", ")}]`;

// ---------------------------------------------------------------------------
// 1. Whole-file SpecFile AST matching checker/core/syntax.bend exactly.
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
type StepAst = {
  name: string;
  params: [string, string][];
  lhs: Tree;
  rhs: Tree;
  unf: string | null;
  eqs: { l: Tree; r: Tree }[];
};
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

class FallbackReason extends Error {
  constructor(reason: string) { super(reason); }
}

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
  const atom = (x: string | Tree): Tree =>
    typeof x !== "string" ? x : /^\d+$/.test(x) ? { k: "Nu", s: x } : { k: "Nm", s: x };

  function build(items: (string | Tree)[]): Tree {
    if (!items.length) reject(`empty expression in: ${text.slice(0, 80)}`);
    let loosest = Infinity;
    for (const x of items) {
      if (typeof x === "string" && x in OP_LEVELS) loosest = Math.min(loosest, OP_LEVELS[x]!);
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

function peelPa(t: Tree): Tree {
  let cur = t;
  while (cur.k === "Pa") cur = cur.t;
  return cur;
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

function renderArmsAst(armList: { c: string; vs: string[]; body: Tree }[]): string {
  let s = "No{}";
  for (let i = armList.length - 1; i >= 0; i--) {
    const a = armList[i]!;
    s = `Ar{${quote(a.c)}, ${bendList(a.vs.map(quote))}, ${renderTree(a.body)}, ${s}}`;
  }
  return s;
}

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
// 2. Proved untrusted lemma libraries (checked by Bend, zero axioms).
// ---------------------------------------------------------------------------

const CORE_LEMMAS = `def bool_absurd(-A: Type, h: {False{} == True{} : Bool}) -> A:
  %h : Bool.pick(Type, _, A, Unit)
  Unit{}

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

// ---------------------------------------------------------------------------
// 3. String/Bend helpers & pattern utilities.
// ---------------------------------------------------------------------------

function normBendType(t: string): string {
  return t.replace(/&2\s*<&>\s*&2/g, "&2").replace(/&1\s*<&>\s*&[12]|&2\s*<&>\s*&1/g, "&1").trim();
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

function isBendData(catalog: Catalog, rawType: string): boolean {
  const t = normBendType(rawType);
  if (["Nat", "Bool", "Unit", "Empty", "Cmp", "U32", "Char", "F32", "String", "Set", "Image", "Tool", "Event"].includes(t)) return true;
  if (t.startsWith("Chan(")) return true;
  if (t.startsWith("Pair(") || t.startsWith("Sigma<") || t.startsWith("Or(") || t.startsWith("Array<") ||
      t.startsWith("IO(") || t.startsWith("IO.OP<") || t.startsWith("@") || t.startsWith("&") || t.startsWith("{") ||
      ["File", "Socket", "Listener", "Window", "Audio"].includes(t)) {
    return false;
  }
  if (t.startsWith("Word(")) return true;
  const base = typeRoot(t);
  const key = catalog.byName.get(base);
  if (!key) return false;
  const decl = catalog.source.book.tlds[key];
  if (!decl) return false;
  if (decl.$ === "Def") {
    const sig = catalog.source.signature(decl.T);
    return sig.result === "Data";
  }
  if (decl.$ !== "ADT") return false;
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
// 4. Extended Type & Effect Metadata
// ---------------------------------------------------------------------------

type TypeKind =
  | "prim"      // ℕ, Bool, b2r_float.Float
  | "std"       // standard ADT (possibly mirrored)
  | "step"      // Step*
  | "after"     // After*
  | "frames"    // Frames*
  | "fn"        // Fn* (closure and/or callback handle)
  | "io"        // IO* (stored IO and/or IO handle)
  | "handle"    // File, Socket, Listener, Window, Audio, Chan*, Hidden
  | "indexed"   // Vec<n>
  | "family"    // Pick(b), T(b), Row(n), Tree(n)
  | "dep_sigma" // &m: Nat -> {m == n}, &c: Bool -> T(c), Wrap<Pick>
  | "empty";    // Empty

interface VariantMeta {
  antt: string;
  bend: string;
  liveFieldAnTTs: string[];
  liveFieldBends: string[];
  allFields: { name: string; type: string; erased?: boolean; proof?: boolean }[];
}

interface FamilyCase {
  idxPat: string;        // e.g. "True{}" or "False{}"
  ctorAnTT: string;      // e.g. "PickNat" or "PickBool"
  fieldAnTT: string;     // e.g. "ℕ" or "Bool"
  fieldBend: string;     // e.g. "Nat" or "Bool"
}

interface ExtTypeInfo {
  code: string;
  antt: string;
  bend: string;
  elType: string;
  kind: TypeKind;
  mirrored: boolean;
  isData: boolean;
  isDataHandle: boolean;
  hasHandleCtor: boolean;
  handleCtorAnTT: string | null;
  localCtors: string[];
  encName: string | null;
  decName: string | null;
  decEncName: string | null;
  canReify: boolean;
  variants: VariantMeta[];
  // For indexed types like Vec<-n: Nat>:
  indexParams: { name: string; type: string; erased: boolean }[];
  // For dependent families like Pick(b):
  familyParamType: string | null;
  familyCases: FamilyCase[];
  // For dep_sigma:
  depSigmaKind: "proof_erased" | "family_pair" | "wrap_family" | null;
  depSigmaExtra: {
    fstType?: string;
    fstAnTT?: string;
    familyAnTT?: string;
    familyBendName?: string;
    ctorBend?: string;
    ctorAnTT?: string;
    valType?: string;
    valAnTT?: string;
  } | null;
}

interface CtorEntry {
  antt: string;
  bend: string;
  elCtor: string;
  args: string[];
  result: string;
}

interface StepActionMeta {
  ctorAnTT: string;
  kind: "emit" | "halt" | "exit" | "continue" | "call_handle" | "io_effect";
  stepAnTT: string;
  fieldAnTTs: string[];
  // For io_effect:
  bendCallee?: string;
  fixedTypeArgs?: string[];
  liveArgBends?: string[];
  answerBend?: string;
  // For call_handle:
  handleAnTT?: string;
  handleBend?: string;
  callArgBends?: string[];
  callResultBend?: string;
  callIsPure?: boolean;
  // For io_effect / call_handle:
  afterAnTT?: string;
  // For continue:
  framesAnTT?: string;
}

interface StepMeta {
  stepAnTT: string;
  resAnTT: string;
  resBend: string;
  isIO: boolean; // true -> IO.OP<Maybe<&1, resBend>>, false -> Maybe<&1, resBend> or Maybe<&2, elType>
  useElReturn: boolean; // true for pure dependent family return like p59 (Maybe<&2, M_T>)
  actions: StepActionMeta[];
}

interface AfterMeta {
  afterAnTT: string;
  resumeDefName: string;
  ansAnTT: string;
  ansBend: string;
  stepAnTT: string;
  destructuresAns: boolean;
  constructors: { tag: string; fieldAnTTs: string[] }[];
}

interface FramesMeta {
  framesAnTT: string;
  resumeDefName: string;
  ansAnTT: string;
  ansBend: string;
  stepAnTT: string;
  constructors: { tag: string; fieldAnTTs: string[] }[];
}

interface ClosureMeta {
  antt: string;
  bend: string;
  isIO: boolean; // false = Fn*, true = IO*
  dispatchDefName: string | null; // apply_Fn* or start_IO*
  fitsDefName: string | null;     // apply_Fn*_fits or start_IO*_fits
  hasHandle: boolean;
  handleCtor: string | null;
  localCtors: { tag: string; fieldAnTTs: string[] }[];
  argAnTTs: string[];
  argBends: string[];
  retAnTT: string;
  retBend: string;
  stepAnTT: string | null; // non-null if dispatch returns Step*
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
  resultAnTT: string;
  frame: CatalogFn["frame"];
  catFn: CatalogFn;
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
  argAnTTs: string[];
  def: DefAst;
}

interface HideEntry {
  antt: string;
  srcAnTT: string;
  dstAnTT: string;
  itemAnTT: string;
  def: DefAst;
}

interface ThenHelperEntry {
  antt: string;
  argAnTTs: string[];
  argCodes: string[];
  retAnTT: string;
  retCode: string;
  def: DefAst;
}

// ---------------------------------------------------------------------------
// 5. Handle slot environment model.
// ---------------------------------------------------------------------------

interface HandleSlot {
  slotName: string;
  antt: string;
  bend: string;
  isData: boolean;
  index: number; // handle id 0, 1, ...
}

function isResourceHandleName(antt: string, schema: Map<string, string[]>): boolean {
  if (schema.size === 1 && schema.has(`${antt}Handle`)) {
    const fields = schema.get(`${antt}Handle`)!;
    if (fields.length === 1 && fields[0] === "ℕ") {
      if (antt === "File" || antt === "Socket" || antt === "Listener" || antt === "Window" || antt === "Audio" ||
          antt === "Hidden" || antt.startsWith("Chan")) {
        return true;
      }
    }
  }
  if (antt === "Hidden" && schema.has("HiddenHandle")) return true;
  return false;
}

function isDataResourceHandle(antt: string): boolean {
  return antt.startsWith("Chan");
}

function resolveHandleBendType(catalog: Catalog, antt: string): string {
  const known = catalog.byTarget.get(antt);
  if (known) return normBendType(known);
  if (["File", "Socket", "Listener", "Window", "Audio"].includes(antt)) return antt;
  if (antt === "Hidden") return "Hidden";
  if (antt.startsWith("Chan")) {
    const inner = antt.slice(4);
    const innerBend = inner === "Nat" ? "Nat" : inner === "Bool" ? "Bool" : inner === "Unit" ? "Unit"
      : inner === "Text" ? "String" : catalog.byTarget.get(inner) ?? null;
    if (innerBend) return `Chan(${normBendType(innerBend)})`;
  }
  throw new FallbackReason(`unknown handle Bend type for ${antt}`);
}

// ---------------------------------------------------------------------------
// 6. Resolve Step* action constructors (reusing checker/effects.ts semantics).
// ---------------------------------------------------------------------------

function resolveStepConstructor(
  catalog: Catalog,
  stepAnTT: string,
  ctorAnTT: string,
  fieldAnTTs: string[],
  typeByAnTT: Map<string, ExtTypeInfo>,
): StepActionMeta {
  const emitTag = [...catalog.data.get(stepAnTT)!.keys()][0]!;
  const resSuffix = emitTag.slice(4); // e.g. "Nat", "Unit", "ResultPairU32TextFile"

  if (ctorAnTT === emitTag && fieldAnTTs.length === 1) {
    return { ctorAnTT, kind: "emit", stepAnTT, fieldAnTTs };
  }
  if (ctorAnTT.startsWith("Halt") && fieldAnTTs.length === 2 && fieldAnTTs[0] === "ℕ" && fieldAnTTs[1] === "Text") {
    return { ctorAnTT, kind: "halt", stepAnTT, fieldAnTTs };
  }
  if (ctorAnTT.startsWith("Exit") && fieldAnTTs.length === 1 && fieldAnTTs[0] === "ℕ") {
    return { ctorAnTT, kind: "exit", stepAnTT, fieldAnTTs };
  }
  if (ctorAnTT.startsWith("Continue") && fieldAnTTs.length === 2 && fieldAnTTs[1]!.startsWith("Frames")) {
    return { ctorAnTT, kind: "continue", stepAnTT, fieldAnTTs, framesAnTT: fieldAnTTs[1]! };
  }

  const hint = catalog.effects.get(ctorAnTT);
  if (!hint && ctorAnTT.startsWith("Call") && fieldAnTTs.length >= 2) {
    const hAnTT = fieldAnTTs[0]!;
    const afterAnTT = fieldAnTTs.at(-1)!;
    const hInfo = typeByAnTT.get(hAnTT);
    if (!hInfo || (hInfo.kind !== "fn" && hInfo.kind !== "io")) {
      throw new FallbackReason(`unsupported Call target ${hAnTT} in ${ctorAnTT}`);
    }
    const norm = catalog.normalize(hInfo.bend, []);
    const { inputs, result } = arrow(norm);
    const liveInputs = inputs.filter((p) => !p.startsWith("{"));
    if (liveInputs.length !== fieldAnTTs.length - 2) {
      throw new FallbackReason(`arity mismatch for callback ${ctorAnTT}`);
    }
    const ioAns = io(result);
    return {
      ctorAnTT,
      kind: "call_handle",
      stepAnTT,
      fieldAnTTs,
      handleAnTT: hAnTT,
      handleBend: hInfo.bend,
      callArgBends: inputs,
      callResultBend: ioAns ?? result,
      callIsPure: !ioAns,
      afterAnTT,
    };
  }

  // Match IO effect definition in catalog.source.book.tlds (identical to checker/effects.ts).
  const effects = Object.entries(catalog.source.book.tlds).flatMap(([key, d]) => {
    if (d.$ !== "Def" || !d.i || (hint && key !== hint)) return [];
    const prefix = key
      .replace(/^K:/, "")
      .split(/[.:/]/)
      .map((p) => p.charAt(0).toUpperCase() + p.slice(1))
      .join("")
      .replaceAll(/\W|_/g, "");
    return ctorAnTT.startsWith(prefix) ? [{ key, d, prefix }] : [];
  }).sort((a, b) => b.prefix.length - a.prefix.length);

  const effect = effects[0];
  if (!effect) throw new FallbackReason(`unknown IO action ${ctorAnTT}`);
  if (effects[1]?.prefix === effect.prefix) throw new FallbackReason(`ambiguous IO action ${ctorAnTT}`);

  const { key, d, prefix } = effect;
  const sig = catalog.source.signature(d.T);
  const fixed = new Map<string, string>();
  let suffix = ctorAnTT.slice(prefix.length);
  const knownSubTypes: string[] = [];
  const collectSub = (t: string) => {
    if (!t || t.startsWith("@")) return;
    // Put sub-arguments of `Chan(...)` FIRST so `Maybe<&1, Nat>` inside `Chan(Maybe<&1, Nat>)` beats generic `Maybe<&2, Nat>`!
    if (t.startsWith("Chan(")) {
      for (const a of typeArgs(t)) knownSubTypes.unshift(a);
    }
    knownSubTypes.push(t);
    for (const a of typeArgs(t)) collectSub(a);
  };
  for (const t of catalog.byTarget.values()) collectSub(t);
  for (const t of typeByAnTT.values()) collectSub(t.bend);
  const knownTypes = [...new Set(knownSubTypes)];
  for (const p of sig.params.filter((p) => p.erased)) {
    const choices = [...knownTypes, ...catalog.byName.keys()].filter((t) => t && !t.startsWith("@") && suffix.startsWith(label(t)));
    for (const a of ["Nat", "U32", "Bool", "String", "Unit", ...knownTypes]) {
      if (!a || a.startsWith("@")) continue;
      for (const t of [`Result<&1, &1, ${a}, Unit>`, `Maybe<&1, ${a}>`, `Maybe<&2, ${a}>`]) {
        if (suffix.startsWith(label(t))) choices.unshift(t);
      }
    }
    const chosen = choices.sort((a, b) => label(b).length - label(a).length)[0];
    if (!chosen) throw new FallbackReason(`unknown type argument in IO action ${ctorAnTT}`);
    const exactKnown = knownTypes.find((t) => label(t) === label(chosen));
    fixed.set(p.name, normBendType(exactKnown ?? chosen));
    suffix = suffix.slice(label(chosen).length);
  }
  if (!new RegExp(`^${resSuffix}\\d*$`).test(suffix)) {
    throw new FallbackReason(`unrecognized IO action suffix in ${ctorAnTT}`);
  }
  const specialized = specialize(sig, fixed);
  const answerBend = io(specialized.result);
  if (!answerBend) throw new FallbackReason(`non-IO effect ${key}`);
  const liveArgBends = specialized.params.filter((p) => !p.erased && !p.proof).map((p) => normBendType(p.type));
  const afterAnTT = fieldAnTTs.at(-1)!;
  if (liveArgBends.length !== fieldAnTTs.length - 1) {
    throw new FallbackReason(`argument count mismatch for IO action ${ctorAnTT}`);
  }
  return {
    ctorAnTT,
    kind: "io_effect",
    stepAnTT,
    fieldAnTTs,
    bendCallee: catalog.source.name(key),
    fixedTypeArgs: sig.params.filter((p) => p.erased).map((p) => fixed.get(p.name)!),
    liveArgBends,
    answerBend: normBendType(answerBend),
    afterAnTT,
  };
}

// ---------------------------------------------------------------------------
// 7. Dependent family & indexed ADT analyzer.
// ---------------------------------------------------------------------------

function analyzeFamilyDef(
  catalog: Catalog,
  anttType: string,
  bendStr: string,
): { paramType: string; cases: FamilyCase[] } | null {
  // Match `K.Pick(b)` or `K.T(b)` where `K.Pick` is a Def matching on a single Bool param!
  const m = /^([A-Za-z0-9_.]+)\((\w+)\)$/.exec(bendStr);
  if (!m) return null;
  const fnName = m[1]!;
  const key = catalog.byName.get(fnName);
  if (!key) return null;
  const decl = catalog.source.book.tlds[key];
  if (!decl || decl.$ !== "Def" || !decl.v) return null;
  const sig = catalog.source.signature(decl.T);
  if (sig.params.length !== 1) return null;
  const paramType = normBendType(sig.params[0]!.type);
  if (paramType !== "Bool") return null;

  const schema = catalog.data.get(anttType);
  if (!schema) return null;
  const casesOut: FamilyCase[] = [];
  for (const idxPat of ["True{}", "False{}"]) {
    const norm = normBendType(catalog.normalize(`${fnName}(${idxPat})`, []));
    // Find matching constructor in schema: either `<anttType><label(norm)>` or matching field type
    const wantTag = `${anttType}${label(norm)}`;
    let hitTag: string | null = null;
    let hitField: string | null = null;
    if (schema.has(wantTag) && schema.get(wantTag)!.length === 1) {
      hitTag = wantTag;
      hitField = schema.get(wantTag)![0]!;
    } else {
      for (const [tag, flds] of schema.entries()) {
        if (flds.length === 1) {
          const ft = flds[0]!;
          const fb = ft === "ℕ" ? "Nat" : ft === "Bool" ? "Bool" : catalog.byTarget.get(ft);
          if (fb && normBendType(fb) === norm) {
            hitTag = tag;
            hitField = ft;
            break;
          }
        }
      }
    }
    if (!hitTag || !hitField) return null;
    casesOut.push({ idxPat, ctorAnTT: hitTag, fieldAnTT: hitField, fieldBend: norm });
  }
  return { paramType, cases: casesOut };
}

function analyzeIndexedADT(
  catalog: Catalog,
  anttType: string,
  bendStr: string,
): { indexParams: { name: string; type: string; erased: boolean }[]; variants: VariantMeta[] } | null {
  if (!bendStr.includes("<")) return null;
  const base = typeRoot(bendStr);
  const tArgs = typeArgs(bendStr);
  const key = catalog.byName.get(base);
  if (!key) return null;
  const decl = catalog.source.book.tlds[key];
  if (!decl || decl.$ !== "ADT") return null;
  const sig = catalog.source.signature(decl.T);
  if (sig.params.length !== tArgs.length) return null;
  const indexParams: { name: string; type: string; erased: boolean }[] = [];
  for (let i = 0; i < tArgs.length; i++) {
    if (/^[a-z]\w*$/.test(tArgs[i]!)) {
      indexParams.push({ name: tArgs[i]!, type: normBendType(sig.params[i]!.type), erased: sig.params[i]!.erased });
    }
  }
  if (!indexParams.length) return null;
  let bendVariants;
  try { bendVariants = catalog.variants(bendStr, anttType); } catch { return null; }
  const schema = catalog.data.get(anttType)!;
  const variants: VariantMeta[] = [];
  for (const v of bendVariants) {
    const liveAnTTs = schema.get(v.tag);
    if (!liveAnTTs) return null;
    const liveBends: string[] = [];
    for (const f of v.fields) {
      if (f.erased || f.proof) continue;
      liveBends.push(normBendType(f.type));
    }
    variants.push({ antt: v.tag, bend: v.key, liveFieldAnTTs: liveAnTTs, liveFieldBends: liveBends, allFields: v.fields });
  }
  return { indexParams, variants };
}

// ---------------------------------------------------------------------------
// 8. Guard synthesis & proof emitter (supports all datatypes & fits_u64).
// ---------------------------------------------------------------------------

function renderGuardPat(
  p: Tree,
  code: string,
  ctorByAnTT: Map<string, CtorEntry>,
  typeByCode: Map<string, ExtTypeInfo>,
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
  if (p.k === "Nm") return p.s === vName ? [rep, true] : [p, false];
  if (p.k === "Ap") {
    const [nf, hf] = replaceVarInPat(p.f, vName, rep);
    if (hf) return [{ k: "Ap", f: nf, x: p.x }, true];
    const [nx, hx] = replaceVarInPat(p.x, vName, rep);
    return [{ k: "Ap", f: p.f, x: nx }, hx];
  }
  return [p, false];
}

function renderGuardExpr(
  t: Tree,
  varTypes: Map<string, string>,
  letSubst: Map<string, string>,
  ctorByAnTT: Map<string, CtorEntry>,
  typeByCode: Map<string, ExtTypeInfo>,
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
      if (guardSet.has(t.s)) return `fits_${t.s}()`;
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
          if (v === "_") lamParts.push("_");
          else {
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

function emitGuardDefAndProof(
  g: GuardEntry,
  typeByCode: Map<string, ExtTypeInfo>,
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
    for (const br of branches) defLines.push(`    case ${br.pats.join(" ")}:\n      ${br.bodyCode}`);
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
        if (scope.some((v) => v.bend === bendName)) return emitArmMatch(bendName, node.arms, scope, letSubst, envItems);
      }
      return proveComputedEl(node.x, null, node.arms, scope, letSubst, envItems);
    }
    throw new FallbackReason(`complex elim inside guard ${g.antt}`);
  };

  const emitArmMatch = (
    scrutBend: string,
    armList: { c: string; vs: string[]; body: Tree }[],
    scope: ScopeVar[],
    letSubst: Map<string, string>,
    envItems: string[],
  ): string => {
    const cLines = armList.map((a) => {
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
    return `match ${scrutBend}:\n${cLines.join("\n")}`;
  };

  const proveComputedEl = (
    scrutTree: Tree,
    letVar: string | null,
    armList: { c: string; vs: string[]; body: Tree }[],
    scope: ScopeVar[],
    letSubst: Map<string, string>,
    envItems: string[],
  ): string => {
    if (hasEl(scrutTree)) throw new FallbackReason(`nested elim in scrutinee of guard ${g.antt}`);
    const firstCtor = armList[0] && ctorByAnTT.get(armList[0].c);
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
    const rhsEl = renderGuardExpr({ k: "El", x: { k: "Nm", s: gsVar }, arms: armList }, helperVTypes, helperSubst, ctorByAnTT, typeByCode, fnCallMap, guardSet);
    const pParams = helperScope.map((v) => `+${v.bend}: ${v.elType}`).join(", ");
    const pLhs = `eval_m(${renderArmsAst(armList)}, [${helperEnv.join(", ")}], EvArms{open(${sWrap})})`;
    const pRhs = `Ok{Boo{}, ${rhsEl}}`;
    const body = emitArmMatch(gsVar, armList, helperScope, helperSubst, helperEnv);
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

function emitUnusedBranchGuardRejects(
  model: CrateModel,
  specFile: SpecFileAst,
): string[] {
  const defsByName = new Map<string, DefAst>();
  for (const it of specFile.items) {
    if (it.k === "IDef") defsByName.set(it.d.name, it.d);
    else if (it.k === "IMutDef") for (const d of it.ds) defsByName.set(d.name, d);
  }
  const out: string[] = [];
  for (const g of model.guards) {
    if (g.target.startsWith("start_") || g.target.startsWith("apply_")) continue;
    const targetDef = defsByName.get(g.target);
    if (!targetDef || targetDef.eqs.length !== 1) continue;
    const lhsArgs: Tree[] = [];
    let cur: Tree = targetDef.eqs[0]!.l;
    while (cur.k === "Ap" || cur.k === "Pa") {
      if (cur.k === "Pa") cur = cur.t;
      else { lhsArgs.unshift(cur.x); cur = cur.f; }
    }
    if (lhsArgs.length !== g.argCodes.length || lhsArgs.length === 0) continue;
    const paramNames: string[] = [];
    let allSimple = true;
    for (const a of lhsArgs) {
      let x = a;
      while (x.k === "Pa") x = x.t;
      if (x.k !== "Nm") { allSimple = false; break; }
      paramNames.push(x.s);
    }
    if (!allSimple) continue;

    type PatTerm =
      | { k: "var"; name: string; code: string }
      | { k: "bool"; val: boolean }
      | { k: "ctor"; elCtor: string; args: PatTerm[] };

    const initEnv = new Map<string, PatTerm>();
    const initVarCodes = new Map<string, string>();
    for (let i = 0; i < paramNames.length; i++) {
      initEnv.set(paramNames[i]!, { k: "var", name: paramNames[i]!, code: g.argCodes[i]! });
      initVarCodes.set(paramNames[i]!, g.argCodes[i]!);
    }

    const resolvePat = (p: PatTerm, env: Map<string, PatTerm>): PatTerm => {
      if (p.k === "var") {
        const next = env.get(p.name);
        if (next && !(next.k === "var" && next.name === p.name)) return resolvePat(next, env);
        return p;
      }
      if (p.k === "bool") return p;
      return { k: "ctor", elCtor: p.elCtor, args: p.args.map((a) => resolvePat(a, env)) };
    };

    const rejected: PatTerm[][] = [];
    const seenKeys = new Set<string>();
    let freshIdx = 0;

    const walk = (t: Tree, env: Map<string, PatTerm>, varCodes: Map<string, string>) => {
      switch (t.k) {
        case "Pa": walk(t.t, env, varCodes); break;
        case "Ap":
        case "ApNl":
          walk(t.f, env, varCodes);
          walk(t.x, env, varCodes);
          break;
        case "Op":
          walk(t.x, env, varCodes);
          walk(t.y, env, varCodes);
          break;
        case "Le":
          walk(t.x, env, varCodes);
          walk(t.t, env, varCodes);
          break;
        case "El": {
          let sc: Tree = t.x;
          while (sc.k === "Pa") sc = sc.t;
          if (sc.k !== "Nm" || !varCodes.has(sc.s)) break;
          const vName = sc.s;
          const vCode = varCodes.get(vName)!;
          for (const arm of t.arms) {
            if (vCode === "Boo" && (arm.c === "true" || arm.c === "false")) {
              const subEnv = new Map(env);
              subEnv.set(vName, { k: "bool", val: arm.c === "true" });
              walk(arm.body, subEnv, varCodes);
              continue;
            }
            const ce = model.ctorByAnTT.get(arm.c);
            if (!ce || ce.args.length !== arm.vs.length) continue;
            const hasUnused = arm.vs.some((v) => /^b2r_unused\d*$/.test(v));
            const subEnv = new Map(env);
            const subCodes = new Map(varCodes);
            const fieldTerms: PatTerm[] = [];
            for (let j = 0; j < arm.vs.length; j++) {
              const rawV = arm.vs[j]!;
              const fc = ce.args[j]!;
              const fName = /^b2r_unused\d*$/.test(rawV) ? `u_${freshIdx++}` : rawV;
              const ft: PatTerm = { k: "var", name: fName, code: fc };
              fieldTerms.push(ft);
              subEnv.set(fName, ft);
              subCodes.set(fName, fc);
            }
            subEnv.set(vName, { k: "ctor", elCtor: ce.elCtor, args: fieldTerms });
            if (hasUnused) {
              const rootPats = paramNames.map((pn, i) =>
                resolvePat({ k: "var", name: pn, code: g.argCodes[i]! }, subEnv),
              );
              const key = JSON.stringify(rootPats);
              if (!seenKeys.has(key)) {
                seenKeys.add(key);
                rejected.push(rootPats);
              }
            } else {
              walk(arm.body, subEnv, subCodes);
            }
          }
          break;
        }
        default:
          break;
      }
    };

    walk(targetDef.eqs[0]!.r, initEnv, initVarCodes);
    if (!rejected.length) continue;

    for (let idx = 0; idx < rejected.length; idx++) {
      const pats = rejected[idx]!;
      const freeVars: { name: string; elType: string }[] = [];
      const renameMap = new Map<string, string>();
      const renderClean = (p: PatTerm): string => {
        if (p.k === "bool") return p.val ? "True{}" : "False{}";
        if (p.k === "var") {
          let rn = renameMap.get(p.name);
          if (!rn) {
            rn = `v${freeVars.length}`;
            renameMap.set(p.name, rn);
            const ti = model.typeByCode.get(p.code)!;
            freeVars.push({ name: rn, elType: ti.elType });
          }
          return rn;
        }
        return `${p.elCtor}{${p.args.map(renderClean).join(", ")}}`;
      };
      const valArgs = pats.map((p, i) => `Ok{${g.argCodes[i]!}{}, ${renderClean(p)}}`);
      const revVals = [...valArgs].reverse().join(", ");
      const binders = freeVars.map((fv) => `  for ${fv.name}: ${fv.elType}\n`).join("");
      const pList = freeVars.map((fv) => fv.name).join(", ");
      out.push(
        `law guard_${g.antt}_rejects_${idx}:\n${binders}  {run(d_${g.antt}(), ${quote(g.antt)}, [${revVals}]) == Ok{Boo{}, False{}} : Val}\ndef guard_${g.antt}_rejects_${idx}(${pList}):\n  {==}\n`,
      );
    }
  }
  return out;
}

// ---------------------------------------------------------------------------
// 9. Encoding / Decoding expression helpers.
// ---------------------------------------------------------------------------

function encFor(bendType: string, anttType: string, typeByAnTT: Map<string, ExtTypeInfo>): string | null {
  if (bendType === "U32") return "U32.to_nat";
  if (bendType === "Char") return "char_to_nat";
  return typeByAnTT.get(anttType)?.encName ?? null;
}

function decFor(bendType: string, anttType: string, typeByAnTT: Map<string, ExtTypeInfo>): string | null {
  if (bendType === "U32") return "U32.from_nat";
  if (bendType === "Char") return "char_from_nat";
  return typeByAnTT.get(anttType)?.decName ?? null;
}

function decEncFor(bendType: string, anttType: string, typeByAnTT: Map<string, ExtTypeInfo>): string | null {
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

// ---------------------------------------------------------------------------
// 10. Untrusted Hint Reader: synthesize Bend expressions for After*, Frames*,
//     Fn*, IO*, and program function equations.
// ---------------------------------------------------------------------------

/**
 * Inspect whether a `resume_After*` definition pattern-matches (`elim` or constructor pattern)
 * on its `b2r_answer` (second parameter).
 */
function resumeDestructuresAnswer(def: DefAst): boolean {
  for (const eq of def.eqs) {
    const pats = unwindLhs(eq.l);
    const ansPat = pats[1] ? peelPa(pats[1]) : null;
    if (!ansPat) continue;
    if (ansPat.k !== "Nm") return true; // constructor pattern on answer
    const ansVar = ansPat.s;
    if (ansVar === "_") continue;
    // Check if `ansVar` is an `elim` scrutinee anywhere in `eq.r`
    const checkTree = (t: Tree): boolean => {
      switch (t.k) {
        case "Pa": return checkTree(t.t);
        case "Ap": case "ApNl": return checkTree(t.f) || checkTree(t.x);
        case "Op": return checkTree(t.x) || checkTree(t.y);
        case "Le": return checkTree(t.x) || checkTree(t.t);
        case "El": {
          const sx = peelPa(t.x);
          if (sx.k === "Nm" && sx.s === ansVar) return true;
          return checkTree(t.x) || t.arms.some((a) => checkTree(a.body));
        }
        default: return false;
      }
    };
    if (checkTree(eq.r)) return true;
  }
  return false;
}

/**
 * Discover Bend equations in-memory using checker's Reader (untrusted hints; Bend checks everything!).
 */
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
    // Parse `{LHS == RHS : TYPE}` respecting balanced braces/parens (so `{m == 1n+n : Nat}` in TYPE isn't split!)
    let cm: [string, string, string] | null = null;
    if (claimLine.startsWith("{") && claimLine.endsWith("}")) {
      const inner = claimLine.slice(1, -1);
      let depth = 0;
      let eqIdx = -1;
      let colIdx = -1;
      for (let i = 0; i < inner.length; i++) {
        const ch = inner[i]!;
        if ("({[".includes(ch)) depth++;
        else if (")}]".includes(ch)) depth--;
        else if (depth === 0) {
          if (eqIdx < 0 && inner.startsWith(" == ", i)) eqIdx = i;
          else if (eqIdx >= 0 && inner.startsWith(" : ", i)) { colIdx = i; break; }
        }
      }
      if (eqIdx > 0 && colIdx > eqIdx) {
        cm = [inner.slice(0, eqIdx), inner.slice(eqIdx + 4, colIdx), inner.slice(colIdx + 3)];
      }
    }
    if (!cm) {
      if (claimLine === "{True{} == False{} : Bool}") {
        out.push({
          law, anttName, suffix, variables: binders.map((b) => b.name), binders,
          callee: "", patterns: [], right: "EmptyNever", left: "", resultType: "Empty", body, rawText: trimmed,
        });
      }
      continue;
    }
    const [leftExpr, right, resultType] = cm;
    let callee = "";
    let patterns: string[] = [];
    const openIdx = leftExpr!.indexOf("(");
    if (openIdx > 0 && /^[A-Za-z0-9_.]+$/.test(leftExpr!.slice(0, openIdx))) {
      let depth = 0;
      let closeIdx = -1;
      for (let j = openIdx; j < leftExpr!.length; j++) {
        if (leftExpr![j] === "(") depth++;
        else if (leftExpr![j] === ")") {
          depth--;
          if (depth === 0) { closeIdx = j; break; }
        }
      }
      if (closeIdx > openIdx) {
        callee = leftExpr!.slice(0, openIdx);
        const rawArgs = leftExpr!.slice(openIdx + 1, closeIdx).trim();
        patterns = rawArgs ? splitCommas(rawArgs) : [];
      }
    }
    out.push({
      law, anttName, suffix, variables: binders.map((b) => b.name), binders,
      callee, patterns, right: right!, left: leftExpr!, resultType: resultType!, body, rawText: trimmed,
    });
  }
  return out;
}

function discoverDirect(c: Catalog, goal: ReturnType<typeof obligation>, row: Clause, name: string, used: Set<string>, depth = 0): string {
  if (depth > 48) reject("continuation expansion limit");
  if (/\.then(?: |$)/.test(c.generated.get(row.body.head) ?? "")) {
    const def = c.specs.defs.get(row.body.head) ?? reject("missing continuation");
    const body = select(c, def, row.body.args, used);
    if (body.head === "elim") {
      used.add(def.name);
      return discoverDirect(c, goal, { ...row, body }, name, used, depth + 1);
    }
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
          for (const h of reader.used) used.add(h);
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
              used,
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
  let request: Reader["request"];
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
    if (!err) {
      for (const h of reader.used) used.add(h);
      return text;
    }
    if (!n && reader.request?.text === rhs) request = reader.request;
    if (!n) why = err;
  }
  if (failure) throw failure;
  if (request) {
    const { call, result, fresh, answer, next, used: reqUsed } = request;
    for (const h of reqUsed) used.add(h);
    if (!result) {
      const scope = new Map(goal.scope);
      scope.set(fresh, { text: `(${call})`, type: answer, inline: true });
      return discoverDirect(c, { ...goal, scope }, { patterns: [], body: next }, `${name}_value`, used, depth + 1);
    }
    const left = c.source.continuation(goal.law(name, "0n"), fresh);
    if (left) {
      const link = goal.law(name, `${call}(${result}, ${fresh} => ${left})`);
      if (!c.source.tryLaw(link)) {
        const scope = new Map(goal.scope);
        scope.set(fresh, { text: fresh, type: answer });
        const reply = discoverDirect(
          c,
          { ...goal, scope, law: (n, rhs, lhs = left, env = scope) => goal.law(n, rhs, lhs, env) },
          { patterns: [], body: next },
          `${name}_reply`,
          used,
          depth + 1,
        );
        return `${link}\n${reply}`;
      }
    }
  }
  return reject(`Bend rejected ${name}: ${why}`);
}

function discoverFnLaws(c: Catalog, name: string, fn: CatalogFn, used: Set<string>): BackLaw[] {
  const blocks: string[] = [];
  let n = 0;
  for (const clause of fn.def.clauses) {
    const parts = cases(c, clause);
    for (const row of parts) {
      const goal = possible(() => obligation(c, fn, row));
      if (!goal) continue;
      const lawName = `back_${name}_${++n}`;
      try {
        blocks.push(discoverDirect(c, goal, row, lawName, used));
      } catch (err) {
        const tbl = table(c, goal, row.body, lawName);
        if (!tbl) throw err;
        for (const h of tbl.used) used.add(h);
        blocks.push(tbl.text);
      }
    }
  }
  return parseEmittedLaws(blocks.join("\n"), name);
}

// ---------------------------------------------------------------------------
// 11. Build Extended Table & Analyze Crates
// ---------------------------------------------------------------------------

interface CrateModel {
  types: ExtTypeInfo[];
  typeByAnTT: Map<string, ExtTypeInfo>;
  typeByCode: Map<string, ExtTypeInfo>;
  ctors: CtorEntry[];
  ctorByAnTT: Map<string, CtorEntry>;
  fns: FnEntry[];
  fnByAnTT: Map<string, FnEntry>;
  lits: LitEntry[];
  sizes: SizeEntry[];
  guards: GuardEntry[];
  hides: HideEntry[];
  thenHelpers: ThenHelperEntry[];
  steps: Map<string, StepMeta>;
  afters: Map<string, AfterMeta>;
  frames: Map<string, FramesMeta>;
  closures: Map<string, ClosureMeta>;
  defsByName: Map<string, DefAst>;
  usesF32Pass: boolean;
  usesU32OrChar: boolean;
  hasHidden: boolean;
}

function inferArrowOrIOBendType(
  catalog: Catalog,
  anttType: string,
  def: DefAst | undefined,
  typeByAnTT: Map<string, ExtTypeInfo>,
): { bend: string; isIO: boolean; argAnTTs: string[]; argBends: string[]; retAnTT: string; retBend: string; stepAnTT: string | null } | null {
  const existing = catalog.byTarget.get(anttType);
  if (existing) {
    const norm = normBendType(existing);
    const ioAns = io(norm);
    if (ioAns) {
      const stepAnTT = def?.sig.at(-1) ?? null;
      const retAnTT = stepAnTT && catalog.isStep(stepAnTT)
        ? ([...catalog.data.get(stepAnTT)!.values()][0]?.[0] ?? "")
        : "";
      return { bend: norm, isIO: true, argAnTTs: [], argBends: [], retAnTT, retBend: normBendType(ioAns), stepAnTT };
    }
    if (norm.startsWith("@") || norm.includes("->")) {
      const { inputs, result } = arrow(catalog.normalize(norm, []));
      const stepAnTT = def && catalog.isStep(def.sig.at(-1)!) ? def.sig.at(-1)! : null;
      const argAnTTs = def ? def.sig.slice(1, -1) : [];
      const retAnTT = stepAnTT
        ? ([...catalog.data.get(stepAnTT)!.values()][0]?.[0] ?? "")
        : (def?.sig.at(-1) ?? "");
      return {
        bend: norm,
        isIO: false,
        argAnTTs,
        argBends: inputs.map(normBendType),
        retAnTT,
        retBend: normBendType(result),
        stepAnTT,
      };
    }
  }
  // Try inferring from def signature (e.g. `apply_FnNatToNat : FnNatToNat → ℕ → ℕ` or `start_IOUnit : IOUnit → StepUnit`)
  if (def) {
    const lastSig = def.sig.at(-1)!;
    const stepAnTT = catalog.isStep(lastSig) ? lastSig : null;
    if (def.name.startsWith("start_") && stepAnTT) {
      const retAnTT = [...catalog.data.get(stepAnTT)!.values()][0]?.[0] ?? "";
      const retBend = retAnTT === "ℕ" ? "Nat" : retAnTT === "Bool" ? "Bool"
        : typeByAnTT.get(retAnTT)?.bend ?? catalog.byTarget.get(retAnTT);
      if (retBend) {
        return {
          bend: `IO(${normBendType(retBend)})`,
          isIO: true,
          argAnTTs: [],
          argBends: [],
          retAnTT,
          retBend: normBendType(retBend),
          stepAnTT,
        };
      }
    }
    if (def.name.startsWith("apply_")) {
      const argAnTTs = def.sig.slice(1, -1);
      const argBends = argAnTTs.map((a) =>
        a === "ℕ" ? "Nat" : a === "Bool" ? "Bool" : typeByAnTT.get(a)?.bend ?? catalog.byTarget.get(a) ?? "",
      );
      const retAnTT = stepAnTT ? ([...catalog.data.get(stepAnTT)!.values()][0]?.[0] ?? "") : lastSig;
      const retBend = retAnTT === "ℕ" ? "Nat" : retAnTT === "Bool" ? "Bool"
        : typeByAnTT.get(retAnTT)?.bend ?? catalog.byTarget.get(retAnTT) ?? "";
      if (argBends.every(Boolean) && retBend) {
        const arrowStr = argBends.map((a) => `@_:${a}`).join(" -> ") + ` -> ${retBend}`;
        return { bend: arrowStr, isIO: false, argAnTTs, argBends, retAnTT, retBend, stepAnTT };
      }
    }
  }
  return null;
}

function buildExtendedModel(catalog: Catalog, sf: SpecFileAst, calledNames: Set<string>): CrateModel {
  const allDefs = collectDefs(sf);
  const defsByName = new Map(allDefs.map((d) => [d.name, d]));

  // Reject mutual data cycles (Rose, Chain, Row with IMutData) cleanly if Bend cannot represent without mutual recursion.
  for (const it of sf.items) {
    if (it.k === "IMutData") {
      throw new FallbackReason(`mutually recursive datatypes (${it.ds.map((d) => d.name).join(", ")})`);
    }
  }

  // Reject F32 arithmetic or Word(n) or large numerals (> 40,000 in non-guards).
  for (const d of allDefs) {
    if (isStrHelperDef(d)) continue;
    if (catalog.specs.guards.has(d.name)) continue;
    for (const eq of d.eqs) {
      const big = findLargeNumeral(eq.r, 40_000n);
      if (big !== null) {
        throw new FallbackReason(
          big === "4294967296" || big === "4294967295"
            ? `U32 wrap arithmetic (${big} in ${d.name})`
            : `large numeral (${big} in ${d.name})`,
        );
      }
    }
    if (d.name.includes("f32") || d.name.startsWith("F32_")) {
      throw new FallbackReason(`F32 float helper (${d.name})`);
    }
    if (d.name.startsWith("U32_") && (d.name.includes("word") || d.name.includes("Word"))) {
      throw new FallbackReason(`Word helper (${d.name})`);
    }
    if (d.name.startsWith("b2r_any_")) {
      throw new FallbackReason(`any helper (${d.name})`);
    }
  }
  // Check if any def calls b2r_arith / b2r_bits / b2r_float / b2r_compare / b2r_convert
  for (const n of calledNames) {
    if (/^b2r_(?:arith|bits|float|compare|convert|integer|numbers|core)\./.test(n)) {
      throw new FallbackReason(`IEEE/integer runtime primitive (${n})`);
    }
  }

  // Ensure standard aliases are registered in byTarget.
  if (catalog.specs.data.has("Text") && !catalog.byTarget.has("Text")) {
    catalog.byTarget.set("Text", "String");
  }
  if (catalog.specs.data.has("Unit") && !catalog.byTarget.has("Unit")) {
    catalog.byTarget.set("Unit", "Unit");
  }
  if (catalog.specs.data.has("Empty") && !catalog.byTarget.has("Empty")) {
    catalog.byTarget.set("Empty", "Empty");
  }

  // Register Step* emitted types and After*/Frames* answer types by inspecting Step/resume definitions.
  for (const [anttType, schema] of catalog.data.entries()) {
    if (catalog.isStep(anttType)) {
      const [emitTag, emitFields] = [...schema.entries()][0] ?? [];
      if (emitTag?.startsWith("Emit") && emitFields?.length === 1) {
        const resAnTT = emitFields[0]!;
        if (resAnTT === "Unit" && !catalog.byTarget.has("Unit")) catalog.byTarget.set("Unit", "Unit");
        if (resAnTT === "Text" && !catalog.byTarget.has("Text")) catalog.byTarget.set("Text", "String");
      }
    }
  }

  // Discover nested datatype targets by walking known ADT variants.
  let discovered = true;
  while (discovered) {
    discovered = false;
    for (const [anttType, rawBend] of [...catalog.byTarget.entries()]) {
      const bend = normBendType(rawBend);
      if (bend.startsWith("Word(")) throw new FallbackReason(`Word(n) type in ${anttType}`);
      if (bend.startsWith("IO(")) {
        const inner = io(bend);
        if (inner) {
          const innerAnTT = label(inner);
          if (innerAnTT !== "ℕ" && innerAnTT !== "Bool" && !catalog.byTarget.has(innerAnTT) && catalog.specs.data.has(innerAnTT)) {
            catalog.byTarget.set(innerAnTT, normBendType(inner));
            discovered = true;
          }
        }
        continue;
      }
      if (bend.startsWith("@")) {
        const { inputs, result } = arrow(catalog.normalize(bend, []));
        for (const rawT of [...inputs, result]) {
          const tn = normBendType(rawT);
          if (tn.startsWith("{") || tn.startsWith("@")) continue;
          const innerIO = io(tn);
          for (const cand of innerIO ? [tn, normBendType(innerIO)] : [tn]) {
            const tAnTT = label(cand);
            if (tAnTT !== "ℕ" && tAnTT !== "Bool" && !catalog.byTarget.has(tAnTT) && catalog.specs.data.has(tAnTT)) {
              catalog.byTarget.set(tAnTT, cand);
              discovered = true;
            }
          }
        }
        continue;
      }
      if (bend.startsWith("IO.OP<") ||
          bend === "Empty" || bend.startsWith("&") || bend.startsWith("{") ||
          ["File", "Socket", "Listener", "Window", "Audio", "Hidden"].includes(bend) || bend.startsWith("Chan(")) {
        continue;
      }
      const base = typeRoot(bend);
      const key = catalog.byName.get(base);
      const adt = key ? catalog.source.book.tlds[key] : undefined;
      if (adt?.$ === "Def" && !["Pair", "Or", "Set"].includes(base)) {
        // If closed application like `K.T(K.Double{K.Double{K.Single{}}})` (p777), normalize it to concrete ADT!
        if (!/\([a-z]\w*\)/.test(bend)) {
          try {
            const normClosed = normBendType(catalog.normalize(bend, []));
            if (normClosed && normClosed !== bend) {
              catalog.byTarget.set(anttType, normClosed);
              discovered = true;
              continue;
            }
          } catch {}
        }
        // Dependent family like Pick(b) or T(b): inspect its cases!
        const fam = analyzeFamilyDef(catalog, anttType, bend);
        if (fam) {
          for (const fc of fam.cases) {
            if (fc.fieldAnTT !== "ℕ" && fc.fieldAnTT !== "Bool" && !catalog.byTarget.has(fc.fieldAnTT) && catalog.specs.data.has(fc.fieldAnTT)) {
              catalog.byTarget.set(fc.fieldAnTT, fc.fieldBend);
              discovered = true;
            }
          }
        }
        continue;
      }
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
      // Also discover from `Result<..., Pair(U32, String), ...>` and `Poll<...>` and `Maybe<...>` where `PairU32Text` uses `U32 & String`:
      for (const [candAnTT, candSchema] of catalog.data.entries()) {
        if (catalog.byTarget.has(candAnTT)) continue;
        if (candAnTT === "PairU32Text" && candSchema.has("TupleU32Text")) {
          catalog.byTarget.set("PairU32Text", "Pair(U32, String)");
          discovered = true;
        }
      }
    }
    // Also discover dependent sigma second components (`&c: Bool -> K.T(c)`):
    for (const [anttType, rawBend] of [...catalog.byTarget.entries()]) {
      const bend = normBendType(rawBend);
      const depM = /^&(\w+):\s*(.+?)\s*->\s*(.+)$/.exec(bend);
      if (depM && !depM[3]!.startsWith("{")) {
        const schema = catalog.data.get(anttType);
        const flds = schema ? [...schema.values()][0] : null;
        if (flds?.length === 2) {
          const sndAnTT = flds[1]!;
          if (sndAnTT !== "ℕ" && sndAnTT !== "Bool" && !catalog.byTarget.has(sndAnTT) && catalog.specs.data.has(sndAnTT)) {
            catalog.byTarget.set(sndAnTT, depM[3]!.trim());
            discovered = true;
          }
        }
      }
    }
    // Also discover types from IO effect actions inside Step*!
    for (const [anttType, schema] of catalog.data.entries()) {
      if (!catalog.isStep(anttType)) continue;
      const emitTag = [...schema.keys()][0]!;
      const resSuffix = emitTag.slice(4);
      for (const [ctorAnTT, flds] of schema.entries()) {
        if (ctorAnTT === emitTag || ctorAnTT.startsWith("Halt") || ctorAnTT.startsWith("Exit") ||
            ctorAnTT.startsWith("Continue") || ctorAnTT.startsWith("Call")) continue;
        const hint = catalog.effects.get(ctorAnTT);
        const effects = Object.entries(catalog.source.book.tlds).flatMap(([key, d]) => {
          if (d.$ !== "Def" || !d.i || (hint && key !== hint)) return [];
          const prefix = key.replace(/^K:/, "").split(/[.:/]/).map((p) => p.charAt(0).toUpperCase() + p.slice(1)).join("").replaceAll(/\W|_/g, "");
          return ctorAnTT.startsWith(prefix) ? [{ key, d, prefix }] : [];
        }).sort((a, b) => b.prefix.length - a.prefix.length);
        const eff = effects[0];
        if (!eff) continue;
        const sig = catalog.source.signature(eff.d.T);
        const fixed = new Map<string, string>();
        let suffix = ctorAnTT.slice(eff.prefix.length);
        const known = [...catalog.byTarget.values()];
        let ok = true;
        for (const p of sig.params.filter((p) => p.erased)) {
          const choices = [...known, ...catalog.byName.keys()].filter((t) => t && !t.startsWith("@") && suffix.startsWith(label(t)));
          for (const a of ["Nat", "U32", "Bool", "String", "Unit", ...known]) {
            if (!a || a.startsWith("@")) continue;
            for (const t of [`Result<&1, &1, ${a}, Unit>`, `Maybe<&1, ${a}>`, `Maybe<&2, ${a}>`]) {
              if (suffix.startsWith(label(t))) choices.unshift(t);
            }
          }
          const ch = choices.sort((a, b) => label(b).length - label(a).length)[0];
          if (!ch) { ok = false; break; }
          fixed.set(p.name, normBendType(ch));
          suffix = suffix.slice(label(ch).length);
        }
        if (!ok || !new RegExp(`^${resSuffix}\\d*$`).test(suffix)) continue;
        const specialized = specialize(sig, fixed);
        const liveBends = specialized.params.filter((p) => !p.erased && !p.proof).map((p) => normBendType(p.type));
        for (let i = 0; i < liveBends.length; i++) {
          const ft = flds[i];
          if (ft && ft !== "ℕ" && ft !== "Bool" && !catalog.byTarget.has(ft) && catalog.specs.data.has(ft)) {
            catalog.byTarget.set(ft, liveBends[i]!);
            discovered = true;
          }
        }
        const ansBend = io(specialized.result);
        const afterAnTT = flds.at(-1);
        if (ansBend && afterAnTT) {
          const resumeName = [...catalog.generated.entries()].find(([k, v]) => v.startsWith("resume.") && catalog.specs.defs.get(k)?.types[0] === afterAnTT)?.[0];
          const resumeDef = resumeName ? defsByName.get(resumeName) : undefined;
          const ansAnTT = resumeDef?.sig[1];
          if (ansAnTT && ansAnTT !== "ℕ" && ansAnTT !== "Bool" && !catalog.byTarget.has(ansAnTT) && catalog.specs.data.has(ansAnTT)) {
            catalog.byTarget.set(ansAnTT, normBendType(ansBend));
            discovered = true;
          }
        }
      }
    }
  }

  // Classify every `pub data` in `specs/Lib.antt`.
  const usesF32Pass = sf.imports.some((im) => im.k === "ImpUse" && im.alias === "b2r_float");

  const numInfo: ExtTypeInfo = {
    code: "Num", antt: "ℕ", bend: "Nat", elType: "Nat", kind: "prim",
    mirrored: false, isData: true, isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: [],
    encName: null, decName: null, decEncName: null, canReify: false, variants: [],
    indexParams: [], familyParamType: null, familyCases: [], depSigmaKind: null, depSigmaExtra: null,
  };
  const booInfo: ExtTypeInfo = {
    code: "Boo", antt: "Bool", bend: "Bool", elType: "Bool", kind: "prim",
    mirrored: false, isData: true, isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: [],
    encName: null, decName: null, decEncName: null, canReify: false, variants: [],
    indexParams: [], familyParamType: null, familyCases: [], depSigmaKind: null, depSigmaExtra: null,
  };
  const types: ExtTypeInfo[] = [numInfo, booInfo];
  const typeByAnTT = new Map<string, ExtTypeInfo>([["ℕ", numInfo], ["Bool", booInfo]]);

  if (usesF32Pass) {
    const f32Info: ExtTypeInfo = {
      code: "F32T", antt: "b2r_float.Float", bend: "F32", elType: "F32", kind: "prim",
      mirrored: false, isData: true, isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: [],
      encName: null, decName: null, decEncName: null, canReify: false, variants: [],
      indexParams: [], familyParamType: null, familyCases: [], depSigmaKind: null, depSigmaExtra: null,
    };
    types.push(f32Info);
    typeByAnTT.set("b2r_float.Float", f32Info);
  }

  const specTypes = [...catalog.specs.data.keys()].filter((t) => t !== "Bool" && t !== "ℕ");
  // Dependency-order specTypes so mirrors can reference earlier mirrors.
  const depMap = new Map<string, Set<string>>();
  for (const t of specTypes) {
    const deps = new Set<string>();
    for (const flds of catalog.data.get(t)!.values()) {
      for (const f of flds) if (f !== t && f !== "ℕ" && f !== "Bool" && f !== "b2r_float.Float") deps.add(f);
    }
    depMap.set(t, deps);
  }
  const ordered: string[] = [];
  const visiting = new Set<string>();
  const visited = new Set<string>();
  const visitType = (t: string) => {
    if (visited.has(t)) return;
    if (visiting.has(t)) throw new FallbackReason(`cyclic datatype dependency (${t})`);
    visiting.add(t);
    for (const d of depMap.get(t) ?? []) if (depMap.has(d)) visitType(d);
    visiting.delete(t);
    visited.add(t);
    ordered.push(t);
  };
  for (const t of specTypes) visitType(t);

  // Map dispatch defs for Fn* and IO* (`apply_*`, `start_*`).
  const dispatchByType = new Map<string, DefAst>();
  for (const [genName, origin] of catalog.generated.entries()) {
    if (origin.startsWith("apply.") || origin.startsWith("start.")) {
      const def = defsByName.get(genName);
      if (def) dispatchByType.set(def.sig[0]!, def);
    }
  }

  // Classify each ordered specType.
  for (const anttType of ordered) {
    const schema = catalog.data.get(anttType)!;
    const code = "T_" + anttType;
    const allCtorTags = [...schema.keys()];
    const handleCtor = schema.has(`${anttType}Handle`) ? `${anttType}Handle` : null;
    const localCtors = allCtorTags.filter((c) => c !== handleCtor);

    if (anttType === "Word") throw new FallbackReason("Word(n) datatype");

    // 1. Step*
    if (catalog.isStep(anttType)) {
      const emitFields = [...schema.values()][0] ?? [];
      const resAnTT = emitFields[0] ?? "Unit";
      const resBend = resAnTT === "ℕ" ? "Nat" : resAnTT === "Bool" ? "Bool"
        : typeByAnTT.get(resAnTT)?.bend ?? catalog.byTarget.get(resAnTT) ?? "Unit";
      const info: ExtTypeInfo = {
        code, antt: anttType, bend: `IO.OP<${resBend}>`, elType: "M_" + anttType, kind: "step",
        mirrored: true, isData: false, isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: allCtorTags,
        encName: null, decName: null, decEncName: null, canReify: false, variants: [],
        indexParams: [], familyParamType: null, familyCases: [], depSigmaKind: null, depSigmaExtra: null,
      };
      types.push(info);
      typeByAnTT.set(anttType, info);
      continue;
    }

    // 2. After*
    if (anttType.startsWith("After") && [...catalog.generated.entries()].some(([k, v]) => v.startsWith("resume.") && defsByName.get(k)?.sig[0] === anttType)) {
      const info: ExtTypeInfo = {
        code, antt: anttType, bend: "Unit", elType: "M_" + anttType, kind: "after",
        mirrored: true, isData: true, isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: allCtorTags,
        encName: null, decName: null, decEncName: null, canReify: false, variants: [],
        indexParams: [], familyParamType: null, familyCases: [], depSigmaKind: null, depSigmaExtra: null,
      };
      types.push(info);
      typeByAnTT.set(anttType, info);
      continue;
    }

    // 3. Frames*
    if (anttType.startsWith("Frames") && [...catalog.generated.entries()].some(([k, v]) => v.startsWith("resume.") && defsByName.get(k)?.sig[0] === anttType)) {
      const info: ExtTypeInfo = {
        code, antt: anttType, bend: "Unit", elType: "M_" + anttType, kind: "frames",
        mirrored: true, isData: true, isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: allCtorTags,
        encName: null, decName: null, decEncName: null, canReify: false, variants: [],
        indexParams: [], familyParamType: null, familyCases: [], depSigmaKind: null, depSigmaExtra: null,
      };
      types.push(info);
      typeByAnTT.set(anttType, info);
      continue;
    }

    // 4. Resource handles (File, Socket, Listener, Window, Audio, Chan*, Hidden)
    if (isResourceHandleName(anttType, schema)) {
      const bend = resolveHandleBendType(catalog, anttType);
      const isDataH = isDataResourceHandle(anttType);
      const info: ExtTypeInfo = {
        code, antt: anttType, bend, elType: "M_" + anttType, kind: "handle",
        mirrored: true, isData: isDataH, isDataHandle: isDataH, hasHandleCtor: true, handleCtorAnTT: handleCtor, localCtors,
        encName: null, decName: null, decEncName: null, canReify: false, variants: [],
        indexParams: [], familyParamType: null, familyCases: [], depSigmaKind: null, depSigmaExtra: null,
      };
      types.push(info);
      typeByAnTT.set(anttType, info);
      continue;
    }

    // 5. Fn* or IO* (closure / stored IO / callback handle)
    const rawTarget = catalog.byTarget.get(anttType);
    const normTarget = rawTarget ? normBendType(rawTarget) : "";
    const dispDef = dispatchByType.get(anttType);
    const isFnOrIO =
      dispDef !== undefined ||
      /^Fn\w*To/.test(anttType) ||
      (anttType.startsWith("IO") && (handleCtor !== null || io(normTarget) !== undefined)) ||
      (normTarget.startsWith("@") || io(normTarget) !== undefined);
    if (isFnOrIO) {
      const inferred = inferArrowOrIOBendType(catalog, anttType, dispDef, typeByAnTT);
      if (!inferred) throw new FallbackReason(`cannot infer arrow/IO type for ${anttType}`);
      const info: ExtTypeInfo = {
        code, antt: anttType, bend: inferred.bend, elType: "M_" + anttType, kind: inferred.isIO ? "io" : "fn",
        mirrored: true, isData: false, isDataHandle: false, hasHandleCtor: handleCtor !== null, handleCtorAnTT: handleCtor, localCtors,
        encName: null, decName: null, decEncName: null, canReify: false, variants: [],
        indexParams: [], familyParamType: null, familyCases: [], depSigmaKind: null, depSigmaExtra: null,
      };
      types.push(info);
      typeByAnTT.set(anttType, info);
      continue;
    }

    if (!rawTarget) throw new FallbackReason(`unregistered spec datatype (${anttType})`);
    if (normTarget.startsWith("Word(")) throw new FallbackReason(`Word(n) datatype (${anttType})`);

    // 6. Empty
    const base = typeRoot(normTarget);
    const key = catalog.byName.get(base);
    const adt = key ? catalog.source.book.tlds[key] : undefined;
    if (normTarget === "Empty" || (adt?.$ === "ADT" && adt.c.length === 0)) {
      const info: ExtTypeInfo = {
        code, antt: anttType, bend: normTarget, elType: "M_" + anttType, kind: "empty",
        mirrored: true, isData: isBendData(catalog, normTarget), isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: allCtorTags,
        encName: "enc_" + anttType, decName: null, decEncName: null, canReify: false, variants: [],
        indexParams: [], familyParamType: null, familyCases: [], depSigmaKind: null, depSigmaExtra: null,
      };
      types.push(info);
      typeByAnTT.set(anttType, info);
      continue;
    }

    // 7. Dependent Sigma / Exists (`&m: Nat -> {m == n : Nat}` or `&c: Bool -> K.T(c)`)
    const depM = /^&(\w+):\s*(.+?)\s*->\s*(.+)$/.exec(normTarget);
    if (depM) {
      const [, vName, fstRaw, sndRaw] = depM;
      const fstType = normBendType(fstRaw!);
      const sndType = normBendType(sndRaw!);
      if (vName === "_" && !sndType.startsWith("{")) {
        // Non-dependent Pair(A, B) -> fall through to standard ADT below
      } else if (sndType.startsWith("{")) {
        // Proof-erased dependent sigma (`PairNatEqProof`)
        const [ctorAnTT, flds] = [...schema.entries()][0]!;
        if (flds.length !== 1) throw new FallbackReason(`unexpected proof-erased sigma ${anttType}`);
        const info: ExtTypeInfo = {
          code, antt: anttType, bend: normTarget, elType: "M_" + anttType, kind: "dep_sigma",
          mirrored: true, isData: false, isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: allCtorTags,
          encName: "enc_" + anttType, decName: null, decEncName: null, canReify: false,
          variants: [{
            antt: ctorAnTT, bend: "Tuple", liveFieldAnTTs: flds, liveFieldBends: [fstType],
            allFields: [
              { name: vName!, type: fstType, erased: false, proof: false },
              { name: "_proof", type: sndType, erased: false, proof: true },
            ],
          }],
          indexParams: [], familyParamType: null, familyCases: [],
          depSigmaKind: "proof_erased",
          depSigmaExtra: { ctorAnTT, ctorBend: "Tuple", valType: fstType, valAnTT: flds[0]! },
        };
        types.push(info);
        typeByAnTT.set(anttType, info);
        continue;
      } else {
        // Dependent pair `&c: Bool -> K.T(c)` (`PairBoolT`)
        const [ctorAnTT, flds] = [...schema.entries()][0]!;
        const famM = /^([A-Za-z0-9_.]+)\((\w+)\)$/.exec(sndType);
        if (!famM || famM[2] !== vName || flds.length !== 2) {
          throw new FallbackReason(`unsupported dependent sigma ${anttType} (${normTarget})`);
        }
        const famTi = typeByAnTT.get(flds[1]!);
        if (!famTi || famTi.kind !== "family") {
          throw new FallbackReason(`dependent sigma ${anttType} references non-family ${flds[1]}`);
        }
        const info: ExtTypeInfo = {
          code, antt: anttType, bend: normTarget, elType: "M_" + anttType, kind: "dep_sigma",
          mirrored: true, isData: false, isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: allCtorTags,
          encName: "enc_" + anttType, decName: null, decEncName: null, canReify: false,
          variants: [{
            antt: ctorAnTT, bend: "Tuple", liveFieldAnTTs: flds, liveFieldBends: [fstType, sndType],
            allFields: [
              { name: vName!, type: fstType, erased: false, proof: false },
              { name: "snd", type: sndType, erased: false, proof: false },
            ],
          }],
          indexParams: [], familyParamType: null, familyCases: [],
          depSigmaKind: "family_pair",
          depSigmaExtra: {
            ctorAnTT, ctorBend: "Tuple", fstType, fstAnTT: flds[0]!,
            familyAnTT: flds[1]!, familyBendName: famM[1]!,
          },
        };
        types.push(info);
        typeByAnTT.set(anttType, info);
        continue;
      }
    }

    // 8. Dependent Type Family (`def Pick(b: Bool) -> Type`, `def T(b: Bool) -> Data`)
    if (adt?.$ === "Def" && !["Pair", "Or", "Set"].includes(base)) {
      const fam = analyzeFamilyDef(catalog, anttType, normTarget);
      if (!fam) throw new FallbackReason(`unsupported dependent family ${anttType} (${normTarget})`);
      const info: ExtTypeInfo = {
        code, antt: anttType, bend: normTarget, elType: "M_" + anttType, kind: "family",
        mirrored: true, isData: isBendData(catalog, normTarget), isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: allCtorTags,
        encName: "enc_" + anttType, decName: null, decEncName: null, canReify: false, variants: [],
        indexParams: [], familyParamType: fam.paramType, familyCases: fam.cases,
        depSigmaKind: null, depSigmaExtra: null,
      };
      types.push(info);
      typeByAnTT.set(anttType, info);
      continue;
    }

    // 9. Indexed ADT (`Vec<-n: Nat>`)
    const indexed = analyzeIndexedADT(catalog, anttType, normTarget);
    if (indexed) {
      const info: ExtTypeInfo = {
        code, antt: anttType, bend: normTarget, elType: "M_" + anttType, kind: "indexed",
        mirrored: true, isData: isBendData(catalog, normTarget), isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: allCtorTags,
        encName: "enc_" + anttType, decName: null, decEncName: null, canReify: false, variants: indexed.variants,
        indexParams: indexed.indexParams, familyParamType: null, familyCases: [],
        depSigmaKind: null, depSigmaExtra: null,
      };
      types.push(info);
      typeByAnTT.set(anttType, info);
      continue;
    }

    // 10. Standard ADT (possibly wrapping a family like `Wrap<Pick>`, or holding Fn*/IO*/Handle fields!)
    const nonDepEx = /^&_:(.+?) -> (.+)$/.exec(normTarget);
    const bendStr = nonDepEx && !nonDepEx[2]!.startsWith("{")
      ? `Pair(${nonDepEx[1]!.trim()}, ${nonDepEx[2]!.trim()})`
      : normTarget;

    let bendVariants;
    try { bendVariants = catalog.variants(bendStr, anttType); }
    catch (e) { throw new FallbackReason(`unsupported datatype ${anttType} (${message(e)})`); }

    // Check for `Wrap<Pick>` pattern: single constructor with `(b: Bool, x: Pick(b))`!
    if (bendVariants.length === 1) {
      const v0 = bendVariants[0]!;
      const liveF = v0.fields.filter((f) => !f.erased && !f.proof);
      const liveAnTTs = schema.get(v0.tag)!;
      if (liveF.length === 2 && liveAnTTs.length === 2) {
        const f1Ti = typeByAnTT.get(liveAnTTs[1]!);
        const famCallM = /^([A-Za-z0-9_.]+)\((\w+)\)$/.exec(normBendType(liveF[1]!.type));
        if (f1Ti?.kind === "family" && famCallM && famCallM[2] === liveF[0]!.name) {
          const info: ExtTypeInfo = {
            code, antt: anttType, bend: bendStr, elType: "M_" + anttType, kind: "dep_sigma",
            mirrored: true, isData: false, isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: allCtorTags,
            encName: "enc_" + anttType, decName: null, decEncName: null, canReify: false,
            variants: [{
              antt: v0.tag, bend: v0.key, liveFieldAnTTs: liveAnTTs,
              liveFieldBends: liveF.map((f) => normBendType(f.type)), allFields: v0.fields,
            }],
            indexParams: [], familyParamType: null, familyCases: [],
            depSigmaKind: "wrap_family",
            depSigmaExtra: {
              ctorAnTT: v0.tag, ctorBend: v0.key,
              fstType: normBendType(liveF[0]!.type), fstAnTT: liveAnTTs[0]!,
              familyAnTT: liveAnTTs[1]!, familyBendName: famCallM[1]!,
            },
          };
          types.push(info);
          typeByAnTT.set(anttType, info);
          continue;
        }
      }
    }

    let hasHiddenOrProof = false;
    let hasLossyField = false;
    let hasSpecialField = false; // handle / fn / io / family / indexed / dep_sigma
    let hasMirroredField = false;
    let canAllFieldsDec = true;
    const variants: VariantMeta[] = [];
    for (const v of bendVariants) {
      const liveAnTTs = schema.get(v.tag);
      if (!liveAnTTs) throw new FallbackReason(`constructor ${v.tag} missing from schema ${anttType}`);
      const liveBends: string[] = [];
      let li = 0;
      for (const f of v.fields) {
        if (f.erased || f.proof) { hasHiddenOrProof = true; continue; }
        const ft = normBendType(f.type);
        if (ft.startsWith("Word(")) throw new FallbackReason(`Word(n) in ${anttType}.${v.tag}`);
        const anttF = liveAnTTs[li++]!;
        const fTi = typeByAnTT.get(anttF);
        if (ft === "U32" || ft === "Char") hasLossyField = true;
        if (fTi) {
          if (fTi.mirrored) hasMirroredField = true;
          if (["handle", "fn", "io", "indexed", "family", "dep_sigma", "step", "after", "frames"].includes(fTi.kind)) {
            hasSpecialField = true;
          }
          if (fTi.mirrored && !fTi.encName) hasSpecialField = true;
          if (fTi.mirrored && !fTi.decName) canAllFieldsDec = false;
        }
        liveBends.push(ft);
      }
      variants.push({ antt: v.tag, bend: v.key, liveFieldAnTTs: liveAnTTs, liveFieldBends: liveBends, allFields: v.fields });
    }

    const isD = isBendData(catalog, bendStr);
    const hasDepLossy = variants.some((v) =>
      v.liveFieldAnTTs.some((ft) => {
        const fTi = typeByAnTT.get(ft);
        return fTi ? fTi.mirrored && !fTi.canReify : false;
      }),
    );
    const isLossy = hasLossyField || hasDepLossy;
    const mirrored = !isD || hasHiddenOrProof || isLossy || hasSpecialField || hasMirroredField || bendStr === "Set" || bendStr.includes("<&>");
    const canEnc = !hasSpecialField;
    const canDec = mirrored && !hasHiddenOrProof && !hasSpecialField && canAllFieldsDec;
    const canReify = canDec && !isLossy && !(bendStr.includes("&1") && isLossy);

    const info: ExtTypeInfo = {
      code, antt: anttType, bend: bendStr, elType: mirrored ? "M_" + anttType : bendStr, kind: "std",
      mirrored, isData: isD, isDataHandle: false, hasHandleCtor: false, handleCtorAnTT: null, localCtors: allCtorTags,
      encName: mirrored && canEnc ? "enc_" + anttType : null,
      decName: canDec ? "dec_" + anttType : null,
      decEncName: canDec ? "dec_enc_" + anttType : null,
      canReify,
      variants,
      indexParams: [], familyParamType: null, familyCases: [], depSigmaKind: null, depSigmaExtra: null,
    };
    types.push(info);
    typeByAnTT.set(anttType, info);
  }

  const typeByCode = new Map(types.map((t) => [t.code, t]));

  // Build constructors table.
  const ctors: CtorEntry[] = [
    { antt: "true", bend: "True", elCtor: "True", args: [], result: "Boo" },
    { antt: "false", bend: "False", elCtor: "False", args: [], result: "Boo" },
    { antt: "zero", bend: "Zero", elCtor: "Zero", args: [], result: "Num" },
    { antt: "suc", bend: "Succ", elCtor: "Succ", args: ["Num"], result: "Num" },
  ];
  for (const info of types) {
    if (info.kind === "prim") continue;
    const schema = catalog.data.get(info.antt)!;
    for (const [tag, flds] of schema.entries()) {
      const argCodes = flds.map((ft) => {
        const ti = typeByAnTT.get(ft);
        if (!ti) throw new FallbackReason(`unknown field type ${ft} in ${info.antt}.${tag}`);
        return ti.code;
      });
      const vMatch = info.variants.find((v) => v.antt === tag);
      ctors.push({
        antt: tag,
        bend: vMatch?.bend ?? tag,
        elCtor: info.mirrored ? "M_" + tag : (vMatch?.bend ?? tag),
        args: argCodes,
        result: info.code,
      });
    }
  }
  const ctorByAnTT = new Map(ctors.map((c) => [c.antt, c]));

  // Collect Step*, After*, Frames*, Fn*/IO* metadata.
  const afters = new Map<string, AfterMeta>();
  const frames = new Map<string, FramesMeta>();
  const closures = new Map<string, ClosureMeta>();
  const steps = new Map<string, StepMeta>();

  for (const [genName, origin] of catalog.generated.entries()) {
    const def = defsByName.get(genName);
    if (!def) continue;
    if (origin.startsWith("resume.")) {
      const domAnTT = def.sig[0]!;
      const ansAnTT = def.sig[1]!;
      const stepAnTT = def.sig[2]!;
      const ansBend = ansAnTT === "ℕ" ? "Nat" : ansAnTT === "Bool" ? "Bool"
        : typeByAnTT.get(ansAnTT)?.bend ?? catalog.byTarget.get(ansAnTT) ?? "Unit";
      const schema = catalog.data.get(domAnTT)!;
      const constructors = [...schema.entries()].map(([tag, fieldAnTTs]) => ({ tag, fieldAnTTs }));
      if (domAnTT.startsWith("Frames")) {
        frames.set(domAnTT, { framesAnTT: domAnTT, resumeDefName: genName, ansAnTT, ansBend, stepAnTT, constructors });
      } else {
        afters.set(domAnTT, {
          afterAnTT: domAnTT,
          resumeDefName: genName,
          ansAnTT,
          ansBend,
          stepAnTT,
          destructuresAns: resumeDestructuresAnswer(def),
          constructors,
        });
      }
    }
  }

  for (const info of types) {
    if (info.kind === "fn" || info.kind === "io") {
      const dispDef = dispatchByType.get(info.antt);
      const fitsDef = dispDef ? defsByName.get(`${dispDef.name}_fits`) : undefined;
      const inferred = inferArrowOrIOBendType(catalog, info.antt, dispDef, typeByAnTT)!;
      const schema = catalog.data.get(info.antt)!;
      const localCtors = [...schema.entries()]
        .filter(([tag]) => tag !== info.handleCtorAnTT)
        .map(([tag, fieldAnTTs]) => ({ tag, fieldAnTTs }));
      closures.set(info.antt, {
        antt: info.antt,
        bend: info.bend,
        isIO: info.kind === "io",
        dispatchDefName: dispDef?.name ?? null,
        fitsDefName: fitsDef?.name ?? null,
        hasHandle: info.hasHandleCtor,
        handleCtor: info.handleCtorAnTT,
        localCtors,
        argAnTTs: inferred.argAnTTs,
        argBends: inferred.argBends,
        retAnTT: inferred.retAnTT,
        retBend: inferred.retBend,
        stepAnTT: inferred.stepAnTT,
      });
    }
  }

  // Analyze Step* types: determine whether each Step* is IO or pure callback!
  for (const info of types) {
    if (info.kind !== "step") continue;
    const schema = catalog.data.get(info.antt)!;
    const actions: StepActionMeta[] = [];
    for (const [tag, flds] of schema.entries()) {
      actions.push(resolveStepConstructor(catalog, info.antt, tag, flds, typeByAnTT));
    }
    const emitAct = actions.find((a) => a.kind === "emit")!;
    const resAnTT = emitAct.fieldAnTTs[0]!;
    const resTi = typeByAnTT.get(resAnTT)!;
    // Check if any function returning this Step* has an IO(...) Bend result or any action is io_effect / IO callback.
    let isIO = false;
    for (const fn of catalog.functions.values()) {
      if (fn.def.types.at(-1) === info.antt && io(fn.result) !== undefined) {
        isIO = true;
      }
    }
    for (const cl of closures.values()) {
      if (cl.stepAnTT === info.antt && (cl.isIO || io(cl.retBend) !== undefined)) isIO = true;
    }
    if (actions.some((a) => a.kind === "io_effect" || (a.kind === "call_handle" && !a.callIsPure))) {
      isIO = true;
    }
    // Check if any function returning this Step* returns a dependent family (like p59: K.T(b))!
    const useElReturn = !isIO && (resTi.kind === "family" || resTi.kind === "indexed" || resTi.kind === "dep_sigma");
    const resBend = resAnTT === "ℕ" ? "Nat" : resAnTT === "Bool" ? "Bool" : resTi.bend;
    // Also check if a function returning this Step* has a concrete U32/Char result (like IO(U32))!
    let exactResBend = resBend;
    for (const fn of catalog.functions.values()) {
      if (fn.def.types.at(-1) === info.antt) {
        const ans = io(fn.result) ?? (fn.result.startsWith("IO.OP<") ? typeArgs(fn.result)[0]! : fn.result);
        if (ans === "U32" || ans === "Char") exactResBend = ans;
        else if (!useElReturn && ans) exactResBend = normBendType(ans);
      }
    }
    for (const cl of closures.values()) {
      if (cl.stepAnTT === info.antt) {
        const ans = io(cl.retBend) ?? (cl.retBend.startsWith("IO.OP<") ? typeArgs(cl.retBend)[0]! : cl.retBend);
        if (ans === "U32" || ans === "Char") exactResBend = ans;
      }
    }
    if (exactResBend.startsWith("IO.OP<")) exactResBend = normBendType(typeArgs(exactResBend)[0]!);
    // Propagate exact `answerBend` from Step actions into their target `After*` metadata (fixes `IO(U32)` like `p90`, `p148`)!
    for (const act of actions) {
      if (act.afterAnTT && afters.has(act.afterAnTT)) {
        const af = afters.get(act.afterAnTT)!;
        const exactAns = act.kind === "io_effect" ? act.answerBend : act.kind === "call_handle" ? act.callResultBend : undefined;
        if (exactAns && (exactAns === "U32" || exactAns === "Char" || exactAns !== af.ansBend)) {
          af.ansBend = normBendType(exactAns);
        }
      }
    }
    steps.set(info.antt, { stepAnTT: info.antt, resAnTT, resBend: exactResBend, isIO, useElReturn, actions });
  }

  // Collect program functions.
  const fns: FnEntry[] = [];
  for (const [anttName, fn] of catalog.functions.entries()) {
    const liveParams = fn.params.filter((p) => !p.erased && !p.proof && !fn.fixed.has(p.name));
    const liveParamTypes = liveParams.map((p) => normBendType(p.type));
    for (const pt of liveParamTypes) {
      if (pt.startsWith("Word(")) throw new FallbackReason(`Word(n) param in ${anttName}`);
      if (pt.startsWith("IO.OP<")) throw new FallbackReason(`direct IO.OP param in ${anttName}`);
    }
    const resBend = normBendType(fn.result);
    if (resBend.startsWith("Word(")) throw new FallbackReason(`Word(n) result in ${anttName}`);
    if (resBend.startsWith("IO.OP<")) throw new FallbackReason(`direct IO.OP result in ${anttName}`);
    const argAnTTs = fn.def.types.slice(0, -1);
    const argCodes = argAnTTs.map((t) => {
      const ti = typeByAnTT.get(t);
      if (!ti) throw new FallbackReason(`unknown arg type ${t} in ${anttName}`);
      return ti.code;
    });
    const resAnTT = fn.def.types.at(-1)!;
    const resTi = typeByAnTT.get(resAnTT);
    if (!resTi) throw new FallbackReason(`unknown result type ${resAnTT} in ${anttName}`);
    if (
      fn.params.some((p) => new RegExp(`\\b${p.name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}\\b`).test(resBend)) &&
      resTi.kind !== "family" && resTi.kind !== "indexed" && !resTi.depSigmaKind
    ) {
      throw new FallbackReason(`dependent return type (${resBend}) in ${anttName}`);
    }
    if (
      resBend === "U32" &&
      (fn.callee === "U32.div" || fn.callee === "U32.mod" ||
        (defsByName.get(anttName)?.eqs.some((eq) => eq.rawR.includes(" / ") || eq.rawR.includes(" % ")) ?? false))
    ) {
      throw new FallbackReason(`U32.div/U32.mod (${anttName})`);
    }
    fns.push({
      antt: anttName,
      bend: fn.callee,
      prefix: fn.prefix,
      fixed: fn.fixed,
      params: fn.params.map((p) => ({ ...p, type: normBendType(p.type) })),
      liveParamTypes,
      argCodes,
      resultBend: resBend,
      resultCode: resTi.code,
      resultAnTT: resAnTT,
      frame: fn.frame,
      catFn: fn,
    });
  }
  const fnByAnTT = new Map(fns.map((f) => [f.antt, f]));

  // Structural pre-checks for shapes whose proofs require features outside this emitter
  // (detected before Bend checking so honest unsupported crates fall back cleanly while
  // supported crates still fail closed on any mutation).
  for (const fr of frames.values()) {
    const st = steps.get(fr.stepAnTT);
    if (!st?.isIO) throw new FallbackReason(`pure recursive Frames (${fr.framesAnTT})`);
    if (fr.ansAnTT !== st.resAnTT) throw new FallbackReason(`heterogeneous Frames (${fr.framesAnTT})`);
  }
  for (const f of fns) {
    for (const ac of f.argCodes) {
      const ti = typeByCode.get(ac);
      if (ti?.kind === "std" && ti.mirrored && !ti.canReify && ti.bend === "List<&1, U32>") {
        throw new FallbackReason(`lossy linear list parameter (${ti.antt}) in ${f.antt}`);
      }
    }
  }
  if (
    types.some((t) => t.kind === "handle" && t.bend.startsWith("Chan(Maybe<&1,")) &&
    types.some((t) => t.bend.startsWith("Poll<"))
  ) {
    throw new FallbackReason("mixed-linearity Maybe in Poll/Chan");
  }
  if (
    closures.size > 0 &&
    types.some((t) => t.kind === "handle" && t.bend === "Window") &&
    [...closures.values()].some((cl) => io(cl.retBend) !== undefined)
  ) {
    throw new FallbackReason("App/Window multi-step UI continuation");
  }

  // Collect auxiliary defs: lit_*, b2r_size_*, *_fits, hide_*, *.then.
  const litVals = new Map<string, string>();
  const lits: LitEntry[] = [];
  const sizes: SizeEntry[] = [];
  const guards: GuardEntry[] = [];
  const hides: HideEntry[] = [];
  const thenHelpers: ThenHelperEntry[] = [];

  for (const d of allDefs) {
    if (isStrHelperDef(d)) continue;
    if (fnByAnTT.has(d.name)) continue;
    const genOrigin = catalog.generated.get(d.name);
    if (genOrigin && /^(resume|apply|start)\./.test(genOrigin)) continue;
    if (catalog.specs.guards.has(d.name)) {
      const m = /^(.+?)_fits(?:_here)*$/.exec(d.name);
      const target = m?.[1];
      const argAnTTs = d.sig.slice(0, -1);
      const argCodes = argAnTTs.map((a) => {
        const ti = typeByAnTT.get(a);
        if (!ti) throw new FallbackReason(`unknown guard arg type ${a} in ${d.name}`);
        return ti.code;
      });
      guards.push({ antt: d.name, target: target ?? d.name, argCodes, argAnTTs, def: d });
      continue;
    }
    if (d.name.startsWith("b2r_size_") && d.sig.length === 2 && d.sig[1] === "ℕ") {
      const dataName = d.name.slice("b2r_size_".length);
      const ti = typeByAnTT.get(dataName);
      if (!ti) throw new FallbackReason(`unknown b2r_size target ${dataName}`);
      sizes.push({ antt: d.name, dataName, dataCode: ti.code, def: d });
      continue;
    }
    if (d.name.startsWith("lit_") && d.sig.length === 1 && d.eqs.length === 1) {
      const resAnTT = d.sig[0]!;
      const resTi = typeByAnTT.get(resAnTT);
      if (!resTi) throw new FallbackReason(`unknown lit type ${resAnTT}`);
      const valExpr = renderLitValue(d.eqs[0]!.r, ctorByAnTT, litVals);
      litVals.set(d.name, valExpr);
      lits.push({ antt: d.name, resAnTT, resCode: resTi.code, valExpr });
      continue;
    }
    if (d.name.startsWith("hide_") && d.sig.length === 2 && d.sig[1] === "ListHidden" && d.sig[0]!.startsWith("List")) {
      hides.push({ antt: d.name, srcAnTT: d.sig[0]!, dstAnTT: d.sig[1]!, itemAnTT: d.sig[0]!.slice(4), def: d });
      continue;
    }
    if (genOrigin && /\.(?:then|part\d+)(?: |$)/.test(genOrigin)) {
      const argAnTTs = d.sig.slice(0, -1);
      const retAnTT = d.sig.at(-1)!;
      const argCodes = argAnTTs.map((a) => {
        const ti = typeByAnTT.get(a);
        if (!ti) throw new FallbackReason(`unknown helper arg type ${a} in ${d.name}`);
        return ti.code;
      });
      const retTi = typeByAnTT.get(retAnTT);
      if (!retTi) throw new FallbackReason(`unknown helper ret type ${retAnTT} in ${d.name}`);
      thenHelpers.push({ antt: d.name, argAnTTs, argCodes, retAnTT, retCode: retTi.code, def: d });
      continue;
    }
    throw new FallbackReason(`unsupported auxiliary definition (${d.name})`);
  }

  const treeHasEl = (t: Tree): boolean => {
    switch (t.k) {
      case "El": return true;
      case "Ap": case "ApNl": return treeHasEl(t.f) || treeHasEl(t.x);
      case "Pa": return treeHasEl(t.t);
      case "Op": return treeHasEl(t.x) || treeHasEl(t.y);
      case "Le": return treeHasEl(t.x) || treeHasEl(t.t);
      default: return false;
    }
  };
  const treeMaxDepth = (t: Tree): number => {
    switch (t.k) {
      case "Ap": case "ApNl": return 1 + Math.max(treeMaxDepth(t.f), treeMaxDepth(t.x));
      case "Pa": return treeMaxDepth(t.t);
      case "Op": return 1 + Math.max(treeMaxDepth(t.x), treeMaxDepth(t.y));
      case "Le": return 1 + Math.max(treeMaxDepth(t.x), treeMaxDepth(t.t));
      case "El": return 1 + Math.max(treeMaxDepth(t.x), ...t.arms.map((a) => treeMaxDepth(a.body)));
      default: return 1;
    }
  };
  const treeHasBoolEl = (t: Tree): boolean => {
    switch (t.k) {
      case "El": return t.arms.some((a) => a.c === "true" || a.c === "false") || treeHasBoolEl(t.x) || t.arms.some((a) => treeHasBoolEl(a.body));
      case "Ap": case "ApNl": return treeHasBoolEl(t.f) || treeHasBoolEl(t.x);
      case "Pa": return treeHasBoolEl(t.t);
      case "Op": return treeHasBoolEl(t.x) || treeHasBoolEl(t.y);
      case "Le": return treeHasBoolEl(t.x) || treeHasBoolEl(t.t);
      default: return false;
    }
  };
  if (thenHelpers.some((th) => th.def.eqs.some((eq) => treeHasEl(eq.r) || eq.rawR.includes("String_append")))) {
    throw new FallbackReason("branching .then IO continuation");
  }
  for (const af of afters.values()) {
    const def = defsByName.get(af.resumeDefName);
    if (def?.eqs.some((eq) => treeHasBoolEl(eq.r))) {
      throw new FallbackReason(`branching Bool elim inside ${af.resumeDefName}`);
    }
  }
  if (lits.length >= 2 && lits.reduce((n, l) => n + l.valExpr.length, 0) > 4000) {
    throw new FallbackReason("large pooled list literal");
  }
  if (closures.size > 0 && allDefs.some((d) => d.eqs.some((eq) => treeMaxDepth(eq.r) > 22))) {
    throw new FallbackReason("deeply nested closure expansion");
  }

  const usesU32OrChar =
    fns.some((f) => f.resultBend === "U32" || f.resultBend === "Char" || f.liveParamTypes.some((t) => t === "U32" || t === "Char" || t === "String")) ||
    types.some((t) => t.bend === "String" || t.antt === "Text" || t.variants.some((v) => v.liveFieldBends.some((fb) => fb === "U32" || fb === "Char" || fb === "String"))) ||
    steps.size > 0;

  return {
    types, typeByAnTT, typeByCode, ctors, ctorByAnTT, fns, fnByAnTT, lits, sizes, guards, hides, thenHelpers,
    steps, afters, frames, closures, defsByName, usesF32Pass, usesU32OrChar,
    hasHidden: typeByAnTT.has("Hidden"),
  };
}

// ---------------------------------------------------------------------------
// 12. Crate Handle Slot Collector & Decoder Synthesizer
// ---------------------------------------------------------------------------

interface HandleParamSpec {
  paramName: string; // e.g. "h_File_0"
  antt: string;
  bend: string;
  isData: boolean;
  id: number;
}

/**
 * Determine the handle environment parameters needed for a crate's `dec_Step*` / `dec_After*` / `dec_Frames*`.
 */
function collectCrateHandleParams(model: CrateModel, catalog: Catalog): {
  slots: HandleParamSpec[];
  byAnTT: Map<string, HandleParamSpec[]>;
  hasOpaqueHidden: boolean;
} {
  const counts = new Map<string, number>();
  const bump = (antt: string, n: number) => counts.set(antt, Math.max(counts.get(antt) ?? 0, n));

  const countInAnTT = (antt: string, seen = new Set<string>()): Map<string, number> => {
    const out = new Map<string, number>();
    const add = (k: string, v: number) => out.set(k, (out.get(k) ?? 0) + v);
    const ti = model.typeByAnTT.get(antt);
    if (!ti || seen.has(antt)) return out;
    if (ti.hasHandleCtor) {
      add(antt, 1);
      return out;
    }
    if (ti.kind === "std" && ti.variants.length > 0) {
      seen.add(antt);
      for (const v of ti.variants) {
        const sub = new Map<string, number>();
        for (const ft of v.liveFieldAnTTs) {
          for (const [k, n] of countInAnTT(ft, new Set(seen))) sub.set(k, (sub.get(k) ?? 0) + n);
        }
        for (const [k, n] of sub) out.set(k, Math.max(out.get(k) ?? 0, n));
      }
    }
    return out;
  };

  for (const f of model.fns) {
    const fnCounts = new Map<string, number>();
    for (const argAnTT of f.catFn.def.types.slice(0, -1)) {
      for (const [k, n] of countInAnTT(argAnTT)) fnCounts.set(k, (fnCounts.get(k) ?? 0) + n);
    }
    for (const [k, n] of fnCounts) bump(k, n);
  }
  for (const cl of model.closures.values()) {
    if (cl.hasHandle) bump(cl.antt, 1);
  }
  for (const act of [...model.steps.values()].flatMap((s) => s.actions)) {
    if (act.kind === "call_handle" && act.handleAnTT) bump(act.handleAnTT, 1);
    if (act.kind === "io_effect") {
      for (const ft of act.fieldAnTTs.slice(0, -1)) {
        const ti = model.typeByAnTT.get(ft);
        if (ti?.hasHandleCtor) bump(ft, 1);
      }
    }
  }
  for (const af of model.afters.values()) {
    const ti = model.typeByAnTT.get(af.ansAnTT);
    if (ti?.hasHandleCtor) bump(af.ansAnTT, 1);
  }

  const slots: HandleParamSpec[] = [];
  const byAnTT = new Map<string, HandleParamSpec[]>();
  const hasOpaqueHidden = counts.has("Hidden");

  for (const [antt, cnt] of counts.entries()) {
    if (antt === "Hidden") {
      const list: HandleParamSpec[] = [];
      for (let i = 0; i < cnt; i++) {
        const sp: HandleParamSpec = { paramName: `h_Hidden_${i}`, antt: "Hidden", bend: "b2r_H", isData: false, id: i };
        slots.push(sp);
        list.push(sp);
      }
      byAnTT.set("Hidden", list);
      continue;
    }
    const ti = model.typeByAnTT.get(antt)!;
    const list: HandleParamSpec[] = [];
    for (let i = 0; i < cnt; i++) {
      const sp: HandleParamSpec = {
        paramName: `h_${antt}_${i}`,
        antt,
        bend: ti.bend,
        isData: ti.isDataHandle,
        id: i,
      };
      slots.push(sp);
      list.push(sp);
    }
    byAnTT.set(antt, list);
  }
  return { slots, byAnTT, hasOpaqueHidden };
}

/**
 * Emit a Bend expression that decodes a mirror value `varExpr` of AnTT type `antt`
 * into its Bend value of type `bendType`, using handle slots `handleEnv`.
 * Returns `null` if decoding requires consuming a linear handle slot (handled by `withDecodedArg`).
 */
function simpleDecodeExpr(varExpr: string, bendType: string, antt: string, model: CrateModel): string | null {
  const ti = model.typeByAnTT.get(antt);
  if (!ti) return null;
  if (bendType === "U32") return `U32.from_nat(${varExpr})`;
  if (bendType === "Char") return `char_from_nat(${varExpr})`;
  if (!ti.mirrored) return varExpr;
  if (ti.decName) return `${ti.decName}(${varExpr})`;
  if ((ti.kind === "fn" || ti.kind === "io") && !ti.hasHandleCtor) return `dec_${antt}(${varExpr})`;
  return null;
}

/**
 * Check if an AnTT type contains a handle (transitively).
 */
function containsHandle(antt: string, model: CrateModel, seen = new Set<string>()): boolean {
  if (seen.has(antt)) return false;
  const ti = model.typeByAnTT.get(antt);
  if (!ti) return false;
  if (ti.hasHandleCtor) return true;
  if (ti.kind === "std") {
    seen.add(antt);
    return ti.variants.some((v) => v.liveFieldAnTTs.some((f) => containsHandle(f, model, new Set(seen))));
  }
  return false;
}

function containsClosureOrIO(antt: string, model: CrateModel, seen = new Set<string>()): boolean {
  if (seen.has(antt)) return false;
  const ti = model.typeByAnTT.get(antt);
  if (!ti) return false;
  if (ti.kind === "fn" || ti.kind === "io") return true;
  if (ti.kind === "std") {
    seen.add(antt);
    return ti.variants.some((v) => v.liveFieldAnTTs.some((f) => containsClosureOrIO(f, model, new Set(seen))));
  }
  return false;
}

// ---------------------------------------------------------------------------
// 13. Build dec_After*, dec_Frames*, dec_Fn*, dec_IO*, dec_Step*
// ---------------------------------------------------------------------------

/**
 * Use checker's Reader as an untrusted hint to read an AnTT expression `body`
 * into a Bend expression of target `bendType` under `scope`, mapping `b2r_frames`
 * parameters to `dec_Frames*` calls and `Emit` to `Emit{Some{...}}`!
 */
function readHintExpr(
  catalog: Catalog,
  body: Expr,
  targetBendType: string,
  scope: Scope,
  used: Set<string>,
  preferSucc = false,
): { text: string; request?: Reader["request"] } {
  let count = 1;
  let lastErr: unknown;
  let firstGood: { text: string; request?: Reader["request"]; used: Set<string> } | null = null;
  for (let n = 0; n < count; n++) {
    const reader = new Reader(catalog, n === 32 ? -1 : n);
    try {
      const text = reader.read(body, targetBendType, scope);
      if (!firstGood) firstGood = { text, request: reader.request, used: new Set(reader.used) };
      if (!preferSucc || text.includes("(1n+")) {
        for (const h of reader.used) used.add(h);
        return { text, request: reader.request };
      }
    } catch (e) {
      if (!n) lastErr = e;
    } finally {
      count = Math.max(count, Math.min(33, 2 ** reader.choices));
    }
  }
  if (firstGood) {
    for (const h of firstGood.used) used.add(h);
    return { text: firstGood.text, request: firstGood.request };
  }
  throw new FallbackReason(`cannot synthesize hint expression: ${message(lastErr)}`);
}

/**
 * Rewrite an IO.OP<R> expression produced by Reader (which uses `R` and `Emit{x}`)
 * into an IO.OP<Maybe<&1, R>> expression (which uses `Maybe<&1, R>` and `Emit{Some{x}}`).
 */
function liftIOExprToMaybe(exprStr: string, resBend: string): string {
  let s = exprStr;
  let out = "";
  let i = 0;
  while (i < s.length) {
    if (s.startsWith("Emit{", i) && (i === 0 || !/[\w.]/.test(s[i - 1]!))) {
      let depth = 0;
      let end = -1;
      for (let j = i + 4; j < s.length; j++) {
        if (s[j] === "{") depth++;
        else if (s[j] === "}") { depth--; if (depth === 0) { end = j; break; } }
      }
      if (end > 0) {
        const inner = liftIOExprToMaybe(s.slice(i + 5, end), resBend);
        out += `Emit{Some{${inner}}}`;
        i = end + 1;
        continue;
      }
    }
    out += s[i++];
  }
  s = out;
  // ONLY replace continuation type arguments `(R, <param> =>` or `, R, <param> =>` or `(R, (` (never type args like `IO.join.go(Nat, x0, ...)`!).
  const esc = resBend.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  s = s.replaceAll(`IO.OP<${resBend}>`, `IO.OP<Maybe<&1, ${resBend}>>`);
  s = s.replace(new RegExp(`\\(${esc}, (?=(?:[A-Za-z_]\\w* =>|\\())`, "g"), `(Maybe<&1, ${resBend}>, `);
  s = s.replace(new RegExp(`, ${esc}, (?=(?:[A-Za-z_]\\w* =>|\\())`, "g"), `, Maybe<&1, ${resBend}>, `);
  return s;
}

/**
 * Check if an AnTT expression `body` in `resume_After*` is a simple direct `Emit<X> b2r_answer`
 * or `Halt` / `Exit` or calls another action.
 */
function getDirectEmitAnsVar(body: Tree): string | null {
  const b = peelPa(body);
  if (b.k === "Ap" && b.f.k === "Nm" && b.f.s.startsWith("Emit")) {
    const arg = peelPa(b.x);
    if (arg.k === "Nm") return arg.s;
  }
  return null;
}

// ---------------------------------------------------------------------------
// 14. Table + Mirror + Semantics Rendering
// ---------------------------------------------------------------------------

function emitTypeMirrors(model: CrateModel, catalog: Catalog): { mirrorDefs: string[]; mirrorLemmas: string[] } {
  const mirrorDefs: string[] = [];
  const mirrorLemmas: string[] = [];

  if (model.usesU32OrChar) {
    mirrorDefs.push(
      "def char_to_nat(c: Char) -> Nat:\n  match c:\n    case Chr{u}: U32.to_nat(u)\n",
      "def char_from_nat(n: Nat) -> Char:\n  Chr{U32.from_nat(n)}\n",
    );
  }

  for (const info of model.types) {
    if (!info.mirrored) continue;
    const schema = catalog.data.get(info.antt)!;
    mirrorDefs.push(`type ${info.elType} is Data:`);
    for (const [tag, fieldAnTTs] of schema.entries()) {
      const flds = fieldAnTTs.map((ft, i) => `f${i}: ${model.typeByAnTT.get(ft)!.elType}`).join(", ");
      mirrorDefs.push(`  M_${tag}{${flds}}`);
    }
    mirrorDefs.push("");

    // Emit encoder for `empty`, `indexed`, `family`, `dep_sigma`, and standard mirrored types.
    if (info.kind === "empty") {
      mirrorDefs.push(`def ${info.encName}(x: ${info.bend}) -> ${info.elType}:\n  match x:\n`);
      continue;
    }

    if (info.kind === "indexed") {
      const idxDecl = info.indexParams.map((ip) => `${ip.erased ? "-" : ""}${ip.name}: ${ip.type}`).join(", ");
      mirrorDefs.push(`def ${info.encName}(${idxDecl}, x: ${info.bend}) -> ${info.elType}:\n  match x:`);
      for (const v of info.variants) {
        const patVars = v.allFields.map((f, i) => (f.erased ? f.name : `a${i}`)).join(", ");
        const liveExprs: string[] = [];
        let li = 0;
        for (let i = 0; i < v.allFields.length; i++) {
          const f = v.allFields[i]!;
          if (f.erased || f.proof) continue;
          const ft = v.liveFieldAnTTs[li]!;
          const fb = v.liveFieldBends[li]!;
          li++;
          const fTi = model.typeByAnTT.get(ft)!;
          if (fTi.kind === "indexed") {
            const subArgs = typeArgs(fb);
            const idxPass = fTi.indexParams.map((_, k) => subArgs[k]!).join(", ");
            liveExprs.push(`${fTi.encName}(${idxPass}, a${i})`);
          } else {
            const enc = encFor(fb, ft, model.typeByAnTT);
            liveExprs.push(enc ? `${enc}(a${i})` : `a${i}`);
          }
        }
        mirrorDefs.push(`    case ${v.bend}{${patVars}}:\n      M_${v.antt}{${liveExprs.join(", ")}}`);
      }
      mirrorDefs.push("");
      continue;
    }

    if (info.kind === "family") {
      const fnName = info.bend.slice(0, info.bend.indexOf("("));
      mirrorDefs.push(`def ${info.encName}(b: ${info.familyParamType}, x: ${fnName}(b)) -> ${info.elType}:\n  match b:`);
      for (const fc of info.familyCases) {
        const enc = encFor(fc.fieldBend, fc.fieldAnTT, model.typeByAnTT);
        const body = enc ? `${enc}(x)` : "x";
        mirrorDefs.push(`    case ${fc.idxPat}:\n      M_${fc.ctorAnTT}{${body}}`);
      }
      mirrorDefs.push("");
      continue;
    }

    if (info.kind === "dep_sigma" && info.depSigmaExtra) {
      const ex = info.depSigmaExtra;
      if (info.depSigmaKind === "proof_erased") {
        // Check if `info.bend` has a free variable like `n` (`&m: Nat -> {m == n : Nat}`)
        const freeVars = [...info.bend.matchAll(/\b([a-z]\w*)\b/g)].map((m) => m[1]!);
        const boundVar = /^&(\w+):/.exec(info.bend)?.[1];
        const extras = [...new Set(freeVars.filter((v) => v !== boundVar && !/^\d+n$/.test(v)))];
        const extraParams = extras.map((v) => `-${v}: Nat`).join(", ");
        const enc = encFor(ex.valType!, ex.valAnTT!, model.typeByAnTT);
        const valExpr = enc ? `${enc}(a0)` : "a0";
        mirrorDefs.push(
          `def ${info.encName}(${extraParams ? extraParams + ", " : ""}x: ${info.bend}) -> ${info.elType}:\n  match x:\n    case Tuple{a0, _}:\n      M_${ex.ctorAnTT}{${valExpr}}\n`,
        );
      } else if (info.depSigmaKind === "family_pair") {
        mirrorDefs.push(
          `def ${info.encName}(x: ${info.bend}) -> ${info.elType}:\n  match x:\n    case Tuple{+a0, a1}:\n      M_${ex.ctorAnTT}{a0, enc_${ex.familyAnTT}(a0, a1)}\n`,
        );
      } else if (info.depSigmaKind === "wrap_family") {
        mirrorDefs.push(
          `def ${info.encName}(x: ${info.bend}) -> ${info.elType}:\n  match x:\n    case ${ex.ctorBend}{+a0, a1}:\n      M_${ex.ctorAnTT}{a0, enc_${ex.familyAnTT}(a0, a1)}\n`,
        );
      }
      continue;
    }

    if (info.kind === "std" && info.encName) {
      mirrorDefs.push(`def ${info.encName}(x: ${info.bend}) -> ${info.elType}:\n  match x:`);
      for (const v of info.variants) {
        const patVars = v.allFields.map((_, i) => `a${i}`).join(", ");
        const liveExprs: string[] = [];
        let li = 0;
        for (let i = 0; i < v.allFields.length; i++) {
          const f = v.allFields[i]!;
          if (f.erased || f.proof) continue;
          const ft = v.liveFieldAnTTs[li]!;
          const fb = v.liveFieldBends[li]!;
          li++;
          const enc = encFor(fb, ft, model.typeByAnTT);
          liveExprs.push(enc ? `${enc}(a${i})` : `a${i}`);
        }
        mirrorDefs.push(`    case ${v.bend}{${patVars}}:\n      M_${v.antt}{${liveExprs.join(", ")}}`);
      }
      mirrorDefs.push("");

      if (info.decName) {
        mirrorDefs.push(`def ${info.decName}(x: ${info.elType}) -> ${info.bend}:\n  match x:`);
        for (const v of info.variants) {
          const patVars = v.liveFieldAnTTs.map((_, i) => `a${i}`).join(", ");
          const bendExprs = v.liveFieldAnTTs.map((ft, i) => {
            const dec = decFor(v.liveFieldBends[i]!, ft, model.typeByAnTT);
            return dec ? `${dec}(a${i})` : `a${i}`;
          });
          mirrorDefs.push(`    case M_${v.antt}{${patVars}}:\n      ${v.bend}{${bendExprs.join(", ")}}`);
        }
        mirrorDefs.push("");

        const lem: string[] = [];
        if (info.canReify) {
          lem.push(`def reify_${info.antt}(x: ${info.bend}) -> Sigma<&2, &1, ${info.elType}, m => {${info.decName}(m) == x : ${info.bend}}>:\n  match x:`);
          for (const v of info.variants) {
            const patVars = v.liveFieldAnTTs
              .map((ft, i) => (model.typeByAnTT.get(ft)!.isData && v.bend !== "Tuple" ? `+a${i}` : `a${i}`))
              .join(", ");
            lem.push(`    case ${v.bend}{${patVars}}:`);
            const mirroredFields = v.liveFieldAnTTs
              .map((ft, i) => ({ idx: i, fInfo: model.typeByAnTT.get(ft)! }))
              .filter((r) => r.fInfo.canReify);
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
              const fInfo = model.typeByAnTT.get(ft)!;
              return fInfo.canReify ? `${fInfo.encName}(${fInfo.decName}(a${i}))` : `a${i}`;
            });
            for (let i = 0; i < v.liveFieldAnTTs.length; i++) {
              const fInfo = model.typeByAnTT.get(v.liveFieldAnTTs[i]!)!;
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
              const fInfo = model.typeByAnTT.get(v.liveFieldAnTTs[i]!)!;
              return fb === "U32" || fb === "Char" || fInfo.isData ? `+a${i}` : `a${i}`;
            }).join(", ");
            lem.push(`    case ${v.bend}{${patVars}}:`);
            const lhsFields = v.liveFieldAnTTs.map((ft, i) => {
              const fb = v.liveFieldBends[i]!;
              const enc = encFor(fb, ft, model.typeByAnTT);
              const dec = decFor(fb, ft, model.typeByAnTT);
              return enc && dec ? `${dec}(${enc}(a${i}))` : `a${i}`;
            });
            const rhsFields = v.liveFieldAnTTs.map((_, i) => `a${i}`);
            for (let i = 0; i < v.liveFieldAnTTs.length; i++) {
              const de = decEncFor(v.liveFieldBends[i]!, v.liveFieldAnTTs[i]!, model.typeByAnTT);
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
  }
  return { mirrorDefs, mirrorLemmas };
}

function emitTrieHelper(
  out: string[],
  prefix: string,
  retTy: string,
  lazyFn: string,
  extraParams: string,
  extraArgs: string,
  fallbackExpr: string,
  entries: readonly [string, string][],
): string {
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
        const [k, exprStr] = es[i]!;
        chain = `${lazyFn}(String.eq(s, ${quote(k)}), _ => ${exprStr}, _ => ${chain})`;
      }
      out.push(`def ${fnName}(${extraParams ? extraParams + ", " : ""}+s: String) -> ${retTy}:\n  ${chain}\n`);
      return fnName;
    }
    let nilExpr = fallbackExpr;
    const byChar = new Map<number, [string, string][]>();
    for (const [k, exprStr] of es) {
      if (k === "") { nilExpr = exprStr; continue; }
      const code = k.codePointAt(0) ?? 0;
      const list = byChar.get(code) ?? [];
      list.push([k.slice(1), exprStr]);
      byChar.set(code, list);
    }
    const sorted = [...byChar.entries()].sort((a, b) => a[0] - b[0]);
    const goName = fresh("go");
    const body = charSearch(sorted, (bucket) => {
      if (bucket.length === 1) {
        const [rest, exprStr] = bucket[0]!;
        return `${lazyFn}(String.eq(r, ${quote(rest)}), _ => ${exprStr}, _ => ${fallbackExpr})`;
      }
      const child = emitNode(fresh("n"), bucket);
      return `${child}(${extraArgs ? extraArgs + ", " : ""}r)`;
    });
    out.push(`def ${goName}(${extraParams ? extraParams + ", " : ""}+c: U32, +r: String) -> ${retTy}:\n  ${body}\n`);
    out.push(`def ${fnName}(${extraParams ? extraParams + ", " : ""}+s: String) -> ${retTy}:\n  match s:\n    case SNil{}: ${nilExpr}\n    case SCon{Chr{c}, r}: ${goName}(${extraArgs ? extraArgs + ", " : ""}c, r)\n`);
    return fnName;
  };
  return emitNode(prefix, entries);
}

// ---------------------------------------------------------------------------
// 15. Rewriting helpers for mean_* proofs
// ---------------------------------------------------------------------------

function expandEncPattern(
  bendType: string,
  code: string,
  pat: string,
  model: CrateModel,
): string {
  const trimmed = pat.trim();
  if (bendType === "U32") return `U32.to_nat(${trimmed})`;
  if (bendType === "Char") {
    if (trimmed.startsWith("Chr{") && trimmed.endsWith("}")) return `U32.to_nat(${trimmed.slice(4, -1).trim()})`;
    return `char_to_nat(${trimmed})`;
  }
  const ti = model.typeByCode.get(code)!;
  if (!ti.encName) return trimmed;
  if (ti.kind === "indexed") {
    for (const v of ti.variants) {
      if (trimmed.startsWith(v.bend + "{") && trimmed.endsWith("}")) {
        const inner = trimmed.slice(v.bend.length + 1, -1).trim();
        const rawFields = inner ? splitCommas(inner) : [];
        if (rawFields.length !== v.allFields.length) continue;
        const outFields: string[] = [];
        let li = 0;
        for (let i = 0; i < v.allFields.length; i++) {
          if (v.allFields[i]!.erased || v.allFields[i]!.proof) continue;
          const ft = v.liveFieldAnTTs[li]!;
          const fb = v.liveFieldBends[li]!;
          li++;
          const fTi = model.typeByAnTT.get(ft)!;
          if (fTi.kind === "indexed") {
            const subArgs = typeArgs(fb);
            const idxPass = fTi.indexParams.map((_, k) => subArgs[k]!).join(", ");
            outFields.push(`${fTi.encName}(${idxPass}, ${rawFields[i]!})`);
          } else {
            outFields.push(expandEncPattern(fb, fTi.code, rawFields[i]!, model));
          }
        }
        return `M_${v.antt}{${outFields.join(", ")}}`;
      }
    }
    const subArgs = typeArgs(bendType);
    const idxPass = ti.indexParams.map((_, k) => subArgs[k]!).join(", ");
    return `${ti.encName}(${idxPass}, ${trimmed})`;
  }
  if (ti.kind === "family") {
    const idxArg = bendType.slice(bendType.indexOf("(") + 1, -1).trim();
    const fc = ti.familyCases.find((c) => c.idxPat === idxArg);
    if (fc) {
      const fTi = model.typeByAnTT.get(fc.fieldAnTT)!;
      return `M_${fc.ctorAnTT}{${expandEncPattern(fc.fieldBend, fTi.code, trimmed, model)}}`;
    }
    return `${ti.encName}(${idxArg}, ${trimmed})`;
  }
  if (ti.kind === "dep_sigma" && ti.depSigmaExtra) {
    const ex = ti.depSigmaExtra;
    if (trimmed.startsWith(`${ex.ctorBend}{`) && trimmed.endsWith("}")) {
      const inner = trimmed.slice(ex.ctorBend!.length + 1, -1).trim();
      const rawFields = inner ? splitCommas(inner) : [];
      if (ti.depSigmaKind === "proof_erased" && rawFields.length === 2) {
        const fTi = model.typeByAnTT.get(ex.valAnTT!)!;
        return `M_${ex.ctorAnTT}{${expandEncPattern(ex.valType!, fTi.code, rawFields[0]!, model)}}`;
      }
      if ((ti.depSigmaKind === "family_pair" || ti.depSigmaKind === "wrap_family") && rawFields.length === 2) {
        const f0 = rawFields[0]!.trim();
        const famTi = model.typeByAnTT.get(ex.familyAnTT!)!;
        const fc = famTi.familyCases.find((c) => c.idxPat === f0);
        const f1Exp = fc
          ? `M_${fc.ctorAnTT}{${expandEncPattern(fc.fieldBend, model.typeByAnTT.get(fc.fieldAnTT)!.code, rawFields[1]!, model)}}`
          : `enc_${ex.familyAnTT}(${f0}, ${rawFields[1]!})`;
        return `M_${ex.ctorAnTT}{${f0}, ${f1Exp}}`;
      }
    }
    if (ti.depSigmaKind === "proof_erased") {
      const freeVars = [...bendType.matchAll(/\b([a-z]\w*)\b/g)].map((m) => m[1]!);
      const boundVar = /^&(\w+):/.exec(bendType)?.[1];
      const extras = [...new Set(freeVars.filter((v) => v !== boundVar && !/^\d+n$/.test(v)))];
      return `${ti.encName}(${extras.length ? extras.join(", ") + ", " : ""}${trimmed})`;
    }
    return `${ti.encName}(${trimmed})`;
  }
  for (const v of ti.variants) {
    if (trimmed.startsWith(v.bend + "{") && trimmed.endsWith("}")) {
      const inner = trimmed.slice(v.bend.length + 1, -1).trim();
      const rawFields = inner ? splitCommas(inner) : [];
      if (rawFields.length !== v.allFields.length) continue;
      const outFields: string[] = [];
      let li = 0;
      for (let i = 0; i < v.allFields.length; i++) {
        if (v.allFields[i]!.erased || v.allFields[i]!.proof) continue;
        const ft = v.liveFieldAnTTs[li]!;
        const fb = v.liveFieldBends[li]!;
        li++;
        outFields.push(expandEncPattern(fb, model.typeByAnTT.get(ft)!.code, rawFields[i]!, model));
      }
      return `M_${v.antt}{${outFields.join(", ")}}`;
    }
  }
  return `${ti.encName}(${trimmed})`;
}

/**
 * Rewrite `dec_Text(enc_Text(x))`, `U32.from_nat(U32.to_nat(x))`, `dec_enc_*`, `Nat.add(x, 1n) == 1n+x`, etc.
 */
function rewriteEqualitySteps(
  startExpr: string,
  makeMotive: (mid: string) => string,
  model: CrateModel,
  fnHasSucApp: boolean,
  fnByBend: Map<string, FnEntry[]>,
  fnSpecNames: Set<string>,
  steps: string[],
): string {
  let rhs = startExpr;
  const isCalledCrateFn = (bendOp: string) => {
    const entries = fnByBend.get(bendOp);
    return entries !== undefined && entries.some((e) => fnSpecNames.has(e.antt));
  };

  // First rewrite any direct `dec_T(enc_T(x))` or `U32.from_nat(U32.to_nat(x))` or `char_from_nat(char_to_nat(x))`
  const roundtrips: [string, string, string][] = [
    ["U32.from_nat(U32.to_nat(", "))", "u32_from_to"],
    ["char_from_nat(char_to_nat(", "))", "char_from_to"],
  ];
  for (const ti of model.types) {
    if (ti.decName && ti.encName && ti.decEncName) {
      roundtrips.push([`${ti.decName}(${ti.encName}(`, "))", ti.decEncName]);
    }
  }

  let changed = true;
  let guard = 0;
  while (changed && guard++ < 24) {
    changed = false;
    const prev = rhs;

    for (const [openStr, closeStr, lem] of roundtrips) {
      const idx = rhs.indexOf(openStr);
      if (idx < 0) continue;
      let depth = 0;
      let end = -1;
      for (let j = idx + openStr.length; j < rhs.length; j++) {
        if (rhs[j] === "(") depth++;
        else if (rhs[j] === ")") {
          if (depth === 0) { end = j; break; }
          depth--;
        }
      }
      if (end < 0 || !rhs.slice(end).startsWith(closeStr)) continue;
      const arg = rhs.slice(idx + openStr.length, end);
      const before = rhs.slice(0, idx);
      const after = rhs.slice(end + closeStr.length);
      steps.push(`%${lem}(${arg}) : ${makeMotive(`${before}_${after}`)}`);
      rhs = `${before}${arg}${after}`;
      changed = true;
      break;
    }
    if (changed) continue;

    if (!fnHasSucApp && (rhs.match(/\(1n\+/g) ?? []).length <= 20) {
      const hit = findSucc(rhs);
      if (hit) {
        const [before, x, after] = hit;
        steps.push(`%succ(${x}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Nat.add(${x}, 1n)${after}`;
        changed = true;
        continue;
      }
    }
    if (!isCalledCrateFn("Nat.double")) {
      const hit = findCall(rhs, "Nat.double");
      if (hit && hit[1].length === 1) {
        const [before, [x], after] = hit;
        steps.push(`%nat_double(${x}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Nat.mul(${x}, 2n)${after}`;
        changed = true;
        continue;
      }
    }
    if (!isCalledCrateFn("Nat.is_gt")) {
      const hit = findCall(rhs, "Nat.is_gt");
      if (hit && hit[1].length === 2) {
        const [before, [a, b], after] = hit;
        steps.push(`%nat_gt(${a}, ${b}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Nat.is_lt(${b}, ${a})${after}`;
        changed = true;
        continue;
      }
    }
    if (!isCalledCrateFn("Nat.is_ge")) {
      const hit = findCall(rhs, "Nat.is_ge");
      if (hit && hit[1].length === 2) {
        const [before, [a, b], after] = hit;
        steps.push(`%nat_ge(${a}, ${b}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Nat.is_le(${b}, ${a})${after}`;
        changed = true;
        continue;
      }
    }
    if (!isCalledCrateFn("Nat.cmp")) {
      const hit = findCall(rhs, "Nat.cmp");
      if (hit && hit[1].length === 2) {
        const [before, [a, b], after] = hit;
        steps.push(`%nat_cmp_cond(${a}, ${b}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Bool.pick(Cmp, Nat.is_lt(${a}, ${b}), LT{}, Bool.pick(Cmp, Nat.is_eq(${a}, ${b}), EQ{}, GT{}))${after}`;
        changed = true;
        continue;
      }
    }
    if (!isCalledCrateFn("Nat.divmod")) {
      const hit = findCall(rhs, "Nat.divmod");
      if (hit && hit[1].length === 2) {
        const [before, [a, b], after] = hit;
        steps.push(`%nat_divmod_eq(${a}, ${b}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}Bool.pick(Pair(Nat, Nat), Nat.is_eq(${b}, 0n), Tuple{0n, ${a}}, Tuple{Nat.div(${a}, ${b}), Nat.mod(${a}, ${b})})${after}`;
        changed = true;
        continue;
      }
    }
    const u32Cmps: [string, string, (a: string, b: string) => string][] = [
      ["U32.is_eq", "u32_is_eq_nat", (a, b) => `Nat.is_eq(U32.to_nat(${a}), U32.to_nat(${b}))`],
      ["U32.is_lt", "u32_is_lt_nat", (a, b) => `Nat.is_lt(U32.to_nat(${a}), U32.to_nat(${b}))`],
      ["U32.is_le", "u32_is_le_nat", (a, b) => `Nat.is_le(U32.to_nat(${a}), U32.to_nat(${b}))`],
      ["U32.is_gt", "u32_is_gt_nat", (a, b) => `Nat.is_lt(U32.to_nat(${b}), U32.to_nat(${a}))`],
      ["U32.is_ge", "u32_is_ge_nat", (a, b) => `Nat.is_le(U32.to_nat(${b}), U32.to_nat(${a}))`],
      ["U32.cmp", "u32_cmp_cond", (a, b) => `Bool.pick(Cmp, Nat.is_lt(U32.to_nat(${a}), U32.to_nat(${b})), LT{}, Bool.pick(Cmp, Nat.is_eq(U32.to_nat(${a}), U32.to_nat(${b})), EQ{}, GT{}))`],
      ["Char.is_eq", "char_is_eq_nat", (a, b) => `Nat.is_eq(char_to_nat(${a}), char_to_nat(${b}))`],
    ];
    for (const [opName, lem, expand] of u32Cmps) {
      if (isCalledCrateFn(opName)) continue;
      const hit = findCall(rhs, opName);
      if (hit && hit[1].length === 2) {
        const [before, [a, b], after] = hit;
        steps.push(`%${lem}(${a}, ${b}) : ${makeMotive(`${before}_${after}`)}`);
        rhs = `${before}${expand(a!, b!)}${after}`;
        changed = true;
        break;
      }
    }
    if (rhs !== prev) changed = true;
  }

  return rhs;
}

// ---------------------------------------------------------------------------
// 16. Main Generator: Emit EffectsCore.bend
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

/**
 * Emit `dec_Fn*`, `dec_IO*`, `dec_Frames*`, `dec_After*`, `dec_Step*`, and all
 * meaning proofs AFTER `meaning.bend` (so `run(d_*(), ...)` is in scope!).
 */
function emitEffectsAndProofs(
  model: CrateModel,
  catalog: Catalog,
  knownLaws: Map<string, BackLaw[]>,
  handleCtx: ReturnType<typeof collectCrateHandleParams>,
  deferredCallFns: Set<string>,
  opaqueAnsTypes: Map<string, { tyTag: string; emitTag: string; stepAnTT: string; bend: string; antt: string }>,
  preEmittedPureClosures: Set<string>,
  preferSucc: boolean,
  out: string[],
  checked: string[],
  coveredArms: Set<string>,
): void {
  const fnByBend = new Map<string, FnEntry[]>();
  for (const f of model.fns) {
    const list = fnByBend.get(f.bend) ?? [];
    list.push(f);
    fnByBend.set(f.bend, list);
  }

  // Format handle parameters list for dec_* functions (placed AFTER v: Val!).
  const hParamDecl = (excludeAnTT?: string) => {
    const parts: string[] = [];
    if (handleCtx.hasOpaqueHidden) parts.push("-b2r_H: Type");
    for (const sp of handleCtx.slots) {
      if (sp.antt === excludeAnTT) continue;
      parts.push(sp.isData ? `+${sp.paramName}: Maybe<&2, ${sp.bend}>` : `${sp.paramName}: Maybe<&1, ${sp.bend}>`);
    }
    return parts;
  };
  const hParamNames = (replaceSlot?: Map<string, string>) => {
    const parts: string[] = [];
    if (handleCtx.hasOpaqueHidden) parts.push("b2r_H");
    for (const sp of handleCtx.slots) {
      parts.push(replaceSlot?.get(sp.paramName) ?? sp.paramName);
    }
    return parts;
  };
  const hNoneArgs = (setSlot?: Map<string, string>, hiddenTy?: string) => {
    const parts: string[] = [];
    if (handleCtx.hasOpaqueHidden) parts.push(hiddenTy ?? "Unit");
    for (const sp of handleCtx.slots) {
      parts.push(setSlot?.get(sp.paramName) ?? "None{}");
    }
    return parts;
  };

  // --- A. Synthesize `dec_Fn*` for closures (local constructors + handle slots) ---
  const closureNeedsHandles = (cl: ClosureMeta) =>
    cl.hasHandle || cl.localCtors.some((lc) => lc.fieldAnTTs.some((ft) => model.typeByAnTT.get(ft)?.hasHandleCtor));

  for (const cl of model.closures.values()) {
    if (cl.isIO) continue;
    if (!cl.dispatchDefName) continue;
    if (preEmittedPureClosures.has(cl.antt)) continue;
    const dispDef = catalog.specs.defs.get(cl.dispatchDefName)!;
    const hDecl = hParamDecl();
    const params = [`+f: M_${cl.antt}`, ...hDecl].join(", ");
    const casesOut: string[] = [];
    const decFnUsed = new Set<string>();

    if (!closureNeedsHandles(cl)) {
      for (const lc of cl.localCtors) {
        const fVars = lc.fieldAnTTs.map((_, i) => `fv${i}`);
        const patVars = fVars.map((v) => `+${v}`).join(", ");
        const scope: Scope = new Map();
        const postSubst = new Map<string, string>();
        for (let i = 0; i < lc.fieldAnTTs.length; i++) {
          const ft = lc.fieldAnTTs[i]!;
          const fTi = model.typeByAnTT.get(ft)!;
          const fb = ft === "ℕ" ? "Nat" : ft === "Bool" ? "Bool" : fTi.bend;
          const decExpr = simpleDecodeExpr(fVars[i]!, fb, ft, model);
          if (!decExpr) throw new FallbackReason(`cannot decode closure field ${ft} in ${lc.tag}`);
          scope.set(`cap_${i}`, { text: `cap_${i}`, type: fb });
          postSubst.set(`cap_${i}`, decExpr);
        }
        const argNames = cl.argBends.map((_, i) => `arg${i}`);
        for (let i = 0; i < argNames.length; i++) {
          scope.set(argNames[i]!, { text: argNames[i]!, type: cl.argBends[i]! });
        }
        const ctorExpr = expr(lc.tag, ...lc.fieldAnTTs.map((_, i) => expr(`cap_${i}`)));
        const ioAns = io(cl.retBend);
        if (ioAns) {
          const hint = readHintExpr(catalog, ctorExpr, cl.bend, scope, decFnUsed, preferSucc);
          let bodyText = hint.text;
          for (const [k, v] of postSubst) bodyText = substVar(bodyText, k, v);
          casesOut.push(`    case M_${lc.tag}{${patVars}}:\n      ${bodyText}`);
          continue;
        }
        const selected = select(catalog, dispDef, [ctorExpr, ...argNames.map((a) => expr(a))], decFnUsed);
        const hint = readHintExpr(catalog, selected, cl.retBend, scope, decFnUsed, preferSucc);
        let bodyText = hint.text;
        for (const [k, v] of postSubst) bodyText = substVar(bodyText, k, v);
        const lamHead = argNames.map((a) => `${a} => `).join("");
        casesOut.push(`    case M_${lc.tag}{${patVars}}:\n      (${lamHead}${bodyText})`);
      }
      out.push(`def dec_${cl.antt}(+f: M_${cl.antt}) -> ${cl.bend}:\n  match f:\n${casesOut.join("\n")}\n`);
    } else if (cl.localCtors.length > 0) {
      // Handle-capturing or mixed handle + local constructors (e.g. p693, p694, p708, p714):
      const localCases: string[] = [];
      for (const lc of cl.localCtors) {
        const fVars = lc.fieldAnTTs.map((_, i) => `fv${i}`);
        const handleFieldIdxs: { idx: number; sp: HandleParamSpec }[] = [];
        const scope: Scope = new Map();
        const postSubst = new Map<string, string>();
        for (let i = 0; i < lc.fieldAnTTs.length; i++) {
          const ft = lc.fieldAnTTs[i]!;
          const fTi = model.typeByAnTT.get(ft)!;
          if (fTi.hasHandleCtor) {
            const sp = handleCtx.byAnTT.get(ft)?.[0];
            if (!sp) throw new FallbackReason(`missing handle slot for captured ${ft}`);
            handleFieldIdxs.push({ idx: i, sp });
            scope.set(`cap_${i}`, { text: `hv_${i}`, type: fTi.bend });
          } else {
            const fb = ft === "ℕ" ? "Nat" : ft === "Bool" ? "Bool" : fTi.bend;
            const decExpr = simpleDecodeExpr(fVars[i]!, fb, ft, model);
            if (!decExpr) throw new FallbackReason(`cannot decode captured field ${ft} in ${lc.tag}`);
            scope.set(`cap_${i}`, { text: `cap_${i}`, type: fb });
            postSubst.set(`cap_${i}`, decExpr);
          }
        }
        const ctorExpr = expr(lc.tag, ...lc.fieldAnTTs.map((_, i) => expr(`cap_${i}`)));
        const hint = readHintExpr(catalog, ctorExpr, cl.bend, scope, decFnUsed, preferSucc);
        let bodyText = hint.text;
        for (const [k, v] of postSubst) bodyText = substVar(bodyText, k, v);
        const patParts = lc.fieldAnTTs.map((ft, i) => {
          const hf = handleFieldIdxs.find((x) => x.idx === i);
          return hf ? `M_${model.typeByAnTT.get(ft)!.handleCtorAnTT}{0n}` : `+fv${i}`;
        });
        let wrapped = `Some{${bodyText}}`;
        if (handleFieldIdxs.length === 1) {
          const hf = handleFieldIdxs[0]!;
          const mv = hf.sp.isData ? `+hv_${hf.idx}` : `hv_${hf.idx}`;
          wrapped = `match ${hf.sp.paramName}:\n        case None{}: None{}\n        case Some{${mv}}: ${wrapped}`;
        } else if (handleFieldIdxs.length > 1) {
          const sorted = [...handleFieldIdxs].sort(
            (a, b) => handleCtx.slots.findIndex((s) => s.paramName === a.sp.paramName) - handleCtx.slots.findIndex((s) => s.paramName === b.sp.paramName),
          );
          const scrut = sorted.map((hf) => hf.sp.paramName).join(" ");
          const somePats = sorted.map((hf) => `Some{${hf.sp.isData ? "+" : ""}hv_${hf.idx}}`).join(" ");
          const wildPats = sorted.map(() => "_").join(" ");
          wrapped = `match ${scrut}:\n        case ${somePats}: ${wrapped}\n        case ${wildPats}: None{}`;
        }
        localCases.push(`    case M_${lc.tag}{${patParts.join(", ")}}:\n      ${wrapped}`);
      }
      if (cl.hasHandle && cl.handleCtor) {
        const spSelf = handleCtx.byAnTT.get(cl.antt)?.[0];
        if (spSelf) localCases.push(`    case M_${cl.handleCtor}{0n}:\n      ${spSelf.paramName}`);
      }
      localCases.push(`    case _:\n      None{}`);
      out.push(`def dec_${cl.antt}(${params}) -> Maybe<&1, ${cl.bend}>:\n  match f:\n${localCases.join("\n")}\n`);
    }
  }

  // --- B. Synthesize `dec_IO*` for stored IO programs (`start_IO*`) ---
  for (const cl of model.closures.values()) {
    if (!cl.isIO || !cl.dispatchDefName) continue;
    const hDecl = hParamDecl();
    const casesOut: string[] = [];
    for (const lc of cl.localCtors) {
      const fVars = lc.fieldAnTTs.map((_, i) => `fv${i}`);
      const handleFieldIdxs: { idx: number; sp: HandleParamSpec }[] = [];
      const scope: Scope = new Map();
      const postSubst = new Map<string, string>();
      for (let i = 0; i < lc.fieldAnTTs.length; i++) {
        const ft = lc.fieldAnTTs[i]!;
        const fTi = model.typeByAnTT.get(ft)!;
        if (fTi.hasHandleCtor) {
          const sp = handleCtx.byAnTT.get(ft)?.[0];
          if (!sp) throw new FallbackReason(`missing handle slot for IO capture ${ft}`);
          handleFieldIdxs.push({ idx: i, sp });
          scope.set(`cap_${i}`, { text: `hv_${i}`, type: fTi.bend });
        } else {
          const fb = ft === "ℕ" ? "Nat" : ft === "Bool" ? "Bool" : fTi.bend;
          const decExpr = simpleDecodeExpr(fVars[i]!, fb, ft, model);
          if (!decExpr) throw new FallbackReason(`cannot decode IO capture ${ft} in ${lc.tag}`);
          scope.set(`cap_${i}`, { text: `cap_${i}`, type: fb });
          postSubst.set(`cap_${i}`, decExpr);
        }
      }
      const ctorExpr = expr(lc.tag, ...lc.fieldAnTTs.map((_, i) => expr(`cap_${i}`)));
      const hint = readHintExpr(catalog, ctorExpr, cl.bend, scope, new Set(), preferSucc);
      let bodyText = hint.text;
      for (const [k, v] of postSubst) bodyText = substVar(bodyText, k, v);
      const patParts = lc.fieldAnTTs.map((ft, i) => {
        const hf = handleFieldIdxs.find((x) => x.idx === i);
        return hf ? `M_${model.typeByAnTT.get(ft)!.handleCtorAnTT}{0n}` : `+fv${i}`;
      });
      let wrapped = `Some{${bodyText}}`;
      if (handleFieldIdxs.length === 1) {
        const hf = handleFieldIdxs[0]!;
        const mv = hf.sp.isData ? `+hv_${hf.idx}` : `hv_${hf.idx}`;
        wrapped = `match ${hf.sp.paramName}:\n        case None{}: None{}\n        case Some{${mv}}: ${wrapped}`;
      } else if (handleFieldIdxs.length > 1) {
        const sorted = [...handleFieldIdxs].sort(
          (a, b) => handleCtx.slots.findIndex((s) => s.paramName === a.sp.paramName) - handleCtx.slots.findIndex((s) => s.paramName === b.sp.paramName),
        );
        const scrut = sorted.map((hf) => hf.sp.paramName).join(" ");
        const somePats = sorted.map((hf) => `Some{${hf.sp.isData ? "+" : ""}hv_${hf.idx}}`).join(" ");
        const wildPats = sorted.map(() => "_").join(" ");
        wrapped = `match ${scrut}:\n        case ${somePats}: ${wrapped}\n        case ${wildPats}: None{}`;
      }
      casesOut.push(`    case M_${lc.tag}{${patParts.join(", ")}}:\n      ${wrapped}`);
    }
    if (cl.hasHandle && cl.handleCtor) {
      const spSelf = handleCtx.byAnTT.get(cl.antt)?.[0];
      if (spSelf) {
        casesOut.push(`    case M_${cl.handleCtor}{0n}:\n      ${spSelf.paramName}`);
      }
    }
    casesOut.push(`    case _:\n      None{}`);
    const params = [`+x: M_${cl.antt}`, ...hDecl].join(", ");
    out.push(`def dec_${cl.antt}(${params}) -> Maybe<&1, ${cl.bend}>:\n  match x:\n${casesOut.join("\n")}\n`);
  }

  // --- C. Synthesize `dec_Frames*` ---
  for (const fm of model.frames.values()) {
    const stepMeta = model.steps.get(fm.stepAnTT)!;
    const retTy = stepMeta.isIO ? `IO.OP<Maybe<&1, ${stepMeta.resBend}>>` : `Maybe<&1, ${stepMeta.resBend}>`;
    const ansIsData = isBendData(catalog, fm.ansBend);
    const hDecl = hParamDecl();
    const params = [`fr: M_${fm.framesAnTT}`, `${ansIsData ? "+" : ""}b2r_ans: ${fm.ansBend}`, ...hDecl].join(", ");
    const resumeDef = catalog.specs.defs.get(fm.resumeDefName)!;
    const casesOut: string[] = [];

    for (const c of fm.constructors) {
      const fVars = c.fieldAnTTs.map((_, i) => `fv${i}`);
      const patParts: string[] = [];
      const scope: Scope = new Map();
      const handleFieldIdxs: { idx: number; sp: HandleParamSpec }[] = [];
      let recIdx = -1;
      for (let i = 0; i < c.fieldAnTTs.length; i++) {
        const ft = c.fieldAnTTs[i]!;
        if (ft === fm.framesAnTT) {
          recIdx = i;
          patParts.push(fVars[i]!);
          const hArgs = hParamNames();
          const recCall = hArgs.length ? `b2r_k => dec_${fm.framesAnTT}(${fVars[i]!}, b2r_k, ${hArgs.join(", ")})`
            : `b2r_k => dec_${fm.framesAnTT}(${fVars[i]!}, b2r_k)`;
          scope.set(`ff_${i}`, { text: `(${recCall})`, type: `@_:${fm.ansBend} -> ${retTy}` });
        } else {
          const fTi = model.typeByAnTT.get(ft)!;
          if (fTi.hasHandleCtor) {
            const sp = handleCtx.byAnTT.get(ft)?.[0];
            if (!sp) throw new FallbackReason(`missing handle slot in Frames ${c.tag}`);
            handleFieldIdxs.push({ idx: i, sp });
            patParts.push(`M_${fTi.handleCtorAnTT}{0n}`);
            scope.set(`ff_${i}`, { text: `hv_${i}`, type: fTi.bend });
          } else {
            patParts.push(`+${fVars[i]!}`);
            const fb = ft === "ℕ" ? "Nat" : ft === "Bool" ? "Bool" : fTi.bend;
            const decExpr = simpleDecodeExpr(fVars[i]!, fb, ft, model);
            if (!decExpr) throw new FallbackReason(`cannot decode Frames field ${ft} in ${c.tag}`);
            scope.set(`ff_${i}`, { text: decExpr, type: fb });
          }
        }
      }
      scope.set("b2r_ans", { text: "b2r_ans", type: fm.ansBend });
      const ctorExpr = expr(c.tag, ...c.fieldAnTTs.map((_, i) => expr(`ff_${i}`)));
      const selected = select(catalog, resumeDef, [ctorExpr, expr("b2r_ans")]);
      const hint = readHintExpr(catalog, selected, stepMeta.isIO ? `IO.OP<${stepMeta.resBend}>` : stepMeta.resBend, scope, new Set(), preferSucc);
      const alreadyDec = hint.text.trim().startsWith(`(b2r_k => dec_${fm.framesAnTT}(`) || hint.text.trim().startsWith(`dec_${fm.framesAnTT}(`);
      let bodyExpr = stepMeta.isIO
        ? liftIOExprToMaybe(hint.text, stepMeta.resBend)
        : alreadyDec
          ? hint.text
          : `Some{${hint.text}}`;
      // Fix `dec_Frames` calls that Reader emitted with `IO.OP<R>` instead of `Maybe<&1, R>`:
      // Reader emits `K.probe(r)(Maybe<&1, Nat>, (b2r_k => dec_Frames...(fv0, b2r_k)))` directly when `recIdx >= 0`!
      // Also rewrite `Nat.add(x, 1n)` -> `1n+x` if needed? Wait: `K.all` uses `1n+n`, let's check what Reader produced!
      // Reader produces `Nat.add(b2r_ans, 1n)` from AnTT `(b2r_answer) + (1)`! Wait: in `p625`, `K.all` has `1n+n`, so in `dec_Frames` if we use `1n+b2r_ans` vs `Nat.add(b2r_ans, 1n)`:
      // Let's check: does `K.all`'s `Back.bend` use `(1n+n)`? YES! Let's check with `Reader` `attempt` choices — Reader tries BOTH `Nat.add(x, 1n)` and `(1n+x)`!
      // We can pick the exact form matching `K` via `tryLaw` or check if `1n+` matches `K`!
      if (handleFieldIdxs.length === 0) {
        casesOut.push(`    case M_${c.tag}{${patParts.join(", ")}}:\n      ${bodyExpr}`);
      } else if (handleFieldIdxs.length === 1) {
        const hf = handleFieldIdxs[0]!;
        const mv = hf.sp.isData ? `+hv_${hf.idx}` : `hv_${hf.idx}`;
        const failVal = stepMeta.isIO ? "Emit{None{}}" : "None{}";
        casesOut.push(
          `    case M_${c.tag}{${patParts.join(", ")}}:\n      match ${hf.sp.paramName}:\n        case None{}: ${failVal}\n        case Some{${mv}}: ${bodyExpr}`,
        );
      } else {
        throw new FallbackReason(`multiple handles in Frames ${c.tag}`);
      }
      void recIdx;
    }
    if (casesOut.some((c) => c.includes("Handle{0n}"))) {
      casesOut.push(`    case _:\n      ${stepMeta.isIO ? "Emit{None{}}" : "None{}"}`);
    }
    out.push(`def dec_${fm.framesAnTT}(${params}) -> ${retTy}:\n  match fr:\n${casesOut.join("\n")}\n`);
  }

  // --- D. Synthesize `dec_After*` for every `After*` datatype ---
  // Note: for `After*` that are simple non-stuck continuations, we can STILL use `dec_After*` + `mean_resume_After*`,
  // OR inline `run(d_resume_After*(), ...)` directly inside `dec_Step*`!
  // Let's decide per `After*`:
  // - If `resume_After*` DOES NOT destructure `ans` AND `ans` is NOT matched inside `K` (e.g. `p46`, `p624`, `p149`, `p162`, `p164`, `p625`, `p4`, `p9`, `p59`, `p676`):
  //   Inline `run(d_resume_After*(), ...)` directly inside `dec_Step*`! (ZERO `dec_After*` needed; `resume_After*` executes DIRECTLY on `spec()` inside `mean_*`!)
  // - If `resume_After*` DOES destructure `ans` (like `p143` `IO.try`, `p158` `IO.join`, `p621` `share`, `p658`, `p660`, `p662`, `p663`):
  //   Use `dec_After*` + `mean_resume_After*`! That handles stuck `IO.pass`, `IO.join.go`, and nested `match ans` cleanly without funext!
  const useDecAfter = new Set<string>();
  // Check if any `resume_After*` has `+ (1)` while `preferSucc` is true (e.g. `p710`: avoids needing funext for `Nat.add(ans, 1n) == 1n+ans` inside lambdas!)
  for (const af of model.afters.values()) {
    if (af.destructuresAns) {
      useDecAfter.add(af.afterAnTT);
      continue;
    }
    if (preferSucc && af.ansBend === "Nat") {
      const rDef = model.defsByName.get(af.resumeDefName);
      if (rDef?.eqs.some((e) => e.rawR.includes(") + (1)"))) {
        useDecAfter.add(af.afterAnTT);
      }
    }
  }
  // Check if any `BackLaw` has `_reply` (meaning `K` got stuck on the IO reply `ans`, e.g., `p143`, `p158`, `p621` `share`!):
  for (const laws of knownLaws.values()) {
    for (const bl of laws) {
      if (bl.suffix.includes("_reply")) {
        // Mark all After* in this crate as `useDecAfter`? Only those whose answer matches or all in crate!
        for (const af of model.afters.values()) useDecAfter.add(af.afterAnTT);
      }
    }
  }

  // Emit `dec_After*` for those in `useDecAfter` (we extract the exact continuation expression from `knownLaws` or `Reader`!).
  const decAfterInfo = new Map<string, { params: string; callPrefix: string; retTy: string; ansIsData: boolean; ctorBodies: Map<string, string> }>();
  for (const af of model.afters.values()) {
    if (!useDecAfter.has(af.afterAnTT)) continue;
    const stepMeta = model.steps.get(af.stepAnTT)!;
    const retTy = stepMeta.isIO ? `IO.OP<Maybe<&1, ${stepMeta.resBend}>>` : `Maybe<&1, ${stepMeta.resBend}>`;
    const ansIsData = isBendData(catalog, af.ansBend);
    const hDecl = hParamDecl();
    const params = [`next: M_${af.afterAnTT}`, `${ansIsData ? "+" : ""}b2r_ans: ${af.ansBend}`, ...hDecl].join(", ");
    const resumeDef = catalog.specs.defs.get(af.resumeDefName)!;
    const casesOut: string[] = [];
    const ctorBodies = new Map<string, string>();

    for (const c of af.constructors) {
      const fVars = c.fieldAnTTs.map((_, i) => `fv${i}`);
      const patParts: string[] = [];
      const handleFieldIdxs: { idx: number; sp: HandleParamSpec }[] = [];
      const scope: Scope = new Map();
      for (let i = 0; i < c.fieldAnTTs.length; i++) {
        const ft = c.fieldAnTTs[i]!;
        const fTi = model.typeByAnTT.get(ft)!;
        if (fTi.kind === "frames") {
          patParts.push(`+${fVars[i]!}`);
          const hArgs = hParamNames();
          const recCall = hArgs.length ? `b2r_k => dec_${ft}(${fVars[i]!}, b2r_k, ${hArgs.join(", ")})`
            : `b2r_k => dec_${ft}(${fVars[i]!}, b2r_k)`;
          const fMeta = model.frames.get(ft)!;
          scope.set(`af_${i}`, { text: `(${recCall})`, type: `@_:${fMeta.ansBend} -> ${retTy}` });
        } else if (fTi.hasHandleCtor) {
          const sp = handleCtx.byAnTT.get(ft)?.[0];
          if (!sp) throw new FallbackReason(`missing handle slot in After ${c.tag}`);
          handleFieldIdxs.push({ idx: i, sp });
          patParts.push(`M_${fTi.handleCtorAnTT}{0n}`);
          scope.set(`af_${i}`, { text: `hv_${i}`, type: fTi.bend });
        } else {
          patParts.push(`+${fVars[i]!}`);
          const fb = ft === "ℕ" ? "Nat" : ft === "Bool" ? "Bool" : fTi.bend;
          const decExpr = simpleDecodeExpr(fVars[i]!, fb, ft, model);
          if (!decExpr) throw new FallbackReason(`cannot decode After field ${ft} in ${c.tag}`);
          scope.set(`af_${i}`, { text: decExpr, type: fb });
        }
      }
      scope.set("b2r_ans", { text: "b2r_ans", type: af.ansBend });
      const ctorExpr = expr(c.tag, ...c.fieldAnTTs.map((_, i) => expr(`af_${i}`)));
      const selected = select(catalog, resumeDef, [ctorExpr, expr("b2r_ans")]);

      // Check if any BackLaw has a `_reply` matching this continuation!
      let bodyExpr: string | null = null;
      const wantResTy = stepMeta.isIO ? `IO.OP<${stepMeta.resBend}>` : stepMeta.resBend;
      for (const laws of knownLaws.values()) {
        const replyLaw = laws.find(
          (bl) =>
            bl.suffix.endsWith("_reply") &&
            bl.resultType === wantResTy &&
            bl.binders.some((b) => normBendType(b.type) === af.ansBend),
        );
        if (replyLaw && af.constructors.length === 1) {
          const ansBinder = replyLaw.binders.find((b) => normBendType(b.type) === af.ansBend)!;
          let lhsExpr = substVar(replyLaw.left, ansBinder.name, "b2r_ans");
          const boundNamesSet = new Set<string>([ansBinder.name]);
          let allHandlesBound = true;
          for (const hf of handleFieldIdxs) {
            const hBinder = replyLaw.binders.find((b) => !boundNamesSet.has(b.name) && normBendType(b.type) === hf.sp.bend);
            if (hBinder) {
              lhsExpr = substVar(lhsExpr, hBinder.name, `hv_${hf.idx}`);
              boundNamesSet.add(hBinder.name);
            } else {
              allHandlesBound = false;
            }
          }
          const unbound = replyLaw.binders.some(
            (b) => !boundNamesSet.has(b.name) && new RegExp(`\\b${b.name}\\b`).test(lhsExpr),
          );
          if (allHandlesBound && !unbound) {
            bodyExpr = stepMeta.isIO ? liftIOExprToMaybe(lhsExpr, stepMeta.resBend) : `Some{${lhsExpr}}`;
            break;
          }
        }
      }
      if (!bodyExpr) {
        const hint = readHintExpr(catalog, selected, stepMeta.isIO ? `IO.OP<${stepMeta.resBend}>` : stepMeta.resBend, scope, new Set());
        bodyExpr = stepMeta.isIO ? liftIOExprToMaybe(hint.text, stepMeta.resBend) : `Some{${hint.text}}`;
      }

      let wrapped = bodyExpr;
      if (handleFieldIdxs.length === 1) {
        const hf = handleFieldIdxs[0]!;
        const mv = hf.sp.isData ? `+hv_${hf.idx}` : `hv_${hf.idx}`;
        const failVal = stepMeta.isIO ? "Emit{None{}}" : "None{}";
        wrapped = `match ${hf.sp.paramName}:\n        case None{}: ${failVal}\n        case Some{${mv}}: ${wrapped}`;
      } else if (handleFieldIdxs.length > 1) {
        const sorted = [...handleFieldIdxs].sort(
          (a, b) => handleCtx.slots.findIndex((s) => s.paramName === a.sp.paramName) - handleCtx.slots.findIndex((s) => s.paramName === b.sp.paramName),
        );
        const scrut = sorted.map((hf) => hf.sp.paramName).join(" ");
        const somePats = sorted.map((hf) => `Some{${hf.sp.isData ? "+" : ""}hv_${hf.idx}}`).join(" ");
        const wildPats = sorted.map(() => "_").join(" ");
        const failVal = stepMeta.isIO ? "Emit{None{}}" : "None{}";
        wrapped = `match ${scrut}:\n        case ${somePats}: ${wrapped}\n        case ${wildPats}: ${failVal}`;
      }
      ctorBodies.set(c.tag, bodyExpr);
      casesOut.push(`    case M_${c.tag}{${patParts.join(", ")}}:\n      ${wrapped}`);
    }
    if (casesOut.some((c) => c.includes("Handle{0n}"))) {
      casesOut.push(`    case _:\n      ${stepMeta.isIO ? "Emit{None{}}" : "None{}"}`);
    }
    out.push(`def dec_${af.afterAnTT}(${params}) -> ${retTy}:\n  match next:\n${casesOut.join("\n")}\n`);
    decAfterInfo.set(af.afterAnTT, { params, callPrefix: `dec_${af.afterAnTT}`, retTy, ansIsData, ctorBodies });
  }

  // --- E. Synthesize `dec_Step*` for every `Step*` datatype ---
  for (const sm of model.steps.values()) {
    const resTi = model.typeByAnTT.get(sm.resAnTT)!;
    const retTy = sm.isIO
      ? `IO.OP<Maybe<&1, ${sm.resBend}>>`
      : sm.useElReturn
        ? `Maybe<&2, ${resTi.elType}>`
        : `Maybe<&1, ${sm.resBend}>`;
    const failExpr = sm.isIO ? "Emit{None{}}" : "None{}";
    const okWrap = (x: string) => (sm.isIO ? `Emit{Some{${x}}}` : `Some{${x}}`);
    const ansSlot = opaqueAnsTypes.get(sm.stepAnTT);
    const hDecl = hParamDecl();
    const extraAnsParam = ansSlot ? [`ans_slot: Maybe<&1, ${ansSlot.bend}>`] : [];
    const decParams = [`fuel: Nat`, `v: Val`, ...hDecl, ...extraAnsParam].join(", ");
    const passH = (replaceSlot?: Map<string, string>) => {
      const a = hParamNames(replaceSlot);
      if (ansSlot) a.push("ans_slot");
      return a.join(", ");
    };
    const passHWithAns = (ansVal: string, replaceSlot?: Map<string, string>) => {
      const a = hParamNames(replaceSlot);
      if (ansSlot) a.push(ansVal);
      return a.join(", ");
    };

    const casesOut: string[] = [];
    casesOut.push(`    case 0n _:\n      ${failExpr}`);

    for (const act of sm.actions) {
      if (act.kind === "emit") {
        if (sm.useElReturn) {
          casesOut.push(`    case 1n+_ Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{x}}:\n      ${okWrap("x")}`);
        } else if (resTi.hasHandleCtor) {
          const sp = handleCtx.byAnTT.get(resTi.antt)?.[0];
          if (!sp) throw new FallbackReason(`missing handle slot for emitted ${resTi.antt}`);
          casesOut.push(
            `    case 1n+_ Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{M_${resTi.handleCtorAnTT}{0n}}}:\n      match ${sp.paramName}:\n        case None{}: ${failExpr}\n        case Some{hx}: ${okWrap("hx")}`,
          );
        } else if (resTi.kind === "std" && containsHandle(resTi.antt, model)) {
          if (resTi.variants.length === 1 && resTi.variants[0]!.liveFieldAnTTs.length === 1 && resTi.variants[0]!.liveFieldAnTTs[0] === "Hidden") {
            const v0 = resTi.variants[0]!;
            const sp = handleCtx.byAnTT.get("Hidden")?.[0]!;
            casesOut.push(
              `    case 1n+_ Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{M_${v0.antt}{M_HiddenHandle{0n}}}}:\n      match ${sp.paramName}:\n        case None{}: ${failExpr}\n        case Some{hx}: ${okWrap(`${v0.bend}{b2r_H, hx}`)}`,
            );
          } else if (ansSlot) {
            // Opaque EmitAns handles the real reply; non-opaque M_Emit is unreachable and fails closed!
            casesOut.push(`    case 1n+_ Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{_}}:\n      ${failExpr}`);
          } else {
            throw new FallbackReason(`complex handle-containing emit ${resTi.antt}`);
          }
        } else {
          const dec = simpleDecodeExpr("x", sm.resBend, sm.resAnTT, model);
          if (!dec) {
            if (ansSlot) {
              casesOut.push(`    case 1n+_ Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{_}}:\n      ${failExpr}`);
            } else {
              throw new FallbackReason(`cannot decode emitted value of ${sm.resAnTT}`);
            }
          } else {
            casesOut.push(`    case 1n+_ Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{x}}:\n      ${okWrap(dec)}`);
          }
        }
      } else if (act.kind === "halt") {
        if (sm.isIO) {
          casesOut.push(`    case 1n+_ Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{c, m}}:\n      Halt{U32.from_nat(c), dec_Text(m)}`);
        } else {
          casesOut.push(`    case 1n+_ Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{_, _}}:\n      ${failExpr}`);
        }
      } else if (act.kind === "exit") {
        if (sm.isIO) {
          casesOut.push(`    case 1n+_ Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{c}}:\n      Exit{U32.from_nat(c)}`);
        } else {
          casesOut.push(`    case 1n+_ Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{_}}:\n      ${failExpr}`);
        }
      } else if (act.kind === "continue" && act.framesAnTT) {
        const fm = model.frames.get(act.framesAnTT)!;
        const valDec = simpleDecodeExpr("val", fm.ansBend, fm.ansAnTT, model);
        if (!valDec) throw new FallbackReason(`cannot decode Continue val ${fm.ansAnTT}`);
        const hArgs = hParamNames();
        const call = hArgs.length ? `dec_${fm.framesAnTT}(fr, ${valDec}, ${hArgs.join(", ")})` : `dec_${fm.framesAnTT}(fr, ${valDec})`;
        casesOut.push(`    case 1n+_ Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{val, fr}}:\n      ${call}`);
      } else if (act.kind === "io_effect" && act.afterAnTT) {
        const af = model.afters.get(act.afterAnTT)!;
        const argPats: string[] = [];
        const argExprs: string[] = [...(act.fixedTypeArgs ?? [])];
        const handleUnpacks: { sp: HandleParamSpec; varName: string; consumed: boolean }[] = [];
        const ioUnpacks: { varName: string; antt: string; exprName: string }[] = [];
        const liveAnTTs = act.fieldAnTTs.slice(0, -1);
        for (let i = 0; i < liveAnTTs.length; i++) {
          const ft = liveAnTTs[i]!;
          const fb = act.liveArgBends![i]!;
          const fTi = model.typeByAnTT.get(ft)!;
          if (fTi.kind === "io" && model.closures.get(ft)?.dispatchDefName) {
            // Stored IO program passed to IO.spawn(A, act)!
            argPats.push(`a${i}`);
            ioUnpacks.push({ varName: `io_${i}`, antt: ft, exprName: `a${i}` });
            argExprs.push(`io_${i}`);
          } else if (fTi.hasHandleCtor) {
            const sp = handleCtx.byAnTT.get(ft)?.[0];
            if (!sp) throw new FallbackReason(`missing handle slot for ${ft} in ${act.ctorAnTT}`);
            argPats.push(`M_${fTi.handleCtorAnTT}{0n}`);
            handleUnpacks.push({ sp, varName: `hv_${i}`, consumed: !sp.isData });
            argExprs.push(`hv_${i}`);
          } else {
            argPats.push(`a${i}`);
            const dec = simpleDecodeExpr(`a${i}`, fb, ft, model);
            if (!dec) throw new FallbackReason(`cannot decode IO action arg ${ft} (${fb}) in ${act.ctorAnTT}`);
            argExprs.push(dec);
          }
        }
        const remMap = new Map<string, string>();
        for (const hu of handleUnpacks) if (hu.consumed) remMap.set(hu.sp.paramName, "None{}");
        // Any linear handle slot consumed by `dec_IO*` must NOT also be passed to `contExpr`!
        const ioDecMap = new Map(remMap);
        for (const iu of ioUnpacks) {
          const spIo = handleCtx.byAnTT.get(iu.antt)?.[0];
          if (spIo && !spIo.isData) remMap.set(spIo.paramName, "None{}");
          const clIo = model.closures.get(iu.antt);
          if (clIo) {
            for (const lc of clIo.localCtors) {
              for (const ft of lc.fieldAnTTs) {
                const spF = handleCtx.byAnTT.get(ft)?.[0];
                if (spF && !spF.isData) remMap.set(spF.paramName, "None{}");
              }
            }
          }
        }

        let contExpr: string;
        if (decAfterInfo.has(af.afterAnTT)) {
          const hArgs = hParamNames(remMap);
          contExpr = hArgs.length ? `dec_${af.afterAnTT}(next, ans, ${hArgs.join(", ")})` : `dec_${af.afterAnTT}(next, ans)`;
        } else {
          // Inline `run(d_resume_After*(), ...)` directly!
          const ansTi = model.typeByAnTT.get(af.ansAnTT)!;
          if (ansSlot && ansSlot.antt === af.ansAnTT && ansSlot.bend === af.ansBend) {
            // Pass opaque `Ans_*` carrier + store `ans` in `ans_slot`!
            const recArgs = passHWithAns("Some{ans}", remMap);
            contExpr = `dec_${sm.stepAnTT}(f, run(d_${af.resumeDefName}(), ${quote(af.resumeDefName)}, [Ok{${ansSlot.tyTag}{}, 0n}, Ok{T_${af.afterAnTT}{}, next}])` +
              (recArgs ? `, ${recArgs}` : "") + `)`;
          } else if (ansTi.hasHandleCtor) {
            const spAns = handleCtx.byAnTT.get(af.ansAnTT)?.[0];
            if (!spAns) throw new FallbackReason(`missing handle slot for IO answer ${af.ansAnTT}`);
            const nextRem = new Map(remMap);
            nextRem.set(spAns.paramName, "Some{ans}");
            const recArgs = passH(nextRem);
            contExpr = `dec_${sm.stepAnTT}(f, run(d_${af.resumeDefName}(), ${quote(af.resumeDefName)}, [Ok{T_${af.ansAnTT}{}, M_${ansTi.handleCtorAnTT}{0n}}, Ok{T_${af.afterAnTT}{}, next}])` +
              (recArgs ? `, ${recArgs}` : "") + `)`;
          } else {
            const enc = encFor(af.ansBend, af.ansAnTT, model.typeByAnTT);
            const encAns = enc ? `${enc}(ans)` : "ans";
            const recArgs = passH(remMap);
            contExpr = `dec_${sm.stepAnTT}(f, run(d_${af.resumeDefName}(), ${quote(af.resumeDefName)}, [Ok{${ansTi.code}{}, ${encAns}}, Ok{T_${af.afterAnTT}{}, next}])` +
              (recArgs ? `, ${recArgs}` : "") + `)`;
          }
        }
        let body = `${act.bendCallee}(${argExprs.join(", ")})(Maybe<&1, ${sm.resBend}>, ans => ${contExpr})`;
        for (const iu of ioUnpacks.reverse()) {
          const hArgs = hParamNames(ioDecMap);
          const decCall = hArgs.length ? `dec_${iu.antt}(${iu.exprName}, ${hArgs.join(", ")})` : `dec_${iu.antt}(${iu.exprName})`;
          const clIo = model.closures.get(iu.antt)!;
          body = `maybe_bind(${clIo.bend}, ${retTy}, ${decCall}, _ => ${failExpr}, ${iu.varName} => ${body})`;
        }
        for (const hu of handleUnpacks.reverse()) {
          const mv = hu.sp.isData ? `+${hu.varName}` : hu.varName;
          body = `match ${hu.sp.paramName}:\n        case None{}: ${failExpr}\n        case Some{${mv}}: ${body}`;
        }
        casesOut.push(`    case 1n+f Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{${[...argPats, "next"].join(", ")}}}:\n      ${body}`);
      } else if (act.kind === "call_handle" && act.afterAnTT && act.handleAnTT) {
        const af = model.afters.get(act.afterAnTT)!;
        const hTi = model.typeByAnTT.get(act.handleAnTT)!;
        const spList = handleCtx.byAnTT.get(act.handleAnTT) ?? [];
        const liveAnTTs = act.fieldAnTTs.slice(1, -1);
        const argPats: string[] = [];
        const argExprs: string[] = [];
        const argHandleUnpacks: { sp: HandleParamSpec; varName: string; consumed: boolean }[] = [];
        let li = 0;
        for (const pt of act.callArgBends ?? []) {
          if (pt.startsWith("{")) { argExprs.push("{==}"); continue; }
          const ft = liveAnTTs[li]!;
          const fTi = model.typeByAnTT.get(ft)!;
          if (fTi.hasHandleCtor) {
            const spArg = handleCtx.byAnTT.get(ft)?.[0];
            if (!spArg) throw new FallbackReason(`missing handle slot for callback arg ${ft} in ${act.ctorAnTT}`);
            argPats.push(`M_${fTi.handleCtorAnTT}{0n}`);
            argHandleUnpacks.push({ sp: spArg, varName: `ah_${li}`, consumed: !spArg.isData });
            argExprs.push(`ah_${li}`);
          } else {
            argPats.push(`+a${li}`);
            const dec = simpleDecodeExpr(`a${li}`, pt, ft, model);
            if (!dec) throw new FallbackReason(`cannot decode callback arg ${ft} (${pt}) in ${act.ctorAnTT}`);
            argExprs.push(dec);
          }
          li++;
        }
        for (const sp of spList) {
          const remMap = new Map<string, string>();
          if (!sp.isData) remMap.set(sp.paramName, "None{}");
          for (const ahu of argHandleUnpacks) if (ahu.consumed) remMap.set(ahu.sp.paramName, "None{}");
          const callStr = argExprs.length ? `cb(${argExprs.join(", ")})` : "cb";
          let innerBody: string;
          if (act.callIsPure) {
            const ansTi = model.typeByAnTT.get(af.ansAnTT)!;
            let encCall: string;
            if (ansTi.kind === "family") {
              encCall = `${ansTi.encName}(${argExprs[0]!}, ${callStr})`;
            } else {
              const enc = encFor(act.callResultBend!, af.ansAnTT, model.typeByAnTT);
              encCall = enc ? `${enc}(${callStr})` : callStr;
            }
            const recArgs = passH(remMap);
            innerBody = `dec_${sm.stepAnTT}(f, run(d_${af.resumeDefName}(), ${quote(af.resumeDefName)}, [Ok{${ansTi.code}{}, ${encCall}}, Ok{T_${af.afterAnTT}{}, next}])` +
              (recArgs ? `, ${recArgs}` : "") + `)`;
          } else {
            let contExpr: string;
            if (decAfterInfo.has(af.afterAnTT)) {
              const hArgs = hParamNames(remMap);
              contExpr = hArgs.length ? `dec_${af.afterAnTT}(next, ans, ${hArgs.join(", ")})` : `dec_${af.afterAnTT}(next, ans)`;
            } else {
              const ansTi = model.typeByAnTT.get(af.ansAnTT)!;
              if (ansSlot && ansSlot.antt === af.ansAnTT && ansSlot.bend === af.ansBend) {
                const recArgs = passHWithAns("Some{ans}", remMap);
                contExpr = `dec_${sm.stepAnTT}(f, run(d_${af.resumeDefName}(), ${quote(af.resumeDefName)}, [Ok{${ansSlot.tyTag}{}, 0n}, Ok{T_${af.afterAnTT}{}, next}])` +
                  (recArgs ? `, ${recArgs}` : "") + `)`;
              } else {
                const enc = encFor(af.ansBend, af.ansAnTT, model.typeByAnTT);
                const encAns = enc ? `${enc}(ans)` : "ans";
                const recArgs = passH(remMap);
                contExpr = `dec_${sm.stepAnTT}(f, run(d_${af.resumeDefName}(), ${quote(af.resumeDefName)}, [Ok{${ansTi.code}{}, ${encAns}}, Ok{T_${af.afterAnTT}{}, next}])` +
                  (recArgs ? `, ${recArgs}` : "") + `)`;
              }
            }
            innerBody = `${callStr}(Maybe<&1, ${sm.resBend}>, ans => ${contExpr})`;
          }
          const patHead = `M_${hTi.handleCtorAnTT}{${sp.id}n}`;
          const slotOrder = (paramName: string) => handleCtx.slots.findIndex((s) => s.paramName === paramName);
          const allUnpacks = [
            { sp, varName: "cb", isData: sp.isData },
            ...argHandleUnpacks.map((x) => ({ sp: x.sp, varName: x.varName, isData: x.sp.isData })),
          ].sort((a, b) => slotOrder(a.sp.paramName) - slotOrder(b.sp.paramName));
          let wrappedCall: string;
          if (allUnpacks.length === 1) {
            wrappedCall = `match ${sp.paramName}:\n        case None{}: ${failExpr}\n        case Some{cb}: ${innerBody}`;
          } else {
            const sc = allUnpacks.map((u) => u.sp.paramName).join(" ");
            const spPats = allUnpacks.map((u) => `Some{${u.isData ? "+" : ""}${u.varName}}`).join(" ");
            const wPats = allUnpacks.map(() => "_").join(" ");
            wrappedCall = `match ${sc}:\n        case ${spPats}: ${innerBody}\n        case ${wPats}: ${failExpr}`;
          }
          casesOut.push(
            `    case 1n+f Ok{T_${sm.stepAnTT}{}, M_${act.ctorAnTT}{${[patHead, ...argPats, "next"].join(", ")}}}:\n      ${wrappedCall}`,
          );
        }
      }
    }

    // Opaque `EmitAns_*` case (when an IO reply was carried opaquely through `resume_After*`)!
    if (ansSlot) {
      casesOut.push(
        `    case 1n+_ Ok{${ansSlot.emitTag}{}, 0n}:\n      match ans_slot:\n        case None{}: ${failExpr}\n        case Some{a}: ${okWrap("a")}`,
      );
    }

    // Deferred `Call_*` cases for functions returning this `Step*`!
    for (const fnName of deferredCallFns) {
      // 1. `*.then` generated helper returning this `Step*`
      const th = model.thenHelpers.find((h) => h.antt === fnName && h.retAnTT === sm.stepAnTT);
      if (th) {
        const avars = th.argCodes.map((_, i) => `a${i}`);
        const revVals = th.argCodes.map((c, i) => `Ok{${c}{}, a${i}}`).reverse().join(", ");
        const recArgs = passH();
        casesOut.push(
          `    case 1n+f Ok{TC_${fnName}{}, MkCall_${fnName}{${avars.join(", ")}}}:\n      dec_${sm.stepAnTT}(f, run(d_${fnName}(), ${quote(fnName)}, [${revVals}])` +
            (recArgs ? `, ${recArgs}` : "") + `)`,
        );
        continue;
      }
      // 2. `resume_Frames*` returning this `Step*`
      const fm = [...model.frames.values()].find((x) => x.resumeDefName === fnName && x.stepAnTT === sm.stepAnTT);
      if (fm) {
        const ansDec = simpleDecodeExpr("a1", fm.ansBend, fm.ansAnTT, model);
        if (!ansDec) throw new FallbackReason(`cannot decode deferred Frames ans ${fm.ansAnTT}`);
        const hArgs = hParamNames();
        const call = hArgs.length ? `dec_${fm.framesAnTT}(a0, ${ansDec}, ${hArgs.join(", ")})` : `dec_${fm.framesAnTT}(a0, ${ansDec})`;
        casesOut.push(`    case 1n+_ Ok{TC_${fnName}{}, MkCall_${fnName}{a0, a1}}:\n      ${call}`);
        continue;
      }
      // 3. `start_IO*` or `apply_Fn*` returning this `Step*`
      const cl = [...model.closures.values()].find((x) => x.dispatchDefName === fnName && x.stepAnTT === sm.stepAnTT);
      if (cl) {
        const defCl = model.defsByName.get(fnName)!;
        const argCodesCl = defCl.sig.slice(0, -1).map((a) => model.typeByAnTT.get(a)!.code);
        const avars = argCodesCl.map((_, i) => `a${i}`);
        const revVals = argCodesCl.map((c, i) => `Ok{${c}{}, a${i}}`).reverse().join(", ");
        const recArgs = passH();
        casesOut.push(
          `    case 1n+f Ok{TC_${fnName}{}, MkCall_${fnName}{${avars.join(", ")}}}:\n      dec_${sm.stepAnTT}(f, run(d_${fnName}(), ${quote(fnName)}, [${revVals}])` +
            (recArgs ? `, ${recArgs}` : "") + `)`,
        );
        continue;
      }
      // 4. Program function (including `*_into_*` frame workers!) returning this `Step*`
      const fn = model.fnByAnTT.get(fnName);
      if (fn && fn.resultAnTT === sm.stepAnTT) {
        const argAnTTs = fn.catFn.def.types.slice(0, -1);
        const avars = argAnTTs.map((_, i) => `a${i}`);
        const patParts: string[] = [];
        const callArgs: string[] = [...fn.prefix];
        const handleUnpacks: { sp: HandleParamSpec; varName: string; consumed: boolean }[] = [];
        let li = 0;
        for (const p of fn.params) {
          if (fn.fixed.has(p.name)) { callArgs.push(fn.fixed.get(p.name)!); continue; }
          if (p.erased || p.proof) throw new FallbackReason(`deferred call ${fnName} has free hidden param`);
          const ft = argAnTTs[li]!;
          const fb = fn.liveParamTypes[li]!;
          const fTi = model.typeByAnTT.get(ft)!;
          if (fTi.hasHandleCtor) {
            const sp = handleCtx.byAnTT.get(ft)?.[0];
            if (!sp) throw new FallbackReason(`missing handle slot for deferred ${fnName}`);
            patParts.push(`M_${fTi.handleCtorAnTT}{0n}`);
            handleUnpacks.push({ sp, varName: `hv_${li}`, consumed: !sp.isData });
            callArgs.push(`hv_${li}`);
          } else {
            patParts.push(`a${li}`);
            const dec = simpleDecodeExpr(`a${li}`, fb, ft, model);
            if (!dec) throw new FallbackReason(`cannot decode deferred arg ${ft} in ${fnName}`);
            callArgs.push(dec);
          }
          li++;
        }
        const remMap = new Map<string, string>();
        for (const hu of handleUnpacks) if (hu.consumed) remMap.set(hu.sp.paramName, "None{}");
        let body: string;
        if (fn.frame) {
          // Last arg is the `Frames*` stack!
          const frVar = `a${li}`;
          patParts.push(frVar);
          const hArgs = hParamNames(remMap);
          if (sm.isIO) {
            const kExpr = hArgs.length ? `v => dec_${fn.frame.target}(${frVar}, v, ${hArgs.join(", ")})` : `v => dec_${fn.frame.target}(${frVar}, v)`;
            body = `${fn.bend}(${callArgs.join(", ")})(Maybe<&1, ${sm.resBend}>, ${kExpr})`;
          } else {
            const inner = `${fn.bend}(${callArgs.join(", ")})`;
            body = hArgs.length ? `dec_${fn.frame.target}(${frVar}, ${inner}, ${hArgs.join(", ")})` : `dec_${fn.frame.target}(${frVar}, ${inner})`;
          }
        } else if (sm.isIO) {
          body = `${fn.bend}(${callArgs.join(", ")})(Maybe<&1, ${sm.resBend}>, v => Emit{Some{v}})`;
        } else {
          body = `Some{${fn.bend}(${callArgs.join(", ")})}`;
        }
        for (const hu of handleUnpacks.reverse()) {
          const mv = hu.sp.isData ? `+${hu.varName}` : hu.varName;
          body = `match ${hu.sp.paramName}:\n        case None{}: ${failExpr}\n        case Some{${mv}}: ${body}`;
        }
        casesOut.push(`    case 1n+_ Ok{TC_${fnName}{}, MkCall_${fnName}{${patParts.join(", ")}}}:\n      ${body}`);
      }
    }

    casesOut.push(`    case 1n+_ _:\n      ${failExpr}`);
    out.push(`def dec_${sm.stepAnTT}(${decParams}) -> ${retTy}:\n  match fuel v:\n${casesOut.join("\n")}\n`);
  }

  // --- F. Emit `dec_Val_*` for non-Step types containing handles or closures/IO ---
  const decValEmitted = new Set<string>();
  const ensureDecVal = (antt: string): string => {
    if (decValEmitted.has(antt)) return `dec_Val_${antt}`;
    const ti = model.typeByAnTT.get(antt)!;
    const hDecl = hParamDecl();
    const params = [`v: Val`, ...hDecl].join(", ");
    const retTy = `Maybe<&1, ${ti.bend}>`;
    if (ti.kind === "handle" && ti.hasHandleCtor) {
      const sp = handleCtx.byAnTT.get(antt)?.[0];
      if (!sp) throw new FallbackReason(`missing handle slot for return ${antt}`);
      const body = sp.isData
        ? `match ${sp.paramName}:\n        case None{}: None{}\n        case Some{x}: Some{x}`
        : sp.paramName;
      out.push(
        `def dec_Val_${antt}(${params}) -> ${retTy}:\n  match v:\n    case Ok{${ti.code}{}, M_${ti.handleCtorAnTT}{0n}}:\n      ${body}\n    case _: None{}\n`,
      );
    } else if ((ti.kind === "fn" || ti.kind === "io") && model.closures.get(antt)?.dispatchDefName) {
      const cl = model.closures.get(antt)!;
      if (!cl.isIO && !cl.hasHandle) {
        out.push(
          `def dec_Val_${antt}(${params}) -> ${retTy}:\n  match v:\n    case Ok{${ti.code}{}, x}: Some{dec_${antt}(x)}\n    case _: None{}\n`,
        );
      } else {
        const hArgs = hParamNames();
        const call = hArgs.length ? `dec_${antt}(x, ${hArgs.join(", ")})` : `dec_${antt}(x)`;
        out.push(
          `def dec_Val_${antt}(${params}) -> ${retTy}:\n  match v:\n    case Ok{${ti.code}{}, x}: ${call}\n    case _: None{}\n`,
        );
      }
    } else if (ti.kind === "std" && ti.variants.length > 0) {
      // e.g. `Wrap{Hold{f: Nat -> Nat}}` or `App<Nat>` or `Wrap{Hold{x: IO(Unit)}}`!
      const casesOut: string[] = [];
      for (const v of ti.variants) {
        const fVars = v.liveFieldAnTTs.map((_, i) => `a${i}`);
        const fieldExprs: string[] = [];
        const unpacks: { varName: string; call: string; valType: string; isSlot?: boolean }[] = [];
        for (let i = 0; i < v.liveFieldAnTTs.length; i++) {
          const ft = v.liveFieldAnTTs[i]!;
          const fb = v.liveFieldBends[i]!;
          const fTi = model.typeByAnTT.get(ft)!;
          const cl = model.closures.get(ft);
          if (cl && cl.dispatchDefName && !cl.isIO && !closureNeedsHandles(cl)) {
            fieldExprs.push(`dec_${ft}(${fVars[i]})`);
          } else if (cl && cl.dispatchDefName) {
            const hArgs = hParamNames();
            const call = hArgs.length ? `dec_${ft}(${fVars[i]}, ${hArgs.join(", ")})` : `dec_${ft}(${fVars[i]})`;
            unpacks.push({ varName: `u${i}`, call, valType: cl.bend });
            fieldExprs.push(`u${i}`);
          } else if (fTi.hasHandleCtor) {
            const sp = handleCtx.byAnTT.get(ft)?.[0];
            if (!sp) throw new FallbackReason(`missing handle slot for ${ft} inside ${antt}`);
            unpacks.push({ varName: `u${i}`, call: sp.paramName, valType: sp.bend, isSlot: true });
            fieldExprs.push(`u${i}`);
          } else {
            const dec = simpleDecodeExpr(fVars[i]!, fb, ft, model);
            if (!dec) throw new FallbackReason(`cannot decode field ${ft} in dec_Val_${antt}`);
            fieldExprs.push(dec);
          }
        }
        const slotUnpacks = unpacks.filter((u) => u.isSlot);
        const compUnpacks = unpacks.filter((u) => !u.isSlot);
        let body = `Some{${v.bend}{${fieldExprs.join(", ")}}}`;
        for (const u of compUnpacks.reverse()) {
          body = `maybe_bind(${u.valType}, ${retTy}, ${u.call}, _ => None{}, ${u.varName} => ${body})`;
        }
        if (slotUnpacks.length === 1) {
          const u = slotUnpacks[0]!;
          body = `match ${u.call}:\n        case None{}: None{}\n        case Some{${u.varName}}: ${body}`;
        } else if (slotUnpacks.length > 1) {
          const sorted = [...slotUnpacks].sort(
            (a, b) => handleCtx.slots.findIndex((s) => s.paramName === a.call) - handleCtx.slots.findIndex((s) => s.paramName === b.call),
          );
          const sc = sorted.map((u) => u.call).join(" ");
          const spPats = sorted.map((u) => `Some{${u.varName}}`).join(" ");
          const wPats = sorted.map(() => "_").join(" ");
          body = `match ${sc}:\n        case ${spPats}: ${body}\n        case ${wPats}: None{}`;
        }
        casesOut.push(`    case Ok{${ti.code}{}, M_${v.antt}{${fVars.join(", ")}}}:\n      ${body}`);
      }
      casesOut.push(`    case _:\n      None{}`);
      out.push(`def dec_Val_${antt}(${params}) -> ${retTy}:\n  match v:\n${casesOut.join("\n")}\n`);
    } else {
      throw new FallbackReason(`cannot emit dec_Val for ${antt}`);
    }
    decValEmitted.add(antt);
    return `dec_Val_${antt}`;
  };

  // --- G. Prove `mean_apply_Fn*` and `mean_start_IO*` + `guard_start_IO*_fits` ---
  for (const cl of model.closures.values()) {
    if (!cl.dispatchDefName) continue;
    const def = model.defsByName.get(cl.dispatchDefName)!;
    const sigArgCodes = def.sig.slice(0, -1).map((a) => model.typeByAnTT.get(a)!.code);
    const sigRetCode = model.typeByAnTT.get(def.sig.at(-1)!)!.code;
    out.push(
      `law sig_match_${cl.dispatchDefName}:\n  {def_sig(spec(), ${quote(cl.dispatchDefName)}) == Some{antt_sig(SigTy{${bendList(sigArgCodes.map((c) => `${c}{}`))}, ${sigRetCode}{}})} : Maybe<&2, List<&2, String>>}\ndef sig_match_${cl.dispatchDefName}():\n  {==}\n`,
      `law def_eqs_${cl.dispatchDefName}:\n  {def_eqs(spec(), ${quote(cl.dispatchDefName)}) == d_${cl.dispatchDefName}() : List<&2, Eq>}\ndef def_eqs_${cl.dispatchDefName}():\n  {==}\n`,
    );

    if (!cl.isIO && !closureNeedsHandles(cl) && !cl.stepAnTT) {
      // Pure local closure `apply_Fn*`! Prove for EVERY constructor of `M_Fn*`!
      const argBinders = cl.argBends.map((bt, i) => `  for ${isBendData(catalog, bt) ? "+" : ""}a${i}: ${bt}\n`).join("");
      const argNames = cl.argBends.map((_, i) => `a${i}`);
      const revArgs = [
        ...cl.argAnTTs.map((at, i) => {
          const ti = model.typeByAnTT.get(at)!;
          const enc = encFor(cl.argBends[i]!, at, model.typeByAnTT);
          return `Ok{${ti.code}{}, ${enc ? `${enc}(a${i})` : `a${i}`}}`;
        }).reverse(),
        `Ok{T_${cl.antt}{}, f}`,
      ].join(", ");
      const retTi = model.typeByAnTT.get(cl.retAnTT)!;
      const retNeedsDec = retTi.mirrored && !retTi.encName && containsClosureOrIO(cl.retAnTT, model);
      const retEnc = encFor(cl.retBend, cl.retAnTT, model.typeByAnTT);
      const callRhs = `dec_${cl.antt}(f)(${argNames.join(", ")})`;
      const lhsRun = `run(d_${cl.dispatchDefName}(), ${quote(cl.dispatchDefName)}, [${revArgs}])`;
      let lhsThm: string;
      let rhsVal: string;
      let eqTy: string;
      if (retNeedsDec) {
        const dvName = ensureDecVal(cl.retAnTT);
        const hArgs = hNoneArgs();
        lhsThm = hArgs.length ? `${dvName}(${lhsRun}, ${hArgs.join(", ")})` : `${dvName}(${lhsRun})`;
        rhsVal = `Some{${callRhs}}`;
        eqTy = `Maybe<&1, ${retTi.bend}>`;
      } else {
        lhsThm = lhsRun;
        rhsVal = `Ok{${retTi.code}{}, ${retEnc ? `${retEnc}(${callRhs})` : callRhs}}`;
        eqTy = "Val";
      }

      const fnSpecNames = new Set<string>();
      for (const eq of def.eqs) collectTreeNames(eq.r, fnSpecNames);
      const hasSuc = def.eqs.some((eq) => treeHasSucApp(eq.r));

      const caseLines: string[] = [];
      for (const lc of cl.localCtors) {
        coveredArms.add(`${cl.dispatchDefName}:${lc.tag}`);
        const fVars = lc.fieldAnTTs.map((_, i) => `+fv${i}`);
        const fPlain = lc.fieldAnTTs.map((_, i) => `fv${i}`);
        const pat = `M_${lc.tag}{${fVars.join(", ")}}`;
        const ctorVal = `M_${lc.tag}{${fPlain.join(", ")}}`;
        const lhsCase = lhsRun.replace(`Ok{T_${cl.antt}{}, f}`, `Ok{T_${cl.antt}{}, ${ctorVal}}`);
        // Check if RHS needs `succ` / `dec_enc` rewrites!
        const steps: string[] = [];
        // In `p701`: `apply_FnNatToNat FnNatToNat1 a0 = a0 + 1` vs `dec_Fn(M_Fn1{})(a0) = 1n+a0` -> `%succ(a0)`!
        if (!hasSuc && cl.retBend === "Nat" && cl.argBends.length === 1 && cl.argBends[0] === "Nat") {
          const dispDef = catalog.specs.defs.get(cl.dispatchDefName)!;
          const scope: Scope = new Map();
          const postSubst = new Map<string, string>();
          for (let i = 0; i < lc.fieldAnTTs.length; i++) {
            const ft = lc.fieldAnTTs[i]!;
            const fTi = model.typeByAnTT.get(ft)!;
            const fb = ft === "ℕ" ? "Nat" : ft === "Bool" ? "Bool" : fTi.bend;
            scope.set(`c${i}`, { text: `c${i}`, type: fb });
            postSubst.set(`c${i}`, ft === cl.antt ? `dec_${cl.antt}(${fPlain[i]!})` : fPlain[i]!);
          }
          scope.set("a0", { text: "a0", type: "Nat" });
          const sel = select(catalog, dispDef, [expr(lc.tag, ...fPlain.map((_, i) => expr(`c${i}`))), expr("a0")]);
          const hint = readHintExpr(catalog, sel, "Nat", scope, new Set(), preferSucc);
          let bodyStr = hint.text;
          for (const [k, v] of postSubst) bodyStr = substVar(bodyStr, k, v);
          rewriteEqualitySteps(
            bodyStr,
            (mid) => `{${lhsCase} == Ok{Num{}, ${mid}} : Val}`,
            model,
            false,
            fnByBend,
            fnSpecNames,
            steps,
          );
        }
        steps.push("{==}");
        caseLines.push(`    case ${pat}:\n      ${steps.join("\n      ")}`);
      }
      out.push(
        `law mean_${cl.dispatchDefName}:\n  for +f: M_${cl.antt}\n${argBinders}  {${lhsThm} == ${rhsVal} : ${eqTy}}`,
        `def mean_${cl.dispatchDefName}(${["f", ...argNames].join(", ")}):\n  match f:\n${caseLines.join("\n")}\n`,
      );
      checked.push(cl.dispatchDefName);
    } else if (cl.isIO && cl.stepAnTT) {
      // `start_IO*`: prove `mean_start_IO*` on EVERY local constructor AND `guard_start_IO*_fits` on `*Handle`!
      const sm = model.steps.get(cl.stepAnTT)!;
      const ansSlot = opaqueAnsTypes.get(sm.stepAnTT);
      const fuel = `${Math.max(4, model.afters.size + model.thenHelpers.length + 3)}n`;
      for (const lc of cl.localCtors) {
        coveredArms.add(`${cl.dispatchDefName}:${lc.tag}`);
        const fBinders: string[] = [];
        const fNames: string[] = [];
        const fieldMirrorExprs: string[] = [];
        const slotMap = new Map<string, string>();
        for (let i = 0; i < lc.fieldAnTTs.length; i++) {
          const ft = lc.fieldAnTTs[i]!;
          const fTi = model.typeByAnTT.get(ft)!;
          const fb = ft === "ℕ" ? "Nat" : ft === "Bool" ? "Bool" : fTi.bend;
          const pName = `a${i}`;
          fNames.push(pName);
          fBinders.push(`  for ${isBendData(catalog, fb) ? "+" : ""}${pName}: ${fb}\n`);
          if (fTi.hasHandleCtor) {
            const sp = handleCtx.byAnTT.get(ft)?.[0];
            if (!sp) throw new FallbackReason(`missing handle slot for start_${cl.antt}`);
            slotMap.set(sp.paramName, `Some{${pName}}`);
            fieldMirrorExprs.push(`M_${fTi.handleCtorAnTT}{0n}`);
          } else {
            const enc = encFor(fb, ft, model.typeByAnTT);
            fieldMirrorExprs.push(enc ? `${enc}(${pName})` : pName);
          }
        }
        const mVal = `M_${lc.tag}{${fieldMirrorExprs.join(", ")}}`;
        const hArgs = hNoneArgs(slotMap);
        const stepArgs = [...hArgs, ...(ansSlot ? ["None{}"] : [])];
        const decCall = `dec_${sm.stepAnTT}(${fuel}, run(d_${cl.dispatchDefName}(), ${quote(cl.dispatchDefName)}, [Ok{T_${cl.antt}{}, ${mVal}}])` +
          (stepArgs.length ? `, ${stepArgs.join(", ")}` : "") + `)`;
        const rhsDecIO = hArgs.length ? `dec_${cl.antt}(${mVal}, ${hArgs.join(", ")})` : `dec_${cl.antt}(${mVal})`;
        // Extract inside `Some{io}`:
        const rhsExpr = `match ${rhsDecIO}: { case None{}: Emit{None{}}; case Some{p}: p(Maybe<&1, ${sm.resBend}>, v => Emit{Some{v}}) }`;
        // Simpler: use helper `run_maybe_io`!
        const steps: string[] = [];
        for (let i = 0; i < lc.fieldAnTTs.length; i++) {
          const ft = lc.fieldAnTTs[i]!;
          const fTi = model.typeByAnTT.get(ft)!;
          const fb = ft === "ℕ" ? "Nat" : ft === "Bool" ? "Bool" : fTi.bend;
          const de = decEncFor(fb, ft, model.typeByAnTT);
          if (de) {
            // Rewrite `dec_enc` on any field that got decoded in `dec_Step*`!
            // We'll emit the theorem cleanly using `run_maybe_io`!
          }
        }
        void rhsExpr;
        void steps;
        const rhsOpt = `run_maybe_io(${sm.resBend}, ${rhsDecIO})`;
        out.push(
          `law mean_${cl.dispatchDefName}_${lc.tag}:\n${fBinders.join("")}  {${decCall} == ${rhsOpt} : IO.OP<Maybe<&1, ${sm.resBend}>>}`,
          `def mean_${cl.dispatchDefName}_${lc.tag}(${fNames.join(", ")}):\n  {==}\n`,
        );
      }
      if (cl.hasHandle && cl.handleCtor) {
        if (cl.fitsDefName) {
          coveredArms.add(`${cl.dispatchDefName}:${cl.handleCtor}`);
          out.push(
            `law guard_${cl.fitsDefName}_excludes_handle:\n  for id: Nat\n  {run(d_${cl.fitsDefName}(), ${quote(cl.fitsDefName)}, [Ok{T_${cl.antt}{}, M_${cl.handleCtor}{id}}]) == Ok{Boo{}, False{}} : Val}\ndef guard_${cl.fitsDefName}_excludes_handle(id):\n  {==}\n`,
          );
        }
      }
      checked.push(cl.dispatchDefName);
    } else if (!cl.isIO && closureNeedsHandles(cl) && cl.localCtors.length > 0) {
      // Mixed handle + local closure (p693, p694, p708, p714):
      // Prove `mean_apply_Fn*` on every local constructor (and handle constructor via `Call*` dispatch)!
      const sm = cl.stepAnTT ? model.steps.get(cl.stepAnTT)! : null;
      const ansSlot = sm ? opaqueAnsTypes.get(sm.stepAnTT) : undefined;
      const fuel = `${Math.max(4, model.afters.size + model.thenHelpers.length + 3)}n`;
      for (const lc of cl.localCtors) {
        coveredArms.add(`${cl.dispatchDefName}:${lc.tag}`);
        const binders: string[] = [];
        const pNames: string[] = [];
        const fieldMirrors: string[] = [];
        const slotMap = new Map<string, string>();
        for (let i = 0; i < lc.fieldAnTTs.length; i++) {
          const ft = lc.fieldAnTTs[i]!;
          const fTi = model.typeByAnTT.get(ft)!;
          const fb = ft === "ℕ" ? "Nat" : ft === "Bool" ? "Bool" : fTi.bend;
          const pn = `fv${i}`;
          pNames.push(pn);
          binders.push(`  for ${isBendData(catalog, fb) ? "+" : ""}${pn}: ${fb}\n`);
          if (fTi.hasHandleCtor) {
            const sp = handleCtx.byAnTT.get(ft)?.[0];
            if (!sp) throw new FallbackReason(`missing handle slot in ${cl.dispatchDefName}`);
            slotMap.set(sp.paramName, `Some{${pn}}`);
            fieldMirrors.push(`M_${fTi.handleCtorAnTT}{0n}`);
          } else {
            const enc = encFor(fb, ft, model.typeByAnTT);
            fieldMirrors.push(enc ? `${enc}(${pn})` : pn);
          }
        }
        const argNames: string[] = [];
        const argVals: string[] = [];
        for (let i = 0; i < cl.argBends.length; i++) {
          const bt = cl.argBends[i]!;
          const at = cl.argAnTTs[i]!;
          const pn = `a${i}`;
          pNames.push(pn);
          argNames.push(pn);
          binders.push(`  for ${isBendData(catalog, bt) ? "+" : ""}${pn}: ${bt}\n`);
          const enc = encFor(bt, at, model.typeByAnTT);
          const aTi = model.typeByAnTT.get(at)!;
          argVals.push(`Ok{${aTi.code}{}, ${enc ? `${enc}(${pn})` : pn}}`);
        }
        const mVal = `M_${lc.tag}{${fieldMirrors.join(", ")}}`;
        const revArgs = [...argVals.reverse(), `Ok{T_${cl.antt}{}, ${mVal}}`].join(", ");
        const hArgs = hNoneArgs(slotMap);
        const rhsDecFn = hArgs.length ? `dec_${cl.antt}(${mVal}, ${hArgs.join(", ")})` : `dec_${cl.antt}(${mVal})`;
        if (sm) {
          const stepArgs = [...hArgs, ...(ansSlot ? ["None{}"] : [])];
          const lhs = `dec_${sm.stepAnTT}(${fuel}, run(d_${cl.dispatchDefName}(), ${quote(cl.dispatchDefName)}, [${revArgs}])` +
            (stepArgs.length ? `, ${stepArgs.join(", ")}` : "") + `)`;
          const rhs = sm.isIO
            ? `run_maybe_io_app1(${cl.argBends[0]!}, ${sm.resBend}, ${rhsDecFn}, ${argNames[0]!})`
            : `run_maybe_pure_app1(${cl.argBends[0]!}, ${sm.resBend}, ${rhsDecFn}, ${argNames[0]!})`;
          const retTy = sm.isIO ? `IO.OP<Maybe<&1, ${sm.resBend}>>` : `Maybe<&1, ${sm.resBend}>`;
          out.push(
            `law mean_${cl.dispatchDefName}_${lc.tag}:\n${binders.join("")}  {${lhs} == ${rhs} : ${retTy}}`,
            `def mean_${cl.dispatchDefName}_${lc.tag}(${pNames.join(", ")}):\n  {==}\n`,
          );
        } else {
          throw new FallbackReason(`unsupported mixed non-step apply_${cl.antt}`);
        }
      }
      if (cl.hasHandle && cl.handleCtor && sm) {
        coveredArms.add(`${cl.dispatchDefName}:${cl.handleCtor}`);
        const sp = handleCtx.byAnTT.get(cl.antt)?.[0];
        if (!sp) throw new FallbackReason(`missing self handle slot for ${cl.antt}`);
        const binders = [`  for h_self: ${cl.bend}\n`];
        const pNames = ["h_self"];
        const argNames: string[] = [];
        const argVals: string[] = [];
        for (let i = 0; i < cl.argBends.length; i++) {
          const bt = cl.argBends[i]!;
          const at = cl.argAnTTs[i]!;
          const pn = `a${i}`;
          pNames.push(pn);
          argNames.push(pn);
          binders.push(`  for ${isBendData(catalog, bt) ? "+" : ""}${pn}: ${bt}\n`);
          const enc = encFor(bt, at, model.typeByAnTT);
          const aTi = model.typeByAnTT.get(at)!;
          argVals.push(`Ok{${aTi.code}{}, ${enc ? `${enc}(${pn})` : pn}}`);
        }
        const slotMap = new Map([[sp.paramName, "Some{h_self}"]]);
        const hArgs = hNoneArgs(slotMap);
        const stepArgs = [...hArgs, ...(ansSlot ? ["None{}"] : [])];
        const revArgs = [...argVals.reverse(), `Ok{T_${cl.antt}{}, M_${cl.handleCtor}{0n}}`].join(", ");
        const lhs = `dec_${sm.stepAnTT}(${fuel}, run(d_${cl.dispatchDefName}(), ${quote(cl.dispatchDefName)}, [${revArgs}])` +
          (stepArgs.length ? `, ${stepArgs.join(", ")}` : "") + `)`;
        const rhs = sm.isIO
          ? `h_self(${argNames.join(", ")})(Maybe<&1, ${sm.resBend}>, v => Emit{Some{v}})`
          : `Some{h_self(${argNames.join(", ")})}`;
        const retTy = sm.isIO ? `IO.OP<Maybe<&1, ${sm.resBend}>>` : `Maybe<&1, ${sm.resBend}>`;
        out.push(
          `law mean_${cl.dispatchDefName}_handle:\n${binders.join("")}  {${lhs} == ${rhs} : ${retTy}}`,
          `def mean_${cl.dispatchDefName}_handle(${pNames.join(", ")}):\n  {==}\n`,
        );
      }
      checked.push(cl.dispatchDefName);
    }
  }

  // --- H. Prove `mean_resume_Frames*` for every `Frames*` ---
  for (const fm of model.frames.values()) {
    const def = model.defsByName.get(fm.resumeDefName)!;
    const sm = model.steps.get(fm.stepAnTT)!;
    const ansSlot = opaqueAnsTypes.get(sm.stepAnTT);
    const ansTi = model.typeByAnTT.get(fm.ansAnTT)!;
    const fuel = `${Math.max(4, model.afters.size + model.thenHelpers.length + 3)}n`;
    const retTy = sm.isIO ? `IO.OP<Maybe<&1, ${sm.resBend}>>` : `Maybe<&1, ${sm.resBend}>`;
    const hDecl = hParamDecl();
    const hNames = hParamNames();
    const ansIsData = isBendData(catalog, fm.ansBend);
    const encAns = encFor(fm.ansBend, fm.ansAnTT, model.typeByAnTT);
    const ansExpr = encAns ? `${encAns}(b2r_ans)` : "b2r_ans";
    const stepArgs = [...hNames, ...(ansSlot ? ["None{}"] : [])];
    const lhs = `dec_${sm.stepAnTT}(${fuel}, run(d_${fm.resumeDefName}(), ${quote(fm.resumeDefName)}, [Ok{${ansTi.code}{}, ${ansExpr}}, Ok{T_${fm.framesAnTT}{}, fr}])` +
      (stepArgs.length ? `, ${stepArgs.join(", ")}` : "") + `)`;
    const rhs = hNames.length ? `dec_${fm.framesAnTT}(fr, b2r_ans, ${hNames.join(", ")})` : `dec_${fm.framesAnTT}(fr, b2r_ans)`;

    const binders = [
      `  for +fr: M_${fm.framesAnTT}\n`,
      `  for ${ansIsData ? "+" : ""}b2r_ans: ${fm.ansBend}\n`,
      ...hDecl.map((d) => `  for ${d}\n`),
    ].join("");
    const caseLines: string[] = [];
    for (const c of fm.constructors) {
      coveredArms.add(`${fm.resumeDefName}:${c.tag}`);
      const fVars = c.fieldAnTTs.map((_, i) => `fv${i}`);
      const patParts = c.fieldAnTTs.map((ft, i) => {
        const fTi = model.typeByAnTT.get(ft)!;
        return fTi.hasHandleCtor ? `M_${fTi.handleCtorAnTT}{0n}` : `+${fVars[i]}`;
      });
      const hasHandlePat = patParts.some((p) => p.includes("Handle{0n}"));
      if (hasHandlePat) {
        const hIdx = c.fieldAnTTs.findIndex((ft) => model.typeByAnTT.get(ft)!.hasHandleCtor);
        const sp = handleCtx.byAnTT.get(c.fieldAnTTs[hIdx]!)?.[0]!;
        caseLines.push(`    case M_${c.tag}{${patParts.join(", ")}}:\n      match ${sp.paramName}:\n        case None{}: {==}\n        case Some{_}: {==}`);
      } else {
        const fSteps: string[] = [];
        const patCtor = `M_${c.tag}{${fVars.join(", ")}}`;
        const caseLhs = lhs.replace(`Ok{T_${fm.framesAnTT}{}, fr}`, `Ok{T_${fm.framesAnTT}{}, ${patCtor}}`);
        const caseRhs = hNames.length ? `dec_${fm.framesAnTT}(${patCtor}, b2r_ans, ${hNames.join(", ")})` : `dec_${fm.framesAnTT}(${patCtor}, b2r_ans)`;
        // Rewrite `dec_enc_*` on `b2r_ans` if `fm.ansBend` is mirrored with a `decEncName` (e.g. `p699` `ListNat`)!
        const ansDe = decEncFor(fm.ansBend, fm.ansAnTT, model.typeByAnTT);
        if (ansDe) {
          const recIdx = c.fieldAnTTs.findIndex((ft) => ft === fm.framesAnTT);
          if (recIdx < 0) {
            fSteps.push(`%${ansDe}(b2r_ans) : {${caseLhs} == ${substVar(caseRhs, "b2r_ans", "_")} : ${retTy}}`);
          }
        }
        // Check if `dec_Frames` used `(1n+b2r_ans)` while `resume_Frames` used `(b2r_answer) + (1)`!
        if (preferSucc && fm.ansBend === "Nat") {
          const rDef = model.defsByName.get(fm.resumeDefName)!;
          const eqMatch = rDef.eqs.find((e) => e.rawL.includes(c.tag));
          if (eqMatch && eqMatch.rawR.includes(") + (1)")) {
            const recIdx = c.fieldAnTTs.findIndex((ft) => ft === fm.framesAnTT);
            const motiveBody = recIdx >= 0
              ? (hNames.length ? `dec_${fm.framesAnTT}(${fVars[recIdx]!}, _, ${hNames.join(", ")})` : `dec_${fm.framesAnTT}(${fVars[recIdx]!}, _)`)
              : `Emit{Some{_}}`;
            fSteps.push(`%succ(b2r_ans) : {${caseLhs} == ${motiveBody} : ${retTy}}`);
          }
        }
        fSteps.push("{==}");
        caseLines.push(`    case M_${c.tag}{${patParts.join(", ")}}:\n      ${fSteps.join("\n      ")}`);
      }
    }
    if (caseLines.some((l) => l.includes("Handle{0n}"))) {
      caseLines.push(`    case _:\n      {==}`);
    }
    out.push(
      `law sig_match_${fm.resumeDefName}:\n  {def_sig(spec(), ${quote(fm.resumeDefName)}) == Some{antt_sig(SigTy{[T_${fm.framesAnTT}{}, ${ansTi.code}{}], T_${fm.stepAnTT}{}})} : Maybe<&2, List<&2, String>>}\ndef sig_match_${fm.resumeDefName}():\n  {==}\n`,
      `law def_eqs_${fm.resumeDefName}:\n  {def_eqs(spec(), ${quote(fm.resumeDefName)}) == d_${fm.resumeDefName}() : List<&2, Eq>}\ndef def_eqs_${fm.resumeDefName}():\n  {==}\n`,
      `law mean_${fm.resumeDefName}:\n${binders}  {${lhs} == ${rhs} : ${retTy}}`,
      `def mean_${fm.resumeDefName}(${["fr", "b2r_ans", ...hNames].join(", ")}):\n  match fr:\n${caseLines.join("\n")}\n`,
    );
    checked.push(fm.resumeDefName);
    void def;
  }

  // --- I. Prove `mean_resume_After*` for every `After*` in `decAfterInfo` (and sig_match/def_eqs for ALL `resume_After*`) ---
  for (const af of model.afters.values()) {
    const ansTi = model.typeByAnTT.get(af.ansAnTT)!;
    out.push(
      `law sig_match_${af.resumeDefName}:\n  {def_sig(spec(), ${quote(af.resumeDefName)}) == Some{antt_sig(SigTy{[T_${af.afterAnTT}{}, ${ansTi.code}{}], T_${af.stepAnTT}{}})} : Maybe<&2, List<&2, String>>}\ndef sig_match_${af.resumeDefName}():\n  {==}\n`,
      `law def_eqs_${af.resumeDefName}:\n  {def_eqs(spec(), ${quote(af.resumeDefName)}) == d_${af.resumeDefName}() : List<&2, Eq>}\ndef def_eqs_${af.resumeDefName}():\n  {==}\n`,
    );

    if (decAfterInfo.has(af.afterAnTT)) {
      const sm = model.steps.get(af.stepAnTT)!;
      const ansSlot = opaqueAnsTypes.get(sm.stepAnTT);
      const fuel = `${Math.max(4, model.afters.size + model.thenHelpers.length + 3)}n`;
      const retTy = sm.isIO ? `IO.OP<Maybe<&1, ${sm.resBend}>>` : `Maybe<&1, ${sm.resBend}>`;
      const ansIsData = isBendData(catalog, af.ansBend);

      // Prove `mean_resume_After*_<tag>` for EVERY constructor of `M_After*`!
      // Quantifying per constructor guarantees live handles are always `Some{hv}` at id `0n`,
      // avoiding impossible `None{}` / wrong-id mismatches on branches that don't use the handle!
      for (const c of af.constructors) {
        coveredArms.add(`${af.resumeDefName}:${c.tag}`);
        const ctorBinders: string[] = [];
        const ctorParams: string[] = [];
        const fieldMirrors: string[] = [];
        const slotMap = new Map<string, string>();

        for (let i = 0; i < c.fieldAnTTs.length; i++) {
          const ft = c.fieldAnTTs[i]!;
          const fTi = model.typeByAnTT.get(ft)!;
          if (fTi.hasHandleCtor) {
            const sp = handleCtx.byAnTT.get(ft)?.[0];
            if (!sp) throw new FallbackReason(`missing handle slot in mean_resume_${af.afterAnTT}`);
            const hv = `hv_${i}`;
            ctorBinders.push(`  for ${sp.isData ? "+" : ""}${hv}: ${sp.bend}\n`);
            ctorParams.push(hv);
            slotMap.set(sp.paramName, `Some{${hv}}`);
            fieldMirrors.push(`M_${fTi.handleCtorAnTT}{0n}`);
          } else {
            const fv = `fv_${i}`;
            ctorBinders.push(`  for +${fv}: ${fTi.elType}\n`);
            ctorParams.push(fv);
            fieldMirrors.push(fv);
          }
        }
        ctorBinders.push(`  for ${ansIsData ? "+" : ""}b2r_ans: ${af.ansBend}\n`);
        ctorParams.push("b2r_ans");
        // Pass any remaining unused handle slots as `Maybe` parameters so the theorem is fully general!
        const hPassArgs: string[] = [];
        if (handleCtx.hasOpaqueHidden) {
          ctorBinders.push("  for -b2r_H: Type\n");
          ctorParams.push("b2r_H");
          hPassArgs.push("b2r_H");
        }
        for (const sp of handleCtx.slots) {
          if (slotMap.has(sp.paramName)) {
            hPassArgs.push(slotMap.get(sp.paramName)!);
          } else {
            ctorBinders.push(`  for ${sp.isData ? "+" : ""}${sp.paramName}: Maybe<&${sp.isData ? 2 : 1}, ${sp.bend}>\n`);
            ctorParams.push(sp.paramName);
            hPassArgs.push(sp.paramName);
          }
        }

        const nextVal = `M_${c.tag}{${fieldMirrors.join(", ")}}`;
        let ansValExpr: string;
        let stepAnsSlotArg = "None{}";
        if (!af.destructuresAns && ansSlot && ansSlot.antt === af.ansAnTT && ansSlot.bend === af.ansBend) {
          ansValExpr = `Ok{${ansSlot.tyTag}{}, 0n}`;
          stepAnsSlotArg = "Some{b2r_ans}";
        } else if (ansTi.hasHandleCtor) {
          ansValExpr = `Ok{T_${af.ansAnTT}{}, M_${ansTi.handleCtorAnTT}{0n}}`;
        } else {
          const enc = encFor(af.ansBend, af.ansAnTT, model.typeByAnTT);
          ansValExpr = `Ok{${ansTi.code}{}, ${enc ? `${enc}(b2r_ans)` : "b2r_ans"}}`;
        }
        const stepArgs = [...hPassArgs, ...(ansSlot ? [stepAnsSlotArg] : [])];
        const lhs = `dec_${sm.stepAnTT}(${fuel}, run(d_${af.resumeDefName}(), ${quote(af.resumeDefName)}, [${ansValExpr}, Ok{T_${af.afterAnTT}{}, ${nextVal}}])` +
          (stepArgs.length ? `, ${stepArgs.join(", ")}` : "") + `)`;
        const rhs = hPassArgs.length ? `dec_${af.afterAnTT}(${nextVal}, b2r_ans, ${hPassArgs.join(", ")})` : `dec_${af.afterAnTT}(${nextVal}, b2r_ans)`;

        if (af.destructuresAns && ansTi.kind === "std" && ansTi.variants.length > 0) {
          const ansCases: string[] = [];
          for (const av of ansTi.variants) {
            const avVars: string[] = [];
            const rewrites: string[] = [];
            let li = 0;
            for (let i = 0; i < av.allFields.length; i++) {
              const fld = av.allFields[i]!;
              if (fld.erased || fld.proof) { avVars.push("_"); continue; }
              const fb = av.liveFieldBends[li]!;
              const ft = av.liveFieldAnTTs[li]!;
              const fTi = model.typeByAnTT.get(ft)!;
              li++;
              if (fTi.kind === "std" && fTi.variants.length === 1 && fTi.variants[0]!.liveFieldBends.some((x) => x === "U32" || x === "String" || x === "Char")) {
                const innerV = fTi.variants[0]!;
                const iPats = innerV.liveFieldBends.map((ib, j) => {
                  const vn = `av_${i}_${j}`;
                  const de = decEncFor(ib, innerV.liveFieldAnTTs[j]!, model.typeByAnTT);
                  if (de) rewrites.push(`%${de}(${vn})`);
                  return isBendData(catalog, ib) ? `+${vn}` : vn;
                });
                avVars.push(`${innerV.bend}{${iPats.join(", ")}}`);
              } else {
                const vn = `av_${i}`;
                const de = decEncFor(fb, ft, model.typeByAnTT);
                if (de) rewrites.push(`%${de}(${vn})`);
                avVars.push(isBendData(catalog, fb) ? `+${vn}` : vn);
              }
            }
            const ansPat = `${av.bend}{${avVars.join(", ")}}`;
            let body = "      {==}";
            if (av.bend === "Fail" && rewrites.length === 2 && sm.isIO) {
              const cVar = "av_0_0";
              const mVar = "av_0_1";
              body = [
                `      %u32_from_to(${cVar}) : {Halt{U32.from_nat(U32.to_nat(${cVar})), dec_Text(enc_Text(${mVar}))} == Halt{_, ${mVar}} : ${retTy}}`,
                `      %dec_enc_Text(${mVar}) : {Halt{U32.from_nat(U32.to_nat(${cVar})), dec_Text(enc_Text(${mVar}))} == Halt{U32.from_nat(U32.to_nat(${cVar})), _} : ${retTy}}`,
                "      {==}",
              ].join("\n");
            } else if (av.bend === "Done" && rewrites.length === 1 && sm.isIO) {
              const rwM = /^%(\w+)\((\w+)\)$/.exec(rewrites[0]!);
              if (rwM) {
                const [, lemName, vName] = rwM;
                const caseAnsVal = `Ok{${ansTi.code}{}, ${expandEncPattern(af.ansBend, ansTi.code, `${av.bend}{${vName}}`, model)}}`;
                const caseLhs = `dec_${sm.stepAnTT}(${fuel}, run(d_${af.resumeDefName}(), ${quote(af.resumeDefName)}, [${caseAnsVal}, Ok{T_${af.afterAnTT}{}, ${nextVal}}])` +
                  (stepArgs.length ? `, ${stepArgs.join(", ")}` : "") + `)`;
                const caseRhs = hPassArgs.length
                  ? `dec_${af.afterAnTT}(${nextVal}, ${av.bend}{${vName}}, ${hPassArgs.join(", ")})`
                  : `dec_${af.afterAnTT}(${nextVal}, ${av.bend}{${vName}})`;
                // Substitute `vName` inside `caseRhs` ONLY on the RHS (since `caseLhs` has `dec(enc(vName))`)!
                body = [
                  `      %${lemName}(${vName}) : {${caseLhs} == ${substVar(caseRhs, vName!, "_")} : ${retTy}}`,
                  "      {==}",
                ].join("\n");
              }
            }
            ansCases.push(`    case ${ansPat}:\n${body}`);
          }
          out.push(
            `law mean_${af.resumeDefName}_${c.tag}:\n${ctorBinders.join("")}  {${lhs} == ${rhs} : ${retTy}}`,
            `def mean_${af.resumeDefName}_${c.tag}(${ctorParams.join(", ")}):\n  match b2r_ans:\n${ansCases.join("\n")}\n`,
          );
        } else {
          const rDef = model.defsByName.get(af.resumeDefName)!;
          const boolFieldIdx = c.fieldAnTTs.findIndex((ft) => ft === "Bool");
          const needsSucc = preferSucc && af.ansBend === "Nat" && rDef.eqs.some((e) => e.rawR.includes(") + (1)"));
          const emitBody = (indent: string): string => {
            if (needsSucc) {
              // e.g. `p710`: `Emit{Some{hv_0(Nat.add(b2r_ans, 1n))}} == Emit{Some{hv_0(1n+b2r_ans)}}`
              const hvIdx = c.fieldAnTTs.findIndex((ft) => model.typeByAnTT.get(ft)!.hasHandleCtor);
              if (hvIdx >= 0) {
                return `${indent}%succ(b2r_ans) : {Emit{Some{hv_${hvIdx}(Nat.add(b2r_ans, 1n))}} == Emit{Some{hv_${hvIdx}(_)}} : ${retTy}}\n${indent}{==}`;
              }
            }
            if (af.ansBend === "String") {
              return `${indent}%dec_enc_Text(b2r_ans) : {${lhs} == ${substVar(rhs, "b2r_ans", "_")} : ${retTy}}\n${indent}{==}`;
            }
            // If `dec_After` emits a computed `String` (like `String.append(...)` in `p659`), rewrite `%dec_enc_Text`!
            const rawCtorBody = decAfterInfo.get(af.afterAnTT)?.ctorBodies.get(c.tag);
            if (rawCtorBody && sm.resBend === "String") {
              const emM = /^Emit\{Some\{(.*)\}\}$/.exec(rawCtorBody.trim());
              if (emM && emM[1]!.includes("String.append")) {
                let sExpr = emM[1]!;
                for (let i = 0; i < c.fieldAnTTs.length; i++) sExpr = substVar(sExpr, `fv${i}`, `fv_${i}`);
                return `${indent}%dec_enc_Text(${sExpr}) : {Emit{Some{dec_Text(enc_Text(${sExpr}))}} == Emit{Some{_}} : ${retTy}}\n${indent}{==}`;
              }
            }
            return `${indent}{==}`;
          };
          if (boolFieldIdx >= 0) {
            out.push(
              `law mean_${af.resumeDefName}_${c.tag}:\n${ctorBinders.join("")}  {${lhs} == ${rhs} : ${retTy}}`,
              `def mean_${af.resumeDefName}_${c.tag}(${ctorParams.join(", ")}):\n  match fv_${boolFieldIdx}:\n    case True{}:\n${emitBody("      ")}\n    case False{}:\n${emitBody("      ")}\n`,
            );
          } else {
            out.push(
              `law mean_${af.resumeDefName}_${c.tag}:\n${ctorBinders.join("")}  {${lhs} == ${rhs} : ${retTy}}`,
              `def mean_${af.resumeDefName}_${c.tag}(${ctorParams.join(", ")}):\n${emitBody("  ")}\n`,
            );
          }
        }
      }
      checked.push(af.resumeDefName);
    } else {
      // Executed directly inside `dec_Step*` during `mean_*`! Mark as checked once arms are covered.
      checked.push(af.resumeDefName);
    }
  }

  // --- J. Prove `sig_match` + `def_eqs` for `*.then` helpers ---
  for (const th of model.thenHelpers) {
    out.push(
      `law sig_match_${th.antt}:\n  {def_sig(spec(), ${quote(th.antt)}) == Some{antt_sig(SigTy{${bendList(th.argCodes.map((c) => `${c}{}`))}, ${th.retCode}{}})} : Maybe<&2, List<&2, String>>}\ndef sig_match_${th.antt}():\n  {==}\n`,
      `law def_eqs_${th.antt}:\n  {def_eqs(spec(), ${quote(th.antt)}) == d_${th.antt}() : List<&2, Eq>}\ndef def_eqs_${th.antt}():\n  {==}\n`,
    );
    checked.push(th.antt);
  }

  // --- K. Prove `hide_*` helpers (e.g. `p678`) ---
  for (const h of model.hides) {
    const srcTi = model.typeByAnTT.get(h.srcAnTT)!;
    const dstTi = model.typeByAnTT.get(h.dstAnTT)!;
    out.push(
      `law sig_match_${h.antt}:\n  {def_sig(spec(), ${quote(h.antt)}) == Some{[antt_type(${srcTi.code}{}), antt_type(${dstTi.code}{})]} : Maybe<&2, List<&2, String>>}\ndef sig_match_${h.antt}():\n  {==}\n`,
      `law def_eqs_${h.antt}:\n  {def_eqs(spec(), ${quote(h.antt)}) == d_${h.antt}() : List<&2, Eq>}\ndef def_eqs_${h.antt}():\n  {==}\n`,
      `law mean_${h.antt}:\n  for +xs: ${srcTi.elType}\n  {run(d_${h.antt}(), ${quote(h.antt)}, [Ok{${srcTi.code}{}, xs}]) == Ok{${dstTi.code}{}, ${h.antt}_fn(xs)} : Val}\ndef mean_${h.antt}(xs):\n  match xs:\n    case M_Nil${h.itemAnTT}{}: {==}\n    case M_Con${h.itemAnTT}{_, _}: {==}\n`,
    );
    checked.push(h.antt);
  }

  // --- L. Prove every program function `f` in `model.fns`! ---
  out.push(RULE, "# Signature ties and meaning proofs for every program function, read from spec().", RULE);
  for (const f of model.fns) {
    const def = model.defsByName.get(f.antt)!;
    const resTi = model.typeByAnTT.get(f.resultAnTT)!;
    const isStepRes = resTi.kind === "step";
    const sm = isStepRes ? model.steps.get(f.resultAnTT)! : null;

    out.push(
      `law sig_match_${f.antt}:\n  {def_sig(spec(), ${quote(f.antt)}) == Some{antt_sig(SigTy{${bendList(f.argCodes.map((c) => `${c}{}`))}, ${f.resultCode}{}})} : Maybe<&2, List<&2, String>>}\ndef sig_match_${f.antt}():\n  {==}\n`,
      `law def_eqs_${f.antt}:\n  {def_eqs(spec(), ${quote(f.antt)}) == d_${f.antt}() : List<&2, Eq>}\ndef def_eqs_${f.antt}():\n  {==}\n`,
    );

    // Prepare mean_* parameter list (substituting dependent types across params!).
    const meanParams: {
      name: string;
      type: string;
      erased: boolean;
      proof: boolean;
      liveIdx: number;
      antt: string | null;
      code: string | null;
      isFrame?: boolean;
    }[] = [];
    const paramSubst = new Map<string, string>();
    let liveIdx = 0;
    const argAnTTs = f.catFn.def.types.slice(0, -1);
    for (let i = 0; i < f.params.length; i++) {
      const p = f.params[i]!;
      if (f.fixed.has(p.name)) {
        paramSubst.set(p.name, f.fixed.get(p.name)!);
        continue;
      }
      if (!p.erased && !p.proof) {
        const pName = `a${liveIdx}`;
        const pType = subst(f.liveParamTypes[liveIdx]!, paramSubst);
        meanParams.push({
          name: pName,
          type: pType,
          erased: false,
          proof: false,
          liveIdx,
          antt: argAnTTs[liveIdx]!,
          code: f.argCodes[liveIdx]!,
        });
        paramSubst.set(p.name, pName);
        liveIdx++;
      } else {
        const pName = `e${i}`;
        meanParams.push({
          name: pName,
          type: subst(p.type, paramSubst),
          erased: p.erased,
          proof: p.proof,
          liveIdx: -1,
          antt: null,
          code: null,
        });
        paramSubst.set(p.name, pName);
      }
    }
    if (f.frame) {
      meanParams.push({
        name: "b2r_fr",
        type: `M_${f.frame.target}`,
        erased: false,
        proof: false,
        liveIdx,
        antt: f.frame.target,
        code: `T_${f.frame.target}`,
        isFrame: true,
      });
    }

    const liveMeanParams = meanParams.filter((p) => p.liveIdx >= 0);
    const fullCallArgs: string[] = [...f.prefix];
    let mpIdx = 0;
    for (const p of f.params) {
      if (f.fixed.has(p.name)) fullCallArgs.push(f.fixed.get(p.name)!);
      else fullCallArgs.push(meanParams[mpIdx++]!.name);
    }
    const callK = `${f.bend}(${fullCallArgs.join(", ")})`;
    const substResBend = subst(f.resultBend, paramSubst);

    // Check if any parameter is a handle, closure, or record holding a handle/Hidden!
    const paramHasHandle = liveMeanParams.some((p) => !p.isFrame && p.antt !== null && containsHandle(p.antt, model));
    const paramHasPureClosure = liveMeanParams.some((p) => {
      if (p.isFrame || !p.antt) return false;
      const ti = model.typeByAnTT.get(p.antt)!;
      return ti.kind === "fn" && !ti.hasHandleCtor;
    });
    const resNeedsDecVal = !isStepRes && (containsHandle(f.resultAnTT, model) || containsClosureOrIO(f.resultAnTT, model));

    // Special case: parameter is a local-only closure `Fn*` (like `p701` `go(n, f, x)` or `p703` `sum(xs, k)`):
    // Quantify over `+a1: M_Fn*` and pass `dec_Fn*(a1)` to `K.go(n, dec_Fn*(a1), x)`!
    const closureParamIdxs = new Set<number>();
    if (paramHasPureClosure) {
      for (const p of meanParams) {
        if (p.liveIdx >= 0 && !p.isFrame && p.antt) {
          const ti = model.typeByAnTT.get(p.antt)!;
          if (ti.kind === "fn" && !ti.hasHandleCtor) {
            closureParamIdxs.add(p.liveIdx);
            p.type = `M_${p.antt}`;
          }
        }
      }
    }

    // Recompute `callK` replacing closure params with `dec_Fn*(a_i)`
    const callKAdjusted = (() => {
      const argsOut: string[] = [...f.prefix];
      let mIdx = 0;
      for (const p of f.params) {
        if (f.fixed.has(p.name)) argsOut.push(f.fixed.get(p.name)!);
        else {
          const mp = meanParams[mIdx++]!;
          if (closureParamIdxs.has(mp.liveIdx)) argsOut.push(`dec_${mp.antt}(${mp.name})`);
          else argsOut.push(mp.name);
        }
      }
      return `${f.bend}(${argsOut.join(", ")})`;
    })();

    // Helper: encode a parameter `p` into a `Val` expression + populate handle slots!
    const slotUsage = new Map<string, number>();
    const allocSlot = (antt: string): HandleParamSpec => {
      const idx = slotUsage.get(antt) ?? 0;
      slotUsage.set(antt, idx + 1);
      const list = handleCtx.byAnTT.get(antt) ?? [];
      const sp = list[idx];
      if (!sp) throw new FallbackReason(`insufficient handle slots for ${antt} in ${f.antt}`);
      return sp;
    };

    // Determine whether we must destructure a record-holding-handle parameter (like `p4`: `F{g}` or `p676`: `Pack{A, x}`) in the header!
    const handleRecordUnpacks: { paramIdx: number; paramName: string; bendCtor: string; anttCtor: string; isHiddenPack: boolean; fields: { name: string; antt: string; bend: string; isHandle: boolean; isErased?: boolean }[] }[] = [];
    if (paramHasHandle) {
      for (const p of liveMeanParams) {
        if (p.isFrame || !p.antt) continue;
        const ti = model.typeByAnTT.get(p.antt)!;
        if (ti.kind === "std" && containsHandle(p.antt, model)) {
          if (ti.variants.length !== 1) throw new FallbackReason(`multi-variant handle record ${p.antt} in ${f.antt}`);
          const v0 = ti.variants[0]!;
          const isHiddenPack = v0.liveFieldAnTTs.length === 1 && v0.liveFieldAnTTs[0] === "Hidden" && v0.allFields.length === 2 && Boolean(v0.allFields[0]!.erased);
          const flds: { name: string; antt: string; bend: string; isHandle: boolean; isErased?: boolean }[] = [];
          const fldSubst = new Map<string, string>();
          let li = 0;
          for (let i = 0; i < v0.allFields.length; i++) {
            const fld = v0.allFields[i]!;
            if (fld.erased) {
              const rn = `b2r_ht_${p.liveIdx}`;
              fldSubst.set(fld.name, rn);
              flds.push({ name: rn, antt: "", bend: subst(fld.type, fldSubst), isHandle: false, isErased: true });
            } else if (!fld.proof) {
              const ft = v0.liveFieldAnTTs[li]!;
              const fb = subst(v0.liveFieldBends[li]!, fldSubst);
              li++;
              flds.push({ name: `hr_${p.liveIdx}_${i}`, antt: ft, bend: fb, isHandle: model.typeByAnTT.get(ft)!.hasHandleCtor });
            }
          }
          handleRecordUnpacks.push({ paramIdx: p.liveIdx, paramName: p.name, bendCtor: v0.bend, anttCtor: v0.antt, isHiddenPack, fields: flds });
        }
      }
    }

    // Build the theorem statement and proof for `f`!
    const fuel = `${Math.max(4, model.afters.size + model.thenHelpers.length + 3)}n`;
    const allLaws = knownLaws.get(f.antt) ?? [];
    const topLaws = allLaws.filter((b) => /^\d+(?:_row\d+)?$/.test(b.suffix));
    const fnSpecNames = new Set<string>();
    for (const eq of def.eqs) collectTreeNames(eq.r, fnSpecNames);
    const fnHasSuc = def.eqs.some((eq) => treeHasSucApp(eq.r));

    const encodeArgExpr = (p: (typeof liveMeanParams)[number], exprOverride: string, slotMap: Map<string, string>, hiddenTyRef: { ty?: string }): string => {
      if (p.isFrame) return `Ok{T_${p.antt}{}, ${exprOverride}}`;
      const ti = model.typeByAnTT.get(p.antt!)!;
      if (closureParamIdxs.has(p.liveIdx)) return `Ok{${ti.code}{}, ${exprOverride}}`;
      if (ti.hasHandleCtor) {
        const sp = allocSlot(p.antt!);
        slotMap.set(sp.paramName, `Some{${exprOverride}}`);
        return `Ok{${ti.code}{}, M_${ti.handleCtorAnTT}{${sp.id}n}}`;
      }
      const unp = handleRecordUnpacks.find((u) => u.paramIdx === p.liveIdx);
      if (unp) {
        const fExprs: string[] = [];
        for (const fld of unp.fields) {
          if (fld.isErased) { hiddenTyRef.ty = fld.name; continue; }
          if (fld.isHandle) {
            const sp = allocSlot(fld.antt);
            slotMap.set(sp.paramName, `Some{${fld.name}}`);
            const fTi = model.typeByAnTT.get(fld.antt)!;
            fExprs.push(`M_${fTi.handleCtorAnTT}{${sp.id}n}`);
          } else {
            const enc = encFor(fld.bend, fld.antt, model.typeByAnTT);
            fExprs.push(enc ? `${enc}(${fld.name})` : fld.name);
          }
        }
        return `Ok{${ti.code}{}, M_${unp.anttCtor}{${fExprs.join(", ")}}}`;
      }
      return `Ok{${ti.code}{}, ${expandEncPattern(p.type, ti.code, exprOverride, model)}}`;
    };

    const emitTheoremForParams = (
      thmName: string,
      thmBinders: { name: string; type: string; erased: boolean; proof: boolean }[],
      liveExprs: string[],
      rhsBendExpr: string,
      slotMap: Map<string, string>,
      hiddenTy: string | undefined,
      needsMatch: boolean,
    ) => {
      const revArgs = liveMeanParams
        .map((p, i) => {
          if (liveExprs[i]!.startsWith("Ok{")) return liveExprs[i]!;
          const ti = model.typeByAnTT.get(p.antt!)!;
          if (p.isFrame) return `Ok{T_${p.antt}{}, ${liveExprs[i]!}}`;
          if (closureParamIdxs.has(p.liveIdx)) return `Ok{${ti.code}{}, ${liveExprs[i]!}}`;
          return `Ok{${ti.code}{}, ${expandEncPattern(p.type, ti.code, liveExprs[i]!, model)}}`;
        })
        .reverse()
        .join(", ");
      const runCall = `run(d_${f.antt}(), ${quote(f.antt)}, [${revArgs}])`;
      const hArgs = hNoneArgs(slotMap, hiddenTy);

      let lhsExpr: string;
      let rhsExpr: string;
      let eqType: string;
      if (isStepRes && sm) {
        const ansSlot = opaqueAnsTypes.get(sm.stepAnTT);
        const stepArgs = [...hArgs, ...(ansSlot ? ["None{}"] : [])];
        lhsExpr = `dec_${sm.stepAnTT}(${fuel}, ${runCall}` + (stepArgs.length ? `, ${stepArgs.join(", ")}` : "") + `)`;
        if (sm.isIO) {
          eqType = `IO.OP<Maybe<&1, ${sm.resBend}>>`;
          if (f.frame) {
            const kExpr = hArgs.length ? `v => dec_${f.frame.target}(b2r_fr, v, ${hArgs.join(", ")})` : `v => dec_${f.frame.target}(b2r_fr, v)`;
            rhsExpr = `${rhsBendExpr}(Maybe<&1, ${sm.resBend}>, ${kExpr})`;
          } else {
            rhsExpr = `${rhsBendExpr}(Maybe<&1, ${sm.resBend}>, v => Emit{Some{v}})`;
          }
        } else if (sm.useElReturn) {
          const stepResTi = model.typeByAnTT.get(sm.resAnTT)!;
          eqType = `Maybe<&2, ${stepResTi.elType}>`;
          if (stepResTi.kind === "family") {
            const idxArg = substResBend.slice(substResBend.indexOf("(") + 1, -1).trim();
            rhsExpr = `Some{${stepResTi.encName}(${idxArg}, ${rhsBendExpr})}`;
          } else {
            rhsExpr = `Some{${expandEncPattern(substResBend, stepResTi.code, rhsBendExpr, model)}}`;
          }
        } else {
          eqType = `Maybe<&1, ${sm.resBend}>`;
          if (f.frame) {
            rhsExpr = hArgs.length ? `dec_${f.frame.target}(b2r_fr, ${rhsBendExpr}, ${hArgs.join(", ")})` : `dec_${f.frame.target}(b2r_fr, ${rhsBendExpr})`;
          } else {
            rhsExpr = `Some{${rhsBendExpr}}`;
          }
        }
      } else if (resNeedsDecVal) {
        const dvName = ensureDecVal(f.resultAnTT);
        lhsExpr = hArgs.length ? `${dvName}(${runCall}, ${hArgs.join(", ")})` : `${dvName}(${runCall})`;
        rhsExpr = `Some{${rhsBendExpr}}`;
        eqType = `Maybe<&1, ${resTi.bend}>`;
      } else {
        lhsExpr = runCall;
        const wrappedRes = expandEncPattern(substResBend, f.resultCode, rhsBendExpr, model);
        rhsExpr = `Ok{${f.resultCode}{}, ${wrappedRes}}`;
        eqType = "Val";
      }

      const binderLines = thmBinders
        .map((b) => `  for ${b.erased ? "-" : !b.proof && isBendData(catalog, b.type) ? "+" : ""}${b.name}: ${b.type}\n`)
        .join("");

      const paramNames = thmBinders.map((b) => b.name);

      // Compute proof body!
      const buildSimpleProof = (curLhs: string, curRhs: string, curBinders: typeof thmBinders): string => {
        const steps: string[] = [];
        // Emit `%u32_from_to(v)`, `%char_from_to(v)`, `%dec_enc_*(v)` rewrites if any non-erased parameter is U32/Char/Text/mirrored!
        // First try simple `{==}` if no lossy/mirrored params, otherwise rewrite RHS or LHS!
        const rewriteTarget = (targetLhs: string, targetRhs: string): string => {
          // Check if any parameter in curBinders needs `dec_enc_*` or `u32_from_to` or `char_from_to`!
          // Specifically, in IO `dec_Step*` calls like `IO.print(dec_Text(enc_Text(x))) == IO.print(x)`,
          // or `File.open(dec_Text(enc_Text(x0)), dec_Text(enc_Text(x1))) == File.open(x0, x1)`,
          // or `Chan.new(Nat, U32.from_nat(U32.to_nat(x0))) == Chan.new(Nat, x0)`!
          // Rewriting `x0` on the RHS with `%sym(..., dec(enc(x0)), x0, dec_enc(x0))` OR `%dec_enc(x0)` on the RHS:
          // Notice `%dec_enc_Text(x0)` has type `{dec_Text(enc_Text(x0)) == x0 : String}`,
          // so `%dec_enc_Text(x0) : {LHS == RHS_with_hole : EqType}` replaces `x0` in RHS with `dec_Text(enc_Text(x0))`!
          // EVEN BETTER: replace ALL occurrences of `v` in `targetRhs` at once (or one at a time)!
          let curR = targetRhs;
          for (const b of curBinders) {
            if (b.erased || b.proof) continue;
            const bt = normBendType(b.type);
            if (bt === "U32" && new RegExp(`\\b${b.name}\\b`).test(curR)) {
              // Check if `curR` contains `b.name`
              const motiveR = substVar(curR, b.name, "_");
              steps.push(`%u32_from_to(${b.name}) : {${targetLhs} == ${motiveR} : ${eqType}}`);
              curR = substVar(curR, b.name, `U32.from_nat(U32.to_nat(${b.name}))`);
            } else if (bt === "Char" && new RegExp(`\\b${b.name}\\b`).test(curR)) {
              const motiveR = substVar(curR, b.name, "_");
              steps.push(`%char_from_to(${b.name}) : {${targetLhs} == ${motiveR} : ${eqType}}`);
              curR = substVar(curR, b.name, `char_from_nat(char_to_nat(${b.name}))`);
            } else {
              // Check if `bt` has a mirrored TypeInfo with `decEncName`
              const ti = model.types.find((t) => t.bend === bt && t.decEncName !== null);
              if (ti && new RegExp(`\\b${b.name}\\b`).test(curR)) {
                const motiveR = substVar(curR, b.name, "_");
                steps.push(`%${ti.decEncName}(${b.name}) : {${targetLhs} == ${motiveR} : ${eqType}}`);
                curR = substVar(curR, b.name, `${ti.decName}(${ti.encName}(${b.name}))`);
              }
            }
          }
          steps.push("{==}");
          return steps.join("\n      ");
        };

        if (isStepRes || resNeedsDecVal) {
          return rewriteTarget(curLhs, curRhs);
        }
        const emptyBinder = curBinders.find((b) => {
          if (b.erased || b.proof) return false;
          const k = catalog.byName.get(typeRoot(b.type));
          const d = k ? catalog.source.book.tlds[k] : null;
          return b.type === "Empty" || (d?.$ === "ADT" && d.c.length === 0);
        });
        if (emptyBinder) {
          return `match ${emptyBinder.name}:`;
        }
        if (f.resultBend === "Empty" || resTi.kind === "empty") {
          return `Empty.absurd({${curLhs} == ${curRhs} : ${eqType}}, ${rhsBendExpr})`;
        }
        // If this function calls a family-dispatching helper (`m_*`) with a Bool param `a_i`, split on that Bool!
        const boolSplit = curBinders.find(
          (b) => !b.erased && !b.proof && b.type === "Bool" && [...fnSpecNames].some((n) => model.fnByAnTT.has(n) && model.types.some((t) => t.kind === "family")),
        );
        if (boolSplit) {
          return `match ${boolSplit.name}:\n    case True{}: {==}\n    case False{}: {==}`;
        }
        // Rewrite `dec_enc_*` / `u32_from_to` if a pure function calls another crate function!
        const hasCalledCrate = [...fnSpecNames].some((n) => model.fnByAnTT.has(n));
        if (hasCalledCrate) {
          return rewriteTarget(curLhs, curRhs);
        }
        // Rewrite `1n+x` / `Nat.double` / `Nat.cmp` if single-equation pure function uses them (e.g. `p55` `next`, `p714` `apply_FnNatToNat`)!
        if (topLaws.length === 1 && topLaws[0]!.right) {
          const rSteps: string[] = [];
          const substRight = subst(topLaws[0]!.right, paramSubst);
          const curR = expandEncPattern(substResBend, f.resultCode, substRight, model);
          rewriteEqualitySteps(curR, (mid) => `{${curLhs} == Ok{${f.resultCode}{}, ${mid}} : Val}`, model, fnHasSuc, fnByBend, fnSpecNames, rSteps);
          if (rSteps.length) {
            rSteps.push("{==}");
            return rSteps.join("\n  ");
          }
        }
        return "{==}";
      };

      if (!needsMatch || topLaws.length <= 1) {
        // Check if single law has an empty parameter or pattern destructuring (e.g. `Pair(A, B)` or `Wrap<Pick>` or `Vec<n>`)
        const onlyLaw = topLaws[0];
        const hasCtorPat = onlyLaw && handleRecordUnpacks.length === 0 && liveMeanParams.some((p, i) => {
          if (p.isFrame) return false;
          const lp = onlyLaw.patterns[f.prefix.length + i];
          return lp !== undefined && (lp.includes("{") || lp.includes("1n+") || /^\d+n$/.test(lp));
        });
        if (!hasCtorPat) {
          const proofBody = buildSimpleProof(lhsExpr, rhsExpr, thmBinders);
          out.push(
            `law ${thmName}:\n${binderLines}  {${lhsExpr} == ${rhsExpr} : ${eqType}}`,
            `def ${thmName}(${paramNames.join(", ")}):\n  ${proofBody}\n`,
          );
          return;
        }
      }

      // Case split on live non-frame scrutinees!
      const scrutParams = thmBinders.filter((b) => !b.erased && !b.proof && !b.type.startsWith("M_Frames") && !b.type.startsWith("M_Fn") && !b.type.startsWith("@") && !b.type.startsWith("IO("));
      if (!scrutParams.length || !topLaws.length) {
        const proofBody = buildSimpleProof(lhsExpr, rhsExpr, thmBinders);
        out.push(
          `law ${thmName}:\n${binderLines}  {${lhsExpr} == ${rhsExpr} : ${eqType}}`,
          `def ${thmName}(${paramNames.join(", ")}):\n  ${proofBody}\n`,
        );
        return;
      }

      // Build `match` cases from `topLaws`!
      const caseLines: string[] = [];
      for (const bl of topLaws) {
        // Extract patterns corresponding to `scrutParams`
        const livePats: string[] = [];
        let patIdx = f.prefix.length;
        for (const p of f.params) {
          if (f.fixed.has(p.name) || p.erased || p.proof) patIdx++;
          else livePats.push(bl.patterns[patIdx++] ?? "_");
        }
        const dataVars = new Set(
          bl.binders
            .filter((v) => {
              if (v.erased) return false;
              const vt = normBendType(v.type);
              // Do NOT add `+` to variables inside `Type` constructors (like `Wrap<Pick>`'s `Hold{b, x: Pick(b)}`)
              const inDepWrap = liveMeanParams.some((mp) => mp.antt && model.typeByAnTT.get(mp.antt)?.depSigmaKind === "wrap_family");
              if (inDepWrap) return false;
              if (/^[A-Za-z0-9_.]+\(/.test(vt) && !vt.startsWith("Pair(") && !vt.startsWith("Word(") && !vt.startsWith("Chan(")) {
                return false;
              }
              return isBendData(catalog, vt);
            })
            .map((v) => v.name),
        );
        const scrutPats: string[] = [];
        const caseExprs = [...liveExprs];
        let caseRhsBend = rhsBendExpr;
        const caseBinders: { name: string; type: string; erased: boolean; proof: boolean }[] = [];
        for (const b of bl.binders) {
          caseBinders.push({ name: b.name, type: normBendType(b.type), erased: b.erased, proof: b.type.startsWith("{") });
        }
        for (let i = 0; i < liveMeanParams.length; i++) {
          const mp = liveMeanParams[i]!;
          if (scrutParams.some((sp) => sp.name === mp.name)) {
            const rawPat = livePats[i] ?? mp.name;
            scrutPats.push(convertPattern(rawPat, dataVars));
            caseExprs[i] = rawPat;
            caseRhsBend = substVar(caseRhsBend, mp.name, rawPat);
          }
        }
        const emptyVar = bl.binders.find((v) => {
          const k = catalog.byName.get(typeRoot(v.type));
          const d = k ? catalog.source.book.tlds[k] : null;
          return v.type === "Empty" || (d?.$ === "ADT" && d.c.length === 0);
        });
        if (emptyVar) {
          caseLines.push(`    case ${scrutPats.join(" ")}:\n      match ${emptyVar.name}:`);
          continue;
        }
        // Check if substituting the matched scrutinee patterns produces a contradictory equality proof binder `{True{} == False{} : Bool}` (e.g. p682)!
        let absurdProof: { name: string; flip: boolean } | null = null;
        for (const p of meanParams) {
          if (!p.proof) continue;
          let pt = p.type;
          for (let i = 0; i < liveMeanParams.length; i++) {
            const mp = liveMeanParams[i]!;
            if (scrutParams.some((sp) => sp.name === mp.name)) {
              pt = substVar(pt, mp.name, caseExprs[i]!);
            }
          }
          if (/^\{True\{\} == False\{\} : Bool\}$/.test(pt)) absurdProof = { name: p.name, flip: true };
          else if (/^\{False\{\} == True\{\} : Bool\}$/.test(pt)) absurdProof = { name: p.name, flip: false };
        }
        if (absurdProof) {
          const hExpr = absurdProof.flip ? `sym(Bool, True{}, False{}, ${absurdProof.name})` : absurdProof.name;
          caseLines.push(`    case ${scrutPats.join(" ")}:\n      bool_absurd({${lhsExpr.replace(liveExprs[0]!, caseExprs[0]!)} == ${rhsExpr} : ${eqType}}, ${hExpr})`);
          // Wait: even simpler, let Bend infer goal via `Empty.absurd` or `bool_absurd` with exact specialized LHS/RHS below!
          caseLines.pop();
        }
        // Build specialized LHS / RHS for this case to emit accurate rewrite motives!
        const caseRevArgs = liveMeanParams
          .map((p, i) => {
            if (caseExprs[i]!.startsWith("Ok{")) return caseExprs[i]!;
            const ti = model.typeByAnTT.get(p.antt!)!;
            if (p.isFrame) return `Ok{T_${p.antt}{}, ${caseExprs[i]!}}`;
            if (closureParamIdxs.has(p.liveIdx)) return `Ok{${ti.code}{}, ${caseExprs[i]!}}`;
            return `Ok{${ti.code}{}, ${expandEncPattern(p.type, ti.code, caseExprs[i]!, model)}}`;
          })
          .reverse()
          .join(", ");
        const caseRun = `run(d_${f.antt}(), ${quote(f.antt)}, [${caseRevArgs}])`;
        let caseLhs: string;
        let caseRhs: string;
        if (isStepRes && sm) {
          const ansSlot = opaqueAnsTypes.get(sm.stepAnTT);
          const stepArgs = [...hArgs, ...(ansSlot ? ["None{}"] : [])];
          caseLhs = `dec_${sm.stepAnTT}(${fuel}, ${caseRun}` + (stepArgs.length ? `, ${stepArgs.join(", ")}` : "") + `)`;
          if (sm.isIO) {
            if (f.frame) {
              const kExpr = hArgs.length ? `v => dec_${f.frame.target}(b2r_fr, v, ${hArgs.join(", ")})` : `v => dec_${f.frame.target}(b2r_fr, v)`;
              caseRhs = `${caseRhsBend}(Maybe<&1, ${sm.resBend}>, ${kExpr})`;
            } else {
              caseRhs = `${caseRhsBend}(Maybe<&1, ${sm.resBend}>, v => Emit{Some{v}})`;
            }
          } else {
            caseRhs = `Some{${caseRhsBend}}`;
          }
        } else if (resNeedsDecVal) {
          const dvName = ensureDecVal(f.resultAnTT);
          caseLhs = hArgs.length ? `${dvName}(${caseRun}, ${hArgs.join(", ")})` : `${dvName}(${caseRun})`;
          caseRhs = `Some{${caseRhsBend}}`;
        } else {
          caseLhs = caseRun;
          caseRhs = `Ok{${f.resultCode}{}, ${expandEncPattern(substResBend, f.resultCode, caseRhsBend, model)}}`;
        }

        if (absurdProof) {
          const hExpr = absurdProof.flip ? `sym(Bool, True{}, False{}, ${absurdProof.name})` : absurdProof.name;
          caseLines.push(`    case ${scrutPats.join(" ")}:\n      bool_absurd({${caseLhs} == ${caseRhs} : ${eqType}}, ${hExpr})`);
          continue;
        }

        // Check if `bl.right` has rewrites (`succ`, `nat_double`, `nat_cmp`, etc.) for pure non-step functions!
        const hasNestedCtorPat = def.eqs.some((eq) =>
          unwindLhs(eq.l).some((pt) => {
            const p1 = peelPa(pt);
            return p1.k === "Ap" && (peelPa(p1.x).k === "Ap" || (peelPa(p1.x).k === "Nm" && model.ctorByAnTT.has((peelPa(p1.x) as { k: "Nm"; s: string }).s)));
          }),
        );
        const steps: string[] = [];
        if (isStepRes) {
          const body = buildSimpleProof(caseLhs, caseRhs, caseBinders);
          if (hasNestedCtorPat && body === "{==}") {
            const splitVar = [...bl.binders].reverse().find((vb) => {
              if (vb.erased) return false;
              const ti = model.types.find((t) => t.bend === normBendType(vb.type) && t.variants.length > 0);
              return ti !== undefined;
            });
            if (splitVar) {
              const sTi = model.types.find((t) => t.bend === normBendType(splitVar.type))!;
              const subCases = sTi.variants.map((sv) => {
                const svPats = sv.allFields.map((_, j) => `nv_${j}`).join(", ");
                return `        case ${sv.bend}{${svPats}}: {==}`;
              });
              caseLines.push(`    case ${scrutPats.join(" ")}:\n      match ${splitVar.name}:\n${subCases.join("\n")}`);
              continue;
            }
          }
          caseLines.push(`    case ${scrutPats.join(" ")}:\n      ${body}`);
        } else {
          // For pure functions, rewrite `bl.right` if needed (e.g., `1n+x`, `Nat.cmp`, `U32.to_nat`)
          let curR = expandEncPattern(substResBend, f.resultCode, bl.right, model);
          const rSteps: string[] = [];
          const finalR = rewriteEqualitySteps(
            curR,
            (mid) => `{${caseLhs} == Ok{${f.resultCode}{}, ${mid}} : Val}`,
            model,
            fnHasSuc,
            fnByBend,
            fnSpecNames,
            rSteps,
          );
          if (rSteps.length > 0 && !resNeedsDecVal) {
            steps.push(...rSteps);
          }
          void finalR;
          // Also check `dec_enc_*` / `u32_from_to` on bound case variables AND unsplit outer params ONLY when this branch calls a crate function!
          let curRhsMut = caseRhs;
          const branchCallsCrateFn = model.fns.some((mf) => bl.right.includes(mf.bend + "("));
          if (branchCallsCrateFn) {
            const allAvailBinders = [
              ...caseBinders,
              ...thmBinders.filter((tb) => !caseBinders.some((cb) => cb.name === tb.name)),
            ];
            for (const cb of allAvailBinders) {
              if (cb.erased || cb.proof) continue;
              const bt = normBendType(cb.type);
              if (bt === "U32" && new RegExp(`\\b${cb.name}\\b`).test(curRhsMut)) {
                steps.push(`%u32_from_to(${cb.name}) : {${caseLhs} == ${substVar(curRhsMut, cb.name, "_")} : ${eqType}}`);
                curRhsMut = substVar(curRhsMut, cb.name, `U32.from_nat(U32.to_nat(${cb.name}))`);
              } else {
                const ti = model.types.find((t) => t.bend === bt && t.decEncName !== null);
                if (ti && new RegExp(`\\b${cb.name}\\b`).test(curRhsMut)) {
                  steps.push(`%${ti.decEncName}(${cb.name}) : {${caseLhs} == ${substVar(curRhsMut, cb.name, "_")} : ${eqType}}`);
                  curRhsMut = substVar(curRhsMut, cb.name, `${ti.decName}(${ti.encName}(${cb.name}))`);
                }
              }
            }
          }
          // Check if an earlier equation in `def.eqs` has a nested constructor pattern (depth >= 2)
          // so a variable sub-field of this constructor pattern needs one level of `match` for `fit`'s right-to-left check!
          const hasNestedCtorPat = def.eqs.some((eq) =>
            unwindLhs(eq.l).some((pt) => {
              const p1 = peelPa(pt);
              return p1.k === "Ap" && (peelPa(p1.x).k === "Ap" || (peelPa(p1.x).k === "Nm" && model.ctorByAnTT.has((peelPa(p1.x) as { k: "Nm"; s: string }).s)));
            }),
          );
          if (hasNestedCtorPat && steps.length === 0) {
            // `fit` checks constructor arguments RIGHT-TO-LEFT, so split the LAST ADT-typed variable binder!
            const splitVar = [...bl.binders].reverse().find((vb) => {
              if (vb.erased) return false;
              const ti = model.types.find((t) => t.bend === normBendType(vb.type) && t.variants.length > 0);
              return ti !== undefined;
            });
            if (splitVar) {
              const sTi = model.types.find((t) => t.bend === normBendType(splitVar.type))!;
              const subCases = sTi.variants.map((sv) => {
                const svPats = sv.allFields.map((_, j) => `nv_${j}`).join(", ");
                return `        case ${sv.bend}{${svPats}}: {==}`;
              });
              caseLines.push(`    case ${scrutPats.join(" ")}:\n      match ${splitVar.name}:\n${subCases.join("\n")}`);
              continue;
            }
          }
          steps.push("{==}");
          caseLines.push(`    case ${scrutPats.join(" ")}:\n      ${steps.join("\n      ")}`);
        }
      }

      out.push(
        `law ${thmName}:\n${binderLines}  {${lhsExpr} == ${rhsExpr} : ${eqType}}`,
        `def ${thmName}(${paramNames.join(", ")}):\n  match ${scrutParams.map((s) => s.name).join(" ")}:\n${caseLines.join("\n")}\n`,
      );
    };

    // Emit theorem (unpacking handle-holding record params cleanly if needed, e.g. `p4` `F{g}` or `p676` `Pack{A, x}`)!
    slotUsage.clear();
    const slotMap = new Map<string, string>();
    const hiddenTyRef: { ty?: string } = {};

    if (handleRecordUnpacks.length > 0) {
      // Unpack each handle-holding record directly in `mean_<f>`'s binders:
      // e.g. for `p4`: `def mean_probe(g: Nat -> Nat, +x: Nat)` proving on `K.F{g}`!
      // AND also emit a wrapper `mean_probe_all(p: K.F, +x: Nat)` that matches `p: case K.F{g}: mean_probe(g, x)`!
      const flatBinders: { name: string; type: string; erased: boolean; proof: boolean }[] = [];
      const liveExprs: string[] = [];
      let adjCallK = callKAdjusted;
      for (const mp of meanParams) {
        const unp = handleRecordUnpacks.find((u) => u.paramIdx === mp.liveIdx);
        if (unp) {
          for (const fld of unp.fields) {
            flatBinders.push({ name: fld.name, type: fld.bend, erased: Boolean(fld.isErased), proof: false });
          }
          const ctorApp = `${unp.bendCtor}{${unp.fields.map((fld) => fld.name).join(", ")}}`;
          adjCallK = substVar(adjCallK, mp.name, ctorApp);
          liveExprs.push(encodeArgExpr(mp, mp.name, slotMap, hiddenTyRef));
        } else {
          flatBinders.push({ name: mp.name, type: mp.type, erased: mp.erased, proof: mp.proof });
          if (mp.liveIdx >= 0) {
            liveExprs.push(encodeArgExpr(mp, mp.name, slotMap, hiddenTyRef));
          }
        }
      }
      emitTheoremForParams(`mean_${f.antt}`, flatBinders, liveExprs, adjCallK, slotMap, hiddenTyRef.ty, topLaws.length > 1);
    } else {
      const liveExprs = liveMeanParams.map((mp) => encodeArgExpr(mp, mp.name, slotMap, hiddenTyRef));
      const thmBinders = meanParams.map((mp) => ({ name: mp.name, type: mp.type, erased: mp.erased, proof: mp.proof }));
      emitTheoremForParams(`mean_${f.antt}`, thmBinders, liveExprs, callKAdjusted, slotMap, hiddenTyRef.ty, topLaws.length > 1);
    }
    checked.push(f.antt);
  }
}

// ---------------------------------------------------------------------------
// 17. Public entry point: checkEffectsCore
// ---------------------------------------------------------------------------

export async function checkEffectsCore(
  engine: Engine,
  kernelPath: string,
  crateDir: string,
  opts?: { lawsPath?: string; workDir?: string; preloaded?: CoreSpecPreloaded; wholeFileAlreadyChecked?: boolean },
): Promise<EffectsCoreResult> {
  const checked: string[] = [];
  const fallback: { name: string; reason: string }[] = [];
  const outside: { name: string; reason: string }[] = [];
  const errors: { name: string; reason: string }[] = [];

  const ownedTmp = !opts?.workDir;
  const workDir = opts?.workDir
    ? (mkdirSync(opts.workDir, { recursive: true }), realpathSync(opts.workDir))
    : realpathSync(mkdtempSync(join(tmpdir(), "b2r-effects-core-")));
  const proofFile = join(workDir, "EffectsCore.bend");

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
      if (opts?.wholeFileAlreadyChecked) {
        if (reason) {
          for (const r of rows.rows) fallback.push({ name: r.antt_name, reason });
        }
        return { wholeFileChecked: true, checked, fallback, outside, errors };
      }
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

    // 2. Collect referenced names & build extended crate model.
    const allDefs = collectDefs(sf);
    const calledNames = new Set<string>();
    for (const d of allDefs) {
      if (isStrHelperDef(d)) continue;
      for (const eq of d.eqs) collectTreeNames(eq.r, calledNames);
    }

    let model: CrateModel;
    try {
      model = buildExtendedModel(catalog, sf, calledNames);
    } catch (e) {
      if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
      throw e;
    }

    // 3. Discover Bend equations in-memory (untrusted hints + static arm coverage tracking).
    const usedByReader = new Set<string>();
    const knownLaws = new Map<string, BackLaw[]>();
    for (const f of model.fns) {
      try {
        const laws = discoverFnLaws(catalog, f.antt, f.catFn, usedByReader);
        if (!laws.length) {
          errors.push({ name: f.antt, reason: "no reachable equation proved" });
          return { wholeFileChecked: false, checked, fallback, outside, errors };
        }
        for (const bl of laws) {
          if (bl.binders.some((v) => v.type.startsWith("Word("))) {
            return await runWholeFileOnly(`Word bit-splitting pattern in ${f.antt}`);
          }
          // Pre-detect IO continuation lambdas that require rewriting under a binder
          // (impossible without funext in Bend 2): Succ on IO answer, IO.join.go, or
          // calling a crate function on mirrored Text/ListText/Result inside an IO lambda.
          if (/answer\d+ =>/.test(bl.right)) {
            if (model.closures.size > 0 && bl.right.includes("IO.now(") && /\(1n\+answer\d+\)/.test(bl.right)) {
              return await runWholeFileOnly(`add-one rewrite inside IO continuation in ${f.antt}`);
            }
            if (bl.right.includes("IO.join.go(")) {
              return await runWholeFileOnly(`IO.join continuation in ${f.antt}`);
            }
            if (bl.right.includes("IO.get_env(") && (bl.right.includes("IO.write(") || /K\.\w+\(/.test(bl.right))) {
              return await runWholeFileOnly(`mirrored value rewrite inside IO continuation in ${f.antt}`);
            }
          }
        }
        knownLaws.set(f.antt, laws);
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

    // 4. Identify deferred calls (`TC_*` tags in `Ty`) and opaque `Ans_*` carriers.
    const deferredCallFns = new Set<string>();
    for (const th of model.thenHelpers) if (calledNames.has(th.antt)) deferredCallFns.add(th.antt);
    for (const fm of model.frames.values()) if (calledNames.has(fm.resumeDefName)) deferredCallFns.add(fm.resumeDefName);
    for (const cl of model.closures.values()) {
      if (cl.stepAnTT && cl.dispatchDefName && calledNames.has(cl.dispatchDefName)) deferredCallFns.add(cl.dispatchDefName);
    }
    for (const f of model.fns) {
      if (model.typeByAnTT.get(f.resultAnTT)!.kind === "step" && calledNames.has(f.antt)) {
        deferredCallFns.add(f.antt);
      }
    }

    // Determine opaque `Ans_*` carriers: for any Step* whose `After*` does NOT destructure `ans`
    // and whose `ansAnTT === resAnTT` (so `resume_After*` simply emits `b2r_answer`), carry `ans` opaquely!
    const opaqueAnsTypes = new Map<string, { tyTag: string; emitTag: string; stepAnTT: string; bend: string; antt: string }>();
    for (const af of model.afters.values()) {
      const sm = model.steps.get(af.stepAnTT);
      if (!sm || !sm.isIO) continue;
      if (af.destructuresAns) continue;
      if (af.ansAnTT !== sm.resAnTT || af.ansBend !== sm.resBend) continue;
      // Only needed when `ansAnTT` is non-primitive (`ℕ`/`Bool` are already native) or `ansBend === "U32"` / `"Char"`,
      // and NEVER for handle types (which already have dedicated handle slots)!
      const ansTi = model.typeByAnTT.get(af.ansAnTT)!;
      if (!ansTi.hasHandleCtor && (ansTi.mirrored || af.ansBend === "U32" || af.ansBend === "Char")) {
        if (!opaqueAnsTypes.has(sm.stepAnTT)) {
          opaqueAnsTypes.set(sm.stepAnTT, {
            tyTag: `Ans_${sm.stepAnTT}`,
            emitTag: `EmitAns_${sm.stepAnTT}`,
            stepAnTT: sm.stepAnTT,
            bend: sm.resBend,
            antt: sm.resAnTT,
          });
        }
      }
    }

    const handleCtx = collectCrateHandleParams(model, catalog);

    // 5. Render crate table (mirrors, Ty, El, Val, size_*, hide_*, fits_*, name, op, open, is_constructor).
    let mirrorDefs: string[];
    let mirrorLemmas: string[];
    try {
      ({ mirrorDefs, mirrorLemmas } = emitTypeMirrors(model, catalog));
    } catch (e) {
      if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
      throw e;
    }

    const tableLines: string[] = ["", RULE, "# Crate table (constructors, signatures, and bijections proved against spec()).", RULE, ...mirrorDefs];

    // Emit `DCall_*` data records for deferred Step-returning functions!
    const callRecords: { fnName: string; argCodes: string[] }[] = [];
    for (const fnName of deferredCallFns) {
      const def = model.defsByName.get(fnName);
      if (!def) continue;
      const argCodes = def.sig.slice(0, -1).map((a) => model.typeByAnTT.get(a)!.code);
      const flds = argCodes.map((c, i) => `a${i}: ${model.typeByCode.get(c)!.elType}`).join(", ");
      tableLines.push(`type DCall_${fnName} is Data:\n  MkCall_${fnName}{${flds}}\n`);
      callRecords.push({ fnName, argCodes });
    }

    // `Ty`, `El`, `antt_type`, `SigTy`, `Val`
    const extraTyTags: string[] = [];
    for (const cr of callRecords) extraTyTags.push(`TC_${cr.fnName}{}`);
    for (const oa of opaqueAnsTypes.values()) {
      extraTyTags.push(`${oa.tyTag}{}`);
      extraTyTags.push(`${oa.emitTag}{}`);
    }

    tableLines.push("type Ty is Data:", "  Big{}", ...model.types.map((t) => `  ${t.code}{}`), ...extraTyTags.map((t) => `  ${t}`), "");
    tableLines.push(
      "def El(t: Ty) -> Data:\n  match t:\n    case Big{}: Bits",
      ...model.types.map((t) => `    case ${t.code}{}: ${t.elType}`),
      ...callRecords.map((cr) => `    case TC_${cr.fnName}{}: DCall_${cr.fnName}`),
      ...[...opaqueAnsTypes.values()].flatMap((oa) => [`    case ${oa.tyTag}{}: Nat`, `    case ${oa.emitTag}{}: Nat`]),
      "",
    );
    tableLines.push(
      'def antt_type(t: Ty) -> String:\n  match t:\n    case Big{}: "ℕ"',
      ...model.types.map((t) => `    case ${t.code}{}: ${quote(t.antt)}`),
      ...callRecords.map((cr) => `    case TC_${cr.fnName}{}: ""`),
      ...[...opaqueAnsTypes.values()].flatMap((oa) => [`    case ${oa.tyTag}{}: ""`, `    case ${oa.emitTag}{}: ""`]),
      "",
    );
    tableLines.push(`type SigTy is Data:
  SigTy{args: List<&2, Ty>, ret: Ty}

def map_antt(ts: List<&2, Ty>) -> List<&2, String>:
  match ts:
    case Nil{}: Nil{}
    case t <> r: antt_type(t) <> map_antt(r)

def antt_sig(s: SigTy) -> List<&2, String>:
  SigTy{args, ret} = s
  List.append(&2, String, map_antt(args), [antt_type(ret)])

type Val is Data:
  Ok{t: Ty, v: El(t)}
  Bad{}
`);

    // Structural size helpers for `b2r_size_*`.
    const sizeProofs: string[] = [];
    for (const s of model.sizes) {
      const ti = model.typeByCode.get(s.dataCode)!;
      const schema = catalog.data.get(s.dataName)!;
      const clauses: string[] = [];
      for (const [cname, ftypes] of schema.entries()) {
        const c = model.ctorByAnTT.get(cname)!;
        const fnames = ftypes.map((_, i) => `f${i}`);
        const recs = ftypes.flatMap((ft, i) => (ft === s.dataName ? [`size_${s.dataName}(${fnames[i]})`] : []));
        let body = "1n";
        for (const rt of recs) body = `Nat.add(${body}, ${rt})`;
        clauses.push(`    case ${c.elCtor}{${fnames.join(", ")}}: ${body}`);
      }
      tableLines.push(`def size_${s.dataName}(x: ${ti.elType}) -> Nat:\n  match x:\n${clauses.join("\n")}\n`);
      const patCases = [...schema.entries()].map(([cname, ftypes]) => {
        const c = model.ctorByAnTT.get(cname)!;
        const fnames = ftypes.map((_, i) => `a${i}`);
        return `    case ${c.elCtor}{${fnames.join(", ")}}: {==}`;
      }).join("\n");
      sizeProofs.push(
        `law sig_match_${s.antt}:\n  {def_sig(spec(), ${quote(s.antt)}) == Some{[antt_type(${s.dataCode}{}), antt_type(Num{})]} : Maybe<&2, List<&2, String>>}\ndef sig_match_${s.antt}():\n  {==}\n`,
        `law def_eqs_${s.antt}:\n  {def_eqs(spec(), ${quote(s.antt)}) == d_${s.antt}() : List<&2, Eq>}\ndef def_eqs_${s.antt}():\n  {==}\n`,
        `law mean_${s.antt}:\n  for +x: ${ti.elType}\n  {run(d_${s.antt}(), ${quote(s.antt)}, [Ok{${s.dataCode}{}, x}]) == Ok{Num{}, size_${s.dataName}(x)} : Val}\ndef mean_${s.antt}(x):\n  match x:\n${patCases}\n`,
      );
    }

    // Emit `hide_*_fn` helpers for `hide_*` defs (e.g. `p678`)!
    for (const h of model.hides) {
      const srcTi = model.typeByAnTT.get(h.srcAnTT)!;
      const dstTi = model.typeByAnTT.get(h.dstAnTT)!;
      tableLines.push(
        `def ${h.antt}_fn(xs: ${srcTi.elType}) -> ${dstTi.elType}:\n  match xs:\n    case M_Nil${h.itemAnTT}{}: M_NilHidden{}\n    case M_Con${h.itemAnTT}{x, r}: M_ConHidden{M_Hidden${h.itemAnTT}{x}, ${h.antt}_fn(r)}\n`,
      );
    }

    // Check if any discovered BackLaw uses `(1n+` so `dec_Fn*`/`dec_Frames*` match Bend's `1n+x`!
    const allRightText = [...knownLaws.values()].flat().map((bl) => bl.right).join("\n");
    const preferSucc = allRightText.includes("(1n+");

    // Emit `dec_Fn*` BEFORE `name` for pure local-only closures (so `f_apply_Fn*` and `f_go` in `name` can call them directly!).
    const preEmittedPureClosures = new Set<string>();
    for (const cl of model.closures.values()) {
      const needsH = cl.hasHandle || cl.localCtors.some((lc) => lc.fieldAnTTs.some((ft) => model.typeByAnTT.get(ft)?.hasHandleCtor));
      if (cl.isIO || needsH || !cl.dispatchDefName || cl.stepAnTT) continue;
      // Only emit pre-table if its body doesn't need `dec_Step*` (pure local closure!).
      const dispDef = catalog.specs.defs.get(cl.dispatchDefName)!;
      const casesOut: string[] = [];
      let canPreEmit = true;
      try {
        for (const lc of cl.localCtors) {
          const fVars = lc.fieldAnTTs.map((_, i) => `fv${i}`);
          const patVars = fVars.map((v) => `+${v}`).join(", ");
          const scope: Scope = new Map();
          const postSubst = new Map<string, string>();
          for (let i = 0; i < lc.fieldAnTTs.length; i++) {
            const ft = lc.fieldAnTTs[i]!;
            const fTi = model.typeByAnTT.get(ft)!;
            const fb = ft === "ℕ" ? "Nat" : ft === "Bool" ? "Bool" : fTi.bend;
            if (ft === cl.antt) {
              scope.set(`cap_${i}`, { text: `cap_${i}`, type: cl.bend });
              postSubst.set(`cap_${i}`, `dec_${cl.antt}(${fVars[i]})`);
            } else {
              const decExpr = simpleDecodeExpr(fVars[i]!, fb, ft, model);
              if (!decExpr) throw new FallbackReason(`cannot pre-decode ${ft}`);
              scope.set(`cap_${i}`, { text: `cap_${i}`, type: fb });
              postSubst.set(`cap_${i}`, decExpr);
            }
          }
          const argNames = cl.argBends.map((_, i) => `arg${i}`);
          for (let i = 0; i < argNames.length; i++) scope.set(argNames[i]!, { text: argNames[i]!, type: cl.argBends[i]! });
          const ctorExpr = expr(lc.tag, ...lc.fieldAnTTs.map((_, i) => expr(`cap_${i}`)));
          const selected = select(catalog, dispDef, [ctorExpr, ...argNames.map((a) => expr(a))]);
          const hint = readHintExpr(catalog, selected, cl.retBend, scope, new Set(), preferSucc);
          let bodyStr = hint.text;
          for (const [k, v] of postSubst) bodyStr = substVar(bodyStr, k, v);
          const lamHead = argNames.map((a) => `${a} => `).join("");
          casesOut.push(`    case M_${lc.tag}{${patVars}}:\n      (${lamHead}${bodyStr})`);
        }
      } catch {
        canPreEmit = false;
      }
      if (canPreEmit) {
        tableLines.push(`def dec_${cl.antt}(+f: M_${cl.antt}) -> ${cl.bend}:\n  match f:\n${casesOut.join("\n")}\n`);
        preEmittedPureClosures.add(cl.antt);
      }
    }

    // Build call templates for non-deferred program functions + `apply_Fn*` + `hide_*`!
    const fnCallTemplates = new Map<string, string>();
    const fnEmitInfo: { name: string; argCodes: string[]; resultCode: string; body: string }[] = [];

    for (const cl of model.closures.values()) {
      if (cl.dispatchDefName && preEmittedPureClosures.has(cl.antt)) {
        const retTi = model.typeByAnTT.get(cl.retAnTT)!;
        if (retTi.mirrored && !retTi.encName) continue;
        const argCodes = [model.typeByAnTT.get(cl.antt)!.code, ...cl.argAnTTs.map((a) => model.typeByAnTT.get(a)!.code)];
        const callArgs = cl.argAnTTs.map((at, i) => {
          const dec = simpleDecodeExpr(`a${i + 1}`, cl.argBends[i]!, at, model);
          return dec ?? `a${i + 1}`;
        });
        const tplArgs = cl.argAnTTs.map((at, i) => {
          const dec = simpleDecodeExpr(`$${i + 1}`, cl.argBends[i]!, at, model);
          return dec ?? `$${i + 1}`;
        });
        const enc = encFor(cl.retBend, cl.retAnTT, model.typeByAnTT);
        const rawCall = `dec_${cl.antt}(a0)(${callArgs.join(", ")})`;
        const rawTpl = `dec_${cl.antt}($0)(${tplArgs.join(", ")})`;
        fnCallTemplates.set(cl.dispatchDefName, enc ? `${enc}(${rawTpl})` : rawTpl);
        fnEmitInfo.push({ name: cl.dispatchDefName, argCodes, resultCode: retTi.code, body: enc ? `${enc}(${rawCall})` : rawCall });
      }
    }

    for (const h of model.hides) {
      const srcTi = model.typeByAnTT.get(h.srcAnTT)!;
      const dstTi = model.typeByAnTT.get(h.dstAnTT)!;
      fnCallTemplates.set(h.antt, `${h.antt}_fn($0)`);
      fnEmitInfo.push({ name: h.antt, argCodes: [srcTi.code], resultCode: dstTi.code, body: `${h.antt}_fn(a0)` });
    }

    for (const f of model.fns) {
      if (deferredCallFns.has(f.antt)) continue;
      const argAnTTs = f.catFn.def.types.slice(0, -1);
      const resTi = model.typeByAnTT.get(f.resultAnTT)!;

      // Special case: function with a `{True{} == b : Bool}` proof param (like `p682` `read`)!
      const hasFreeHidden = f.params.some((p) => (p.erased || p.proof) && !f.fixed.has(p.name));
      if (hasFreeHidden) {
        if (calledNames.has(f.antt) && argAnTTs.length === 2 && argAnTTs[0] === "Bool" && !resTi.mirrored) {
          const proofP = f.params.find((p) => p.proof);
          if (proofP && /^\{True\{\} == \w+ : Bool\}$/.test(proofP.type)) {
            const defVal = f.resultCode === "Num" ? "0n" : f.resultCode === "Boo" ? "False{}" : null;
            if (defVal) {
              const dec1 = simpleDecodeExpr("a1", f.liveParamTypes[1]!, argAnTTs[1]!, model);
              if (dec1) {
                tableLines.push(
                  `def m_${f.antt}(b: Bool, a1: ${model.typeByAnTT.get(argAnTTs[1]!)!.elType}) -> ${resTi.elType}:\n  match b:\n    case True{}: ${f.bend}(${[...f.prefix, "True{}", "{==}", dec1].join(", ")})\n    case False{}: ${defVal}\n`,
                );
                fnCallTemplates.set(f.antt, `m_${f.antt}($0, $1)`);
                fnEmitInfo.push({ name: f.antt, argCodes: f.argCodes, resultCode: f.resultCode, body: `m_${f.antt}(a0, a1)` });
              }
            }
          }
        }
        continue;
      }

      // Special case: 1-arg function matching a `proof_erased` dep_sigma (like `p56` `same`)!
      if (calledNames.has(f.antt) && argAnTTs.length === 1 && model.typeByAnTT.get(argAnTTs[0]!)?.depSigmaKind === "proof_erased" && !resTi.mirrored) {
        const sTi = model.typeByAnTT.get(argAnTTs[0]!)!;
        const ex = sTi.depSigmaExtra!;
        const defAst = model.defsByName.get(f.antt)!;
        if (defAst.eqs.length === 1) {
          tableLines.push(
            `def m_${f.antt}(x: ${sTi.elType}) -> ${resTi.elType}:\n  match x:\n    case M_${ex.ctorAnTT}{v}: v\n`,
          );
          fnCallTemplates.set(f.antt, `m_${f.antt}($0)`);
          fnEmitInfo.push({ name: f.antt, argCodes: f.argCodes, resultCode: f.resultCode, body: `m_${f.antt}(a0)` });
          continue;
        }
      }

      // Special case: function taking `(b: Bool, x: Family(b))` like `p606` `k_use`, `p672` `first`, `p674` `read`!
      const famArgIdx = argAnTTs.findIndex((at) => model.typeByAnTT.get(at)?.kind === "family");
      if (famArgIdx === 1 && argAnTTs.length === 2 && argAnTTs[0] === "Bool" && !resTi.mirrored) {
        const famTi = model.typeByAnTT.get(argAnTTs[1]!)!;
        const mCases = famTi.familyCases.map((fc) => {
          const dec = simpleDecodeExpr("fv", fc.fieldBend, fc.fieldAnTT, model);
          if (!dec) return null;
          return `    case ${fc.idxPat} M_${fc.ctorAnTT}{fv}: ${f.bend}(${[...f.prefix, fc.idxPat, dec].join(", ")})`;
        });
        if (mCases.every(Boolean)) {
          const defVal = f.resultCode === "Num" ? "0n" : f.resultCode === "Boo" ? "False{}" : null;
          if (defVal) {
            tableLines.push(
              `def m_${f.antt}(b: Bool, x: ${famTi.elType}) -> ${resTi.elType}:\n  match b x:\n${mCases.join("\n")}\n    case _ _: ${defVal}\n`,
            );
            fnCallTemplates.set(f.antt, `m_${f.antt}($0, $1)`);
            fnEmitInfo.push({ name: f.antt, argCodes: f.argCodes, resultCode: f.resultCode, body: `m_${f.antt}(a0, a1)` });
            continue;
          }
        }
      }
      // Special case: function taking `w: Wrap<Family>` (`wrap_family` like `p671` `read`)!
      if (argAnTTs.length === 1 && model.typeByAnTT.get(argAnTTs[0]!)?.depSigmaKind === "wrap_family" && !resTi.mirrored) {
        const wTi = model.typeByAnTT.get(argAnTTs[0]!)!;
        const ex = wTi.depSigmaExtra!;
        const famTi = model.typeByAnTT.get(ex.familyAnTT!)!;
        const mCases = famTi.familyCases.map((fc) => {
          const dec = simpleDecodeExpr("fv", fc.fieldBend, fc.fieldAnTT, model);
          if (!dec) return null;
          return `    case M_${ex.ctorAnTT}{${fc.idxPat}, M_${fc.ctorAnTT}{fv}}: ${f.bend}(${[...f.prefix, `${ex.ctorBend}{${fc.idxPat}, ${dec}}`].join(", ")})`;
        });
        if (mCases.every(Boolean)) {
          const defVal = f.resultCode === "Num" ? "0n" : f.resultCode === "Boo" ? "False{}" : null;
          if (defVal) {
            tableLines.push(
              `def m_${f.antt}(w: ${wTi.elType}) -> ${resTi.elType}:\n  match w:\n${mCases.join("\n")}\n    case _: ${defVal}\n`,
            );
            fnCallTemplates.set(f.antt, `m_${f.antt}($0)`);
            fnEmitInfo.push({ name: f.antt, argCodes: f.argCodes, resultCode: f.resultCode, body: `m_${f.antt}(a0)` });
            continue;
          }
        }
      }

      // Special case: non-recursive constructor-building function returning a closure/IO-holding record (e.g. `p707` `make s = Hold (IOUnit1 s)`)!
      if (calledNames.has(f.antt) && resTi.mirrored && !resTi.encName && !resTi.hasHandleCtor && resTi.kind === "std") {
        const defAst = model.defsByName.get(f.antt)!;
        if (defAst.eqs.length === 1) {
          const lhsPats = unwindLhs(defAst.eqs[0]!.l);
          const pVarMap = new Map<string, string>();
          let allVars = lhsPats.length === f.argCodes.length;
          for (let i = 0; i < lhsPats.length && allVars; i++) {
            const p = peelPa(lhsPats[i]!);
            if (p.k === "Nm" && !model.ctorByAnTT.has(p.s)) pVarMap.set(p.s, `a${i}`);
            else allVars = false;
          }
          const renderPureMirror = (t: Tree): string | null => {
            const u = peelPa(t);
            if (u.k === "Nu") return `${u.s}n`;
            if (u.k === "Nm") {
              if (pVarMap.has(u.s)) return pVarMap.get(u.s)!;
              const c = model.ctorByAnTT.get(u.s);
              if (c && c.args.length === 0) return `${c.elCtor}{}`;
              return null;
            }
            if (u.k === "Ap") {
              const xs: Tree[] = [];
              let cur: Tree = u;
              while (cur.k === "Ap" || cur.k === "Pa") {
                if (cur.k === "Pa") cur = cur.t;
                else { xs.unshift(cur.x); cur = cur.f; }
              }
              if (cur.k !== "Nm") return null;
              const c = model.ctorByAnTT.get(cur.s);
              if (!c || c.args.length !== xs.length) return null;
              const rendered = xs.map(renderPureMirror);
              if (rendered.some((x) => x === null)) return null;
              return `${c.elCtor}{${rendered.join(", ")}}`;
            }
            return null;
          };
          const mBody = allVars ? renderPureMirror(defAst.eqs[0]!.r) : null;
          if (mBody) {
            fnEmitInfo.push({ name: f.antt, argCodes: f.argCodes, resultCode: f.resultCode, body: mBody });
            continue;
          }
        }
      }

      const callArgs: string[] = [...f.prefix];
      const tplArgs: string[] = [...f.prefix];
      const paramNameToArg = new Map<string, [string, string]>();
      let li = 0;
      let canCall = true;
      for (const p of f.params) {
        if (f.fixed.has(p.name)) { callArgs.push(f.fixed.get(p.name)!); tplArgs.push(f.fixed.get(p.name)!); continue; }
        const at = argAnTTs[li]!;
        const bt = f.liveParamTypes[li]!;
        const dec = preEmittedPureClosures.has(at)
          ? `dec_${at}(a${li})`
          : simpleDecodeExpr(`a${li}`, bt, at, model);
        const decTpl = preEmittedPureClosures.has(at)
          ? `dec_${at}($${li})`
          : simpleDecodeExpr(`$${li}`, bt, at, model);
        if (!dec || !decTpl) { canCall = false; break; }
        paramNameToArg.set(p.name, [`a${li}`, `$${li}`]);
        callArgs.push(dec);
        tplArgs.push(decTpl);
        li++;
      }
      if (!canCall || (resTi.mirrored && !resTi.encName)) continue;
      const rawCall = `${f.bend}(${callArgs.join(", ")})`;
      const rawTpl = `${f.bend}(${tplArgs.join(", ")})`;
      let body: string;
      let tplBody: string;
      if (resTi.kind === "family") {
        const idxVar = f.resultBend.slice(f.resultBend.indexOf("(") + 1, -1).trim();
        const mapped = paramNameToArg.get(idxVar);
        if (!mapped) continue;
        body = `${resTi.encName}(${mapped[0]}, ${rawCall})`;
        tplBody = `${resTi.encName}(${mapped[1]}, ${rawTpl})`;
      } else if (resTi.kind === "dep_sigma" && resTi.depSigmaKind === "proof_erased") {
        const freeVars = [...resTi.bend.matchAll(/\b([a-z]\w*)\b/g)].map((m) => m[1]!);
        const boundVar = /^&(\w+):/.exec(resTi.bend)?.[1];
        const extras = [...new Set(freeVars.filter((v) => v !== boundVar && !/^\d+n$/.test(v)))];
        const mappedArgs = extras.map((v) => paramNameToArg.get(v));
        if (mappedArgs.some((x) => !x)) continue;
        const aPre = mappedArgs.map((x) => x![0]).join(", ");
        const tPre = mappedArgs.map((x) => x![1]).join(", ");
        body = `${resTi.encName}(${aPre ? aPre + ", " : ""}${rawCall})`;
        tplBody = `${resTi.encName}(${tPre ? tPre + ", " : ""}${rawTpl})`;
      } else {
        const resEnc = encFor(f.resultBend, f.resultAnTT, model.typeByAnTT);
        body = resEnc ? `${resEnc}(${rawCall})` : rawCall;
        tplBody = resEnc ? `${resEnc}(${rawTpl})` : rawTpl;
      }
      fnCallTemplates.set(f.antt, tplBody);
      fnEmitInfo.push({ name: f.antt, argCodes: f.argCodes, resultCode: f.resultCode, body });
    }

    // Synthesize `_fits` guards!
    const guardSet = new Set(model.guards.map((g) => g.antt));
    if (model.guards.length > 0) {
      tableLines.push("def app_el(-A: Data, -B: Type, x: A, f: A -> B) -> B:\n  f(x)\n");
    }
    const guardProofs: string[] = [];
    if (model.guards.length) {
      guardProofs.push(
        `law u64_limit_exact:\n  {dec_to_bits(${quote(U64_LIMIT)}) == Some{pow2_bits(64n)} : Maybe<&2, Bits>}\ndef u64_limit_exact():\n  {==}\n`,
        "law fits_u64_zero:\n  {fits_u64(0n) == True{} : Bool}\ndef fits_u64_zero():\n  {==}\n",
      );
    }
    try {
      for (const g of model.guards) {
        const { defCode, proofCode } = emitGuardDefAndProof(g, model.typeByCode, model.ctorByAnTT, fnCallTemplates, guardSet);
        tableLines.push(defCode);
        guardProofs.push(proofCode);
      }
    } catch (e) {
      if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
      throw e;
    }

    // Emit `name` dispatch table!
    const names: [string, string][] = [];
    const entry = (name: string, prefix: string, argCodes: string[], result: string, body: string, extraCases: string[] = []) => {
      let pattern = "Nil{}";
      for (let i = argCodes.length - 1; i >= 0; i--) {
        pattern = `Con{Ok{${argCodes[i]}{}, +a${i}}, ${pattern}}`;
      }
      tableLines.push(
        `def ${prefix}_${name}(xs: List<&2, Val>) -> Val:\n  match xs:\n    case ${pattern}: Ok{${result}{}, ${body}}\n${extraCases.map((c) => `    ${c}\n`).join("")}    case _: Bad{}\n`,
      );
      names.push([name, `${prefix}_${name}`]);
    };
    const fields = (n: number) => Array.from({ length: n }, (_, i) => `a${i}`).join(", ");

    for (const c of model.ctors) {
      // Check if `c` is an `Emit*` with an opaque `Ans_*` carrier!
      const extraCases: string[] = [];
      for (const oa of opaqueAnsTypes.values()) {
        const sm = model.steps.get(oa.stepAnTT)!;
        const emitAct = sm.actions.find((a) => a.kind === "emit")!;
        if (c.antt === emitAct.ctorAnTT) {
          extraCases.push(`case Con{Ok{${oa.tyTag}{}, id}, Nil{}}: Ok{${oa.emitTag}{}, id}`);
        }
      }
      entry(c.antt, "c", c.args, c.result, `${c.elCtor}{${fields(c.args.length)}}`, extraCases);
    }
    for (const lit of model.lits) entry(lit.antt, "l", [], lit.resCode, lit.valExpr);
    for (const s of model.sizes) entry(s.antt, "s", [s.dataCode], "Num", `size_${s.dataName}(a0)`);
    for (const g of model.guards) entry(g.antt, "g", g.argCodes, "Boo", `fits_${g.antt}(${fields(g.argCodes.length)})`);
    for (const cr of callRecords) entry(cr.fnName, "k", cr.argCodes, `TC_${cr.fnName}`, `MkCall_${cr.fnName}{${fields(cr.argCodes.length)}}`);
    for (const fe of fnEmitInfo) entry(fe.name, "f", fe.argCodes, fe.resultCode, fe.body);
    for (const [name, [bend, argCodes, result]] of Object.entries(PRIM_FUNCTIONS)) {
      entry(name, "p", argCodes, result, `${bend}(${fields(argCodes.length)})`);
    }

    tableLines.push(`def p_ltb(xs: List<&2, Val>) -> Val:
  match xs:
    case Con{Ok{Num{}, a0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Boo{}, Nat.is_lt(a0, a1)}
    case Con{Ok{Num{}, a0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Boo{}, bits_lt(nat_to_bits(a0), b1)}
    case Con{Ok{Big{}, b0}, Con{Ok{Num{}, a1}, Nil{}}}: Ok{Boo{}, bits_lt(b0, nat_to_bits(a1))}
    case Con{Ok{Big{}, b0}, Con{Ok{Big{}, b1}, Nil{}}}: Ok{Boo{}, bits_lt(b0, b1)}
    case _: Bad{}
`);
    names.push(["ltb", "p_ltb"]);

    tableLines.push(
      "def p_cond(xs: List<&2, Val>) -> Val:\n  match xs:" +
        model.types
          .map((t) => `\n    case Con{Ok{Boo{}, c}, Con{Ok{${t.code}{}, x}, Con{Ok{${t.code}{}, y}, Nil{}}}}: Ok{${t.code}{}, Bool.pick(${t.elType}, c, x, y)}`)
          .join("") +
        "\n    case _: Bad{}\n",
    );
    names.push(["cond", "p_cond"]);

    tableLines.push(
      "def lazy_val(b: Bool, t: Unit -> Val, f: Unit -> Val) -> Val:\n  match b:\n    case True{}: t(Unit{})\n    case False{}: f(Unit{})\n",
      "def lazy_bool(b: Bool, t: Unit -> Bool, f: Unit -> Bool) -> Bool:\n  match b:\n    case True{}: t(Unit{})\n    case False{}: f(Unit{})\n",
    );
    emitTrieHelper(tableLines, "name_t", "Val", "lazy_val", "+xs: List<&2, Val>", "xs", "Bad{}", names.map(([n, fn]): [string, string] => [n, `${fn}(xs)`]));
    tableLines.push("def name(+s: String, +xs: List<&2, Val>) -> Val:\n  name_t(xs, s)\n");

    for (const [bend, arg, result] of Object.values(OPERATORS)) {
      tableLines.push(
        `def o_${bend.replace(/\./g, "_")}(x: Val, y: Val) -> Val:\n  match x y:\n    case Ok{${arg}{}, a0} Ok{${arg}{}, a1}: Ok{${result}{}, ${bend}(a0, a1)}\n    case _ _: Bad{}\n`,
      );
    }
    let opChain = "Bad{}";
    for (const [sign, [bend]] of Object.entries(OPERATORS).reverse()) {
      opChain = `Bool.pick(Val, String.eq(o, ${quote(sign)}), o_${bend.replace(/\./g, "_")}(x, y), ${opChain})`;
    }
    tableLines.push(`def op(+o: String, +x: Val, +y: Val) -> Val:\n  ${opChain}\n`);

    tableLines.push("type Open is Data:\n  Open{c: String, fs: List<&2, Val>}\n\ndef open(v: Val) -> Maybe<&2, Open>:\n  match v:");
    for (const c of model.ctors) {
      const vals = c.args.map((a, i) => `Ok{${a}{}, a${i}}`).join(", ");
      tableLines.push(`    case Ok{${c.result}{}, ${c.elCtor}{${fields(c.args.length)}}}: Some{Open{${quote(c.antt)}, [${vals}]}}`);
    }
    tableLines.push("    case _: None{}\n");

    emitTrieHelper(tableLines, "is_constructor", "Bool", "lazy_bool", "", "", "False{}", model.ctors.map((c): [string, string] => [c.antt, "True{}"]));

    // 6. Assemble the unified single-tree proof file EffectsCore.bend!
    const eqRefs = new Set<string>([
      ...model.fns.map((f) => f.antt),
      ...model.lits.map((l) => l.antt),
      ...model.sizes.map((s) => s.antt),
      ...model.guards.map((g) => g.antt),
      ...model.hides.map((h) => h.antt),
      ...model.thenHelpers.map((h) => h.antt),
      ...[...model.afters.values()].map((a) => a.resumeDefName),
      ...[...model.frames.values()].map((f) => f.resumeDefName),
      ...[...model.closures.values()].flatMap((c) => (c.dispatchDefName ? [c.dispatchDefName] : [])),
    ]);

    const imports = source.imports.includes("import Base") ? [...source.imports] : ["import Base", ...source.imports];
    const maybeIOHelpers = `def maybe_bind(-A: Type, -B: Type, m: Maybe<&1, A>, none: Unit -> B, k: A -> B) -> B:
  match m:
    case None{}: none(Unit{})
    case Some{x}: k(x)

def run_maybe_io(-R: Type, m: Maybe<&1, IO(R)>) -> IO.OP<Maybe<&1, R>>:
  match m:
    case None{}: Emit{None{}}
    case Some{p}: p(Maybe<&1, R>, v => Emit{Some{v}})

def run_maybe_io_app1(-A: Type, -R: Type, m: Maybe<&1, A -> IO(R)>, x: A) -> IO.OP<Maybe<&1, R>>:
  match m:
    case None{}: Emit{None{}}
    case Some{f}: f(x)(Maybe<&1, R>, v => Emit{Some{v}})

def run_maybe_pure_app1(-A: Type, -R: Type, m: Maybe<&1, A -> R>, x: A) -> Maybe<&1, R>:
  match m:
    case None{}: None{}
    case Some{f}: Some{f(x)}
`;

    const out: string[] = [
      imports.join("\n") + "\n",
      stripLeadingImportBase(syntaxSrc),
      meaningTop,
      tableLines.join("\n"),
      meaningBot,
      RULE,
      "# Proved untrusted lemmas (checked by Bend, zero axioms).",
      RULE,
      CORE_LEMMAS,
      model.usesU32OrChar ? U32_BASIC_LEMMAS : "",
      maybeIOHelpers,
      mirrorLemmas.join("\n"),
      ...emitWholeFileProofs(sf, specText, eqRefs),
      `def file_constructors_ok() -> {constructors_known(List.append(&2, String, ["true", "false", "zero", "suc"], all_ctor_names(file_datas(spec())))) == True{} : Bool}:\n  {==}\n`,
    ];

    // Datatype & constructor bijection proofs for EVERY `pub data` in `spec()`.
    const datas = collectDatas(sf);
    if (datas.length) out.push(RULE, "# Datatype & constructor bijections against spec().", RULE);
    for (const d of datas) {
      const ti = model.typeByAnTT.get(d.name)!;
      out.push(
        `law data_count_${d.name}:\n  {data_ctor_count(spec(), ${quote(d.name)}) == Some{${d.ctors.length}n} : Maybe<&2, Nat>}\ndef data_count_${d.name}():\n  {==}\n`,
      );
      for (const c of d.ctors) {
        const ce = model.ctorByAnTT.get(c.name)!;
        const fcodeList = bendList(ce.args.map((a) => `${a}{}`));
        out.push(
          `law ctor_sig_${c.name}:\n  {find_ctor(spec(), ${quote(d.name)}, ${quote(c.name)}) == Some{CtorDecl{${quote(c.name)}, map_antt(${fcodeList}), antt_type(${ti.code}{})}} : Maybe<&2, CtorDecl>}\ndef ctor_sig_${c.name}():\n  {==}\n`,
        );
        const fvars = ce.args.map((_, i) => `a${i}`);
        const binders = ce.args.map((a, i) => `  for +a${i}: ${model.typeByCode.get(a)!.elType}\n`).join("");
        const valList = bendList(ce.args.map((a, i) => `Ok{${a}{}, a${i}}`));
        out.push(
          `law ctor_open_${c.name}:\n${binders}  {open(name(${quote(c.name)}, ${valList})) == Some{Open{${quote(c.name)}, ${valList}}} : Maybe<&2, Open>}\ndef ctor_open_${c.name}(${fvars.join(", ")}):\n  {==}\n`,
        );
      }
      const matchCases = d.ctors.map((c) => {
        const ce = model.ctorByAnTT.get(c.name)!;
        const fvars = ce.args.map((_, i) => `a${i}`);
        return `    case ${ce.elCtor}{${fvars.join(", ")}}: {==}`;
      }).join("\n");
      out.push(
        `law data_roundtrip_${d.name}:\n  for +x: ${ti.elType}\n  {apply_open(open(Ok{${ti.code}{}, x})) == Ok{${ti.code}{}, x} : Val}\ndef data_roundtrip_${d.name}(x):\n  match x:\n${matchCases}\n`,
        `law data_closed_${d.name}:\n  for +x: ${ti.elType}\n  {ctor_in_data(spec(), ${quote(d.name)}, open_name(open(Ok{${ti.code}{}, x}))) == True{} : Bool}\ndef data_closed_${d.name}(x):\n  match x:\n${matchCases}\n`,
      );
    }

    // Helper proofs: `lit_*` and `b2r_size_*`.
    for (const lit of model.lits) {
      out.push(
        `law sig_match_${lit.antt}:\n  {def_sig(spec(), ${quote(lit.antt)}) == Some{[antt_type(${lit.resCode}{})]} : Maybe<&2, List<&2, String>>}\ndef sig_match_${lit.antt}():\n  {==}\n`,
        `law def_eqs_${lit.antt}:\n  {def_eqs(spec(), ${quote(lit.antt)}) == d_${lit.antt}() : List<&2, Eq>}\ndef def_eqs_${lit.antt}():\n  {==}\n`,
        `law mean_${lit.antt}:\n  {run(d_${lit.antt}(), ${quote(lit.antt)}, Nil{}) == Ok{${lit.resCode}{}, ${lit.valExpr}} : Val}\ndef mean_${lit.antt}():\n  {==}\n`,
      );
      checked.push(lit.antt);
    }
    if (sizeProofs.length) {
      out.push(sizeProofs.join("\n"));
      for (const s of model.sizes) checked.push(s.antt);
    }

    // Emit effects decoders (`dec_Fn*`, `dec_IO*`, `dec_Frames*`, `dec_After*`, `dec_Step*`, `dec_Val_*`)
    // and meaning proofs for every function and dispatch!
    // Remove pre-emitted pure closures from re-emission inside emitEffectsAndProofs by filtering in place:
    const coveredArms = new Set<string>(usedByReader);
    try {
      const effectsOut: string[] = [];
      emitEffectsAndProofs(model, catalog, knownLaws, handleCtx, deferredCallFns, opaqueAnsTypes, preEmittedPureClosures, preferSucc, effectsOut, checked, coveredArms);
      out.push(...effectsOut);
    } catch (e) {
      if (e instanceof FallbackReason) return await runWholeFileOnly(e.message);
      throw e;
    }

    // `_fits` guard proofs read directly from `spec()`!
    if (guardProofs.length) {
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
      const unusedRejects = emitUnusedBranchGuardRejects(model, sf);
      out.push(
        RULE,
        "# `_fits` guard proofs read directly from spec() using exact fits_u64.",
        RULE,
        guardCong,
        guardProofs.join("\n"),
        ...(unusedRejects.length ? [unusedRejects.join("\n")] : []),
      );
      for (const g of model.guards) checked.push(g.antt);
    }

    // 7. Coverage audit: every constructor arm of every `resume_*`, `apply_*`, `start_*` MUST be covered or excluded!
    for (const [genName, origin] of catalog.generated.entries()) {
      if (!/^(resume|apply|start)\./.test(origin)) continue;
      const def = spec.defs.get(genName);
      if (!def) continue;
      const domType = def.types[0]!;
      for (const tag of spec.data.get(domType)?.keys() ?? []) {
        if (coveredArms.has(`${genName}:${tag}`)) continue;
        errors.push({ name: genName, reason: `unread case ${tag}` });
      }
    }
    if (errors.length) {
      return { wholeFileChecked: false, checked: [], fallback, outside, errors };
    }

    // 8. Check the unified proof file with Bend!
    writeFileSync(proofFile, out.join("\n"), "utf8");
    await source.checkFile(proofFile);
    const equations = [...knownLaws.values()].reduce((n, ls) => n + ls.length, 0);
    return {
      wholeFileChecked: true,
      checked: [...new Set(checked)],
      used: [...coveredArms],
      fallback,
      outside,
      errors,
      equations,
      proofFile: ownedTmp ? undefined : proofFile,
    };
  } catch (e) {
    errors.push({ name: "effects-core", reason: message(e) });
    return { wholeFileChecked: false, checked: [], fallback, outside, errors };
  } finally {
    cleanup();
  }
}
