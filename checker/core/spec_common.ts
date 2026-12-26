// Shared whole-file SpecFile AST, parser, renderer, and trie dispatch helpers
// used by both checker/core/spec.ts and checker/core/effects_core.ts.
import type { Catalog } from "../catalog.ts";
import { reject } from "../source.ts";
import { args, label, live } from "../types.ts";

export const RULE = "# " + "-".repeat(75);
export const CHUNK_THRESHOLD = 10_000;
export const CHUNK_TARGET = 8_000;
export const MAX_CORE_SPEC_BYTES = 100_000;
export const U64_LIMIT = "18446744073709551616";

export const quote = (s: string) =>
  '"' + s.replace(/\\/g, "\\\\").replace(/"/g, '\\"').replace(/\n/g, "\\n") + '"';
export const bendList = (xs: string[]) => `[${xs.join(", ")}]`;

export class FallbackReason extends Error {
  constructor(reason: string) {
    super(reason);
  }
}

export function* signatureTypes(catalog: Catalog, names: Iterable<string> = catalog.functions.keys()) {
  for (const name of names) {
    const fn = catalog.functions.get(name);
    if (!fn) continue;
    for (const p of fn.params) if (live(p) && !fn.fixed.has(p.name)) yield p.type;
    yield fn.result;
  }
}

// AnTT drops container quantities. A core table can only give each target
// one Bend type. Never let the last signature silently choose it for all.
export function containerTypes(catalog: Catalog, types: Iterable<string>) {
  const found = new Map<string, string>();
  // Bend says whether two spellings are one type, such as `&2 <&> &2` and `&2`.
  const same = (a: string, b: string) => a === b ||
    !catalog.source.tryLaw(`law same_type:\n  for x: ${a}\n  {x == x : ${b}}\ndef same_type(x):\n  {==}\n`);
  const note = (ty: string) => {
    if (!/^(List|Maybe)</.test(ty)) return;
    const target = catalog.label(ty);
    const old = found.get(target);
    if (old && !same(old, ty)) throw new FallbackReason(`different Bend types for ${target}: ${old} and ${ty}`);
    if (!old) found.set(target, ty);
    for (const part of args(ty)) note(part);
  };
  for (const ty of types) note(ty);
  return found;
}

export type Tree =
  | { k: "Nm"; s: string }
  | { k: "Nu"; s: string }
  | { k: "Ap"; f: Tree; x: Tree }
  | { k: "ApNl"; f: Tree; x: Tree }
  | { k: "Pa"; t: Tree }
  | { k: "Op"; o: string; x: Tree; y: Tree }
  | { k: "Le"; v: string; ty: string | null; x: Tree; t: Tree }
  | { k: "El"; x: Tree; arms: { c: string; vs: string[]; body: Tree }[] };

export type ImpAst =
  | { k: "ImpFrom"; mod: string; items: string[] }
  | { k: "ImpUse"; mod: string; alias: string };

export type CtorAst = { name: string; fields: string[]; result: string };
export type DataAst = { name: string; ctors: CtorAst[] };
export type DefKindAst = "abbrev pub" | "unfoldable pub" | "pub";
export type EqAst = { l: Tree; r: Tree; rawL: string; rawR: string };
export type DefAst = { kind: DefKindAst; name: string; sig: string[]; eqs: EqAst[] };
export type StepAst = {
  name: string;
  params: [string, string][];
  lhs: Tree;
  rhs: Tree;
  unf: string | null;
  eqs: { l: Tree; r: Tree }[];
};
export type ItemAst =
  | { k: "IData"; d: DataAst }
  | { k: "IMutData"; ds: DataAst[] }
  | { k: "IDef"; d: DefAst }
  | { k: "IMutDef"; ds: DefAst[] }
  | { k: "IStep"; s: StepAst };
export type SpecFileAst = { imports: ImpAst[]; items: ItemAst[] };

const OP_LEVELS: Record<string, number> = {
  "||": 1, "&&": 2, "+": 3, "-": 3, "∷": 4, "*": 5, "/": 5, "%": 5, "^": 6,
};
const RIGHT_ASSOC = new Set(["∷", "^"]);

export function parseExprTree(text: string): Tree {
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
  const joined = joinContinuations(lines);
  const m = /^pub (\S+) : (.+?) → (.+?) ≡ ([\s\S]+)$/.exec(joined[0] ?? "");
  if (!m) reject(`bad step header: ${joined[0]}`);
  const [, name, paramsStr, lhsStr, rhsStr] = m;
  const params: [string, string][] = [...paramsStr!.matchAll(/\((\S+) : ([^)]+)\)/g)].map((x) => [x[1]!, x[2]!]);
  let idx = 1;
  let unf: string | null = null;
  if (idx < joined.length && joined[idx]!.startsWith("unfolding ")) {
    unf = joined[idx]!.slice("unfolding ".length);
    idx++;
  }
  const eqs: { l: Tree; r: Tree }[] = [];
  for (const l of joined.slice(idx)) {
    const eq = l.indexOf(" = ");
    if (eq < 0) reject(`malformed step equation: ${l}`);
    eqs.push({ l: parseExprTree(l.slice(0, eq)), r: parseExprTree(l.slice(eq + 3)) });
  }
  return { name: name!, params, lhs: parseExprTree(lhsStr!), rhs: parseExprTree(rhsStr!), unf, eqs };
}

export function parseSpecFile(text: string): SpecFileAst {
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
    } else if (lines[i] === "unfoldable mutual") {
      throw new FallbackReason("mutually recursive definitions");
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

export function expectedFileEntries(rawText: string): string[] {
  const lines = rawText.split("\n");
  if (lines.at(-1) === "") lines.pop();
  const out: string[] = [];
  for (const l of lines) {
    if (out.length && /^  (?:\(|\d|\S+$)/.test(l)) {
      out[out.length - 1] += "\n" + l;
    } else {
      out.push(l);
    }
  }
  return out;
}

export function renderTree(t: Tree): string {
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

export function renderSpecFile(sf: SpecFileAst, eqRefs?: ReadonlySet<string>, eqsOf = (name: string) => `d_${name}()`): string {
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
      ? eqsOf(d.name)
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

function hasApNl(t: Tree): boolean {
  switch (t.k) {
    case "ApNl": return true;
    case "Ap": return hasApNl(t.f) || hasApNl(t.x);
    case "Pa": return hasApNl(t.t);
    case "Op": return hasApNl(t.x) || hasApNl(t.y);
    case "Le": return hasApNl(t.x) || hasApNl(t.t);
    case "El": return hasApNl(t.x) || t.arms.some((a) => hasApNl(a.body));
    default: return false;
  }
}

export function hasMultilineStep(sf: SpecFileAst): boolean {
  return sf.items.some((it) => it.k === "IStep" && hasApNl(it.s.rhs));
}

/** `syntax.bend` takes a name that starts with _ for a pattern, so it cannot read a definition with one. */
export function unreadName(sf: SpecFileAst): string | undefined {
  const def = collectDefs(sf).find((d) => d.name.startsWith("_"));
  if (def) return `the core reads no name that starts with _ (${def.name})`;
  if (hasMultilineStep(sf)) return "a multi-line step declaration";
}

export function collectDefs(sf: SpecFileAst): DefAst[] {
  const out: DefAst[] = [];
  for (const it of sf.items) {
    if (it.k === "IDef") out.push(it.d);
    else if (it.k === "IMutDef") out.push(...it.ds);
  }
  return out;
}

export function collectDatas(sf: SpecFileAst): DataAst[] {
  const out: DataAst[] = [];
  for (const it of sf.items) {
    if (it.k === "IData") out.push(it.d);
    else if (it.k === "IMutData") out.push(...it.ds);
  }
  return out;
}

export function isLawLimitHelper(name: string): boolean {
  return name === "b2r_word_len" || name.startsWith("b2r_len_") || name.startsWith("b2r_in_");
}

export function isStrHelperDef(d: DefAst): boolean {
  if (d.kind !== "abbrev pub") return false;
  if (d.sig.join(",") === "List ℕ,List ℕ,Bool" && d.eqs.length === 1 &&
      d.eqs[0]!.rawL === `${d.name} a b` && d.eqs[0]!.rawR === "text_eq a b") return true;
  if (d.sig.join(",") === "List ℕ,Bool" && d.eqs.length === 2 &&
      d.eqs[0]!.rawL === `${d.name} []` && d.eqs[0]!.rawR === "true" &&
      d.eqs[1]!.rawL === `${d.name} (_ ∷ _)` && d.eqs[1]!.rawR === "false") return true;
  return false;
}

// Generic signatures are outside SpecFile, but the prelude before them is not.
export function readerStringHelpersOk(text: string): boolean {
  const prelude = parseSpecFile(text.split("\n\n", 3).join("\n\n"));
  const [eq, empty] = prelude.items;
  return prelude.imports.some((i) => i.k === "ImpFrom" && i.mod === "Rattle.core.specs.Traits.Cmp" && i.items.join() === "text_eq")
    && eq?.k === "IDef" && /^str_eq(?:_\d+)?$/.test(eq.d.name) && eq.d.eqs.length === 1 && isStrHelperDef(eq.d)
    && empty?.k === "IDef" && /^str_is_empty(?:_\d+)?$/.test(empty.d.name) && empty.d.eqs.length === 2 && isStrHelperDef(empty.d);
}

export function collectTreeNames(t: Tree, acc: Set<string>): void {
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

export function collectElimScrutineeNames(t: Tree, acc: Set<string>): void {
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

export function findLargeNumeral(t: Tree, limit: bigint): string | null {
  switch (t.k) {
    case "Nu": return BigInt(t.s) > limit ? t.s : null;
    case "Nm": return null;
    case "Ap":
    case "ApNl": return t.f.k === "Nm" && t.f.s === "#lit" ? null : findLargeNumeral(t.f, limit) ?? findLargeNumeral(t.x, limit);
    case "Pa": return findLargeNumeral(t.t, limit);
    case "Op": return findLargeNumeral(t.x, limit) ?? findLargeNumeral(t.y, limit);
    case "Le": return findLargeNumeral(t.x, limit) ?? findLargeNumeral(t.t, limit);
    case "El": return findLargeNumeral(t.x, limit) ?? t.arms.reduce<string | null>((acc, a) => acc ?? findLargeNumeral(a.body, limit), null);
  }
}

export function treeHasSucApp(t: Tree): boolean {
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

export function peelPa(t: Tree): Tree {
  let cur = t;
  while (cur.k === "Pa") cur = cur.t;
  return cur;
}

export function unwindLhs(l: Tree): Tree[] {
  const xs: Tree[] = [];
  let cur = l;
  while (cur.k === "Ap" || cur.k === "Pa") {
    if (cur.k === "Pa") cur = cur.t;
    else { xs.unshift(cur.x); cur = cur.f; }
  }
  return xs;
}

export function hasEl(t: Tree): boolean {
  switch (t.k) {
    case "El": return true;
    case "Pa": return hasEl(t.t);
    case "Ap": case "ApNl": return hasEl(t.f) || hasEl(t.x);
    case "Op": return hasEl(t.x) || hasEl(t.y);
    case "Le": return hasEl(t.x) || hasEl(t.t);
    default: return false;
  }
}

export function renderArmsAst(armList: { c: string; vs: string[]; body: Tree }[]): string {
  let s = "No{}";
  for (let i = armList.length - 1; i >= 0; i--) {
    const a = armList[i]!;
    s = `Ar{${quote(a.c)}, ${bendList(a.vs.map(quote))}, ${renderTree(a.body)}, ${s}}`;
  }
  return s;
}

export function stripLeadingImportBase(text: string): string {
  return text.replace(/^import Base\r?\n/, "");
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

// Only a step's parenthesized right side can use continuation layout.
// Check that layout with the same reads judgment as a definition, and check
// the original single-line grammar after replacing only ApNl with Ap in Bend.
// Printing, imports, heads, data and helper checks still use the exact tree.
const STEP_LAYOUT = `def single_line(t: T) -> T:
  match t:
    case ApNl{f, x}: Ap{single_line(f), single_line(x)}
    case Ap{f, x}: Ap{single_line(f), single_line(x)}
    case Pa{x}: Pa{single_line(x)}
    case Op{o, x, y}: Op{o, single_line(x), single_line(y)}
    case Le{v, ty, x, u}: Le{v, ty, single_line(x), single_line(u)}
    case El{x, arms}: El{single_line(x), single_line(arms)}
    case Ar{c, vs, u, next}: Ar{c, vs, single_line(u), single_line(next)}
    case x: x
def step_layout(it: Item) -> Bool:
  match it:
    case IStep{StepDecl{_, _, _, Pa{u}, _, _}}: reads(Pa{u}, Level{1n}, False{}, True{})
    case IStep{s}: step_reads(s)
    case _: True{}
def single_line_step(it: Item) -> Item:
  match it:
    case IStep{StepDecl{n, ps, l, r, u, es}}: IStep{StepDecl{n, ps, l, single_line(r), u, es}}
    case other: other
def single_line_file(sf: SpecFile) -> SpecFile:
  SpecFile{imps, its} = sf
  SpecFile{imps, List.foldr(&2, Item, List<&2, Item>, it => r => single_line_step(it) <> r, its, Nil{})}
def step_layouts(sf: SpecFile) -> Bool:
  SpecFile{_, its} = sf
  List.all(&2, Item, step_layout, its)
def file_step_layouts_ok() -> {step_layouts(spec()) == True{} : Bool}:
  {==}
`;

/** `f32` has the definitions as the F32 table writes them, and `eqsOf` puts the file's own trees back. */
export function emitWholeFileProofs(
  sf: SpecFileAst, specText: string, eqRefs?: ReadonlySet<string>, f32 = sf, eqsOf?: (name: string) => string,
): string[] {
  const entries = expectedFileEntries(specText);
  const rejoined = entries.map((e) => e + "\n").join("");
  if (rejoined !== specText) reject("specs/Lib.antt line normalization mismatch");
  const out: string[] = [
    RULE,
    "# Single syntax tree for the whole specs/Lib.antt file.",
    RULE,
  ];
  if (eqRefs?.size) {
    for (const d of collectDefs(f32)) {
      if (!eqRefs.has(d.name)) continue;
      const eqsExpr = bendList(d.eqs.map((e) => `Eq{${renderTree(e.l)}, ${renderTree(e.r)}}`));
      out.push(`def d_${d.name}() -> List<&2, Eq>:\n  ${eqsExpr}\n`);
    }
  }
  out.push(`def spec() -> SpecFile:\n  ${renderSpecFile(sf, eqRefs, eqsOf)}\n`);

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
    // Chunk boundaries cannot split an equation. On a very long line, compare every
    // character in Bend instead of nesting a definitional equality per character. That
    // takes Bend longer, and it can still compare 13,000 characters directly.
    const oversized = chunkStrings.some((s) => s.length > 2 * CHUNK_TARGET);
    const equal = (a: string, b: string) => oversized
      ? `str_list_eq(${a}, ${b}) == True{} : Bool`
      : `${a} == ${b} : List<&2, String>`;
    const expected = `[\n    ${chunkStrings.map(quote).join(",\n    ")}\n  ]`;
    out.push(
      CHUNK_SOUND_LEMMAS,
      `def file_chunks() -> List<&2, List<&2, String>>:\n  [\n    ${chunks.map((c) => `[${c.map(quote).join(", ")}]`).join(",\n    ")}\n  ]\n`,
      `def file_text() -> {${equal("show_file(spec())", "List.concat(&2, String, file_chunks())")}}:\n  {==}\n`,
      `def file_text_chunks() -> {${equal("map_unlines(file_chunks())", expected)}}:\n  {==}\n`,
    );
  }

  const multiline = hasMultilineStep(sf);
  if (multiline) out.push(STEP_LAYOUT);
  out.push(
    "def file_imports_ok() -> {imports_ok(spec()) == True{} : Bool}:\n  {==}\n",
    "def file_datas_ok() -> {datas_ok(spec()) == True{} : Bool}:\n  {==}\n",
    "def file_heads_ok() -> {eq_heads_ok(spec()) == True{} : Bool}:\n  {==}\n",
    `def file_reads_ok() -> {file_reads(${multiline ? "single_line_file(spec())" : "spec()"}) == True{} : Bool}:\n  {==}\n`,
    "def file_str_helpers_ok() -> {str_helpers_ok(spec()) == True{} : Bool}:\n  {==}\n",
  );
  return out;
}

export function emitTrieHelper(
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
}

export function splitCommas(s: string): string[] {
  const out: string[] = [];
  let depth = 0;
  let now = "";
  for (let i = 0; i < s.length; i++) {
    const ch = s[i]!;
    if (ch === '"') {
      now += ch;
      i++;
      while (i < s.length) {
        now += s[i]!;
        if (s[i] === "\\" && i + 1 < s.length) {
          i++;
          now += s[i]!;
        } else if (s[i] === '"') {
          break;
        }
        i++;
      }
      continue;
    }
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
