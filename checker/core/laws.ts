import { copyFileSync, mkdirSync, readFileSync, realpathSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { parseSpecs, type Claim, type Specs } from "../antt.ts";
import { Source, type Engine } from "../book.ts";
import { Catalog, message } from "../catalog.ts";
import { file } from "../pins.ts";
import { lawItemBodies, lawStatements, links, stripRustCode } from "../contracts.ts";
import { checkLawHeader, checkLawsProof, crateName, lawOutside, otherLaws, usesFloatBits } from "../crate.ts";
import { reject } from "../source.ts";
import { NAN_PAYLOAD_REASON, NaNPayload } from "../tables.ts";
import { args, live } from "../types.ts";
import { kernelLawsProofs, lawsProofs, specPartsProofs } from "./kernel_items.ts";
import { isBendData } from "./spec.ts";
import {
  containerTypes,
  FallbackReason as Fallback,
  isLawLimitHelper,
  peelPa,
  signatureTypes,
  stripLeadingImportBase,
  collectTreeNames,
  parseExprTree,
  renderTree,
  type Tree,
} from "./spec_common.ts";

export interface CoreLawsResult {
  readonly checked: string[];
  readonly fallback: { name: string; reason: string }[];
  readonly outside: { name: string; reason: string }[];
  readonly errors: { name: string; reason: string }[];
  readonly used?: string[];
  readonly proofFile?: string;
}

export interface CoreLawsPreloaded {
  readonly read: (rel: string) => string;
  readonly manifestText: string;
  readonly rows: ReturnType<typeof links>;
  readonly specText: string;
  readonly spec: Specs;
  readonly statements: ReturnType<typeof lawStatements>;
  readonly source: Source;
  readonly catalog: Catalog;
}

const core = (name: string) => stripLeadingImportBase(readFileSync(join(import.meta.dir, name), "utf8"));
const RULE = "# " + "-".repeat(75);
const STR_EQ_THRESHOLD = 1_000;

const STR_EQ_LEMMAS = `def str_bool_absurd(-A: Type, h: {False{} == True{} : Bool}) -> A:
  %h : Bool.pick(Type, _, A, Unit)
  Unit{}

law str_word_cmp_same:
  for b: Bool
  for c: Cmp
  {Word.cmp.fin(b, b, c) == c : Cmp}
def str_word_cmp_same(b, c):
  match b c:
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

law str_word_cmp_diff01:
  for c: Cmp
  {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}
def str_word_cmp_diff01(c):
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

law str_word_cmp_diff10:
  for c: Cmp
  {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == False{} : Bool}
def str_word_cmp_diff10(c):
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

law str_word_eq_step:
  for b: Bool
  for c: Cmp
  for h: {Cmp.is_eq(Word.cmp.fin(b, b, c)) == True{} : Bool}
  {Cmp.is_eq(c) == True{} : Bool}
def str_word_eq_step(b, c, h):
  %str_word_cmp_same(b, c) : {Cmp.is_eq(_) == True{} : Bool}
  h

law str_word_eq_to_eq:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  for h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}
  {a == b : Word(n)}
def str_word_eq_to_eq(n, a, b, h):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n+p:
      match a b:
        case WCon{False{}, +x} WCon{False{}, +y}:
          %str_word_eq_to_eq(p, x, y, str_word_eq_step(False{}, Word.cmp(p, x, y), h)) : {WCon{False{}, x} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, +x} WCon{True{}, +y}:
          %str_word_eq_to_eq(p, x, y, str_word_eq_step(True{}, Word.cmp(p, x, y), h)) : {WCon{True{}, x} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, +x} WCon{True{}, +y}:
          str_bool_absurd({WCon{False{}, x} == WCon{True{}, y} : Word(1n+p)}, Equal.trans(Bool, False{}, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, x, y))), True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, x, y))), False{}, str_word_cmp_diff01(Word.cmp(p, x, y))), h))
        case WCon{True{}, +x} WCon{False{}, +y}:
          str_bool_absurd({WCon{True{}, x} == WCon{False{}, y} : Word(1n+p)}, Equal.trans(Bool, False{}, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, x, y))), True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, x, y))), False{}, str_word_cmp_diff10(Word.cmp(p, x, y))), h))

law str_u32_eq_to_eq:
  for +a: U32
  for +b: U32
  for h: {U32.is_eq(a, b) == True{} : Bool}
  {a == b : U32}
def str_u32_eq_to_eq(a, b, h):
  match a b:
    case U32{+aw} U32{+bw}:
      %str_word_eq_to_eq(32n, aw, bw, h) : {U32{aw} == U32{_} : U32}
      {==}

law str_eq_head:
  for ar: String
  for br: String
  for b: Bool
  for h: {String.eq.go(ar, br, b) == True{} : Bool}
  {b == True{} : Bool}
def str_eq_head(ar, br, b, h):
  match b:
    case True{}: {==}
    case False{}: h

law str_eq_tail:
  for ar: String
  for br: String
  for b: Bool
  for h: {String.eq.go(ar, br, b) == True{} : Bool}
  {String.eq(ar, br) == True{} : Bool}
def str_eq_tail(ar, br, b, h):
  match b:
    case True{}: h
    case False{}: str_bool_absurd({String.eq(ar, br) == True{} : Bool}, h)

law str_eq_to_eq:
  for +a: String
  for +b: String
  for +h: {String.eq(a, b) == True{} : Bool}
  {a == b : String}
def str_eq_to_eq(a, b, h):
  match a b:
    case SNil{} SNil{}: {==}
    case SNil{} SCon{c, r}: str_bool_absurd({SNil{} == SCon{c, r} : String}, h)
    case SCon{c, r} SNil{}: str_bool_absurd({SCon{c, r} == SNil{} : String}, h)
    case SCon{Chr{+ac}, +ar} SCon{Chr{+bc}, +br}:
      %str_u32_eq_to_eq(ac, bc, str_eq_head(ar, br, U32.is_eq(ac, bc), h)) : {SCon{Chr{ac}, ar} == SCon{Chr{_}, br} : String}
      %str_eq_to_eq(ar, br, str_eq_tail(ar, br, U32.is_eq(ac, bc), h)) : {SCon{Chr{ac}, ar} == SCon{Chr{ac}, _} : String}
      {==}
`;

const ANTT_PRIMS: Readonly<Record<string, readonly [string, readonly string[], string]>> = {
  leb: ["Nat.is_le", ["Num", "Num"], "Boo"],
  ltb: ["Nat.is_lt", ["Num", "Num"], "Boo"],
  eqb: ["Nat.is_eq", ["Num", "Num"], "Boo"],
  min: ["Nat.min", ["Num", "Num"], "Num"],
  max: ["Nat.max", ["Num", "Num"], "Num"],
  not: ["Bool.not", ["Boo"], "Boo"],
};

const ANTT_OPS: Readonly<Record<string, readonly [string, string, string, string]>> = {
  "+": ["Nat.add", "Num", "Num", "o_add"],
  "-": ["Nat.sub", "Num", "Num", "o_sub"],
  "*": ["Nat.mul", "Num", "Num", "o_mul"],
  "&&": ["Bool.and", "Boo", "Boo", "o_and"],
  "||": ["Bool.or", "Boo", "Boo", "o_or"],
};

function fallback(reason: string): never { throw new Fallback(reason); }

function quote(s: string): string {
  return '"' + s.replace(/\\/g, "\\\\").replace(/"/g, '\\"').replace(/\n/g, "\\n") + '"';
}

// ===========================================================================
// 1. Whitespace-preserving ASTs & parsers for `src/laws.rt` and `LAWS.bend`
// ===========================================================================

type Sep = { readonly tag: "Em" } | { readonly tag: "Sp"; readonly n: number } | { readonly tag: "Nl"; readonly n: number };

function sepFromWs(ws: string): Sep {
  if (ws === "") return { tag: "Em" };
  if (!ws.includes("\n")) {
    if (!/^ +$/.test(ws)) fallback(`unsupported whitespace ${JSON.stringify(ws)}`);
    return { tag: "Sp", n: ws.length };
  }
  const m = /^\n( *)$/.exec(ws);
  if (!m) fallback(`unsupported multiline whitespace ${JSON.stringify(ws)}`);
  return { tag: "Nl", n: m[1]!.length };
}

function showSep(s: Sep): string {
  if (s.tag === "Em") return "";
  if (s.tag === "Sp") return " ".repeat(s.n);
  return "\n" + " ".repeat(s.n);
}

function emitSep(s: Sep): string {
  return s.tag === "Em" ? "Em{}" : `${s.tag}{${s.n}n}`;
}

type RtClaim =
  | { readonly tag: "CEq" | "CNe"; readonly l: Tree; readonly r: Tree }
  | { readonly tag: "COr"; readonly a: RtClaim; readonly b: RtClaim }
  | { readonly tag: "CPa"; readonly c: RtClaim };

type RtBody =
  | { readonly tag: "LClaim"; readonly c: RtClaim }
  | { readonly tag: "LFor"; readonly vs: readonly string[]; readonly ty: string; readonly rest: RtBody }
  | { readonly tag: "LCond"; readonly c: RtClaim; readonly rest: RtBody };

type RtLaw = { readonly name: string; readonly label?: string; readonly body: RtBody };

const oneBlank = (text: string) => text.replace(/[ \n]+/g, " ");

function splitTop(text: string, sign: string): string[] {
  const parts = [""];
  let depth = 0;
  for (const ch of text) {
    depth += Number(ch === "(") - Number(ch === ")");
    if (depth === 0 && ch === sign) parts.push("");
    else parts[parts.length - 1] += ch;
  }
  return parts.map((p) => p.trim());
}

function parseRtTerm(text: string): Tree {
  const known = (t: Tree): boolean => t.k === "Nm" || t.k === "Nu" || (t.k === "Pa" ? known(t.t)
    : t.k === "Ap" ? known(t.f) && known(t.x) : t.k === "Op" && known(t.x) && known(t.y));
  let tree: Tree;
  try { tree = parseExprTree(text); } catch (e) { return fallback(message(e)); }
  return known(tree) ? tree : fallback("a let or an elim in a law");
}

function parseRtClaim(text: string): RtClaim {
  // Only a claim in parentheses has nothing at the top level.
  if (/^\(.*\)$/.test(text) && ["⊎", "≡", "≢"].every((sign) => splitTop(text, sign).length === 1)) {
    return { tag: "CPa", c: parseRtClaim(text.slice(1, -1)) };
  }
  const [first, ...more] = splitTop(text, "⊎");
  if (more.length) return { tag: "COr", a: parseRtClaim(first!), b: parseRtClaim(more.join(" ⊎ ")) };
  for (const [sign, tag] of [["≡", "CEq"], ["≢", "CNe"]] as const) {
    const [l, r, ...others] = splitTop(text, sign);
    if (r !== undefined && !others.length) return { tag, l: parseRtTerm(l!), r: parseRtTerm(r) };
  }
  return fallback("cannot parse AnTT claim");
}

function parseRtLaw(name: string, body: string, label?: string): RtLaw {
  const parts = splitTop(oneBlank(body), "→");
  return { name, label, body: parts.slice(0, -1).reduceRight<RtBody>((rest, part) => {
    if (!part.includes(":")) return { tag: "LCond", c: parseRtClaim(part), rest };
    const binder = /^\(([^():]+) : ([^():\s]+)\)$/.exec(part) ?? fallback("malformed binder");
    return { tag: "LFor", vs: binder[1]!.split(" "), ty: binder[2]!, rest };
  }, { tag: "LClaim", c: parseRtClaim(parts.at(-1)!) }) };
}

function showRtTerm(t: Tree): string {
  switch (t.k) {
    case "Nm": case "Nu": return t.s;
    case "Ap": return `${showRtTerm(t.f)} ${showRtTerm(t.x)}`;
    case "Pa": return `(${showRtTerm(t.t)})`;
    case "Op": return `${showRtTerm(t.x)} ${t.o} ${showRtTerm(t.y)}`;
    default: return fallback("a let or an elim in a law");
  }
}

function showRtClaim(c: RtClaim): string {
  switch (c.tag) {
    case "CEq": return `${showRtTerm(c.l)} ≡ ${showRtTerm(c.r)}`;
    case "CNe": return `${showRtTerm(c.l)} ≢ ${showRtTerm(c.r)}`;
    case "COr": return `${showRtClaim(c.a)} ⊎ ${showRtClaim(c.b)}`;
    case "CPa": return `(${showRtClaim(c.c)})`;
  }
}

function showRtBody(l: RtBody): string {
  switch (l.tag) {
    case "LClaim": return showRtClaim(l.c);
    case "LFor": return `(${l.vs.join(" ")} : ${l.ty}) → ${showRtBody(l.rest)}`;
    case "LCond": return `${showRtClaim(l.c)} → ${showRtBody(l.rest)}`;
  }
}

function showRtLaw(r: RtLaw): string {
  return `#[total] pub fn ${r.name}() ensures ${r.label ? `${r.label} ` : ""}{ ${showRtBody(r.body)} } {}`;
}

function emitRtClaim(c: RtClaim): string {
  switch (c.tag) {
    case "CEq": case "CNe": return `${c.tag}{${renderTree(c.l)}, ${renderTree(c.r)}}`;
    case "COr": return `COr{${emitRtClaim(c.a)}, ${emitRtClaim(c.b)}}`;
    case "CPa": return `CPa{${emitRtClaim(c.c)}}`;
  }
}

function emitRtBody(l: RtBody): string {
  switch (l.tag) {
    case "LClaim": return `LClaim{${emitRtClaim(l.c)}}`;
    case "LFor": return `LFor{[${l.vs.map(quote).join(", ")}], ${quote(l.ty)}, ${emitRtBody(l.rest)}}`;
    case "LCond": return `LCond{${emitRtClaim(l.c)}, ${emitRtBody(l.rest)}}`;
  }
}

function emitRtLaw(r: RtLaw): string {
  return `RtLaw{${quote(r.name)}, ${r.label ? `Some{${quote(r.label)}}` : "None{}"}, ${emitRtBody(r.body)}}`;
}

// ---- LAWS.bend AST & parser ----

type BQ = "BQ0" | "BQ1" | "BQ2";
type BT =
  | { readonly tag: "BVar" | "BNat" | "BStr"; readonly s: string }
  | { readonly tag: "BSucc"; readonly x: BT }
  | { readonly tag: "BCons"; readonly h: BT; readonly s1: Sep; readonly s2: Sep; readonly t: BT }
  | { readonly tag: "BCon"; readonly name: string; readonly args: BT }
  | { readonly tag: "BCall"; readonly name: string; readonly tpls: readonly string[]; readonly args: BT }
  | { readonly tag: "BList"; readonly items: BT }
  | { readonly tag: "BTNil" }
  | { readonly tag: "BTOne"; readonly pre: Sep; readonly x: BT }
  | { readonly tag: "BTMore"; readonly pre: Sep; readonly x: BT; readonly rest: BT };

type BProp =
  | { readonly tag: "BPEq" | "BPNe"; readonly s0: Sep; readonly l: BT; readonly s1: Sep; readonly s2: Sep; readonly r: BT; readonly s3: Sep; readonly s4: Sep; readonly ty: string; readonly s5: Sep }
  | { readonly tag: "BPAnd" | "BPOrBar"; readonly a: BProp; readonly s1: Sep; readonly s2: Sep; readonly b: BProp }
  | { readonly tag: "BPOrCall"; readonly a: BProp; readonly s1: Sep; readonly b: BProp }
  | { readonly tag: "BPPred"; readonly name: string; readonly args: BT };

type BLaw =
  | { readonly tag: "BLawEnd"; readonly lead: Sep; readonly prop: BProp }
  | { readonly tag: "BLawForVal"; readonly q: BQ; readonly name: string; readonly ty: string; readonly rest: BLaw }
  | { readonly tag: "BLawForProp"; readonly q: BQ; readonly name: string; readonly prop: BProp; readonly rest: BLaw };

type BendLaw = { readonly name: string; readonly body: BLaw };

class BendParser {
  i = 0;
  constructor(readonly s: string) {}
  eof() { return this.i >= this.s.length; }
  peek(n = 1) { return this.s.slice(this.i, this.i + n); }
  takeWs(): Sep {
    let j = this.i;
    while (j < this.s.length && (this.s[j] === " " || this.s[j] === "\n")) j++;
    const ws = this.s.slice(this.i, j);
    this.i = j;
    return sepFromWs(ws);
  }
  expect(lit: string) {
    if (!this.s.startsWith(lit, this.i)) fallback(`expected ${lit} at ${this.i}`);
    this.i += lit.length;
  }
  takeIdent(): string {
    const m = /^[A-Za-z_][A-Za-z0-9_.]*/.exec(this.s.slice(this.i));
    if (!m) fallback(`expected Bend ident at ${this.i}`);
    this.i += m[0].length;
    return m[0];
  }
  parseBtList(endChar: string): BT {
    if (this.peek() === endChar) return { tag: "BTNil" };
    const items: [Sep, BT][] = [];
    while (true) {
      const pre = this.takeWs();
      const x = this.parseBt();
      items.push([pre, x]);
      if (this.peek() === ",") this.i++;
      else break;
    }
    let node: BT = { tag: "BTOne", pre: items[items.length - 1]![0], x: items[items.length - 1]![1] };
    for (let k = items.length - 2; k >= 0; k--) {
      node = { tag: "BTMore", pre: items[k]![0], x: items[k]![1], rest: node };
    }
    return node;
  }
  parseBt(): BT {
    const left = this.parseBtAtom();
    const save = this.i;
    const s1 = this.takeWs();
    if (this.peek(2) === "<>") {
      this.i += 2;
      const s2 = this.takeWs();
      return { tag: "BCons", h: left, s1, s2, t: this.parseBt() };
    }
    this.i = save;
    return left;
  }
  parseBtAtom(): BT {
    const ch = this.peek();
    if (ch === '"') {
      this.i++;
      const j = this.s.indexOf('"', this.i);
      if (j < 0) fallback("unterminated Bend string");
      const val = this.s.slice(this.i, j);
      if (val.includes("\\") || val.includes("\n")) fallback("escaped Bend string");
      this.i = j + 1;
      return { tag: "BStr", s: val };
    }
    if (ch === "[") {
      this.i++;
      const items = this.parseBtList("]");
      this.expect("]");
      return { tag: "BList", items };
    }
    const nm = /^(\d+)n/.exec(this.s.slice(this.i));
    if (nm) {
      if (nm[1] === "1" && this.s.startsWith("1n+", this.i)) {
        this.i += 3;
        return { tag: "BSucc", x: this.parseBtAtom() };
      }
      this.i += nm[0].length;
      return { tag: "BNat", s: nm[1]! };
    }
    const name = this.takeIdent();
    if (this.peek() === "{") {
      this.i++;
      const args = this.parseBtList("}");
      this.expect("}");
      return { tag: "BCon", name, args };
    }
    if (this.peek() === "(") {
      this.i++;
      const tpls: string[] = [];
      while (this.peek() === "~") {
        this.i++;
        tpls.push(this.takeIdent());
        this.expect(",");
        if (this.peek(2) === " ~") this.i++;
      }
      const args = this.parseBtList(")");
      this.expect(")");
      return { tag: "BCall", name, tpls, args };
    }
    return { tag: "BVar", s: name };
  }
  parseBProp(): BProp {
    const left = this.parseBPropAtom();
    const save = this.i;
    const s1 = this.takeWs();
    if (this.peek() === "&") {
      this.i++;
      const s2 = this.takeWs();
      return { tag: "BPAnd", a: left, s1, s2, b: this.parseBProp() };
    }
    if (this.peek() === "|") {
      this.i++;
      const s2 = this.takeWs();
      return { tag: "BPOrBar", a: left, s1, s2, b: this.parseBProp() };
    }
    this.i = save;
    return left;
  }
  parseBPropAtom(): BProp {
    if (this.peek() === "{") {
      this.i++;
      const s0 = this.takeWs();
      const l = this.parseBt();
      const s1 = this.takeWs();
      let tag: "BPEq" | "BPNe";
      if (this.peek(2) === "==") { tag = "BPEq"; this.i += 2; }
      else if (this.peek(2) === "!=") { tag = "BPNe"; this.i += 2; }
      else fallback("expected == or != in Bend claim");
      const s2 = this.takeWs();
      const r = this.parseBt();
      const s3 = this.takeWs();
      this.expect(":");
      const s4 = this.takeWs();
      const j = this.s.indexOf("}", this.i);
      if (j < 0) fallback("unterminated Bend claim");
      const ty = this.s.slice(this.i, j).trimEnd();
      const s5 = sepFromWs(this.s.slice(this.i + ty.length, j));
      this.i = j + 1;
      return { tag, s0, l, s1, s2, r, s3, s4, ty, s5 };
    }
    if (this.s.startsWith("Or(", this.i)) {
      this.i += 3;
      const a = this.parseBProp();
      this.expect(",");
      const s1 = this.takeWs();
      const b = this.parseBProp();
      this.expect(")");
      return { tag: "BPOrCall", a, s1, b };
    }
    const name = this.takeIdent();
    this.expect("(");
    const args = this.parseBtList(")");
    this.expect(")");
    return { tag: "BPPred", name, args };
  }
}

function parseBendLaw(block: string, predNames: ReadonlySet<string>): BendLaw {
  const lines = block.split("\n");
  const m = /^law\s+(\w+):$/.exec(lines[0] ?? "");
  if (!m) fallback(`bad Bend law header ${lines[0]}`);
  const name = m[1]!;
  let idx = 1;
  const binders: ({ kind: "val"; q: BQ; name: string; ty: string } | { kind: "prop"; q: BQ; name: string; prop: BProp })[] = [];
  while (idx < lines.length && lines[idx]!.startsWith("  for ")) {
    const fm = /^  for ([-+]?)(\w+): (.*)$/.exec(lines[idx]!);
    if (!fm) fallback(`bad Bend binder ${lines[idx]}`);
    const q: BQ = fm[1] === "-" ? "BQ0" : fm[1] === "+" ? "BQ2" : "BQ1";
    const vname = fm[2]!;
    const tyStr = fm[3]!;
    const isProp = tyStr.startsWith("{") || tyStr.startsWith("Or(") || tyStr.includes(" & ") || tyStr.includes(" | ") ||
      [...predNames].some((p) => tyStr.startsWith(p + "("));
    if (isProp) {
      const p = new BendParser(tyStr);
      const prop = p.parseBProp();
      if (!p.eof()) fallback(`trailing text in Bend prop binder ${tyStr}`);
      binders.push({ kind: "prop", q, name: vname, prop });
    } else {
      if (tyStr.includes("#") || /\s$/.test(tyStr)) fallback(`comment or trailing whitespace in Bend binder ${tyStr}`);
      binders.push({ kind: "val", q, name: vname, ty: tyStr });
    }
    idx++;
  }
  const rest = lines.slice(idx).join("\n");
  const p = new BendParser(rest);
  const lead = p.takeWs();
  const prop = p.parseBProp();
  if (!p.eof()) fallback(`trailing text in Bend conclusion of ${name}`);
  let node: BLaw = { tag: "BLawEnd", lead, prop };
  for (let k = binders.length - 1; k >= 0; k--) {
    const b = binders[k]!;
    node = b.kind === "val"
      ? { tag: "BLawForVal", q: b.q, name: b.name, ty: b.ty, rest: node }
      : { tag: "BLawForProp", q: b.q, name: b.name, prop: b.prop, rest: node };
  }
  return { name, body: node };
}

function showBt(t: BT): string {
  switch (t.tag) {
    case "BVar": return t.s;
    case "BNat": return `${t.s}n`;
    case "BStr": return `"${t.s}"`;
    case "BSucc": return `1n+${showBt(t.x)}`;
    case "BCons": return showBt(t.h) + showSep(t.s1) + "<>" + showSep(t.s2) + showBt(t.t);
    case "BCon": return `${t.name}{${showBt(t.args)}}`;
    case "BCall": {
      const tpls = t.tpls.length ? t.tpls.map((x) => `~${x}`).join(", ") + "," : "";
      return `${t.name}(${tpls}${showBt(t.args)})`;
    }
    case "BList": return `[${showBt(t.items)}]`;
    case "BTNil": return "";
    case "BTOne": return showSep(t.pre) + showBt(t.x);
    case "BTMore": return showSep(t.pre) + showBt(t.x) + "," + showBt(t.rest);
  }
}

function showBProp(p: BProp): string {
  switch (p.tag) {
    case "BPEq": return `{${showSep(p.s0)}${showBt(p.l)}${showSep(p.s1)}==${showSep(p.s2)}${showBt(p.r)}${showSep(p.s3)}:${showSep(p.s4)}${p.ty}${showSep(p.s5)}}`;
    case "BPNe": return `{${showSep(p.s0)}${showBt(p.l)}${showSep(p.s1)}!=${showSep(p.s2)}${showBt(p.r)}${showSep(p.s3)}:${showSep(p.s4)}${p.ty}${showSep(p.s5)}}`;
    case "BPAnd": return showBProp(p.a) + showSep(p.s1) + "&" + showSep(p.s2) + showBProp(p.b);
    case "BPOrBar": return showBProp(p.a) + showSep(p.s1) + "|" + showSep(p.s2) + showBProp(p.b);
    case "BPOrCall": return `Or(${showBProp(p.a)},${showSep(p.s1)}${showBProp(p.b)})`;
    case "BPPred": return `${p.name}(${showBt(p.args)})`;
  }
}

function showBLaw(b: BLaw): string {
  switch (b.tag) {
    case "BLawEnd": return showSep(b.lead) + showBProp(b.prop);
    case "BLawForVal": return `  for ${b.q === "BQ0" ? "-" : b.q === "BQ2" ? "+" : ""}${b.name}: ${b.ty}\n${showBLaw(b.rest)}`;
    case "BLawForProp": return `  for ${b.q === "BQ0" ? "-" : b.q === "BQ2" ? "+" : ""}${b.name}: ${showBProp(b.prop)}\n${showBLaw(b.rest)}`;
  }
}

function showBendLaw(b: BendLaw): string {
  return `law ${b.name}:\n${showBLaw(b.body)}`;
}

function emitBt(t: BT): string {
  switch (t.tag) {
    case "BVar": case "BNat": case "BStr": return `${t.tag}{${quote(t.s)}}`;
    case "BSucc": return `BSucc{${emitBt(t.x)}}`;
    case "BCons": return `BCons{${emitBt(t.h)}, ${emitSep(t.s1)}, ${emitSep(t.s2)}, ${emitBt(t.t)}}`;
    case "BCon": return `BCon{${quote(t.name)}, ${emitBt(t.args)}}`;
    case "BCall": return `BCall{${quote(t.name)}, [${t.tpls.map(quote).join(", ")}], ${emitBt(t.args)}}`;
    case "BList": return `BList{${emitBt(t.items)}}`;
    case "BTNil": return "BTNil{}";
    case "BTOne": return `BTOne{${emitSep(t.pre)}, ${emitBt(t.x)}}`;
    case "BTMore": return `BTMore{${emitSep(t.pre)}, ${emitBt(t.x)}, ${emitBt(t.rest)}}`;
  }
}

function emitBProp(p: BProp): string {
  switch (p.tag) {
    case "BPEq": case "BPNe":
      return `${p.tag}{${emitSep(p.s0)}, ${emitBt(p.l)}, ${emitSep(p.s1)}, ${emitSep(p.s2)}, ${emitBt(p.r)}, ${emitSep(p.s3)}, ${emitSep(p.s4)}, ${quote(p.ty)}, ${emitSep(p.s5)}}`;
    case "BPAnd": case "BPOrBar":
      return `${p.tag}{${emitBProp(p.a)}, ${emitSep(p.s1)}, ${emitSep(p.s2)}, ${emitBProp(p.b)}}`;
    case "BPOrCall":
      return `BPOrCall{${emitBProp(p.a)}, ${emitSep(p.s1)}, ${emitBProp(p.b)}}`;
    case "BPPred":
      return `BPPred{${quote(p.name)}, ${emitBt(p.args)}}`;
  }
}

function emitBLaw(b: BLaw): string {
  switch (b.tag) {
    case "BLawEnd": return `BLawEnd{${emitSep(b.lead)}, ${emitBProp(b.prop)}}`;
    case "BLawForVal": return `BLawForVal{${b.q}{}, ${quote(b.name)}, ${quote(b.ty)}, ${emitBLaw(b.rest)}}`;
    case "BLawForProp": return `BLawForProp{${b.q}{}, ${quote(b.name)}, ${emitBProp(b.prop)}, ${emitBLaw(b.rest)}}`;
  }
}

function emitBendLaw(b: BendLaw): string {
  return `BendLaw{${quote(b.name)}, ${emitBLaw(b.body)}}`;
}

// ===========================================================================
// 2. Extract verbatim law blocks, predicates, proof records, literals
// ===========================================================================

function extractRtBlocks(text: string): Map<string, { full: string; label?: string; body: string }> {
  // Use the exact same Rust lexical stripping as contracts.ts so inline `//`
  // comments, block comments, raw strings, and string literals can never diverge.
  const normalized = text.replace(/\r\n/g, "\n");
  const expected = lawItemBodies(normalized);
  const clean = stripRustCode(normalized);
  const out = new Map<string, { full: string; label?: string; body: string }>();
  const re = /#\[total\][ \n]+pub fn (\w+)\(\)[ \n]+ensures (?:(\w+) )?\{([^{}]*)\}[ \n]*\{[ \n]*\}/g;
  for (const m of clean.matchAll(re)) {
    const name = m[1]!;
    if (out.has(name)) reject(`duplicate law ${name}`);
    const body = m[3]!;
    const canonical = expected.get(name);
    if (canonical === undefined || body.replace(/\s+/g, " ").trim() !== canonical) {
      reject(`law block ${name} does not match parsed Rust contract`);
    }
    out.set(name, { full: m[0], label: m[2], body });
  }
  return out;
}

function extractBendLawBlocks(text: string): { order: string[]; blocks: Map<string, string> } {
  const lines = text.replace(/\r\n/g, "\n").split("\n");
  const order: string[] = [];
  const blocks = new Map<string, string>();
  const seen = new Set<string>();
  for (let i = 0; i < lines.length;) {
    const m = /^law\s+(\w+):$/.exec(lines[i]!);
    if (m) {
      const name = m[1]!;
      const blk = [lines[i]!];
      i++;
      let hasGap = false;
      while (i < lines.length) {
        const line = lines[i]!;
        if (line.startsWith("  ")) {
          blk.push(line);
          i++;
        } else if (/^\s*(?:#.*)?$/.test(line)) {
          let j = i + 1;
          while (j < lines.length && /^\s*(?:#.*)?$/.test(lines[j]!)) j++;
          if (j < lines.length && lines[j]!.startsWith("  ")) {
            hasGap = true;
            i = j;
          } else break;
        } else break;
      }
      if (seen.has(name)) reject(`duplicate law ${name} in LAWS.bend`);
      seen.add(name);
      order.push(name);
      if (!hasGap) blocks.set(name, blk.join("\n"));
    } else {
      i++;
    }
  }
  return { order, blocks };
}

type PredInfo = { params: [string, string][]; body: string };
type ProofRecordInfo = { ctr: string; live: [string, string][]; erased: [string, string] };

function extractLawsHelpers(lawsText: string): {
  helperDefs: Set<string>;
  preds: Map<string, PredInfo>;
  proofRecords: Map<string, ProofRecordInfo>;
} {
  const helperDefs = new Set<string>();
  const preds = new Map<string, PredInfo>();
  const proofRecords = new Map<string, ProofRecordInfo>();

  for (const m of lawsText.matchAll(/^def\s+(\w+)\(/gm)) helperDefs.add(m[1]!);
  for (const m of lawsText.matchAll(/^def\s+(\w+)\(([^)]*)\)\s*->\s*Type:\n((?:  .*\n?)+)/gm)) {
    const [, pname, paramsS, bodyS] = m;
    const params = paramsS!.split(",").map((p) => p.trim()).filter(Boolean).map((p): [string, string] => {
      const [k, v] = p.split(":");
      return [k!.trim().replace(/^[+-]/, ""), v!.trim()];
    });
    preds.set(pname!, { params, body: bodyS!.trim() });
  }
  const splitCommas = (s: string) => {
    const out: string[] = [];
    let depth = 0, cur = "";
    for (const ch of s) {
      if ("({[<".includes(ch)) depth++;
      else if (")}]>".includes(ch)) depth--;
      if (ch === "," && depth === 0) { out.push(cur.trim()); cur = ""; }
      else cur += ch;
    }
    if (cur.trim()) out.push(cur.trim());
    return out;
  };
  for (const m of lawsText.matchAll(/^type\s+(\w+)\s+is\s+Data:\n  (\w+)\{([^\n]+)\}$/gm)) {
    const [, tname, cname, fieldsS] = m;
    const fields = splitCommas(fieldsS!);
    const erased = fields.filter((f) => f.startsWith("-"));
    if (erased.length === 1) {
      const live = fields.filter((f) => !f.startsWith("-")).map((f): [string, string] => {
        const idx = f.indexOf(":");
        return [f.slice(0, idx).trim().replace(/^\+/, ""), f.slice(idx + 1).trim()];
      });
      const eIdx = erased[0]!.indexOf(":");
      proofRecords.set(tname!, {
        ctr: cname!,
        live,
        erased: [erased[0]!.slice(1, eIdx).trim(), erased[0]!.slice(eIdx + 1).trim()],
      });
    }
  }
  return { helperDefs, preds, proofRecords };
}

function collectRtNames(body: RtBody, refs: Set<string>, types: Set<string>): void {
  const visitTerm = (t: Tree, bound: ReadonlySet<string>) => {
    const names = new Set<string>();
    collectTreeNames(t, names);
    for (const s of names) if (!bound.has(s) && s !== "[]") refs.add(s);
  };
  const visitClaim = (c: RtClaim, bound: ReadonlySet<string>) => {
    if (c.tag === "CPa") visitClaim(c.c, bound);
    else if (c.tag === "COr") { visitClaim(c.a, bound); visitClaim(c.b, bound); }
    else { visitTerm(c.l, bound); visitTerm(c.r, bound); }
  };
  const visitBody = (l: RtBody, bound: ReadonlySet<string>) => {
    if (l.tag === "LClaim") visitClaim(l.c, bound);
    else if (l.tag === "LFor") {
      types.add(l.ty);
      visitBody(l.rest, new Set([...bound, ...l.vs]));
    } else {
      visitClaim(l.c, bound);
      visitBody(l.rest, bound);
    }
  };
  visitBody(body, new Set());
}

const CORE_QUALIFIERS = new Set([
  "Nat", "Bool", "String", "List", "Maybe", "Char", "U32", "F32",
  "Pair", "Either", "Word", "Array", "Empty", "Equal", "Cmp", "Result",
]);

function collectBendUses(trees: readonly BendLaw[], kernelAlias: string) {
  const found = new Map<string, readonly string[]>();
  const annotations = new Set<string>();
  const checkQual = (s: string) => {
    for (const m of s.matchAll(/(?<![\w.])([A-Za-z_]\w*)\./g)) {
      if (m[1] !== kernelAlias && !CORE_QUALIFIERS.has(m[1]!)) fallback(`non-K module qualifier ${m[1]}`);
    }
  };
  const visitBt = (t: BT) => {
    // The law interpreter counts a numeral up from its digits, with a call
    // for each step. With Bend 2.0.41 on Bun 1.4.4 it reads 6000 and runs out
    // of stack at 7000 (9999 and 20000 with the deeper stack of the CLI).
    // The reader hands Bend the literal itself.
    if (t.tag === "BNat" && Number(t.s) > 4000) fallback("large unary Nat in law");
    if (t.tag === "BCall") {
      // cond omits the type argument. Ops only has monomorphic calls.
      if (t.name === "Bool.pick") fallback("polymorphic Bool.pick");
      checkQual(t.name);
      for (const ty of t.tpls) checkQual(ty);
      if (t.tpls.length) found.set(t.name, t.tpls);
      visitBt(t.args);
    } else if (t.tag === "BSucc") visitBt(t.x);
    else if (t.tag === "BCons") { visitBt(t.h); visitBt(t.t); }
    else if (t.tag === "BCon") { checkQual(t.name); visitBt(t.args); }
    else if (t.tag === "BList") visitBt(t.items);
    else if (t.tag === "BTOne") visitBt(t.x);
    else if (t.tag === "BTMore") { visitBt(t.x); visitBt(t.rest); }
  };
  const visitProp = (p: BProp) => {
    switch (p.tag) {
      case "BPPred": checkQual(p.name); visitBt(p.args); break;
      case "BPEq": case "BPNe": checkQual(p.ty); annotations.add(p.ty); visitBt(p.l); visitBt(p.r); break;
      case "BPAnd": case "BPOrBar": case "BPOrCall": visitProp(p.a); visitProp(p.b); break;
    }
  };
  const visitLaw = (b: BLaw) => {
    if (b.tag === "BLawEnd") visitProp(b.prop);
    else if (b.tag === "BLawForVal") { checkQual(b.ty); annotations.add(b.ty); visitLaw(b.rest); }
    else { visitProp(b.prop); visitLaw(b.rest); }
  };
  for (const t of trees) visitLaw(t.body);
  return { tplCalls: found, annotations };
}

// ===========================================================================
// 4. Trie dispatch codegen (O(log N) lookup via U32 char binary search)
// ===========================================================================

function emitTrieDispatch(
  out: string[],
  prefix: string,
  retTy: string,
  extraParams: string,
  extraArgs: string,
  fallbackExpr: string,
  entries: readonly [string, string][],
): string {
  let seq = 0;
  const fresh = (tag: string) => `${prefix}_${tag}_${++seq}`;

  function buildCharSearch(
    buckets: readonly [number, readonly [string, string][]][],
    emitBucket: (es: readonly [string, string][]) => string,
  ): string {
    if (!buckets.length) return fallbackExpr;
    if (buckets.length === 1) {
      const [code, es] = buckets[0]!;
      return `Bool.pick(${retTy}, U32.is_eq(c, ${code}), ${emitBucket(es)}, ${fallbackExpr})`;
    }
    const mid = Math.floor(buckets.length / 2);
    const pivot = buckets[mid]![0];
    const left = buildCharSearch(buckets.slice(0, mid), emitBucket);
    const right = buildCharSearch(buckets.slice(mid), emitBucket);
    return `Bool.pick(${retTy}, U32.is_lt(c, ${pivot}), ${left}, ${right})`;
  }

  function emitNode(fnName: string, es: readonly [string, string][]): string {
    if (!es.length) {
      out.push(`def ${fnName}(${extraParams ? extraParams + ", " : ""}+s: String) -> ${retTy}:\n  ${fallbackExpr}\n`);
      return fnName;
    }
    if (es.length <= 2) {
      let chain = fallbackExpr;
      for (let i = es.length - 1; i >= 0; i--) {
        const [k, expr] = es[i]!;
        chain = `Bool.pick(${retTy}, String.eq(s, ${quote(k)}), ${expr}, ${chain})`;
      }
      out.push(`def ${fnName}(${extraParams ? extraParams + ", " : ""}+s: String) -> ${retTy}:\n  ${chain}\n`);
      return fnName;
    }
    let nilExpr = fallbackExpr;
    const byChar = new Map<number, [string, string][]>();
    for (const [k, expr] of es) {
      if (k === "") { nilExpr = expr; continue; }
      const code = k.charCodeAt(0);
      const list = byChar.get(code) ?? [];
      list.push([k.slice(1), expr]);
      byChar.set(code, list);
    }
    const sorted = [...byChar.entries()].sort((a, b) => a[0] - b[0]);
    const goName = fresh("go");
    const callBody = buildCharSearch(sorted, (bucket) => {
      if (bucket.length === 1) {
        const [rest, expr] = bucket[0]!;
        return `Bool.pick(${retTy}, String.eq(r, ${quote(rest)}), ${expr}, ${fallbackExpr})`;
      }
      const child = emitNode(fresh("n"), bucket);
      return `${child}(${extraArgs ? extraArgs + ", " : ""}r)`;
    });
    out.push(`def ${goName}(${extraParams ? extraParams + ", " : ""}+c: U32, +r: String) -> ${retTy}:\n  ${callBody}\n`);
    out.push(
      `def ${fnName}(${extraParams ? extraParams + ", " : ""}+s: String) -> ${retTy}:\n` +
      `  match s:\n` +
      `    case SNil{}: ${nilExpr}\n` +
      `    case SCon{Chr{c}, r}: ${goName}(${extraArgs ? extraArgs + ", " : ""}c, r)\n`,
    );
    return fnName;
  }

  return emitNode(prefix, entries);
}

// ===========================================================================
// 5. Crate table + LawsCore.bend generation
// ===========================================================================

interface TypeEntry {
  readonly code: string;
  readonly antt: string;
  readonly bend: string;
  readonly el: string;
  readonly realEl: string;
  readonly kind: "builtin" | "string" | "kernel" | "laws_adt" | "proof_record" | "list" | "maybe" | "pair";
  readonly elem?: string;
  readonly rec?: ProofRecordInfo;
}

interface FuncEntry {
  readonly antt: string;
  readonly field: string;
  readonly args: readonly string[];
  readonly ret: string;
  readonly bendKey: string;
  readonly realExpr: string;
  readonly usesPr: boolean;
}

interface LawPair {
  readonly name: string;
  readonly rt: RtLaw;
  readonly rtLength: number;
  readonly module: boolean;
  readonly bend: BendLaw;
  readonly bendFull: string;
}

function termHasPlusOne(t: Tree): boolean {
  switch (t.k) {
    case "Op": return (t.o === "+" && t.y.k === "Nu" && t.y.s === "1") || termHasPlusOne(t.x) || termHasPlusOne(t.y);
    case "Ap": return termHasPlusOne(t.f) || termHasPlusOne(t.x);
    case "Pa": return termHasPlusOne(t.t);
    default: return false;
  }
}

function rtHasPlusOne(t: RtBody | RtClaim): boolean {
  switch (t.tag) {
    case "CEq": case "CNe": return termHasPlusOne(t.l) || termHasPlusOne(t.r);
    case "COr": return rtHasPlusOne(t.a) || rtHasPlusOne(t.b);
    case "CPa": return rtHasPlusOne(t.c);
    case "LClaim": return rtHasPlusOne(t.c);
    case "LFor": return rtHasPlusOne(t.rest);
    case "LCond": return rtHasPlusOne(t.c) || rtHasPlusOne(t.rest);
  }
}

function bendHasSucc(b: BendLaw | BLaw | BProp | BT): boolean {
  if ("body" in b) return bendHasSucc(b.body);
  switch (b.tag) {
    case "BSucc": return true;
    case "BCons": return bendHasSucc(b.h) || bendHasSucc(b.t);
    case "BCon": return bendHasSucc(b.args);
    case "BCall": return bendHasSucc(b.args);
    case "BList": return bendHasSucc(b.items);
    case "BTOne": return bendHasSucc(b.x);
    case "BTMore": return bendHasSucc(b.x) || bendHasSucc(b.rest);
    case "BVar": case "BNat": case "BStr": case "BTNil": return false;
    case "BPEq": case "BPNe": return bendHasSucc(b.l) || bendHasSucc(b.r);
    case "BPAnd": case "BPOrBar": case "BPOrCall": return bendHasSucc(b.a) || bendHasSucc(b.b);
    case "BPPred": return bendHasSucc(b.args);
    case "BLawEnd": return bendHasSucc(b.prop);
    case "BLawForVal": return bendHasSucc(b.rest);
    case "BLawForProp": return bendHasSucc(b.prop) || bendHasSucc(b.rest);
  }
}

function buildLawsCoreSource(
  source: Source,
  catalog: Catalog,
  spec: Specs,
  specText: string,
  manifestDefs: ReadonlyMap<string, string>,
  lawsText: string,
  kernelAlias: string,
  lawPairs: readonly LawPair[],
  files: readonly string[],
  erasedAdts: ReadonlyMap<string, string[][]>,
): {
  source: string;
  used: string[];
  lawTexts: Map<string, string>;
  limitHelpers: readonly { readonly name: string; readonly clauses: number }[];
} {
  const { helperDefs, preds, proofRecords } = extractLawsHelpers(lawsText);
  const kernelPrefix = `${kernelAlias}.`;
  const stripKernel = (s: string) => (s.startsWith(kernelPrefix) ? s.slice(kernelPrefix.length) : s);
  const toKernelRe = new RegExp(`(?<![\\w.])${kernelAlias}\\.`, "g");
  const toK = (s: string) => (kernelAlias === "K" ? s : s.replace(toKernelRe, "K."));
  const fromK = (s: string) => (kernelAlias === "K" ? s : s.replace(/(?<![\w.])K\./g, kernelPrefix));

  // Find every AnTT name and type referenced across the laws to check.
  const usedRtRefs = new Set<string>();
  const usedRtTypes = new Set<string>();
  for (const p of lawPairs) collectRtNames(p.rt.body, usedRtRefs, usedRtTypes);

  const stripSpecs = (s: string) => (s.startsWith("specs.") ? s.slice(6) : s);
  const qualifiedRefs = new Set([...usedRtRefs].filter((s) => s.startsWith("specs.")));
  const qualifiedTypes = new Set([...usedRtTypes].filter((s) => s.startsWith("specs.")));
  const usedNames = new Set([...usedRtRefs, ...usedRtTypes].map(stripSpecs));
  // The law in Bend has to keep its meaning if the statement of Rattle names something else.
  const kernelCtorRe = new RegExp(`(?<![\\w.])${kernelAlias}\\.(\\w+)\\{`, "g");
  for (const { bendFull } of lawPairs) {
    const called = new Set([...bendFull.matchAll(/([A-Za-z][\w.]*)\(/g)].map((m) => stripKernel(m[1]!)));
    for (const [antt, bend] of manifestDefs) if (called.has(bend)) usedNames.add(antt);
    for (const [, name] of bendFull.matchAll(kernelCtorRe)) {
      for (const [tname, ctors] of spec.data) {
        for (const c of ctors.keys()) {
          if (c === name || c === `Mk${name}` || catalog.ctorBendName(tname, c) === name) usedNames.add(c);
        }
      }
    }
  }
  const { tplCalls, annotations } = collectBendUses(lawPairs.map((p) => p.bend), source.kernelAlias ?? "");

  // Keep the original spelling for the exact printer, but look up the
  // quantity Bend assigned to List<T>, +List<T> and explicit forms alike.
  const spellings = new Map<string, string>();
  for (const ty of annotations) {
    if (/^\+?(List|Maybe)</.test(ty)) spellings.set(ty, source.normalize(toK(ty), []));
  }

  // Collect all AnTT types needed.
  const neededTypes = new Set<string>(["ℕ", "Bool"]);
  const addType = (t: string) => {
    if (neededTypes.has(t)) return;
    neededTypes.add(t);
    const ctors = spec.data.get(t);
    if (ctors) for (const fs of ctors.values()) for (const f of fs) addType(f);
  };
  for (const name of usedNames) {
    if (spec.data.has(name)) addType(name);
    const def = spec.defs.get(name);
    if (def) for (const t of def.types) addType(t);
    for (const [tname, ctors] of spec.data) {
      const fs = ctors.get(name);
      if (fs) { addType(tname); for (const f of fs) addType(f); }
    }
  }

  // Classify Bend ADTs from the real loaded book.
  const kernelAdts = new Map<string, string[]>();
  const lawsAdts = new Map<string, string[]>();
  for (const [key, decl] of Object.entries(source.book.tlds)) {
    if (decl.$ !== "ADT") continue;
    if (key.startsWith("K:")) kernelAdts.set(key.slice(2), decl.c.map((c) => c.k.slice(2)));
    else if (key.startsWith("L:")) lawsAdts.set(key.slice(2), decl.c.map((c) => c.k.slice(2)));
  }

  // AnTT drops container quantities. Take them from what this batch uses in
  // Bend: function signatures, law annotations and record fields.
  const batchTypes = [...signatureTypes(catalog, usedNames), ...[...annotations].map((t) => spellings.get(t) ?? toK(t))];
  for (const [ns, adts] of [["K", kernelAdts], ["L", lawsAdts]] as const) {
    for (const tname of neededTypes) {
      const bendAdt = catalog.adtBend.get(tname) ?? tname;
      const decl = adts.has(bendAdt) ? source.book.tlds[`${ns}:${bendAdt}`] : undefined;
      if (decl?.$ !== "ADT" || decl.n) continue;
      for (const c of decl.c) for (const p of source.signature(c.T).params) if (live(p)) batchTypes.push(p.type);
    }
  }
  for (const ty of batchTypes) {
    if (/\b(Char|U32)\b/.test(ty)) fallback(`the law core reads ℕ as Nat, not ${ty}`);
  }
  const containers = containerTypes(catalog, batchTypes);

  const usedCodes = new Set(["Bad", "Num", "Boo"]);
  const makeCode = (name: string) => {
    let cand = "T_" + name.replace(/[^A-Za-z0-9]/g, "");
    while (usedCodes.has(cand)) cand += "_";
    usedCodes.add(cand);
    return cand;
  };

  const tyByAntt = new Map<string, string>([["ℕ", "Num"], ["Bool", "Boo"]]);
  const types = new Map<string, TypeEntry>([
    ["Num", { code: "Num", antt: "ℕ", bend: "Nat", el: "Nat", realEl: "Nat", kind: "builtin" }],
    ["Boo", { code: "Boo", antt: "Bool", bend: "Bool", el: "Bool", realEl: "Bool", kind: "builtin" }],
  ]);
  let textCode: string | undefined;
  const listTypes: { code: string; elem: string; nilC: string; conC: string }[] = [];
  const maybeTypes: { code: string; elem: string; noneC: string; someC: string }[] = [];

  // Pass 1: Text, kernel ADTs, proof records, plain L: ADTs
  for (const tname of [...neededTypes].sort()) {
    if (tyByAntt.has(tname)) continue;
    const ctors = spec.data.get(tname);
    if (!ctors) fallback(`unknown AnTT type ${tname}`);
    const ctorNames = [...ctors.keys()];
    const bendAdt = catalog.adtBend.get(tname) ?? tname;
    if (tname === "Text" && ctorNames.length === 2 && ctors.has("SNil") && ctors.has("SCon")) {
      const code = "Txt";
      usedCodes.add(code);
      tyByAntt.set(tname, code);
      types.set(code, { code, antt: tname, bend: "String", el: "String", realEl: "String", kind: "string" });
      textCode = code;
    } else if (proofRecords.has(tname) && (!kernelAdts.has(bendAdt) || annotations.has(tname))) {
      const code = makeCode(tname);
      tyByAntt.set(tname, code);
      types.set(code, {
        code, antt: tname, bend: tname, el: `Ops_${tname}(ops)`, realEl: `L.${tname}`,
        kind: "proof_record", rec: proofRecords.get(tname)!,
      });
    } else if (lawsAdts.has(bendAdt) && (annotations.has(bendAdt) || !kernelAdts.has(bendAdt))) {
      const registered = catalog.byTarget.get(tname);
      if (registered && registered !== `L.${bendAdt}`) reject(`conflicting types for ${tname}: ${registered} and L.${bendAdt}`);
      const code = makeCode(tname);
      tyByAntt.set(tname, code);
      types.set(code, { code, antt: tname, bend: bendAdt, el: `L.${bendAdt}`, realEl: `L.${bendAdt}`, kind: "laws_adt" });
    } else if (kernelAdts.has(bendAdt)) {
      const code = makeCode(tname);
      tyByAntt.set(tname, code);
      types.set(code, { code, antt: tname, bend: `${kernelPrefix}${bendAdt}`, el: `K.${bendAdt}`, realEl: `K.${bendAdt}`, kind: "kernel" });
    }
  }

  // Pass 2: List*, Maybe*, Pair* (iterate until fixed point)
  const container = (name: string, kind: string, elem: string) => {
    const ty = containers.get(name);
    if (!ty || !ty.startsWith(`${kind}<`) || args(ty)[1] !== elem) fallback(`no Bend type for ${name}`);
    return ty;
  };
  for (let progress = true; progress;) {
    progress = false;
    for (const tname of [...neededTypes].sort()) {
      if (tyByAntt.has(tname)) continue;
      const ctors = spec.data.get(tname)!;
      const entries = [...ctors.entries()];
      const nilC = entries.filter(([, fs]) => fs.length === 0);
      const conC = entries.filter(([, fs]) => fs.length === 2 && fs[1] === tname);
      const someC = entries.filter(([, fs]) => fs.length === 1);
      if (entries.length === 2 && nilC.length === 1 && conC.length === 1) {
        const elemCode = tyByAntt.get(conC[0]![1][0]!);
        if (!elemCode) continue;
        const el = container(tname, "List", types.get(elemCode)!.el);
        const code = makeCode(tname);
        tyByAntt.set(tname, code);
        types.set(code, {
          code, antt: tname, bend: fromK(el), el, realEl: el, kind: "list", elem: elemCode,
        });
        listTypes.push({ code, elem: elemCode, nilC: nilC[0]![0], conC: conC[0]![0] });
        progress = true;
      } else if (entries.length === 2 && nilC.length === 1 && someC.length === 1) {
        const elemCode = tyByAntt.get(someC[0]![1][0]!);
        if (!elemCode) continue;
        const el = container(tname, "Maybe", types.get(elemCode)!.el);
        const code = makeCode(tname);
        tyByAntt.set(tname, code);
        types.set(code, {
          code, antt: tname, bend: fromK(el), el, realEl: el, kind: "maybe", elem: elemCode,
        });
        maybeTypes.push({ code, elem: elemCode, noneC: nilC[0]![0], someC: someC[0]![0] });
        progress = true;
      } else if (entries.length === 1 && entries[0]![0].startsWith("Tuple") && entries[0]![1].length === 2) {
        const c0 = tyByAntt.get(entries[0]![1][0]!);
        const c1 = tyByAntt.get(entries[0]![1][1]!);
        if (!c0 || !c1) continue;
        const b0 = types.get(c0)!.bend;
        const b1 = types.get(c1)!.bend;
        const e0 = types.get(c0)!.el;
        const e1 = types.get(c1)!.el;
        spellings.set(`${b0} & ${b1}`, `Pair(${e0}, ${e1})`);
        const code = makeCode(tname);
        tyByAntt.set(tname, code);
        types.set(code, {
          code, antt: tname, bend: `Pair(${b0}, ${b1})`, el: `Pair(${e0}, ${e1})`,
          realEl: `Pair(${e0}, ${e1})`, kind: "pair",
        });
        progress = true;
      }
    }
  }
  for (const tname of neededTypes) {
    if (!tyByAntt.has(tname)) fallback(`unsupported ADT ${tname}`);
  }
  if (listTypes.length > 1) fallback("multiple List types in laws");
  if (maybeTypes.length > 1) fallback("multiple Maybe types in laws");

  // Constructors table
  const ctrs = new Map<string, { bname: string; args: string[]; ret: string; kind: "plain" | "scon" | "proof_record" }>([
    ["true", { bname: "True", args: [], ret: "Boo", kind: "plain" }],
    ["false", { bname: "False", args: [], ret: "Boo", kind: "plain" }],
  ]);
  const bendCtrs = new Map<string, { bname: string; args: string[]; ret: string }>([
    ["True", { bname: "True", args: [], ret: "Boo" }],
    ["False", { bname: "False", args: [], ret: "Boo" }],
  ]);
  // A reserved constructor (e.g. Send) can receive Mk even if it does
  // not share its type's name. As in the ADT folds below, require the
  // original constructor to exist. Never strip a real Mk prefix blindly.
  const sourceCtor = (type: string, tag: string, names: readonly string[]): string => {
    const mapped = catalog.ctorBendName(type, tag);
    if (mapped) return mapped;
    if (names.includes(tag)) return tag;
    const matches = names.filter((n) => tag === 'Mk' + n || tag === 'Own' + n);
    return matches.length === 1 ? matches[0]! : reject(`no unique constructor for ${tag} in ${type}`);
  };
  for (const [tname, code] of tyByAntt) {
    if (tname === "ℕ" || tname === "Bool") continue;
    const info = types.get(code)!;
    const dataCtors = spec.data.get(tname)!;
    for (const [cname, ftypes] of dataCtors) {
      const fcodes = ftypes.map((ft) => tyByAntt.get(ft)!);
      if (info.kind === "string") {
        if (cname === "SNil") {
          ctrs.set(cname, { bname: "SNil", args: [], ret: code, kind: "plain" });
          bendCtrs.set("SNil", { bname: "SNil", args: [], ret: code });
        } else if (cname === "SCon") {
          ctrs.set(cname, { bname: "SCon", args: fcodes, ret: code, kind: "scon" });
        }
      } else if (info.kind === "list") {
        const bname = fcodes.length === 0 ? "Nil" : "Con";
        ctrs.set(cname, { bname, args: fcodes, ret: code, kind: "plain" });
        bendCtrs.set(bname, { bname, args: fcodes, ret: code });
      } else if (info.kind === "maybe") {
        const bname = fcodes.length === 0 ? "None" : "Some";
        ctrs.set(cname, { bname, args: fcodes, ret: code, kind: "plain" });
        bendCtrs.set(bname, { bname, args: fcodes, ret: code });
      } else if (info.kind === "kernel") {
        const bendAdt = catalog.adtBend.get(tname) ?? tname;
        const kadts = kernelAdts.get(bendAdt)!;
        const bname = sourceCtor(tname, cname, kadts);
        const decl = source.book.tlds[`K:${bendAdt}`];
        const ctor = decl?.$ === "ADT" ? decl.c.find((c) => c.k === `K:${bname}`) : undefined;
        // Skip constructors with erased Bend fields not present in AnTT.
        if (ctor && ctor.n !== fcodes.length) continue;
        ctrs.set(cname, { bname: `K.${bname}`, args: fcodes, ret: code, kind: "plain" });
        bendCtrs.set(`${kernelPrefix}${bname}`, { bname: `K.${bname}`, args: fcodes, ret: code });
      } else if (info.kind === "laws_adt") {
        const bendAdt = catalog.adtBend.get(tname) ?? tname;
        const ladts = lawsAdts.get(bendAdt)!;
        const bname = sourceCtor(tname, cname, ladts);
        const decl = source.book.tlds[`L:${bendAdt}`];
        const ctor = decl?.$ === "ADT" ? decl.c.find((c) => c.k === `L:${bname}`) : undefined;
        if (ctor && ctor.n !== fcodes.length) continue;
        ctrs.set(cname, { bname: `L.${bname}`, args: fcodes, ret: code, kind: "plain" });
        bendCtrs.set(bname, { bname: `L.${bname}`, args: fcodes, ret: code });
      } else if (info.kind === "pair") {
        ctrs.set(cname, { bname: "Tuple", args: fcodes, ret: code, kind: "plain" });
        bendCtrs.set("Tuple", { bname: "Tuple", args: fcodes, ret: code });
      } else if (info.kind === "proof_record") {
        ctrs.set(cname, { bname: tname, args: fcodes, ret: code, kind: "proof_record" });
      }
    }
  }

  // Extract lit_* equations from specs/Lib.antt
  const litEqs = new Map<string, string>();
  for (const m of specText.matchAll(/^(lit_\w+) = (.*)$/gm)) litEqs.set(m[1]!, m[2]!.trim());

  // Classify used specs.defs into string literals, law limit helpers, and functions.
  const literals = new Map<string, { valStr: string; rhs: string; tree: Tree }>();
  const funcs = new Map<string, FuncEntry>();
  type CoreLimClause = {
    readonly line: number;
    readonly indent: string;
    readonly lhs: Tree;
    readonly rhs: Tree;
    readonly ctor: string;
    readonly binds: readonly string[];
  };
  type CoreLimHelper = {
    readonly name: string;
    readonly targetAntt: string;
    readonly targetCode: string;
    readonly clauses: readonly CoreLimClause[];
    readonly deps: ReadonlySet<string>;
  };
  const limitHelpersRaw = new Map<string, CoreLimHelper>();
  const unwindRt = (t: Tree): Tree[] => {
    const p = peelPa(t);
    return p.k === "Ap" ? [...unwindRt(p.f), peelPa(p.x)] : [p];
  };
  const specLines = specText.split("\n");
  const parseLimitHelper = (hName: string): CoreLimHelper => {
    const def = spec.defs.get(hName);
    if (!def || def.types.length !== 2 || def.types[1] !== "Bool") {
      fallback(`unsupported law limit helper signature for ${hName}`);
    }
    const targetAntt = def.types[0]!;
    addType(targetAntt);
    const targetCode = tyByAntt.get(targetAntt);
    if (!targetCode) fallback(`unknown target type ${targetAntt} for ${hName}`);
    const re = new RegExp(`^( *)(${hName}\\b[^=]*?) = (.*)$`);
    const clauses: CoreLimClause[] = [];
    const deps = new Set<string>();
    for (const [line, raw] of specLines.entries()) {
      const m = re.exec(raw);
      if (!m) continue;
      const indent = m[1]!;
      const lhs = parseRtTerm(m[2]!);
      const rhs = parseRtTerm(m[3]!);
      if (`${indent}${showRtTerm(lhs)} = ${showRtTerm(rhs)}` !== raw) fallback(`limit equation verbatim mismatch on ${hName}`);
      const lhsParts = unwindRt(lhs);
      if (lhsParts.length !== 2 || lhsParts[0]!.k !== "Nm" || lhsParts[0]!.s !== hName) {
        fallback(`unsupported limit helper clause shape in ${hName}`);
      }
      const patParts = unwindRt(lhsParts[1]!);
      if (!patParts.length || patParts[0]!.k !== "Nm") fallback(`unsupported limit pattern in ${hName}`);
      const ctor = patParts[0]!.s;
      const binds = patParts.slice(1).map((p) => (p.k === "Nm" ? p.s : fallback(`nested limit pattern in ${hName}`)));
      const refs = new Set<string>();
      collectTreeNames(rhs, refs);
      for (const ref of refs) {
        const r = stripSpecs(ref);
        if (r !== hName && isLawLimitHelper(r) && spec.defs.has(r)) deps.add(r);
      }
      clauses.push({ line, indent, lhs, rhs, ctor, binds });
    }
    if (clauses.length !== def.clauses.length || clauses.length === 0) {
      reject(`limit helper ${hName} equations do not match specs/Lib.antt`);
    }
    return { name: hName, targetAntt, targetCode, clauses, deps };
  };
  // A long string continues in another literal, named at its end.
  const litText = (name: string, seen: readonly string[] = []): string => {
    const rhs = litEqs.get(name);
    if (rhs === undefined || seen.includes(name)) fallback(`malformed string literal ${name}`);
    const next = /\blit_\w+\b/.exec(rhs)?.[0];
    const text = [...rhs.matchAll(/\b(\d+)\b/g)].map((m) => String.fromCharCode(Number(m[1]!))).join("");
    return next ? text + litText(next, [...seen, name]) : text;
  };
  const names = [...usedNames].sort();
  for (const anttName of names) {
    const def = spec.defs.get(anttName);
    if (!def) continue;
    if (isLawLimitHelper(anttName)) {
      if (!limitHelpersRaw.has(anttName)) {
        const helper = parseLimitHelper(anttName);
        limitHelpersRaw.set(anttName, helper);
        for (const dep of helper.deps) if (!names.includes(dep)) names.push(dep);
      }
      continue;
    }
    const argTs = def.types.slice(0, -1);
    const retT = def.types[def.types.length - 1]!;
    if (litEqs.has(anttName) && argTs.length === 0 && retT === "Text") {
      const rhs = litEqs.get(anttName)!;
      const next = /\blit_\w+\b/.exec(rhs)?.[0];
      if (next && !names.includes(next)) names.push(next);
      literals.set(anttName, { valStr: litText(anttName), rhs, tree: parseRtTerm(rhs) });
      continue;
    }
    const acodes = argTs.map((t) => tyByAntt.get(t)!);
    const rcode = tyByAntt.get(retT)!;
    const bname = manifestDefs.get(anttName) ?? (helperDefs.has(anttName) ? anttName : undefined);
    if (!bname) fallback(`no Bend mapping for ${anttName}`);
    let bendKey: string;
    let realExpr: string;
    // The compact law grammar cannot supply erased type arguments to a
    // monomorphised helper. Let the typed reader reconstruct the original
    // call (and check it), rather than inventing K.helper.Instance.
    const resolved = catalog.functions.get(anttName);
    if (resolved?.fixed.size && resolved.key.startsWith("L:") && !helperDefs.has(bname)) {
      fallback(`specialised law helper ${bname}`);
    }
    if (helperDefs.has(bname)) {
      bendKey = bname;
      realExpr = `L.${bname}`;
    } else if (bname === "String.eq" || bname === "String.is_empty" || bname in source.engine.base.tlds) {
      bendKey = bname;
      realExpr = bname;
    } else if (bname.includes("~")) {
      const baseName = bname.split("~")[0]!;
      const tpls = tplCalls.get(baseName);
      if (!tpls) fallback(`missing template arguments for ${baseName}`);
      bendKey = baseName + tpls.map((t) => `~${t}`).join("");
      const vs = acodes.map((_, i) => `v${i}`);
      const tplS = tpls.map((t) => `~${t}`).join(", ");
      realExpr = `${vs.join(" => ")} => ${baseName}(${tplS}, ${vs.join(", ")})`;
    } else {
      bendKey = `${kernelPrefix}${bname}`;
      realExpr = `K.${bname}`;
    }
    const usesPr = acodes.some((c) => types.get(c)!.kind === "proof_record") || types.get(rcode)!.kind === "proof_record";
    funcs.set(anttName, { antt: anttName, field: `f_${anttName}`, args: acodes, ret: rcode, bendKey, realExpr, usesPr });
  }

  // Order limit helpers topologically (callee before caller); mutual cycles fall back to the reader.
  const limitHelpers: CoreLimHelper[] = [];
  const limState = new Map<string, 1 | 2>();
  const visitLim = (hName: string) => {
    const st = limState.get(hName);
    if (st === 2) return;
    if (st === 1) fallback(`mutually recursive limit helper ${hName}`);
    limState.set(hName, 1);
    const h = limitHelpersRaw.get(hName)!;
    for (const d of [...h.deps].sort()) visitLim(d);
    limState.set(hName, 2);
    limitHelpers.push(h);
  };
  for (const hName of [...limitHelpersRaw.keys()].sort()) visitLim(hName);
  const limitHelperByName = new Map(limitHelpers.map((h) => [h.name, h]));

  // ---- Emit Bend code ----
  const imports = ["import Base"];
  for (const imp of source.imports) if (imp !== "import Base") imports.push(imp);
  imports.push("import ./bin.bend as B");
  if (limitHelpers.length) imports.push("import ./law_limit_lemmas.bend as LL");
  const [trees, meaning] = core("laws_core.bend").split("# --- What src/laws.rt says ---");

  const out: string[] = [imports.join("\n"), "", core("syntax.bend"), core("contracts.bend").split("# --- An item and the specification ---")[0]!, trees!, ...files, RULE, "# Crate table (abstract Ops, types, and trie-dispatched name lookup).", RULE];

  const etaWrap = (expr: string, n: number) => {
    if (expr.includes("=>")) return expr;
    if (n === 0) return `${expr}()`;
    const vs = Array.from({ length: n }, (_, i) => `v${i}`);
    return `${vs.join(" => ")} => ${expr}(${vs.join(", ")})`;
  };

  type OpsField = { name: string; sig: string; real: string };
  const opsFields: OpsField[] = [];
  for (const [pname, [bname, acodes, rcode]] of Object.entries(ANTT_PRIMS)) {
    const sig = [...acodes.map((a) => types.get(a)!.el), types.get(rcode)!.el].join(" -> ");
    opsFields.push({ name: `p_${pname}`, sig, real: etaWrap(bname, acodes.length) });
  }
  for (const [, [bname, acode, rcode, fname]] of Object.entries(ANTT_OPS)) {
    const sig = `${types.get(acode)!.el} -> ${types.get(acode)!.el} -> ${types.get(rcode)!.el}`;
    opsFields.push({ name: fname, sig, real: etaWrap(bname, 2) });
  }
  const plainFuncs = [...funcs.values()].filter((f) => !f.usesPr);
  const prFuncs = [...funcs.values()].filter((f) => f.usesPr);
  for (const f of plainFuncs) {
    const sig = [...f.args.map((a) => types.get(a)!.el), types.get(f.ret)!.el].join(" -> ");
    opsFields.push({ name: f.field, sig, real: etaWrap(f.realExpr, f.args.length) });
  }

  // Proof-carrying records
  type PrHelper = {
    predName: string;
    predArg: string;
    pvar: string;
    pty: string;
    usedFields: string[];
    rec: ProofRecordInfo;
  };
  const prHelpers = new Map<string, PrHelper>();
  const sigByField = new Map(opsFields.map((f) => [f.name, f.sig]));
  const realByField = new Map(opsFields.map((f) => [f.name, f.real]));
  for (const [tname, rec] of proofRecords) {
    if (!tyByAntt.has(tname)) continue;
    const [eName, eTy] = rec.erased;
    const pm = /^(\w+)\((.*)\)$/.exec(eTy);
    if (!pm) fallback(`unsupported proof-record invariant ${eTy}`);
    const predName = pm[1]!;
    const predArg = toK(pm[2]!);
    const pred = preds.get(predName);
    if (!pred || pred.params.length !== 1) fallback(`unsupported predicate ${predName}`);
    const [pvar, rawPty] = pred.params[0]!;
    const pty = toK(rawPty);
    const callMap = new Map<string, string>([
      ["Nat.is_le", "p_leb"], ["Nat.is_lt", "p_ltb"], ["Nat.is_eq", "p_eqb"], ["Bool.not", "p_not"],
      ...plainFuncs.map((f): [string, string] => [f.bendKey, f.field]),
    ]);
    const usedFields: string[] = [];
    const opsPredBody = toK(pred.body.replace(/([A-Za-z_][A-Za-z0-9_.]*)\(/g, (m, fn: string) => {
      const fld = callMap.get(fn);
      if (!fld) return m;
      if (!usedFields.includes(fld)) usedFields.push(fld);
      return `${fld}(`;
    }));
    const mkParams = [...usedFields.map((fld) => `-${fld}: ${sigByField.get(fld)!}`), `-${pvar}: ${pty}`].join(", ");
    out.push(`def mk_${predName}(${mkParams}) -> Type:\n  ${opsPredBody}\n`);
    const liveS = rec.live.map(([fn, ft]) => `${fn}: ${toK(ft)}`).join(", ");
    out.push(`type P_${tname}<-P: @-${pvar}: ${pty} -> Type> is Data:\n  P_${tname}{${liveS}, -${eName}: P(${predArg})}\n`);
    const realPredApp = `mk_${predName}(${usedFields.map((fld) => `(${realByField.get(fld)!})`).join(", ")})`;
    const lvNames = rec.live.map(([fn]) => fn).join(", ");
    out.push(`def of_P_${tname}(b: P_${tname}<${realPredApp}>) -> L.${tname}:\n  match b:\n    case P_${tname}{${lvNames}, r}: L.${rec.ctr}{${lvNames}, r}\n`);
    prHelpers.set(tname, { predName, predArg, pvar, pty, usedFields, rec });
  }

  const prElForOps = (code: string) => {
    const info = types.get(code)!;
    if (info.kind === "proof_record") {
      const h = prHelpers.get(info.antt)!;
      return `P_${info.antt}<mk_${h.predName}(${h.usedFields.join(", ")})>`;
    }
    return info.el;
  };
  for (const f of prFuncs) {
    const sig = [...f.args.map(prElForOps), prElForOps(f.ret)].join(" -> ");
    const vnames = f.args.map((_, i) => `v${i}`);
    const callArgs = vnames.map((v, i) => {
      const aInfo = types.get(f.args[i]!)!;
      return aInfo.kind === "proof_record" ? `of_P_${aInfo.antt}(${v})` : v;
    });
    const real = vnames.length
      ? `${vnames.join(" => ")} => ${f.realExpr}(${callArgs.join(", ")})`
      : `${f.realExpr}()`;
    opsFields.push({ name: f.field, sig, real });
  }

  // Group Ops into 2 levels when > 12 fields (and no proof records or predicates).
  const grouped = opsFields.length > 12 && prHelpers.size === 0 && preds.size === 0;
  const groups: OpsField[][] = [];
  const fieldLoc = new Map<string, { g: number; idx: number }>();
  if (grouped) {
    const G = 8;
    for (let i = 0; i < opsFields.length; i += G) {
      const gIdx = groups.length;
      const chunk = opsFields.slice(i, i + G);
      groups.push(chunk);
      chunk.forEach((f, idx) => fieldLoc.set(f.name, { g: gIdx, idx }));
    }
    for (let g = 0; g < groups.length; g++) {
      out.push(`type OpsG${g} is Data:\n  OpsG${g}{\n${groups[g]!.map((f) => `    -${f.name}: ${f.sig}`).join(",\n")}\n  }\n`);
    }
    out.push(`type Ops is Data:\n  Ops{${groups.map((_, g) => `g${g}: OpsG${g}`).join(", ")}}\n`);
    out.push(
      `def real_ops() -> Ops:\n  Ops{\n` +
      groups.map((chunk, g) => `    OpsG${g}{${chunk.map((f) => f.real).join(", ")}}`).join(",\n") +
      `\n  }\n`,
    );
  } else {
    out.push(`type Ops is Data:\n  Ops{\n${opsFields.map((f) => `    -${f.name}: ${f.sig}`).join(",\n")}\n  }\n`);
    out.push(`def real_ops() -> Ops:\n  Ops{\n${opsFields.map((f) => `    ${f.real}`).join(",\n")}\n  }\n`);
  }

  const flatPat = (wanted: Record<string, string>) =>
    `Ops{${opsFields.map((f) => wanted[f.name] ?? "_").join(", ")}}`;

  for (const [tname, h] of prHelpers) {
    const pat = flatPat(Object.fromEntries(h.usedFields.map((fld) => [fld, fld])));
    out.push(`def Ops_${h.predName}(ops: Ops, -${h.pvar}: ${h.pty}) -> Type:\n  match ops:\n    case ${pat}: mk_${h.predName}(${h.usedFields.join(", ")}, ${h.pvar})\n`);
    out.push(`def Ops_${tname}(ops: Ops) -> Data:\n  match ops:\n    case ${pat}: P_${tname}<mk_${h.predName}(${h.usedFields.join(", ")})>\n`);
  }

  if (grouped) {
    const { g, idx } = fieldLoc.get("o_add")!;
    const gPat = `OpsG${g}{${groups[g]!.map((_, i) => (i === idx ? "add" : "_")).join(", ")}}`;
    const oPat = `Ops{${groups.map((_, i) => (i === g ? "gg" : "_")).join(", ")}}`;
    out.push(`def AddOne_g(gg: OpsG${g}) -> Type:\n  match gg:\n    case ${gPat}: @-n: Nat -> {add(n, 1n) == 1n+n : Nat}\n`);
    out.push(`def AddOne(ops: Ops) -> Type:\n  match ops:\n    case ${oPat}: AddOne_g(gg)\n`);
  } else {
    out.push(`def AddOne(ops: Ops) -> Type:\n  match ops:\n    case ${flatPat({ o_add: "add" })}: @-n: Nat -> {add(n, 1n) == 1n+n : Nat}\n`);
  }

  // Ty, El, is_bad, bad, mk_num, bend_succ
  const codes = [...types.keys()];
  out.push(`type Ty is Data:\n  Bad{}\n${codes.map((c) => `  ${c}{}`).join("\n")}\n`);
  out.push(`def El(ops: Ops, t: Ty) -> Type:\n  match t:\n    case Bad{}: Unit\n${codes.map((c) => `    case ${c}{}: ${types.get(c)!.el}`).join("\n")}\n`);
  out.push(`def is_bad(t: Ty) -> Bool:\n  match t:\n    case Bad{}: True{}\n    case _: False{}\n`);
  out.push(`def ty_name(t: Ty) -> String:\n  match t:\n    case Bad{}: ""\n${codes.map((c) => `    case ${c}{}: ${quote(types.get(c)!.antt)}`).join("\n")}\n`);
  const prCodes = codes.filter((c) => types.get(c)!.kind === "proof_record");
  out.push(
    prCodes.length
      ? `def is_pr(t: Ty) -> Bool:\n  match t:\n${prCodes.map((c) => `    case ${c}{}: True{}`).join("\n")}\n    case _: False{}\n`
      : `def is_pr(t: Ty) -> Bool:\n  False{}\n`,
  );
  out.push(`def bad(-ops: Ops) -> Val<Ty, El(ops)>:\n  Val{Bad{}, Unit{}}\n`);
  out.push(`def mk_num(-ops: Ops, n: Nat) -> Val<Ty, El(ops)>:\n  Val{Num{}, n}\n`);
  out.push(`def bend_succ(-ops: Ops, v: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:\n  match v:\n    case Val{Num{}, n}: Val{Num{}, 1n+n}\n    case _: bad(ops)\n`);

  // rt_type_of / bend_type_of (via trie)
  const rtTyEntries: [string, string][] = [];
  for (const c of codes) {
    const antt = types.get(c)!.antt;
    rtTyEntries.push([antt, `${c}{}`]);
    if (qualifiedTypes.has(`specs.${antt}`)) rtTyEntries.push([`specs.${antt}`, `${c}{}`]);
  }
  emitTrieDispatch(out, "rt_type_of", "Ty", "", "", "Bad{}", rtTyEntries);
  const byCanonical = new Map([...types.values()].map((t) => [t.el, `${t.code}{}`]));
  const bendTypes = new Map([...types.values()].map((t) => [t.bend, `${t.code}{}`]));
  for (const [spelling, canonical] of spellings) {
    const code = byCanonical.get(canonical) ?? bendTypes.get(canonical);
    if (code) bendTypes.set(spelling, code);
  }
  emitTrieDispatch(out, "bend_type_of", "Ty", "", "", "Bad{}", [...bendTypes]);

  // same_val, diff_val, same_val_at, diff_val_at (returning bad_prop(loose) on Bad{} or mismatched tag)
  for (const [mode, opSym] of [["same", "=="], ["diff", "!="]] as const) {
    for (const c of codes) {
      const el = types.get(c)!.el;
      out.push(`def ${mode}_${c}(-ops: Ops, loose: Bool, -x: ${el}, v: Val<Ty, El(ops)>) -> Type:\n  match v:\n    case Val{${c}{}, y}: {x ${opSym} y : ${el}}\n    case _: bad_prop(loose)\n`);
    }
    out.push(
      `def ${mode}_val(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:\n  match u:\n` +
      codes.map((c) => `    case Val{${c}{}, x}: ${mode}_${c}(ops, loose, x, v)`).join("\n") +
      `\n    case _: bad_prop(loose)\n`,
    );
    for (const c of codes) {
      out.push(`def ${mode}_at_${c}(-ops: Ops, loose: Bool, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:\n  match u:\n    case Val{${c}{}, x}: ${mode}_${c}(ops, loose, x, v)\n    case _: bad_prop(loose)\n`);
    }
    out.push(
      `def ${mode}_val_at(-ops: Ops, loose: Bool, ty: Ty, u: Val<Ty, El(ops)>, v: Val<Ty, El(ops)>) -> Type:\n  match ty:\n` +
      codes.map((c) => `    case ${c}{}: ${mode}_at_${c}(ops, loose, u, v)`).join("\n") +
      `\n    case Bad{}: bad_prop(loose)\n`,
    );
  }

  // Constructors, literals, functions
  const listPat = (acodes: readonly string[]) => {
    let pat = "Nil{}";
    for (let i = acodes.length - 1; i >= 0; i--) pat = `Con{Val{${acodes[i]!}{}, a${i}}, ${pat}}`;
    return pat;
  };
  const fieldsS = (n: number) => Array.from({ length: n }, (_, i) => `a${i}`).join(", ");

  const rtEntries: [string, string][] = [];
  const bendCtrEntries: [string, string][] = [];
  const bendCallEntries: [string, string][] = [];

  const addRtEntry = (antt: string, hname: string) => {
    rtEntries.push([antt, `${hname}(ops, xs)`]);
    if (qualifiedRefs.has(`specs.${antt}`)) rtEntries.push([`specs.${antt}`, `${hname}(ops, xs)`]);
  };

  for (const [anttC, c] of ctrs) {
    if (c.kind === "proof_record") continue;
    const hname = `c_${anttC}`;
    const body = c.kind === "scon"
      ? `Val{${c.ret}{}, SCon{Char.from_u32(U32.from_nat(a0)), a1}}`
      : `Val{${c.ret}{}, ${c.bname}{${fieldsS(c.args.length)}}}`;
    out.push(`def ${hname}(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:\n  match xs:\n    case ${listPat(c.args)}: ${body}\n    case _: bad(ops)\n`);
    addRtEntry(anttC, hname);
  }

  for (const [litName, { valStr }] of literals) {
    const hname = `l_${litName}`;
    out.push(`def ${hname}(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:\n  match xs:\n    case Nil{}: Val{${textCode!}{}, ${quote(valStr)}}\n    case _: bad(ops)\n`);
    addRtEntry(litName, hname);
  }

  for (const [bendC, c] of bendCtrs) {
    const hname = `bc_${bendC.replace(/\W/g, "_")}`;
    out.push(`def ${hname}(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:\n  match xs:\n    case ${listPat(c.args)}: Val{${c.ret}{}, ${c.bname}{${fieldsS(c.args.length)}}}\n    case _: bad(ops)\n`);
    bendCtrEntries.push([bendC, `${hname}(ops, xs)`]);
  }

  const emitOpsFn = (hname: string, fld: string, acodes: readonly string[], rcode: string, swap = false) => {
    const callExpr = acodes.length === 0 ? "fn" : swap ? "fn(a1, a0)" : `fn(${fieldsS(acodes.length)})`;
    if (grouped) {
      const { g, idx } = fieldLoc.get(fld)!;
      const gPat = `OpsG${g}{${groups[g]!.map((_, i) => (i === idx ? "fn" : "_")).join(", ")}}`;
      const oPat = `Ops{${groups.map((_, i) => (i === g ? "gg" : "_")).join(", ")}}`;
      out.push(
        `def ${hname}_g(-ops: Ops, gg: OpsG${g}, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:\n` +
        `  match gg xs:\n` +
        `    case ${gPat} ${listPat(acodes)}: Val{${rcode}{}, ${callExpr}}\n` +
        `    case _ _: bad(ops)\n`,
      );
      out.push(
        `def ${hname}(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:\n` +
        `  match ops:\n` +
        `    case ${oPat}: ${hname}_g(ops, gg, xs)\n`,
      );
    } else {
      out.push(
        `def ${hname}(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:\n` +
        `  match ops xs:\n` +
        `    case ${flatPat({ [fld]: "fn" })} ${listPat(acodes)}: Val{${rcode}{}, ${callExpr}}\n` +
        `    case _ _: bad(ops)\n`,
      );
    }
  };

  for (const [pname, [bname, acodes, rcode]] of Object.entries(ANTT_PRIMS)) {
    const hname = `p_${pname}`;
    emitOpsFn(hname, `p_${pname}`, acodes, rcode);
    addRtEntry(pname, hname);
    bendCallEntries.push([bname, `${hname}(ops, xs)`]);
  }
  emitOpsFn("p_geb", "p_leb", ["Num", "Num"], "Boo", true);
  bendCallEntries.push(["Nat.is_ge", "p_geb(ops, xs)"]);
  emitOpsFn("p_gtb", "p_ltb", ["Num", "Num"], "Boo", true);
  bendCallEntries.push(["Nat.is_gt", "p_gtb(ops, xs)"]);

  for (const [, [bname, acode, rcode, fld]] of Object.entries(ANTT_OPS)) {
    const hname = `opfn_${fld}`;
    emitOpsFn(hname, fld, [acode, acode], rcode);
    bendCallEntries.push([bname, `${hname}(ops, xs)`]);
  }

  for (const f of funcs.values()) {
    const hname = `fn_${f.antt}`;
    emitOpsFn(hname, f.field, f.args, f.ret);
    addRtEntry(f.antt, hname);
    bendCallEntries.push([f.bendKey, `${hname}(ops, xs)`]);
  }

  // name_val via trie
  emitTrieDispatch(
    out, "name_val_t", "Val<Ty, El(ops)>",
    "+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>", "ops, xs", "bad(ops)", rtEntries,
  );
  out.push(`def name_val(+ops: Ops, +s: String, +xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:\n  name_val_t(ops, xs, s)\n`);

  // call_name (CPS for proof records)
  const prCtrs = [...ctrs.entries()].filter(([, c]) => c.kind === "proof_record");
  if (!prCtrs.length) {
    out.push(`def call_name(+ops: Ops, +s: String, +xs: List<&2, Val<Ty, El(ops)>>, k: Val<Ty, El(ops)> -> Type) -> Type:\n  k(name_val(ops, s, xs))\n`);
  } else {
    if (prCtrs.length > 1) fallback("multiple proof records in laws");
    const [anttC, c] = prCtrs[0]!;
    const tname = c.bname;
    const h = prHelpers.get(tname)!;
    const pat = flatPat(Object.fromEntries(h.usedFields.map((fld) => [fld, fld])));
    const liveNames = h.rec.live.map(([fn]) => fn);
    let lpat = "Nil{}";
    for (let i = c.args.length - 1; i >= 0; i--) lpat = `Con{Val{${c.args[i]!}{}, ${liveNames[i]!}}, ${lpat}}`;
    const predExpr = `mk_${h.predName}(${h.usedFields.join(", ")}, ${h.predArg})`;
    out.push(
      `def mk_${anttC}(ops: Ops, xs: List<&2, Val<Ty, El(ops)>>, k: Val<Ty, El(ops)> -> Type) -> Type:\n` +
      `  match ops xs:\n` +
      `    case ${pat} ${lpat}:\n` +
      `      epair(${predExpr}, @-real: ${predExpr} -> k(Val{${c.ret}{}, P_${tname}{${liveNames.join(", ")}, real}}))\n` +
      `    case _ _: k(bad(ops))\n`,
    );
    out.push(
      `def call_name_go(hit: Bool, +ops: Ops, +s: String, +xs: List<&2, Val<Ty, El(ops)>>, k: Val<Ty, El(ops)> -> Type) -> Type:\n` +
      `  match hit:\n` +
      `    case True{}: mk_${anttC}(ops, xs, k)\n` +
      `    case False{}: k(name_val(ops, s, xs))\n`,
    );
    const hitCond = qualifiedRefs.has(`specs.${anttC}`)
      ? `Bool.or(String.eq(s, ${quote(anttC)}), String.eq(s, ${quote(`specs.${anttC}`)}))`
      : `String.eq(s, ${quote(anttC)})`;
    out.push(
      `def call_name(+ops: Ops, +s: String, +xs: List<&2, Val<Ty, El(ops)>>, k: Val<Ty, El(ops)> -> Type) -> Type:\n` +
      `  call_name_go(${hitCond}, ops, s, xs, k)\n`,
    );
  }

  // op_val
  for (const [, [, acode, rcode, fld]] of Object.entries(ANTT_OPS)) {
    if (grouped) {
      const { g, idx } = fieldLoc.get(fld)!;
      const gPat = `OpsG${g}{${groups[g]!.map((_, i) => (i === idx ? "fn" : "_")).join(", ")}}`;
      const oPat = `Ops{${groups.map((_, i) => (i === g ? "gg" : "_")).join(", ")}}`;
      out.push(
        `def do_${fld}_g(-ops: Ops, gg: OpsG${g}, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:\n` +
        `  match gg x y:\n` +
        `    case ${gPat} Val{${acode}{}, a0} Val{${acode}{}, a1}: Val{${rcode}{}, fn(a0, a1)}\n` +
        `    case _ _ _: bad(ops)\n`,
      );
      out.push(
        `def do_${fld}(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:\n` +
        `  match ops:\n` +
        `    case ${oPat}: do_${fld}_g(ops, gg, x, y)\n`,
      );
    } else {
      out.push(
        `def do_${fld}(ops: Ops, x: Val<Ty, El(ops)>, y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:\n` +
        `  match ops x y:\n` +
        `    case ${flatPat({ [fld]: "fn" })} Val{${acode}{}, a0} Val{${acode}{}, a1}: Val{${rcode}{}, fn(a0, a1)}\n` +
        `    case _ _ _: bad(ops)\n`,
      );
    }
  }
  let opChain = "bad(ops)";
  for (const [sign, [, , , fld]] of Object.entries(ANTT_OPS).reverse()) {
    opChain = `Bool.pick(Val<Ty, El(ops)>, String.eq(o, ${quote(sign)}), do_${fld}(ops, x, y), ${opChain})`;
  }
  out.push(`def op_val(+ops: Ops, +o: String, +x: Val<Ty, El(ops)>, +y: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:\n  ${opChain}\n`);

  // Bend helpers: bend_str, bend_cons, bend_list, bend_ctr, bend_call, bend_pred
  out.push(textCode
    ? `def bend_str(-ops: Ops, s: String) -> Val<Ty, El(ops)>:\n  Val{${textCode}{}, s}\n`
    : `def bend_str(-ops: Ops, s: String) -> Val<Ty, El(ops)>:\n  bad(ops)\n`);

  if (listTypes.length) {
    const { code: lc, elem: ec } = listTypes[0]!;
    out.push(
      `def bend_cons(-ops: Ops, h: Val<Ty, El(ops)>, tl: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:\n` +
      `  match h tl:\n` +
      `    case Val{${ec}{}, x} Val{${lc}{}, xs}: Val{${lc}{}, Con{x, xs}}\n` +
      `    case _ _: bad(ops)\n`,
    );
    out.push(
      `def bend_list(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:\n` +
      `  match xs:\n` +
      `    case Nil{}: Val{${lc}{}, Nil{}}\n` +
      `    case Con{h, r}: bend_cons(ops, h, bend_list(ops, r))\n`,
    );
  } else {
    out.push(`def bend_cons(-ops: Ops, h: Val<Ty, El(ops)>, tl: Val<Ty, El(ops)>) -> Val<Ty, El(ops)>:\n  bad(ops)\n`);
    out.push(`def bend_list(-ops: Ops, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:\n  bad(ops)\n`);
  }

  emitTrieDispatch(
    out, "bend_ctr_t", "Val<Ty, El(ops)>",
    "+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>", "ops, xs", "bad(ops)", bendCtrEntries,
  );
  out.push(`def bend_ctr(+ops: Ops, +s: String, +xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:\n  bend_ctr_t(ops, xs, s)\n`);

  emitTrieDispatch(
    out, "bend_call_t", "Val<Ty, El(ops)>",
    "+ops: Ops, +xs: List<&2, Val<Ty, El(ops)>>", "ops, xs", "bad(ops)", bendCallEntries,
  );
  out.push(`def bend_call(+ops: Ops, +s: String, +xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:\n  bend_call_t(ops, xs, s)\n`);

  // Named predicates (e.g. Real)
  const usedPreds = [...preds.entries()].filter(([pname]) => [...prHelpers.values()].some((h) => h.predName === pname));
  // Also include predicates used directly in any law even without a proof record.
  for (const [pname, pinfo] of preds) {
    if (usedPreds.some(([k]) => k === pname)) continue;
    if (pinfo.params.length === 1 && [...types.values()].some((ti) => ti.bend === pinfo.params[0]![1])) {
      // Emit standalone Ops_<pname> if not already emitted for a proof record
      const [pvar, rawPty] = pinfo.params[0]!;
      const pty = toK(rawPty);
      const callMap = new Map<string, string>([
        ["Nat.is_le", "p_leb"], ["Nat.is_lt", "p_ltb"], ["Nat.is_eq", "p_eqb"], ["Bool.not", "p_not"],
        ...plainFuncs.map((f): [string, string] => [f.bendKey, f.field]),
      ]);
      const usedFields: string[] = [];
      const opsPredBody = toK(pinfo.body.replace(/([A-Za-z_][A-Za-z0-9_.]*)\(/g, (m, fn: string) => {
        const fld = callMap.get(fn);
        if (!fld) return m;
        if (!usedFields.includes(fld)) usedFields.push(fld);
        return `${fld}(`;
      }));
      const mkParams = [...usedFields.map((fld) => `-${fld}: ${sigByField.get(fld)!}`), `-${pvar}: ${pty}`].join(", ");
      out.push(`def mk_${pname}(${mkParams}) -> Type:\n  ${opsPredBody}\n`);
      const pat = flatPat(Object.fromEntries(usedFields.map((fld) => [fld, fld])));
      out.push(`def Ops_${pname}(ops: Ops, -${pvar}: ${pty}) -> Type:\n  match ops:\n    case ${pat}: mk_${pname}(${usedFields.join(", ")}, ${pvar})\n`);
      usedPreds.push([pname, pinfo]);
    }
  }
  if (!usedPreds.length) {
    out.push(`def bend_pred(+ops: Ops, loose: Bool, +s: String, +xs: List<&2, Val<Ty, El(ops)>>) -> Type:\n  bad_prop(loose)\n`);
  } else {
    if (usedPreds.length > 1) fallback("multiple predicates in laws");
    const [pname, pinfo] = usedPreds[0]!;
    const pcode = [...types.values()].find((ti) => ti.bend === pinfo.params[0]![1])!.code;
    out.push(
      `def pred_${pname}(+ops: Ops, loose: Bool, xs: List<&2, Val<Ty, El(ops)>>) -> Type:\n` +
      `  match xs:\n` +
      `    case Con{Val{${pcode}{}, a0}, Nil{}}: Ops_${pname}(ops, a0)\n` +
      `    case _: bad_prop(loose)\n` +
      `def bend_pred_go(hit: Bool, +ops: Ops, loose: Bool, xs: List<&2, Val<Ty, El(ops)>>) -> Type:\n` +
      `  match hit:\n` +
      `    case True{}: pred_${pname}(ops, loose, xs)\n` +
      `    case False{}: bad_prop(loose)\n` +
      `def bend_pred(+ops: Ops, loose: Bool, +s: String, +xs: List<&2, Val<Ty, El(ops)>>) -> Type:\n` +
      `  bend_pred_go(String.eq(s, ${quote(pname)}), ops, loose, xs)\n`,
    );
  }

  // Limit helpers (verified against specs/Lib.antt and proved true for every value of the Bend type).
  if (!limitHelpers.length) {
    out.push(
      `def val_lv(-ops: Ops, v: Val<Ty, El(ops)>) -> LV<Val<Ty, El(ops)>, B.Bin>:\n  LBad{}\n`,
      `def lim_call(-ops: Ops, +s: String, +xs: List<&2, LV<Val<Ty, El(ops)>, B.Bin>>) -> LV<Val<Ty, El(ops)>, B.Bin>:\n  LBad{}\n`,
    );
  } else {
    const transLimTerm = (
      t: Tree,
      varEnv: ReadonlyMap<string, { readonly kind: "u32" | "nat" | "bool" | "adt"; readonly bend: string }>,
    ): { readonly expr: string; readonly proof: string | null } => {
      const p = peelPa(t);
      if (p.k === "Nu") return { expr: `B.dec_to_bin(${quote(p.s)})`, proof: null };
      if (p.k === "Nm") {
        if (p.s === "true") return { expr: "True{}", proof: "{==}" };
        if (p.s === "false") return { expr: "False{}", proof: null };
        const v = varEnv.get(p.s);
        if (!v) reject(`unbound name ${p.s} in limit helper`);
        return { expr: v.bend, proof: null };
      }
      if (p.k === "Op") {
        const l = transLimTerm(p.x, varEnv);
        const r = transLimTerm(p.y, varEnv);
        if (p.o === "&&") {
          const proof = l.proof && r.proof ? `LL.lim_and_true(${l.expr}, ${r.expr}, ${l.proof}, ${r.proof})` : null;
          return { expr: `Bool.and(${l.expr}, ${r.expr})`, proof };
        }
        if (p.o === "||") return { expr: `Bool.or(${l.expr}, ${r.expr})`, proof: null };
        if (p.o === "+") return { expr: `B.bin_add(${l.expr}, ${r.expr})`, proof: null };
        if (p.o === "-") return { expr: `B.bin_sub(${l.expr}, ${r.expr})`, proof: null };
        if (p.o === "*") return { expr: `B.bin_mul(${l.expr}, ${r.expr})`, proof: null };
        reject(`unsupported operator ${p.o} in limit helper`);
      }
      const parts = unwindRt(p);
      if (parts[0]?.k !== "Nm") reject("malformed call in limit helper");
      const fn = stripSpecs(parts[0]!.s);
      const argsT = parts.slice(1);
      if (fn === "not" && argsT.length === 1) {
        return { expr: `Bool.not(${transLimTerm(argsT[0]!, varEnv).expr})`, proof: null };
      }
      if ((fn === "leb" || fn === "ltb" || fn === "eqb") && argsT.length === 2) {
        const a = transLimTerm(argsT[0]!, varEnv);
        const b = transLimTerm(argsT[1]!, varEnv);
        const op = fn === "leb" ? "B.bin_is_le" : fn === "ltb" ? "B.bin_is_lt" : "B.bin_is_eq";
        const aPeel = peelPa(argsT[0]!);
        const v0 = aPeel.k === "Nm" ? varEnv.get(aPeel.s) : undefined;
        // Always synthesize the exact U32 proof when leb applies to a U32 field,
        // so any forged constant (e.g. 4294967294) fails Bend typechecking!
        const proof = fn === "leb" && aPeel.k === "Nm" && v0?.kind === "u32" ? `LL.lim_u32_le_max(${aPeel.s})` : null;
        return { expr: `${op}(${a.expr}, ${b.expr})`, proof };
      }
      if (limitHelperByName.has(fn) && argsT.length === 1) {
        const a = transLimTerm(argsT[0]!, varEnv);
        const aPeel = peelPa(argsT[0]!);
        const proof = aPeel.k === "Nm" ? `dom_lim_${fn}(${aPeel.s})` : null;
        return { expr: `lim_${fn}(${a.expr})`, proof };
      }
      reject(`unsupported call ${fn} in limit helper`);
    };

    out.push("", RULE, "# Verified law domain limit helpers from specs/Lib.antt.", RULE);
    for (const h of limitHelpers) {
      const targetInfo = types.get(h.targetCode)!;
      const fnClauses: string[] = [];
      const domClauses: string[] = [];
      for (const cl of h.clauses) {
        const c = ctrs.get(cl.ctor);
        if (!c || c.ret !== h.targetCode || c.args.length !== cl.binds.length) {
          reject(`limit helper ${h.name} constructor ${cl.ctor} does not match ${h.targetAntt}`);
        }
        const varEnv = new Map<string, { kind: "u32" | "nat" | "bool" | "adt"; bend: string }>();
        const patBinds: string[] = [];
        for (let i = 0; i < cl.binds.length; i++) {
          const bn = cl.binds[i]!;
          if (c.kind === "scon" && i === 0) {
            patBinds.push(`Chr{+${bn}}`);
            varEnv.set(bn, { kind: "u32", bend: `B.u32_to_bin(${bn})` });
          } else {
            const fc = c.args[i]!;
            const isData = isBendData(catalog, types.get(fc)!.realEl);
            patBinds.push(`${isData ? "+" : ""}${bn}`);
            if (fc === "Num") varEnv.set(bn, { kind: "nat", bend: `B.nat_to_bin(${bn})` });
            else if (fc === "Boo") varEnv.set(bn, { kind: "bool", bend: bn });
            else varEnv.set(bn, { kind: "adt", bend: bn });
          }
        }
        const { expr, proof } = transLimTerm(cl.rhs, varEnv);
        const bendPat = `${c.bname}{${patBinds.join(", ")}}`;
        fnClauses.push(`    case ${bendPat}: ${expr}`);
        domClauses.push(`    case ${bendPat}: ${proof ?? "{==}"}`);
      }
      const sharedArg = isBendData(catalog, targetInfo.realEl) ? "+" : "";
      out.push(`def lim_${h.name}(x: ${targetInfo.realEl}) -> Bool:\n  match x:\n${fnClauses.join("\n")}\n`);
      out.push(
        `law dom_lim_${h.name}:\n  for ${sharedArg}x: ${targetInfo.realEl}\n  {lim_${h.name}(x) == True{} : Bool}\n` +
        `def dom_lim_${h.name}(x):\n  match x:\n${domClauses.join("\n")}\n`,
      );
    }

    out.push(
      `def val_lv(-ops: Ops, v: Val<Ty, El(ops)>) -> LV<Val<Ty, El(ops)>, B.Bin>:\n` +
      `  match v:\n` +
      `    case Val{Num{}, n}: LNum{B.nat_to_bin(n)}\n` +
      `    case Val{Boo{}, b}: LBoo{b}\n` +
      `    case Val{Bad{}, _}: LBad{}\n` +
      `    case u: LVal{u}\n`,
    );
    const limCallEntries: [string, string][] = [];
    for (const h of limitHelpers) {
      const hfn = `lh_${h.name}`;
      out.push(
        `def ${hfn}(-ops: Ops, xs: List<&2, LV<Val<Ty, El(ops)>, B.Bin>>) -> LV<Val<Ty, El(ops)>, B.Bin>:\n` +
        `  match xs:\n` +
        `    case Con{LVal{Val{${h.targetCode}{}, x}}, Nil{}}: LBoo{lim_${h.name}(x)}\n` +
        `    case _: LBad{}\n`,
      );
      limCallEntries.push([h.name, `${hfn}(ops, xs)`]);
      if (qualifiedRefs.has(`specs.${h.name}`)) limCallEntries.push([`specs.${h.name}`, `${hfn}(ops, xs)`]);
    }
    emitTrieDispatch(
      out, "lim_call_t", "LV<Val<Ty, El(ops)>, B.Bin>",
      "-ops: Ops, +xs: List<&2, LV<Val<Ty, El(ops)>, B.Bin>>", "ops, xs", "LBad{}", limCallEntries,
    );
    out.push(`def lim_call(-ops: Ops, +s: String, +xs: List<&2, LV<Val<Ty, El(ops)>, B.Bin>>) -> LV<Val<Ty, El(ops)>, B.Bin>:\n  lim_call_t(ops, xs, s)\n`);
  }

  out.push(`# --- What src/laws.rt says ---${meaning}`, core("laws_lemmas.bend"));

  // ---- Emit ADT correspondence proofs (every non-builtin Ty against spec_datas()) ----
  out.push("", RULE, "# ADT correspondence: each non-builtin Ty matches its `pub data` in specs/Lib.antt.", RULE);
  for (const code of codes) {
    const info = types.get(code)!;
    if (info.kind === "builtin") continue;
    if (info.kind === "string") {
      out.push(`law data_Txt:\n  {data_is_text(spec_datas()) == True{} : Bool}\ndef data_Txt():\n  {==}\n`);
      continue;
    }
    const dname = info.antt;
    const dataCtors = spec.data.get(dname);
    if (!dataCtors) reject(`missing pub data ${dname} in specs/Lib.antt`);
    const specEntries = [...dataCtors.entries()];
    const csBend = `[${specEntries.map(([cn, fs]) => `CtorDecl{${quote(cn)}, [${fs.map(quote).join(", ")}], ${quote(dname)}}`).join(", ")}]`;

    if (info.kind === "proof_record") {
      if (specEntries.length !== 1) reject(`proof record ${dname} must have 1 constructor`);
      const lv = info.rec!.live.map(([fn]) => fn);
      const lvS = lv.join(", ");
      out.push(
        `def fold_${code}(-R: Type, algs: data_algs(real_ops(), ${quote(dname)}, R, ${csBend}), x: El(real_ops(), ${code}{})) -> Boxed<R>:\n` +
        `  match algs x:\n` +
        `    case AlgCons{a0, AlgNil{}} P_${dname}{${lvS}, _}: Boxed{a0(${lvS})}\n`,
      );
      out.push(`law data_pr_${code}:\n  data_pr_ok(real_ops(), spec_datas(), ty_name(${code}{}), ${code}{}, fold_${code})\ndef data_pr_${code}():\n  Unit{}\n`);
      continue;
    }

    if (info.kind === "kernel" || info.kind === "laws_adt") {
      const ns = info.kind === "kernel" ? "K" : "L";
      const local = catalog.adtBend.get(dname) ?? dname;
      const decl = source.book.tlds[`${ns}:${local}`];
      if (decl?.$ !== "ADT") reject(`missing Bend ADT ${ns}:${local}`);
      const hasErased = decl.c.some((c) => source.signature(c.T).params.slice(decl.n).some((p) => p.erased && !p.proof));
      if (hasErased) {
        const erInfo = erasedAdts.get(info.el);
        if (!erInfo) reject(`unexpected erased ADT ${dname}`);
        const wantS = `[${erInfo.map((fs) => `[${fs.map(quote).join(", ")}]`).join(", ")}]`;
        out.push(
          `law data_erased_${code}:\n` +
          `  Pair({El(real_ops(), ${code}{}) == ${info.el} : Type}, {data_erased_ok(spec_datas(), ${code}{}, ${quote(dname)}, ${wantS}) == True{} : Bool})\n` +
          `def data_erased_${code}():\n  Tuple{{==}, {==}}\n`,
        );
        continue;
      }
    }

    // Match each spec CtorDecl to its exact Bend constructor.
    const matched: { anttC: string; bCtor: string; ftypes: string[] }[] = [];
    if (info.kind === "list") {
      for (const [anttC, ftypes] of specEntries) matched.push({ anttC, bCtor: ftypes.length === 0 ? "Nil" : "Con", ftypes });
    } else if (info.kind === "maybe") {
      for (const [anttC, ftypes] of specEntries) matched.push({ anttC, bCtor: ftypes.length === 0 ? "None" : "Some", ftypes });
    } else if (info.kind === "pair") {
      for (const [anttC, ftypes] of specEntries) matched.push({ anttC, bCtor: "Tuple", ftypes });
    } else {
      const ns = info.kind === "kernel" ? "K" : "L";
      const local = catalog.adtBend.get(dname) ?? dname;
      const decl = source.book.tlds[`${ns}:${local}`];
      if (decl?.$ !== "ADT") reject(`missing Bend ADT ${ns}:${local}`);
      if (decl.c.length !== specEntries.length) reject(`ADT constructor count mismatch for ${dname}`);
      const usedB = new Set<string>();
      for (const [anttC, ftypes] of specEntries) {
        const mapped = catalog.ctorBendName(dname, anttC);
        const c = decl.c.find((cd) => {
          const ln = cd.k.slice(2);
          return !usedB.has(cd.k) && (mapped ? mapped === ln : anttC === ln || anttC === `Mk${ln}` || anttC === `Own${ln}`) &&
            source.signature(cd.T).params.slice(decl.n).length === ftypes.length;
        });
        if (!c) reject(`ADT constructor mismatch for ${dname}: ${anttC}`);
        usedB.add(c.k);
        matched.push({ anttC, bCtor: `${ns}.${c.k.slice(2)}`, ftypes });
      }
    }

    const T = info.el;
    const aNames = matched.map((_, i) => `a_${i}`);
    const aParams = matched.map((m, i) => `-a_${i}: ctor_alg(real_ops(), ${quote(dname)}, R, [${m.ftypes.map(quote).join(", ")}])`);
    const inExprs = matched.map((m) => {
      const vs = m.ftypes.map((_, j) => `x${j}`);
      return vs.length ? `${vs.join(" => ")} => ${m.bCtor}{${vs.join(", ")}}` : `${m.bCtor}{}`;
    });
    const inAlg = inExprs.reduceRight((acc, e) => `AlgCons{${e}, ${acc}}`, "AlgNil{}");
    const algPat = aNames.reduceRight((acc, a) => `AlgCons{${a}, ${acc}}`, "AlgNil{}");

    // Emit fold_<code>_go and fold_<code>
    const foldCases = matched.map((m, i) => {
      const vs = m.ftypes.map((_, j) => `x${j}`);
      const recIdx = m.ftypes.flatMap((f, j) => (f === dname ? [j] : []));
      if (!recIdx.length) {
        const call = vs.length ? `a_${i}(${vs.join(", ")})` : `a_${i}`;
        return `    case ${m.bCtor}{${vs.join(", ")}}: Boxed{${call}}`;
      }
      const rVars = recIdx.map((j) => `r${j}`);
      const argsWithR = m.ftypes.map((f, j) => (f === dname ? `r${j}` : `x${j}`));
      let acc = `Boxed{${rVars.join(" => ")} => a_${i}(${argsWithR.join(", ")})}`;
      for (let p = 0; p < recIdx.length; p++) {
        const j = recIdx[p]!;
        const remTy = p === recIdx.length - 1 ? "R" : `${recIdx.slice(p + 1).map((q) => `@-r${q}: R`).join(" -> ")} -> R`;
        acc = `ap_box(R, ${remTy}, ${acc}, fold_${code}_go(R, ${aNames.join(", ")}, x${j}))`;
      }
      return `    case ${m.bCtor}{${vs.join(", ")}}: ${acc}`;
    });
    out.push(
      `def fold_${code}_go(-R: Type, ${aParams.join(", ")}, x: ${T}) -> Boxed<R>:\n  match x:\n${foldCases.join("\n")}\n`,
    );
    out.push(
      `def fold_${code}(-R: Type, algs: data_algs(real_ops(), ${quote(dname)}, R, ${csBend}), x: ${T}) -> Boxed<R>:\n` +
      `  match algs:\n    case ${algPat}: fold_${code}_go(R, ${aNames.join(", ")}, x)\n`,
    );
    out.push(`def in_${code}() -> data_algs(real_ops(), ${quote(dname)}, ${T}, ${csBend}):\n  ${inAlg}\n`);

    // Emit in_fold_<code>: @x: T -> {fold_<code>(T, in_<code>(), x) == Boxed{x} : Boxed<T>}
    const inFoldCases = matched.map((m) => {
      const vs = m.ftypes.map((_, j) => `x${j}`);
      const recIdx = m.ftypes.flatMap((f, j) => (f === dname ? [j] : []));
      if (!recIdx.length) return `    case ${m.bCtor}{${vs.join(", ")}}: {==}`;
      const rewrites: string[] = [];
      for (let p = 0; p < recIdx.length; p++) {
        const j = recIdx[p]!;
        const remVars = recIdx.slice(p).map((q) => `r${q}`);
        const ctorArgs = m.ftypes.map((f, q) => (f === dname && recIdx.indexOf(q) >= p ? `r${q}` : `x${q}`));
        let expr = `Boxed{${remVars.join(" => ")} => ${m.bCtor}{${ctorArgs.join(", ")}}}`;
        for (let q = p; q < recIdx.length; q++) {
          const rj = recIdx[q]!;
          const remTy = q === recIdx.length - 1 ? T : `${recIdx.slice(q + 1).map((u) => `@-r${u}: ${T}`).join(" -> ")} -> ${T}`;
          const arg = q === p ? "_" : `fold_${code}_go(${T}, ${inExprs.map((e) => `(${e})`).join(", ")}, x${rj})`;
          expr = `ap_box(${T}, ${remTy}, ${expr}, ${arg})`;
        }
        const lhsFold = `fold_${code}_go(${T}, ${inExprs.map((e) => `(${e})`).join(", ")}, x${j})`;
        rewrites.push(`      %Equal.sym(Boxed<${T}>, ${lhsFold}, Boxed{x${j}}, in_fold_${code}(x${j})) : {${expr} == Boxed{${m.bCtor}{${vs.join(", ")}}} : Boxed<${T}>}`);
      }
      return `    case ${m.bCtor}{${vs.join(", ")}}:\n${rewrites.join("\n")}\n      {==}`;
    });
    out.push(
      `law in_fold_${code}:\n  for x: ${T}\n  {fold_${code}_go(${T}, ${inExprs.map((e) => `(${e})`).join(", ")}, x) == Boxed{x} : Boxed<${T}>}\n` +
      `def in_fold_${code}(x):\n  match x:\n${inFoldCases.join("\n")}\n`,
    );

    // Emit iso_<code>_step: ctors_step(...)
    const stepTerms = matched.map((m, i) => {
      const recIdx = m.ftypes.flatMap((f, j) => (f === dname ? [j] : []));
      if (!recIdx.length) {
        const vs = m.ftypes.map((_, j) => `x${j}`);
        return vs.length ? `${vs.join(" => ")} => {==}` : "{==}";
      }
      const fieldEl = (f: string) => types.get(tyByAntt.get(f)!)!.el;
      const buildGoal = (p: number, bp: string, fromField: number): string => {
        if (fromField === m.ftypes.length) {
          const remVars = recIdx.slice(p).map((q) => `u${q}`);
          const argsU = m.ftypes.map((f, q) => {
            if (f !== dname) return `x${q}`;
            const rk = recIdx.indexOf(q);
            return rk < p ? `r${q}` : `u${q}`;
          });
          let lhs = `Boxed{${remVars.join(" => ")} => a_${i}(${argsU.join(", ")})}`;
          for (let q = p; q < recIdx.length; q++) {
            const rj = recIdx[q]!;
            const remTy = q === recIdx.length - 1 ? "R" : `${recIdx.slice(q + 1).map((u) => `@-u${u}: R`).join(" -> ")} -> R`;
            const arg = q === p ? bp : `fold_${code}_go(R, ${aNames.join(", ")}, x${rj})`;
            lhs = `ap_box(R, ${remTy}, ${lhs}, ${arg})`;
          }
          const argsR = m.ftypes.map((f, q) => (f === dname ? `r${q}` : `x${q}`));
          return `{${lhs} == Boxed{a_${i}(${argsR.join(", ")})} : Boxed<R>}`;
        }
        const f = m.ftypes[fromField]!;
        if (f !== dname) return `@x${fromField}: ${fieldEl(f)} -> ${buildGoal(p, bp, fromField + 1)}`;
        return `@x${fromField}: ${T} -> bind_box(R, fold_${code}_go(R, ${aNames.join(", ")}, x${fromField}), r${fromField} => ${buildGoal(p, bp, fromField + 1)})`;
      };
      const buildProof = (idx: number): string => {
        if (idx === m.ftypes.length) return "{==}";
        if (m.ftypes[idx] !== dname) return `x${idx} => ${buildProof(idx + 1)}`;
        const p = recIdx.indexOf(idx);
        const bp = `b${p}`;
        const pred = `${bp} => bind_box(R, ${bp}, r${idx} => ${buildGoal(p, bp, idx + 1)})`;
        return `x${idx} => box_case(R, ${pred}, r${idx} => ${buildProof(idx + 1)}, fold_${code}_go(R, ${aNames.join(", ")}, x${idx}))`;
      };
      return buildProof(0);
    });
    const stepTuple = stepTerms.reduceRight((acc, t) => `Tuple{${t}, ${acc}}`, "Unit{}");
    out.push(
      `law iso_${code}_step:\n  for -R: Type\n  for algs: data_algs(real_ops(), ${quote(dname)}, R, ${csBend})\n` +
      `  ctors_step(real_ops(), ${quote(dname)}, ${code}{}, R, fold_${code}(R, algs), ${csBend}, algs, in_${code}())\n` +
      `def iso_${code}_step(R, algs):\n  match algs:\n    case ${algPat}:\n      ${stepTuple}\n`,
    );
    out.push(
      `law data_iso_${code}:\n  data_iso(real_ops(), spec_datas(), ty_name(${code}{}), ${code}{}, fold_${code}, in_${code}())\n` +
      `def data_iso_${code}():\n  Tuple{iso_${code}_step, in_fold_${code}}\n`,
    );
  }

  // Length selects the proof, never the text: Rattle's side still comes from the checked file.
  let emittedStrEq = false;
  const emitText = (name: string, lhs: string, rhs: string, length: number) => {
    const long = length > STR_EQ_THRESHOLD;
    if (long && !emittedStrEq) {
      out.push("", RULE, "# Proved string equality reflection for long law texts.", RULE, STR_EQ_LEMMAS);
      emittedStrEq = true;
    }
    const proof = long ? `str_eq_to_eq(${lhs}, ${rhs}, {==})` : "{==}";
    out.push(`law text_${name}:\n  {${lhs} == ${rhs} : String}\ndef text_${name}():\n  ${proof}\n`);
  };

  // ---- Emit verbatim equation proofs for every limit helper in specs/Lib.antt ----
  if (limitHelpers.length) {
    out.push("", RULE, "# Verbatim equation proofs for law domain limit helpers in specs/Lib.antt.", RULE);
    for (const h of limitHelpers) {
      for (let i = 0; i < h.clauses.length; i++) {
        const cl = h.clauses[i]!;
        const c = ctrs.get(cl.ctor)!;
        const forLines: string[] = [];
        const lbinds: string[] = [];
        const ctrArgs: string[] = [];
        for (let j = 0; j < cl.binds.length; j++) {
          const bn = cl.binds[j]!;
          if (c.kind === "scon" && j === 0) {
            forLines.push(`  for +${bn}: U32\n`);
            lbinds.push(`LBind{${quote(bn)}, LNum{B.u32_to_bin(${bn})}}`);
            ctrArgs.push(`Chr{${bn}}`);
          } else {
            const fc = c.args[j]!;
            const ft = types.get(fc)!.realEl;
            const sh = isBendData(catalog, ft) ? "+" : "";
            forLines.push(`  for ${sh}${bn}: ${ft}\n`);
            const lv = fc === "Num" ? `LNum{B.nat_to_bin(${bn})}`
              : fc === "Boo" ? `LBoo{${bn}}`
              : `LVal{Val{${fc}{}, ${bn}}}`;
            lbinds.push(`LBind{${quote(bn)}, ${lv}}`);
            ctrArgs.push(bn);
          }
        }
        const envExpr = lbinds.length ? `[${lbinds.join(", ")}]` : "Nil{}";
        const paramsS = cl.binds.join(", ");
        out.push(`def r_lim_${h.name}_${i}() -> T:\n  ${renderTree(cl.rhs)}\n`);
        out.push(`def eq_lim_${h.name}_${i}() -> Eq:\n  Eq{${renderTree(cl.lhs)}, r_lim_${h.name}_${i}()}\n`);
        out.push(`law text_lim_${h.name}_${i}:\n  {show_eq(eq_lim_${h.name}_${i}(), ${quote(cl.indent)}) == spec_line(show_spec_parts(spec_parts()), ${cl.line}n) : String}\ndef text_lim_${h.name}_${i}():\n  {==}\n`);
        out.push(`law reads_lim_${h.name}_${i}:\n  {lim_eq_reads(eq_lim_${h.name}_${i}()) == True{} : Bool}\ndef reads_lim_${h.name}_${i}():\n  {==}\n`);
        out.push(
          `law mean_lim_${h.name}_${i}:\n${forLines.join("")}  {eval_lim(real_ops(), r_lim_${h.name}_${i}(), ${envExpr}, Nil{}) == LBoo{lim_${h.name}(${c.bname}{${ctrArgs.join(", ")}})} : LV<Val<Ty, El(real_ops())>, B.Bin>}\n` +
          `def mean_lim_${h.name}_${i}(${paramsS}):\n  {==}\n`,
        );
      }
    }
  }

  // ---- Emit string literal proofs ----
  if (literals.size) {
    out.push("", RULE, "# String literal definitions from specs/Lib.antt.", RULE);
    for (const [litName, { valStr, rhs, tree }] of literals) {
      out.push(`def t_${litName}() -> T:\n  ${renderTree(tree)}\n`);
      const text = `${litName} = ${rhs}`;
      emitText(litName, `show_to(Nm{"${litName}"}, String.append(" = ", show_to(t_${litName}(), "")))`, quote(text), text.length);
      out.push(`law reads_${litName}:\n  {Bool.and(chars_fit(t_${litName}()), reads(t_${litName}(), Level{0n}, False{}, False{})) == True{} : Bool}\ndef reads_${litName}():\n  {==}\n`);
      out.push(`law mean_${litName}:\n  {eval_lit(real_ops(), t_${litName}(), Nil{}) == Val{${textCode!}{}, ${quote(valStr)}} : Val<Ty, El(real_ops())>}\ndef mean_${litName}():\n  {==}\n`);
    }
  }

  // ---- Emit per-law theorems ----
  out.push("", RULE, "# Laws: verbatim text, parseability, parametric equivalence, and concrete grounding.", RULE);

  const helperTypes = new Set([...proofRecords.keys(), ...lawsAdts.keys()]);
  const qualBt = (t: BT): string => {
    switch (t.tag) {
      case "BVar": return t.s;
      case "BNat": return `${t.s}n`;
      case "BStr": return quote(t.s);
      case "BSucc": return `1n+${qualBt(t.x)}`;
      case "BCons": return `(${qualBt(t.h)} <> ${qualBt(t.t)})`;
      case "BCon": return `${lawsAdts.has(t.name) || [...lawsAdts.values()].some((cs) => cs.includes(t.name)) ? `L.${t.name}` : toK(t.name)}{${qualBt(t.args)}}`;
      case "BCall": {
        const nm = helperDefs.has(t.name) ? `L.${t.name}` : toK(t.name);
        const tpls = t.tpls.map((x) => `~${toK(x)}, `).join("");
        return `${nm}(${tpls}${qualBt(t.args)})`;
      }
      case "BList": return `[${qualBt(t.items)}]`;
      case "BTNil": return "";
      case "BTOne": return qualBt(t.x);
      case "BTMore": return `${qualBt(t.x)}, ${qualBt(t.rest)}`;
    }
  };
  const qualBp = (p: BProp): string => {
    switch (p.tag) {
      case "BPEq": case "BPNe": {
        const ty = helperTypes.has(p.ty) ? `L.${p.ty}` : toK(p.ty);
        return `{${qualBt(p.l)} ${p.tag === "BPEq" ? "==" : "!="} ${qualBt(p.r)} : ${ty}}`;
      }
      case "BPAnd": return `Pair(${qualBp(p.a)}, ${qualBp(p.b)})`;
      case "BPOrBar": case "BPOrCall": return `Or(${qualBp(p.a)}, ${qualBp(p.b)})`;
      case "BPPred": return `${helperDefs.has(p.name) ? `L.${p.name}` : toK(p.name)}(${qualBt(p.args)})`;
    }
  };

  // Helper to collect which Ops groups a Bend law touches (for grouped Ops unpacking)
  const opsGroupsUsed = (bend: BendLaw): number[] => {
    if (!grouped) return [];
    const gs = new Set<number>();
    const addField = (fld: string) => { const loc = fieldLoc.get(fld); if (loc) gs.add(loc.g); };
    const visitBt = (t: BT) => {
      if (t.tag === "BCall") {
        const key = t.name + t.tpls.map((x) => `~${x}`).join("");
        for (const [pn, [bn]] of Object.entries(ANTT_PRIMS)) if (bn === key) addField(`p_${pn}`);
        if (key === "Nat.is_ge") addField("p_leb");
        if (key === "Nat.is_gt") addField("p_ltb");
        for (const [, [bn, , , fn]] of Object.entries(ANTT_OPS)) if (bn === key) addField(fn);
        for (const f of funcs.values()) if (f.bendKey === key) addField(f.field);
        visitBt(t.args);
      } else if (t.tag === "BSucc") { addField("o_add"); visitBt(t.x); }
      else if (t.tag === "BCons") { visitBt(t.h); visitBt(t.t); }
      else if (t.tag === "BCon") visitBt(t.args);
      else if (t.tag === "BList") visitBt(t.items);
      else if (t.tag === "BTOne") visitBt(t.x);
      else if (t.tag === "BTMore") { visitBt(t.x); visitBt(t.rest); }
    };
    const visitProp = (p: BProp) => {
      switch (p.tag) {
        case "BPPred": visitBt(p.args); break;
        case "BPEq": case "BPNe": visitBt(p.l); visitBt(p.r); break;
        case "BPAnd": case "BPOrBar": case "BPOrCall": visitProp(p.a); visitProp(p.b); break;
      }
    };
    const visitLaw = (b: BLaw) => {
      if (b.tag === "BLawEnd") visitProp(b.prop);
      else if (b.tag === "BLawForVal") visitLaw(b.rest);
      else { visitProp(b.prop); visitLaw(b.rest); }
    };
    visitLaw(bend.body);
    return [...gs].sort((a, b) => a - b);
  };

  // Emit `match ops:` (unpacking only needed groups when grouped) around `body`.
  const wrapMatchOps = (usedGs: readonly number[], body: string, indent = "  "): string => {
    if (!grouped) {
      return `${indent}match ops:\n${indent}  case ${flatPat({})}:\n${indent}    ${body}`;
    }
    if (!usedGs.length) return `${indent}${body}`;
    const oPat = `Ops{${groups.map((_, g) => (usedGs.includes(g) ? `g${g}` : "_")).join(", ")}}`;
    const gNames = usedGs.map((g) => `g${g}`).join(" ");
    const gPats = usedGs.map((g) => `OpsG${g}{${groups[g]!.map(() => "_").join(", ")}}`).join(" ");
    return (
      `${indent}match ops:\n` +
      `${indent}  case ${oPat}:\n` +
      `${indent}    match ${gNames}:\n` +
      `${indent}      case ${gPats}:\n` +
      `${indent}        ${body}`
    );
  };

  const lawTexts = new Map<string, string>();
  for (const { name, rt, rtLength, module, bend, bendFull } of lawPairs) {
    type BBinder = { kind: "val" | "prop" | "and" | "pr"; q: BQ; name: string; ty?: string; prop?: BProp };
    const bendBinders: BBinder[] = [];
    let cur = bend.body;
    while (cur.tag !== "BLawEnd") {
      if (cur.tag === "BLawForVal") {
        bendBinders.push({ kind: proofRecords.has(cur.ty) ? "pr" : "val", q: cur.q, name: cur.name, ty: cur.ty });
        cur = cur.rest;
      } else {
        bendBinders.push({ kind: cur.prop.tag === "BPAnd" ? "and" : "prop", q: cur.q, name: cur.name, prop: cur.prop });
        cur = cur.rest;
      }
    }
    const bendConcl = cur.prop;
    // Whether a proof may use the variable more than once. Bend allows that
    // for a `+` binder, and for a linear value of a Data type passed on as `+`.
    const shared = bendBinders.map((b) => b.q === "BQ2" || (b.kind === "val" && b.q === "BQ1" &&
      isBendData(catalog, spellings.get(b.ty!) ?? (helperTypes.has(b.ty!) ? `L.${b.ty}` : toK(b.ty!)))));

    const hasPr = bendBinders.some((b) => b.kind === "pr");
    const countAnd = (p: BProp): number => (p.tag === "BPAnd" ? countAnd(p.a) + countAnd(p.b) : 1);
    const bendCondCount = bendBinders.reduce((n, b) => n + (b.kind === "val" ? 0 : b.kind === "and" ? countAnd(b.prop!) : 1), 0);

    const rtVarTypes = new Map<string, string>();
    const rtConds: RtClaim[] = [];
    for (let rcur: RtBody = rt.body; rcur.tag !== "LClaim"; rcur = rcur.rest) {
      if (rcur.tag === "LFor") for (const v of rcur.vs) rtVarTypes.set(v, stripSpecs(rcur.ty));
      else rtConds.push(rcur.c);
    }
    const extraCount = rtConds.length - bendCondCount;
    const peelCl = (cl: RtClaim): RtClaim => (cl.tag === "CPa" ? peelCl(cl.c) : cl);
    const matchCoreLimit = (cl: RtClaim): { readonly helper: string; readonly varName: string } | undefined => {
      const c = peelCl(cl);
      if (c.tag !== "CEq") return;
      const rhs = peelPa(c.r);
      if (rhs.k !== "Nm" || rhs.s !== "true") return;
      const parts = unwindRt(c.l);
      if (parts.length !== 2 || parts[0]!.k !== "Nm" || parts[1]!.k !== "Nm") return;
      const hName = stripSpecs(parts[0]!.s);
      const vName = parts[1]!.s;
      const h = limitHelperByName.get(hName);
      if (!h || rtVarTypes.get(vName) !== h.targetAntt) return;
      return { helper: hName, varName: vName };
    };

    const qsKinds: ("CUser" | "CErased" | "CLimit")[] = [];
    const limitAtCond = new Map<number, { readonly helper: string; readonly varName: string }>();
    for (let i = 0; i < rtConds.length; i++) {
      const lim = i < extraCount ? matchCoreLimit(rtConds[i]!) : undefined;
      if (lim) {
        qsKinds.push("CLimit");
        limitAtCond.set(i, lim);
      } else {
        qsKinds.push(hasPr ? "CErased" : "CUser");
      }
    }
    const qsExpr = qsKinds.some((q) => q !== "CUser") ? `[${qsKinds.map((q) => `${q}{}`).join(", ")}]` : "Nil{}";

    // Build exact RT parameter/call order (inserting limit proofs in from_rattle and ignored _lim params in to_rattle).
    const bendValIdx = new Map<string, number>();
    bendBinders.forEach((b, i) => { if (b.kind === "val") bendValIdx.set(b.name, i); });
    // Rattle escapes reserved names (from -> k_from) and disambiguates
    // collisions. The two quantifier sequences are compared positionally
    // in Bend. Only the adapter arguments need the source spelling here;
    // keep both syntax trees and all the domain checks unchanged.
    const orderedValues = [...bendValIdx.keys()];
    const sourceBinder = new Map<string, string>();
    const rtSlots: ({ kind: "val"; name: string } | { kind: "limit"; helper: string; varName: string; limName: string } | { kind: "cond"; condIdx: number })[] = [];
    let condSeq = 0;
    let limSeq = 0;
    for (let rcur: RtBody = rt.body; rcur.tag !== "LClaim"; rcur = rcur.rest) {
      if (rcur.tag === "LFor") {
        for (const v of rcur.vs) {
          const original = orderedValues[sourceBinder.size] ?? v;
          if (sourceBinder.has(v)) fallback(`repeated binder ${v}`);
          sourceBinder.set(v, original);
          rtSlots.push({ kind: "val", name: original });
        }
      } else {
        const lim = limitAtCond.get(condSeq);
        if (lim) {
          const original = sourceBinder.get(lim.varName) ?? fallback(`unbound domain argument ${lim.varName}`);
          rtSlots.push({ kind: "limit", helper: lim.helper, varName: original, limName: `_lim${limSeq++}` });
        }
        else rtSlots.push({ kind: "cond", condIdx: condSeq });
        condSeq++;
      }
    }
    const hasLimits = limSeq > 0;

    const usesSucc = bendHasSucc(bend) && rtHasPlusOne(rt.body);
    const hasAnd = bendBinders.some((b) => b.kind === "and");
    const usedGs = opsGroupsUsed(bend);

    out.push(`# --- ${name} ---`);
    out.push(`def rt_${name}() -> RtLaw:\n  ${emitRtLaw(rt)}\n`);
    emitText(`rt_${name}`, `show_rt(rt_${name}())`, `law_text(${module ? "laws_in(laws_rt())" : "kernel()"}, ${quote(rt.name)})`, rtLength);
    out.push(`law reads_rt_${name}:\n  {is_rt_law(rt_${name}()) == True{} : Bool}\ndef reads_rt_${name}():\n  {==}\n`);
    out.push(`def bend_${name}() -> BendLaw:\n  ${emitBendLaw(bend)}\n`);
    emitText(`bend_${name}`, `show_bend(bend_${name}())`, quote(bendFull), bendFull.length);
    out.push(`law reads_bend_${name}:\n  {is_bend_law(bend_${name}()) == True{} : Bool}\ndef reads_bend_${name}():\n  {==}\n`);

    if (!hasPr && !hasAnd && !usesSucc) {
      const vlist = bendBinders.map((_, i) => `v${i}`);
      let bodyP: string;
      let bodyG: string;
      if (!hasLimits) {
        bodyP = vlist.length ? `${vlist.join(" => ")} => proved(${vlist.join(", ")})` : "proved";
        bodyG = vlist.length ? `${vlist.join(" => ")} => given(${vlist.join(", ")})` : "given";
      } else {
        let pVal = 0;
        const propIndices = bendBinders.flatMap((b, i) => (b.kind === "val" ? [] : [i]));
        let pProp = 0;
        const provedArgs: string[] = [];
        const toParams: string[] = [];
        const givenArgs = new Array<string>(bendBinders.length);
        for (const slot of rtSlots) {
          if (slot.kind === "val") {
            const bi = bendValIdx.get(slot.name) ?? pVal;
            pVal++;
            provedArgs.push(`v${bi}`);
            toParams.push(`v${bi}`);
            givenArgs[bi] = `v${bi}`;
          } else if (slot.kind === "limit") {
            const bi = bendValIdx.get(slot.varName);
            const argV = bi !== undefined ? `v${bi}` : slot.varName;
            provedArgs.push(`dom_lim_${slot.helper}(${argV})`);
            toParams.push(slot.limName);
          } else {
            const bi = propIndices[pProp++];
            if (bi !== undefined) {
              provedArgs.push(`v${bi}`);
              toParams.push(`v${bi}`);
              givenArgs[bi] = `v${bi}`;
            } else {
              // Extra unmatched condition: keep wrong arity so Bend rejects it.
              toParams.push(`_extra${slot.condIdx}`);
            }
          }
        }
        bodyP = vlist.length ? `${vlist.join(" => ")} => proved(${provedArgs.join(", ")})` : `proved(${provedArgs.join(", ")})`;
        bodyG = toParams.length ? `${toParams.join(" => ")} => given(${givenArgs.join(", ")})` : "given";
      }
      out.push(
        `law from_rattle_${name}:\n  for +ops: Ops\n  for proved: says_rt(ops, rt_${name}(), ${qsExpr}, True{})\n  says_bend(ops, bend_${name}(), False{})\n` +
        `def from_rattle_${name}(ops, proved):\n${wrapMatchOps(usedGs, bodyP)}\n`,
      );
      out.push(
        `law to_rattle_${name}:\n  for +ops: Ops\n  for given: says_bend(ops, bend_${name}(), True{})\n  says_rt(ops, rt_${name}(), ${qsExpr}, False{})\n` +
        `def to_rattle_${name}(ops, given):\n${wrapMatchOps(usedGs, bodyG)}\n`,
      );
    } else if (hasAnd) {
      const pParams: string[] = [], pCalls: string[] = [], gParams: string[] = [], gCalls: string[] = [];
      const andVars: string[] = [];
      const condArgs: string[] = [];
      const condParams: string[] = [];
      bendBinders.forEach((b, i) => {
        if (b.kind === "and") {
          andVars.push(`v${i}`);
          pParams.push(`v${i}`);
          condArgs.push(`v${i}_a`, `v${i}_b`);
          condParams.push(`v${i}_a`, `v${i}_b`);
          gCalls.push(`Tuple{v${i}_a, v${i}_b}`);
        } else if (b.kind === "val") {
          pParams.push(`v${i}`);
          gCalls.push(`v${i}`);
        } else {
          pParams.push(`v${i}`);
          condArgs.push(`v${i}`);
          condParams.push(`v${i}`);
          gCalls.push(`v${i}`);
        }
      });
      if (!hasLimits) {
        bendBinders.forEach((b, i) => {
          if (b.kind === "and") { pCalls.push(`v${i}_a`, `v${i}_b`); gParams.push(`v${i}_a`, `v${i}_b`); }
          else { pCalls.push(`v${i}`); gParams.push(`v${i}`); }
        });
      } else {
        let cIdx = 0;
        for (const slot of rtSlots) {
          if (slot.kind === "val") {
            const bi = bendValIdx.get(slot.name)!;
            pCalls.push(`v${bi}`);
            gParams.push(`v${bi}`);
          } else if (slot.kind === "limit") {
            const bi = bendValIdx.get(slot.varName)!;
            pCalls.push(`dom_lim_${slot.helper}(v${bi})`);
            gParams.push(slot.limName);
          } else {
            pCalls.push(condArgs[cIdx] ?? `_extra${slot.condIdx}`);
            gParams.push(condParams[cIdx] ?? `_extra${slot.condIdx}`);
            cIdx++;
          }
        }
      }
      const andMatch = `match ${andVars.join(" ")}:\n      case ${andVars.map((v) => `Tuple{${v}_a, ${v}_b}`).join(" ")}:\n        proved(${pCalls.join(", ")})`;
      out.push(
        `law from_rattle_${name}:\n  for +ops: Ops\n  for proved: says_rt(ops, rt_${name}(), ${qsExpr}, True{})\n  says_bend(ops, bend_${name}(), False{})\n` +
        `def from_rattle_${name}(ops, proved, ${pParams.join(", ")}):\n${wrapMatchOps(usedGs, andMatch)}\n`,
      );
      out.push(
        `law to_rattle_${name}:\n  for +ops: Ops\n  for given: says_bend(ops, bend_${name}(), True{})\n  says_rt(ops, rt_${name}(), ${qsExpr}, False{})\n` +
        `def to_rattle_${name}(ops, given, ${gParams.join(", ")}):\n${wrapMatchOps(usedGs, `given(${gCalls.join(", ")})`)}\n`,
      );
    } else if (hasPr) {
      if (bendBinders.length !== 1 || bendBinders[0]!.kind !== "pr") fallback(`complex proof record law ${name}`);
      const tname = bendBinders[0]!.ty!;
      const h = prHelpers.get(tname)!;
      const liveNames = h.rec.live.map(([fn]) => fn);
      const allOpsPat = flatPat(Object.fromEntries(opsFields.map((f) => [f.name, f.name])));
      const predExpr = `mk_${h.predName}(${h.usedFields.join(", ")}, ${h.predArg})`;
      let prCount = 0;
      const btOps = (t: BT): string => {
        switch (t.tag) {
          case "BVar": return `P_${tname}{${liveNames.join(", ")}, rr${prCount++}}`;
          case "BNat": return `${t.s}n`;
          case "BCon": return `${toK(t.name)}{${btOps(t.args)}}`;
          case "BCall": {
            const f = [...funcs.values()].find((x) => x.bendKey === t.name);
            if (!f) fallback(`unmapped call ${t.name} in proof-record law`);
            return `${f.field}(${btOps(t.args)})`;
          }
          case "BTOne": return btOps(t.x);
          case "BTMore": return `${btOps(t.x)}, ${btOps(t.rest)}`;
          default: fallback(`unsupported term ${t.tag} in proof-record law`);
        }
      };
      if (bendConcl.tag !== "BPEq" && bendConcl.tag !== "BPNe") fallback(`unsupported conclusion in proof-record law ${name}`);
      const opSym = bendConcl.tag === "BPNe" ? "!=" : "==";
      const conclTy = bendConcl.ty === tname ? `P_${tname}<mk_${h.predName}(${h.usedFields.join(", ")})>` : toK(bendConcl.ty);
      const bodyProp = `{${btOps(bendConcl.l)} ${opSym} ${btOps(bendConcl.r)} : ${conclTy}}`;
      if (prCount !== 1) fallback(`proof-record binder used ${prCount} times in ${name}`);
      let goalProp = bodyProp.replaceAll(`P_${tname}{${liveNames.join(", ")}, rr0}`, "b");
      const unwrap = `epair_val(${predExpr}, @-rr0: ${predExpr} -> ${bodyProp}, proved(${liveNames.join(", ")}, r))(r)`;
      const wrapTo = `EPair{h, rr0 => given(P_${tname}{${liveNames.join(", ")}, rr0})}`;
      out.push(
        `law from_rattle_${name}_go:\n` +
        opsFields.map((f) => `  for -${f.name}: ${f.sig}\n`).join("") +
        `  for proved: says_rt(${allOpsPat}, rt_${name}(), ${qsExpr}, True{})\n` +
        `  for b: P_${tname}<mk_${h.predName}(${h.usedFields.join(", ")})>\n` +
        `  ${goalProp}\n` +
        `def from_rattle_${name}_go(${opsFields.map((f) => f.name).join(", ")}, proved, b):\n` +
        `  match b:\n` +
        `    case P_${tname}{${liveNames.map((n) => `+${n}`).join(", ")}, r}:\n` +
        `      ${unwrap}\n`,
      );
      out.push(
        `law from_rattle_${name}:\n  for +ops: Ops\n  for proved: says_rt(ops, rt_${name}(), ${qsExpr}, True{})\n  says_bend(ops, bend_${name}(), False{})\n` +
        `def from_rattle_${name}(ops, proved):\n  match ops:\n    case ${allOpsPat}: from_rattle_${name}_go(${opsFields.map((f) => f.name).join(", ")}, proved)\n`,
      );
      out.push(
        `law to_rattle_${name}:\n  for +ops: Ops\n  for given: says_bend(ops, bend_${name}(), True{})\n  says_rt(ops, rt_${name}(), ${qsExpr}, False{})\n` +
        `def to_rattle_${name}(ops, given, ${liveNames.join(", ")}, h):\n` +
        `  match ops:\n    case ${allOpsPat}: ${wrapTo}\n`,
      );
    } else if (usesSucc) {
      if (bendConcl.tag !== "BPEq" || bendConcl.r.tag !== "BSucc") fallback(`unsupported succ law ${name}`);
      const vlist = bendBinders.map((_, i) => `v${i}`);
      const vmap = new Map(bendBinders.map((b, i) => [b.name, { variable: `v${i}`, shared: shared[i]! }]));
      const btOps = (t: BT, operand: boolean): string => {
        switch (t.tag) {
          case "BVar": {
            const v = vmap.get(t.s) ?? fallback(`unbound successor variable ${t.s}`);
            // The concrete proof needs the operand for both succ and the
            // law itself. It cannot consume a linear variable twice.
            if (operand && !v.shared) fallback(`linear successor operand in ${name}`);
            return v.variable;
          }
          case "BNat": return `${t.s}n`;
          // This proof transports only the outer successor on the right.
          case "BSucc": fallback(`nested successor in ${name}`);
          case "BCall": {
            const f = [...funcs.values()].find((x) => x.bendKey === t.name);
            if (!f) fallback(`unmapped call ${t.name} in succ law`);
            return `${f.field}(${btOps(t.args, operand)})`;
          }
          case "BTOne": return btOps(t.x, operand);
          case "BTMore": return `${btOps(t.x, operand)}, ${btOps(t.rest, operand)}`;
          default: fallback(`unsupported term ${t.tag} in succ law`);
        }
      };
      const lhsS = btOps(bendConcl.l, false);
      const innerS = btOps(bendConcl.r.x, true);
      const matchAll = (body: string) => {
        if (!grouped) return `  match ops:\n    case ${flatPat(Object.fromEntries(opsFields.map((f) => [f.name, f.name])))}:\n      ${body}`;
        const oPat = `Ops{${groups.map((_, g) => `g${g}`).join(", ")}}`;
        const gNames = groups.map((_, g) => `g${g}`).join(" ");
        const gPats = groups.map((ch, g) => `OpsG${g}{${ch.map((f) => f.name).join(", ")}}`).join(" ");
        return `  match ops:\n    case ${oPat}:\n      match ${gNames}:\n        case ${gPats}:\n          ${body}`;
      };
      const succProvedArgs = hasLimits
        ? rtSlots.map((slot) => {
            if (slot.kind === "val") return `v${bendValIdx.get(slot.name)!}`;
            if (slot.kind === "limit") return `dom_lim_${slot.helper}(v${bendValIdx.get(slot.varName)!})`;
            return `v${bendBinders.findIndex((b, idx) => b.kind !== "val" && idx >= 0)}`;
          })
        : vlist;
      const succToParams = hasLimits
        ? rtSlots.map((slot) => {
            if (slot.kind === "val") return `v${bendValIdx.get(slot.name)!}`;
            if (slot.kind === "limit") return slot.limName;
            return `v${bendBinders.findIndex((b, idx) => b.kind !== "val" && idx >= 0)}`;
          })
        : vlist;
      out.push(
        `law from_rattle_${name}:\n  for +ops: Ops\n  for add1: AddOne(ops)\n  for proved: says_rt(ops, rt_${name}(), ${qsExpr}, True{})\n  says_bend(ops, bend_${name}(), False{})\n` +
        `def from_rattle_${name}(ops, add1, proved, ${vlist.join(", ")}):\n` +
        matchAll(`%add1(${innerS}) : {${lhsS} == _ : Nat}\n          proved(${succProvedArgs.join(", ")})`) + "\n",
      );
      out.push(
        `law to_rattle_${name}:\n  for +ops: Ops\n  for add1: AddOne(ops)\n  for given: says_bend(ops, bend_${name}(), True{})\n  says_rt(ops, rt_${name}(), ${qsExpr}, False{})\n` +
        `def to_rattle_${name}(ops, add1, given, ${succToParams.join(", ")}):\n` +
        matchAll(`%Equal.sym(Nat, o_add(${innerS}, 1n), 1n+${innerS}, add1(${innerS})) : {${lhsS} == _ : Nat}\n          given(${vlist.join(", ")})`) + "\n",
      );
    }

    // ---- Concrete grounding at real_ops() ----
    const cBinders: [string, string, string][] = [];
    let cCur = bend.body;
    while (cCur.tag !== "BLawEnd") {
      const q = cCur.q === "BQ0" ? "-" : cCur.q === "BQ2" ? "+" : "";
      if (cCur.tag === "BLawForVal") {
        cBinders.push([q, cCur.name, helperTypes.has(cCur.ty) ? `L.${cCur.ty}` : toK(cCur.ty)]);
        cCur = cCur.rest;
      } else {
        cBinders.push([q, cCur.name, qualBp(cCur.prop)]);
        cCur = cCur.rest;
      }
    }
    const cConcl = qualBp(cCur.prop);
    const cArrow = [
      ...cBinders.map(([q, nm, ty]) => `@${q}${nm}: ${/->| & | \| /.test(ty) ? `(${ty})` : ty}`),
      cConcl,
    ].join(" -> ");
    const cForLines = cBinders.map(([q, nm, ty]) => `  for ${q}${nm}: ${ty}\n`).join("");
    const cVnames = cBinders.map(([, nm]) => nm);
    lawTexts.set(name, `law check_core:\n${cForLines}  ${cConcl}\n`);

    if (hasPr) {
      const tname = bendBinders[0]!.ty!;
      const h = prHelpers.get(tname)!;
      const lv = h.rec.live.map(([fn]) => fn).join(", ");
      const bn = cVnames[0]!;
      out.push(
        `law real_from_rattle_${name}:\n  for proved: says_rt(real_ops(), rt_${name}(), ${qsExpr}, True{})\n${cForLines}  ${cConcl}\n` +
        `def real_from_rattle_${name}(proved, ${bn}):\n  match ${bn}:\n    case L.${h.rec.ctr}{${lv}, r}: from_rattle_${name}(real_ops(), proved, P_${tname}{${lv}, r})\n`,
      );
      out.push(
        `law real_to_rattle_${name}:\n  for given: ${cArrow}\n  says_rt(real_ops(), rt_${name}(), ${qsExpr}, False{})\n` +
        `def real_to_rattle_${name}(given):\n  to_rattle_${name}(real_ops(), b => given(of_P_${tname}(b)))\n`,
      );
    } else if (usesSucc) {
      const cLhs = cConcl.slice(1).split(" == ", 1)[0]!;
      const cRhsInner = cConcl.split(" == 1n+", 2)[1]!.split(" : ", 1)[0]!;
      const cArgsS = cVnames.join(", ");
      const realSuccProved = hasLimits
        ? rtSlots.map((slot) => (slot.kind === "val" ? slot.name : slot.kind === "limit" ? `dom_lim_${slot.helper}(${slot.varName})` : cVnames[cVnames.length - 1]!)).join(", ")
        : cArgsS;
      const realSuccToParams = hasLimits
        ? rtSlots.map((slot) => (slot.kind === "val" ? slot.name : slot.kind === "limit" ? slot.limName : cVnames[cVnames.length - 1]!)).join(", ")
        : cArgsS;
      // succ consumes its operand, and the law is applied to the same
      // variables. So both directions take what can be shared as `+`.
      const goFor = cBinders.map(([q, nm, ty], i) => `  for ${shared[i] ? "+" : q}${nm}: ${ty}\n`).join("");
      out.push(
        `law real_from_rattle_${name}_go:\n  for proved: says_rt(real_ops(), rt_${name}(), ${qsExpr}, True{})\n${goFor}  ${cConcl}\n` +
        `def real_from_rattle_${name}_go(proved, ${cArgsS}):\n  %succ(${cRhsInner}) : {${cLhs} == _ : Nat}\n  proved(${realSuccProved})\n`,
      );
      out.push(
        `law real_from_rattle_${name}:\n  for proved: says_rt(real_ops(), rt_${name}(), ${qsExpr}, True{})\n${cForLines}  ${cConcl}\n` +
        `def real_from_rattle_${name}(proved, ${cArgsS}):\n  real_from_rattle_${name}_go(proved, ${cArgsS})\n`,
      );
      out.push(
        `law real_to_rattle_${name}_go:\n  for given: ${cArrow}\n${goFor}  {${cLhs} == Nat.add(${cRhsInner}, 1n) : Nat}\n` +
        `def real_to_rattle_${name}_go(given, ${cArgsS}):\n  %Equal.sym(Nat, Nat.add(${cRhsInner}, 1n), 1n+${cRhsInner}, succ(${cRhsInner})) : {${cLhs} == _ : Nat}\n  given(${cArgsS})\n`,
      );
      out.push(
        `law real_to_rattle_${name}:\n  for given: ${cArrow}\n  says_rt(real_ops(), rt_${name}(), ${qsExpr}, False{})\n` +
        `def real_to_rattle_${name}(given, ${realSuccToParams}):\n  real_to_rattle_${name}_go(given, ${cArgsS})\n`,
      );
    } else if (cConcl.includes("Nat.is_ge(") || cBinders.some(([, , ty]) => ty.includes("Nat.is_ge("))) {
      const findGe = (s: string): [string, string, string, string] | undefined => {
        const idx = s.indexOf("Nat.is_ge(");
        if (idx < 0) return;
        let depth = 0, comma = -1, j = idx + 9;
        while (j < s.length) {
          const ch = s[j]!;
          if ("({[<".includes(ch)) depth++;
          else if (")}]>".includes(ch)) { depth--; if (depth === 0) break; }
          else if (ch === "," && depth === 1 && comma < 0) comma = j;
          j++;
        }
        return [s.slice(0, idx), s.slice(idx + 10, comma).trim(), s.slice(comma + 1, j).trim(), s.slice(j + 1)];
      };
      const goForFrom: string[] = [], goForTo: string[] = [], fromArgs: string[] = [], toArgs: string[] = [];
      cBinders.forEach(([q, nm, ty], i) => {
        if (bendBinders[i]!.kind === "val") {
          goForFrom.push(`  for +${nm}: ${ty}\n`);
          goForTo.push(`  for +${nm}: ${ty}\n`);
          fromArgs.push(nm);
          toArgs.push(nm);
        } else {
          const hit = findGe(ty);
          if (hit) {
            const [before, a, b, after] = hit;
            const rhsC = after.split("==", 2)[1]!.split(":", 1)[0]!.trim();
            goForFrom.push(`  for ${q}${nm}: ${ty}\n`);
            goForTo.push(`  for ${q}${nm}: ${before}Nat.is_le(${b}, ${a})${after}\n`);
            fromArgs.push(`cast_ge_to_le(${a}, ${b}, ${rhsC}, ${nm})`);
            toArgs.push(`cast_le_to_ge(${a}, ${b}, ${rhsC}, ${nm})`);
          } else {
            goForFrom.push(`  for ${q}${nm}: ${ty}\n`);
            goForTo.push(`  for ${q}${nm}: ${ty}\n`);
            fromArgs.push(nm);
            toArgs.push(nm);
          }
        }
      });
      const fromSteps: string[] = [];
      const leSteps: [string, string, string, string][] = [];
      let curS = cConcl;
      for (let hit = findGe(curS); hit; hit = findGe(curS)) {
        const [before, a, b, after] = hit;
        fromSteps.push(`  %Equal.sym(Bool, Nat.is_ge(${a}, ${b}), Nat.is_le(${b}, ${a}), ge_eq_le(${a}, ${b})) : ${before}_${after}`);
        leSteps.push(hit);
        curS = `${before}Nat.is_le(${b}, ${a})${after}`;
      }
      const leConcl = curS;
      const toSteps: string[] = [];
      let curT = leConcl;
      for (let i = leSteps.length - 1; i >= 0; i--) {
        const [before, a, b] = leSteps[i]!;
        const target = `Nat.is_le(${b}, ${a})`;
        const pos = curT.indexOf(target, before.length);
        const tb = curT.slice(0, pos), ta = curT.slice(pos + target.length);
        toSteps.push(`  %ge_eq_le(${a}, ${b}) : ${tb}_${ta}`);
        curT = `${tb}Nat.is_ge(${a}, ${b})${ta}`;
      }
      const cArgsS = cVnames.join(", ");
      const geRtParams = hasLimits
        ? (() => {
            const pNames = cBinders.flatMap(([, nm], i) => (bendBinders[i]!.kind === "val" ? [] : [nm]));
            let pi = 0;
            return rtSlots.map((slot) => (slot.kind === "val" ? slot.name : slot.kind === "limit" ? slot.limName : pNames[pi++]!)).join(", ");
          })()
        : cArgsS;
      out.push(
        `law real_from_rattle_${name}_go:\n  for proved: says_rt(real_ops(), rt_${name}(), ${qsExpr}, True{})\n${goForFrom.join("")}  ${cConcl}\n` +
        `def real_from_rattle_${name}_go(proved, ${cArgsS}):\n${fromSteps.length ? fromSteps.join("\n") + "\n" : ""}  from_rattle_${name}(real_ops(), proved, ${fromArgs.join(", ")})\n`,
      );
      out.push(
        `law real_from_rattle_${name}:\n  for proved: says_rt(real_ops(), rt_${name}(), ${qsExpr}, True{})\n${cForLines}  ${cConcl}\n` +
        `def real_from_rattle_${name}(proved, ${cArgsS}):\n  real_from_rattle_${name}_go(proved, ${cArgsS})\n`,
      );
      out.push(
        `law real_to_rattle_${name}_go:\n  for given: ${cArrow}\n${goForTo.join("")}  ${leConcl}\n` +
        `def real_to_rattle_${name}_go(given, ${cArgsS}):\n${toSteps.length ? toSteps.join("\n") + "\n" : ""}  given(${toArgs.join(", ")})\n`,
      );
      out.push(
        `law real_to_rattle_${name}:\n  for given: ${cArrow}\n  says_rt(real_ops(), rt_${name}(), ${qsExpr}, False{})\n` +
        `def real_to_rattle_${name}(given, ${geRtParams}):\n  real_to_rattle_${name}_go(given, ${cArgsS})\n`,
      );
    } else {
      const callArgs = cVnames.length ? `, ${cVnames.join(", ")}` : "";
      out.push(
        `law real_from_rattle_${name}:\n  for proved: says_rt(real_ops(), rt_${name}(), ${qsExpr}, True{})\n${cForLines}  ${cConcl}\n` +
        `def real_from_rattle_${name}(proved${callArgs}):\n  from_rattle_${name}(real_ops(), proved${callArgs})\n`,
      );
      const gWrap = cVnames.length ? `${cVnames.join(" => ")} => given(${cVnames.join(", ")})` : "given";
      out.push(
        `law real_to_rattle_${name}:\n  for given: ${cArrow}\n  says_rt(real_ops(), rt_${name}(), ${qsExpr}, False{})\n` +
        `def real_to_rattle_${name}(given):\n  to_rattle_${name}(real_ops(), ${gWrap})\n`,
      );
    }
  }

  return {
    source: out.join("\n") + "\n",
    used: [...literals.keys(), ...limitHelpers.map((h) => h.name)],
    lawTexts,
    limitHelpers: limitHelpers.map((h) => ({ name: h.name, clauses: h.clauses.length })),
  };
}

// ===========================================================================
// 6. Main entry point: checkLawsCore
// ===========================================================================

export async function checkLawsCore(
  engine: Engine,
  kernelPath: string,
  lawsPath: string,
  crateDir: string,
  opts?: { proved?: boolean; workDir?: string; preloaded?: CoreLawsPreloaded },
): Promise<CoreLawsResult> {
  const checked: string[] = [];
  const fb: { name: string; reason: string }[] = [];
  const outside: { name: string; reason: string }[] = [];
  const errors: { name: string; reason: string }[] = [];
  const used = new Set<string>();

  const dir = opts?.workDir ?? join(crateDir, "roundtrip");
  mkdirSync(dir, { recursive: true });
  const proofPath = join(realpathSync(dir), "LawsCore.bend");

  try {
    let read: (rel: string) => string;
    let manifestText: string;
    let rows: ReturnType<typeof links>;
    let specText: string;
    let spec: Specs;
    let statements: ReturnType<typeof lawStatements>;
    let source: Source;
    let catalog: Catalog;
    if (opts?.preloaded) {
      ({ read, manifestText, rows, specText, spec, statements, source, catalog } = opts.preloaded);
    } else {
      read = (rel: string) => file(join(crateDir, rel)).toString("utf8");
      manifestText = read("bend2rattle.manifest.json");
      crateName(manifestText, read);
      rows = links(manifestText, read("src/kernel.rt"));
      specText = read("specs/Lib.antt");
      if (specText.length > 5_000_000) reject("specification exceeds reader limit");
      spec = parseSpecs(specText, new Set(rows.rows.map((r) => r.antt_name)));
      rows.check(spec.data);
      statements = lawStatements(manifestText, spec, read);
      source = new Source(engine, kernelPath, lawsPath);
      await source.load(proofPath);
      catalog = new Catalog(source, spec, rows);
    }

    const lawsText = file(lawsPath).toString("utf8");
    const { order, blocks: bendBlocks } = extractBendLawBlocks(lawsText);
    const { preds } = extractLawsHelpers(lawsText);
    const manifestObj = JSON.parse(manifestText) as {
      crate_name: string;
      laws?: { name: string; placement: string; rattle_fn: string }[];
    };

    // Extract verbatim #[total] pub fn blocks from src/laws.rt (and src/kernel.rt if needed).
    const rtBlockFiles = new Map<string, ReturnType<typeof extractRtBlocks>>();
    const getRtBlocks = (path: string) => {
      let m = rtBlockFiles.get(path);
      if (!m) { m = extractRtBlocks(read(path)); rtBlockFiles.set(path, m); }
      return m;
    };
    const rtByLaw = new Map<string, { full: string; label?: string; body: string; fn: string; module: boolean }>();
    for (const entry of manifestObj.laws ?? []) {
      const path = entry.placement === "laws_module" ? "src/laws.rt" : "src/kernel.rt";
      const fn = entry.rattle_fn.replace(/^laws::/, "");
      const blk = getRtBlocks(path).get(fn) ?? reject(`no verbatim law block ${fn} in ${path}`);
      rtByLaw.set(entry.name, { ...blk, fn, module: path === "src/laws.rt" });
    }

    // Verify exact law-set parity between LAWS.bend and Rattle crate.
    errors.push(...otherLaws(new Set(statements.keys()), source));

    const extended = (c: Claim): boolean =>
      c.op !== "≡" && c.op !== "≢" && (c.op !== "⊎" || c.parts.some(extended));
    // Iterate every law in statements (not only regex-matched `order`), so nothing is ever skipped.
    const allNames = [...new Set([...order.filter((n) => statements.has(n)), ...statements.keys()])];
    const pairs: LawPair[] = [];
    const erasedAdts = new Map<string, string[][]>();
    for (const name of allNames) {
      if (errors.some((e) => e.name === name)) continue;
      const statement = statements.get(name)!;
      const poly = statement.given.some((g) => !("op" in g) && g.type.includes(" "));
      if (poly || extended(statement.says) || statement.given.some((g) => "op" in g && extended(g))) {
        fb.push({ name, reason: poly ? "polymorphic law" : "extended proposition" });
        continue;
      }
      try {
        if (usesFloatBits(source, name, statement, catalog.models)) throw new NaNPayload(NAN_PAYLOAD_REASON);
        const outCheck = lawOutside(source, name);
        for (const [k, v] of outCheck.erased) erasedAdts.set(k, v);
        if (outCheck.less && !opts?.proved) {
          outside.push({ name, reason: outCheck.less });
          continue;
        }
      } catch (e) {
        if (e instanceof NaNPayload) {
          outside.push({ name, reason: e.message });
          for (const model of catalog.models.keys()) used.add(model);
          continue;
        }
        errors.push({ name, reason: source.explain(e) });
        continue;
      }

      const rtInfo = rtByLaw.get(name);
      const bendFull = bendBlocks.get(name);
      if (!bendFull) {
        fb.push({ name, reason: `law header not in core syntax: ${name}` });
        continue;
      }
      if (!rtInfo) {
        errors.push({ name, reason: `missing Rattle law block for ${name}` });
        continue;
      }
      try {
        const rt = parseRtLaw(rtInfo.fn, rtInfo.body, rtInfo.label);
        if (/\bSCon\s+\(*[^\s(\d]/.test(rtInfo.body)) fallback(`a character that is not a literal in ${name}`);
        if (showRtLaw(rt) !== oneBlank(rtInfo.full)) fallback(`rt verbatim mismatch on ${name}`);
        const bend = parseBendLaw(bendFull, new Set(preds.keys()));
        if (/\bNat\.is_gt\(/.test(bendFull)) fallback(`Nat.is_gt in ${name}`);
        if (showBendLaw(bend) !== bendFull) fallback(`bend verbatim mismatch on ${name}`);
        pairs.push({ name, rt, rtLength: rtInfo.full.length, module: rtInfo.module, bend, bendFull });
      } catch (e) {
        if (e instanceof Fallback) fb.push({ name, reason: e.message });
        else errors.push({ name, reason: message(e) });
      }
    }

    if (!pairs.length) return { checked, fallback: fb, outside, errors, used: [...used] };

    const manifestDefs = new Map(rows.rows.map((r) => [r.antt_name, r.bend_name]));
    const kernelAlias = source.kernelAlias ?? "K";
    copyFileSync(join(import.meta.dir, "bin.bend"), join(dirname(proofPath), "bin.bend"));
    let copiedLimitLemmas = false;
    const ensureLimitLemmas = () => {
      if (copiedLimitLemmas) return;
      for (const f of ["bin_lemmas.bend", "word_lemmas.bend", "law_limit_lemmas.bend"]) {
        copyFileSync(join(import.meta.dir, f), join(dirname(proofPath), f));
      }
      copiedLimitLemmas = true;
    };

    let lawsFile: string[] | undefined;
    let kernelFile: string[] | undefined;
    let specPartsFile: string[] | undefined;
    const build = (batch: readonly LawPair[]) => {
      try {
        const files = [
          ...(specPartsFile ??= specPartsProofs(specText)),
          ...(batch.some((p) => p.module) ? (lawsFile ??= lawsProofs(read("src/laws.rt"), manifestObj.crate_name, new Set([...rtByLaw.values()].map((l) => l.fn)))) : []),
          ...(batch.some((p) => !p.module) ? (kernelFile ??= kernelLawsProofs(read("src/kernel.rt"))) : []),
        ];
        return buildLawsCoreSource(source, catalog, spec, specText, manifestDefs, lawsText, kernelAlias, batch, files, erasedAdts);
      } catch (e) {
        if (e instanceof Fallback) return e.message;
        throw e;
      }
    };
    // The core says which laws it cannot state before Bend sees any of them.
    // Only those go to the reader. What Bend refuses below is an error.
    const able = pairs.filter((p) => {
      const built = build([p]);
      if (typeof built === "string") fb.push({ name: p.name, reason: built });
      return typeof built !== "string";
    });

    let files = 0;
    const halves = async (batch: readonly LawPair[]) => {
      const mid = Math.floor(batch.length / 2);
      await verifyBatch(batch.slice(0, mid));
      await verifyBatch(batch.slice(mid));
    };
    const verifyBatch = async (batch: readonly LawPair[]): Promise<void> => {
      const built = build(batch);
      // One table has one reading of e.g. ListNat. Laws that need different
      // ones get a file each, and each proof stays exactly as Bend saw it.
      if (typeof built === "string") return halves(batch);
      if (built.limitHelpers.length) ensureLimitLemmas();
      const path = files ? join(dirname(proofPath), `LawsCore${files + 1}.bend`) : proofPath;
      writeFileSync(path, built.source);
      try {
        const book = await source.checkFile(path);
        checkLawsProof(source, book, batch.map((p) => p.name), batch.some((p) => p.module), batch.some((p) => !p.module), erasedAdts);
        for (const h of built.limitHelpers) {
          if (book.tlds[`dom_lim_${h.name}`]?.$ !== "Def") reject(`missing theorem dom_lim_${h.name}`);
          for (let i = 0; i < h.clauses; i++) {
            for (const prefix of ["text_lim_", "reads_lim_", "mean_lim_"]) {
              if (book.tlds[`${prefix}${h.name}_${i}`]?.$ !== "Def") reject(`missing theorem ${prefix}${h.name}_${i}`);
            }
          }
        }
        for (const p of batch) {
          try {
            checkLawHeader(source, book, p.name, built.lawTexts.get(p.name)!, catalog.omitted);
            checked.push(p.name);
          } catch (e) {
            errors.push({ name: p.name, reason: source.explain(e) });
          }
        }
      } catch (e) {
        // A refused proof is an error, and never a reason to try the reader.
        // The other laws are checked again only to name the one at fault.
        const reason = source.explain(e);
        const limLoc = /Location:\s+(?:dom_lim_|text_lim_|reads_lim_|mean_lim_)(\w+)/.exec(reason);
        if (limLoc) {
          errors.push({ name: limLoc[1]!, reason });
          return;
        }
        const loc = /Location:\s+(?:text_rt_|reads_rt_|text_bend_|reads_bend_|from_rattle_|to_rattle_|real_from_rattle_|real_to_rattle_)(\w+)/.exec(reason);
        const failing = batch.find((p) => p.name === loc?.[1]) ?? batch.find((p) => `${p.name}_go` === loc?.[1]) ??
          (batch.length === 1 ? batch[0] : undefined);
        if (!failing) return halves(batch);
        errors.push({ name: failing.name, reason });
        if (batch.length > 1 && batch.length <= 10) await verifyBatch(batch.filter((p) => p !== failing));
        return;
      }
      files++;
      for (const u of built.used) used.add(u);
    };
    if (able.length) await verifyBatch(able);
    return { checked, fallback: fb, outside, errors, used: [...used], proofFile: files ? proofPath : undefined };
  } catch (e) {
    errors.push({ name: "crate", reason: message(e) });
    return { checked, fallback: fb, outside, errors, used: [] };
  }
}
