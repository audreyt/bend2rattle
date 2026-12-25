import { copyFileSync, mkdirSync, realpathSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { parseSpecs, type Specs } from "../antt.ts";
import { Source, type Book, type Engine } from "../book.ts";
import { Catalog, message } from "../catalog.ts";
import { file } from "../pins.ts";
import { crateName, lawItemBodies, lawStatements, links, stripRustCode } from "../contracts.ts";
import { reject } from "../source.ts";
import { NAN_PAYLOAD_REASON, NaNPayload } from "../tables.ts";
import { args, io, live } from "../types.ts";
import { isBendData } from "./spec.ts";
import { containerTypes, FallbackReason as Fallback, signatureTypes } from "./spec_common.ts";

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

const CORE_PATH = join(dirname(import.meta.path), "laws_core.bend");
const RULE = "# " + "-".repeat(75);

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

function forkBook(book: Book): Book {
  return {
    ...book,
    order: [...book.order],
    ctrs: { ...book.ctrs },
    tlds: { ...book.tlds },
    tmps: Object.fromEntries(Object.entries(book.tmps).map(([k, v]) => [k, new Map(v)])),
  };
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
  return s.tag === "Em" ? "C.Em{}" : `C.${s.tag}{${s.n}n}`;
}

type RtTerm =
  | { readonly tag: "Nm"; readonly s: string }
  | { readonly tag: "Nu"; readonly s: string }
  | { readonly tag: "Ap"; readonly f: RtTerm; readonly sep: Sep; readonly x: RtTerm }
  | { readonly tag: "Pa"; readonly t: RtTerm }
  | { readonly tag: "Op"; readonly o: string; readonly s1: Sep; readonly x: RtTerm; readonly s2: Sep; readonly y: RtTerm };

type RtClaim =
  | { readonly tag: "CEq" | "CNe"; readonly l: RtTerm; readonly s1: Sep; readonly s2: Sep; readonly r: RtTerm }
  | { readonly tag: "COr"; readonly a: RtClaim; readonly s1: Sep; readonly s2: Sep; readonly b: RtClaim }
  | { readonly tag: "CPa"; readonly c: RtClaim };

type RtBody =
  | { readonly tag: "LClaim"; readonly c: RtClaim }
  | { readonly tag: "LFor"; readonly vs: readonly string[]; readonly ty: string; readonly sa: Sep; readonly rest: RtBody }
  | { readonly tag: "LCond"; readonly c: RtClaim; readonly s1: Sep; readonly s2: Sep; readonly rest: RtBody };

type RtLaw = {
  readonly name: string;
  readonly s1: Sep;
  readonly s2: Sep;
  readonly label?: string;
  readonly lead: Sep;
  readonly body: RtBody;
  readonly trail: Sep;
  readonly s3: Sep;
};

type WsTok = [string, string];
const RT_TOK_RE = /\s+|&&|\|\||[()→≡≢⊎+\-*∷/%^:]|[^\s()→≡≢⊎+\-*∷/%^:]+/gu;

function lexWs(text: string): { lead: string; toks: WsTok[]; trail: string } {
  let pos = 0;
  let lead = "";
  const raw: WsTok[] = [];
  for (const m of text.matchAll(RT_TOK_RE)) {
    if (m.index !== pos) fallback(`unlexed text at ${pos}`);
    pos = m.index + m[0].length;
    const s = m[0];
    if (/^\s+$/.test(s)) {
      if (!raw.length) lead += s;
      else raw[raw.length - 1]![1] += s;
    } else {
      raw.push([s, ""]);
    }
  }
  if (pos !== text.length) fallback("unlexed trailing text");
  let trail = "";
  if (raw.length) {
    trail = raw[raw.length - 1]![1];
    raw[raw.length - 1]![1] = "";
  }
  return { lead, toks: raw, trail };
}

function buildRtTerm(items: [RtTerm, string][]): RtTerm {
  if (!items.length) fallback("empty AnTT term");
  const prec: readonly (readonly [readonly string[], boolean])[] = [
    [["||"], false],
    [["&&"], false],
    [["+", "-"], false],
    [["∷"], true],
    [["*", "/", "%"], false],
    [["^"], true],
  ];
  for (const [ops, rightAssoc] of prec) {
    const start = rightAssoc ? 0 : items.length - 1;
    const end = rightAssoc ? items.length : -1;
    const step = rightAssoc ? 1 : -1;
    for (let k = start; k !== end; k += step) {
      const [node, wsAfter] = items[k]!;
      if (node.tag === "Nm" && ops.includes(node.s)) {
        if (k === 0 || k + 1 >= items.length) fallback(`dangling operator ${node.s}`);
        const leftItems = items.slice(0, k).map(([n, w]): [RtTerm, string] => [n, w]);
        const wsBefore = leftItems[leftItems.length - 1]![1];
        leftItems[leftItems.length - 1]![1] = "";
        const rightItems = items.slice(k + 1);
        return {
          tag: "Op",
          o: node.s,
          s1: sepFromWs(wsBefore),
          x: buildRtTerm(leftItems),
          s2: sepFromWs(wsAfter),
          y: buildRtTerm(rightItems),
        };
      }
    }
  }
  let tree = items[0]![0];
  let sep = items[0]![1];
  for (let i = 1; i < items.length; i++) {
    const [node, ws] = items[i]!;
    tree = { tag: "Ap", f: tree, sep: sepFromWs(sep), x: node };
    sep = ws;
  }
  return tree;
}

function parseRtTerm(toks: readonly WsTok[]): RtTerm {
  const items: [RtTerm, string][] = [];
  for (let i = 0; i < toks.length;) {
    const [t, ws] = toks[i]!;
    if (t === "(") {
      if (ws !== "") fallback("space after '(' in AnTT term");
      let depth = 1;
      let j = i + 1;
      while (j < toks.length && depth > 0) {
        if (toks[j]![0] === "(") depth++;
        else if (toks[j]![0] === ")") depth--;
        j++;
      }
      if (depth !== 0 || j <= i + 2) fallback("unmatched or empty () in AnTT term");
      const inner = toks.slice(i + 1, j - 1);
      if (inner[inner.length - 1]![1] !== "") fallback("space before ')' in AnTT term");
      const closeWs = toks[j - 1]![1];
      items.push([{ tag: "Pa", t: parseRtTerm(inner) }, closeWs]);
      i = j;
    } else {
      const node: RtTerm = /^\d+$/.test(t) ? { tag: "Nu", s: t } : { tag: "Nm", s: t };
      items.push([node, ws]);
      i++;
    }
  }
  return buildRtTerm(items);
}

function splitTopLevel(toks: readonly WsTok[], target: string): { parts: WsTok[][]; seps: [Sep, Sep][] } {
  const parts: WsTok[][] = [];
  const seps: [Sep, Sep][] = [];
  let cur: WsTok[] = [];
  let depth = 0;
  for (const [t, ws] of toks) {
    if (t === "(") { depth++; cur.push([t, ws]); }
    else if (t === ")") { depth--; cur.push([t, ws]); }
    else if (depth === 0 && t === target) {
      if (!cur.length) fallback(`empty side before ${target}`);
      const wsBefore = cur[cur.length - 1]![1];
      cur[cur.length - 1]![1] = "";
      parts.push(cur);
      seps.push([sepFromWs(wsBefore), sepFromWs(ws)]);
      cur = [];
    } else {
      cur.push([t, ws]);
    }
  }
  parts.push(cur);
  return { parts, seps };
}

function parseRtClaim(toks: readonly WsTok[]): RtClaim {
  if (toks.length >= 2 && toks[0]![0] === "(" && toks[toks.length - 1]![0] === ")") {
    let depth = 0;
    let wraps = true;
    for (let i = 0; i < toks.length - 1; i++) {
      depth += Number(toks[i]![0] === "(") - Number(toks[i]![0] === ")");
      if (depth === 0) { wraps = false; break; }
    }
    if (wraps) {
      if (toks[0]![1] !== "" || toks[toks.length - 2]![1] !== "") fallback("space inside grouped claim");
      return { tag: "CPa", c: parseRtClaim(toks.slice(1, -1)) };
    }
  }
  const { parts, seps } = splitTopLevel(toks, "⊎");
  if (parts.length > 1) {
    let node = parseRtClaim(parts[parts.length - 1]!);
    for (let i = parts.length - 2; i >= 0; i--) {
      const [s1, s2] = seps[i]!;
      node = { tag: "COr", a: parseRtClaim(parts[i]!), s1, s2, b: node };
    }
    return node;
  }
  let depth = 0;
  for (let i = 0; i < toks.length; i++) {
    const [t, ws] = toks[i]!;
    if (t === "(") depth++;
    else if (t === ")") depth--;
    else if (depth === 0 && (t === "≡" || t === "≢")) {
      const left = toks.slice(0, i).map(([a, b]): WsTok => [a, b]);
      if (!left.length || i + 1 >= toks.length) fallback(`missing side of ${t}`);
      const ws1 = left[left.length - 1]![1];
      left[left.length - 1]![1] = "";
      const right = toks.slice(i + 1);
      return { tag: t === "≡" ? "CEq" : "CNe", l: parseRtTerm(left), s1: sepFromWs(ws1), s2: sepFromWs(ws), r: parseRtTerm(right) };
    }
  }
  fallback("cannot parse AnTT claim");
}

function parseRtLaw(name: string, s1: string, s2: string, body: string, s3: string, label?: string): RtLaw {
  const { lead, toks, trail } = lexWs(body);
  const { parts, seps } = splitTopLevel(toks, "→");
  let node: RtBody = { tag: "LClaim", c: parseRtClaim(parts[parts.length - 1]!) };
  for (let i = parts.length - 2; i >= 0; i--) {
    const part = parts[i]!;
    const [sepBefore, sepAfter] = seps[i]!;
    if (part.length >= 4 && part[0]![0] === "(" && part[part.length - 1]![0] === ")" && part.some(([t]) => t === ":")) {
      if (sepBefore.tag !== "Sp" || sepBefore.n !== 1) fallback("non-standard binder spacing before →");
      const inner = part.slice(1, -1);
      const colons = inner.flatMap(([t], idx) => (t === ":" ? [idx] : []));
      if (colons.length !== 1 || colons[0] !== inner.length - 2 || colons[0]! < 1) fallback("malformed binder");
      const vs = inner.slice(0, colons[0]!).map(([t]) => t);
      const ty = inner[colons[0]! + 1]![0];
      node = { tag: "LFor", vs, ty, sa: sepAfter, rest: node };
    } else {
      node = { tag: "LCond", c: parseRtClaim(part), s1: sepBefore, s2: sepAfter, rest: node };
    }
  }
  return { name, s1: sepFromWs(s1), s2: sepFromWs(s2), label, lead: sepFromWs(lead), body: node, trail: sepFromWs(trail), s3: sepFromWs(s3) };
}

function showRtTerm(t: RtTerm): string {
  switch (t.tag) {
    case "Nm": case "Nu": return t.s;
    case "Ap": return showRtTerm(t.f) + showSep(t.sep) + showRtTerm(t.x);
    case "Pa": return `(${showRtTerm(t.t)})`;
    case "Op": return showRtTerm(t.x) + showSep(t.s1) + t.o + showSep(t.s2) + showRtTerm(t.y);
  }
}

function showRtClaim(c: RtClaim): string {
  switch (c.tag) {
    case "CEq": return showRtTerm(c.l) + showSep(c.s1) + "≡" + showSep(c.s2) + showRtTerm(c.r);
    case "CNe": return showRtTerm(c.l) + showSep(c.s1) + "≢" + showSep(c.s2) + showRtTerm(c.r);
    case "COr": return showRtClaim(c.a) + showSep(c.s1) + "⊎" + showSep(c.s2) + showRtClaim(c.b);
    case "CPa": return `(${showRtClaim(c.c)})`;
  }
}

function showRtBody(l: RtBody): string {
  switch (l.tag) {
    case "LClaim": return showRtClaim(l.c);
    case "LFor": return `(${l.vs.join(" ")} : ${l.ty}) →${showSep(l.sa)}${showRtBody(l.rest)}`;
    case "LCond": return showRtClaim(l.c) + showSep(l.s1) + "→" + showSep(l.s2) + showRtBody(l.rest);
  }
}

function showRtLaw(r: RtLaw): string {
  return `#[total]${showSep(r.s1)}pub fn ${r.name}()${showSep(r.s2)}ensures ${r.label ? `${r.label} ` : ""}{${showSep(r.lead)}${showRtBody(r.body)}${showSep(r.trail)}}${showSep(r.s3)}{}`;
}

function emitRtTerm(t: RtTerm): string {
  switch (t.tag) {
    case "Nm": return `C.Nm{${quote(t.s)}}`;
    case "Nu": return `C.Nu{${quote(t.s)}}`;
    case "Ap": return `C.Ap{${emitRtTerm(t.f)}, ${emitSep(t.sep)}, ${emitRtTerm(t.x)}}`;
    case "Pa": return `C.Pa{${emitRtTerm(t.t)}}`;
    case "Op": return `C.Op{${quote(t.o)}, ${emitSep(t.s1)}, ${emitRtTerm(t.x)}, ${emitSep(t.s2)}, ${emitRtTerm(t.y)}}`;
  }
}

function emitRtClaim(c: RtClaim): string {
  switch (c.tag) {
    case "CEq": case "CNe": return `C.${c.tag}{${emitRtTerm(c.l)}, ${emitSep(c.s1)}, ${emitSep(c.s2)}, ${emitRtTerm(c.r)}}`;
    case "COr": return `C.COr{${emitRtClaim(c.a)}, ${emitSep(c.s1)}, ${emitSep(c.s2)}, ${emitRtClaim(c.b)}}`;
    case "CPa": return `C.CPa{${emitRtClaim(c.c)}}`;
  }
}

function emitRtBody(l: RtBody): string {
  switch (l.tag) {
    case "LClaim": return `C.LClaim{${emitRtClaim(l.c)}}`;
    case "LFor": return `C.LFor{[${l.vs.map(quote).join(", ")}], ${quote(l.ty)}, ${emitSep(l.sa)}, ${emitRtBody(l.rest)}}`;
    case "LCond": return `C.LCond{${emitRtClaim(l.c)}, ${emitSep(l.s1)}, ${emitSep(l.s2)}, ${emitRtBody(l.rest)}}`;
  }
}

function emitRtLaw(r: RtLaw): string {
  const lbl = r.label ? `Some{${quote(r.label)}}` : "None{}";
  return `C.RtLaw{${quote(r.name)}, ${emitSep(r.s1)}, ${emitSep(r.s2)}, ${lbl}, ${emitSep(r.lead)}, ${emitRtBody(r.body)}, ${emitSep(r.trail)}, ${emitSep(r.s3)}}`;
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
  | { readonly tag: "BPEq" | "BPNe"; readonly l: BT; readonly s1: Sep; readonly s2: Sep; readonly r: BT; readonly s3: Sep; readonly s4: Sep; readonly ty: string }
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
      const ty = this.s.slice(this.i, j);
      this.i = j + 1;
      return { tag, l, s1, s2, r, s3, s4, ty };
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
    case "BPEq": return `{${showBt(p.l)}${showSep(p.s1)}==${showSep(p.s2)}${showBt(p.r)}${showSep(p.s3)}:${showSep(p.s4)}${p.ty}}`;
    case "BPNe": return `{${showBt(p.l)}${showSep(p.s1)}!=${showSep(p.s2)}${showBt(p.r)}${showSep(p.s3)}:${showSep(p.s4)}${p.ty}}`;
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
    case "BVar": case "BNat": case "BStr": return `C.${t.tag}{${quote(t.s)}}`;
    case "BSucc": return `C.BSucc{${emitBt(t.x)}}`;
    case "BCons": return `C.BCons{${emitBt(t.h)}, ${emitSep(t.s1)}, ${emitSep(t.s2)}, ${emitBt(t.t)}}`;
    case "BCon": return `C.BCon{${quote(t.name)}, ${emitBt(t.args)}}`;
    case "BCall": return `C.BCall{${quote(t.name)}, [${t.tpls.map(quote).join(", ")}], ${emitBt(t.args)}}`;
    case "BList": return `C.BList{${emitBt(t.items)}}`;
    case "BTNil": return "C.BTNil{}";
    case "BTOne": return `C.BTOne{${emitSep(t.pre)}, ${emitBt(t.x)}}`;
    case "BTMore": return `C.BTMore{${emitSep(t.pre)}, ${emitBt(t.x)}, ${emitBt(t.rest)}}`;
  }
}

function emitBProp(p: BProp): string {
  switch (p.tag) {
    case "BPEq": case "BPNe":
      return `C.${p.tag}{${emitBt(p.l)}, ${emitSep(p.s1)}, ${emitSep(p.s2)}, ${emitBt(p.r)}, ${emitSep(p.s3)}, ${emitSep(p.s4)}, ${quote(p.ty)}}`;
    case "BPAnd": case "BPOrBar":
      return `C.${p.tag}{${emitBProp(p.a)}, ${emitSep(p.s1)}, ${emitSep(p.s2)}, ${emitBProp(p.b)}}`;
    case "BPOrCall":
      return `C.BPOrCall{${emitBProp(p.a)}, ${emitSep(p.s1)}, ${emitBProp(p.b)}}`;
    case "BPPred":
      return `C.BPPred{${quote(p.name)}, ${emitBt(p.args)}}`;
  }
}

function emitBLaw(b: BLaw): string {
  switch (b.tag) {
    case "BLawEnd": return `C.BLawEnd{${emitSep(b.lead)}, ${emitBProp(b.prop)}}`;
    case "BLawForVal": return `C.BLawForVal{C.${b.q}{}, ${quote(b.name)}, ${quote(b.ty)}, ${emitBLaw(b.rest)}}`;
    case "BLawForProp": return `C.BLawForProp{C.${b.q}{}, ${quote(b.name)}, ${emitBProp(b.prop)}, ${emitBLaw(b.rest)}}`;
  }
}

function emitBendLaw(b: BendLaw): string {
  return `C.BendLaw{${quote(b.name)}, ${emitBLaw(b.body)}}`;
}

// ===========================================================================
// 2. Soundness pre-check via Source + Catalog (red/laws + less/outside rules)
// ===========================================================================

type Open = { $: string; k: string; q: { $: string }; A: Open; B: (v: object) => Open; T: Open; x: Open[] };

function checkLawAgainstBook(
  catalog: Catalog,
  name: string,
  statement: ReturnType<typeof lawStatements> extends Map<string, infer V> ? V : never,
): { less?: string } {
  const { bend, book } = catalog.source;
  const decl = book.tlds[`L:${name}`];
  if (decl?.$ !== "Def") reject("LAWS.bend does not have it");
  const hasFloatBitsExpr = (e: { head: string; args: { head: string; args: unknown[] }[] }): boolean => {
    if (catalog.models.get(e.head) === "bits" || e.head === "b2r_bits.to_bits") return true;
    if (e.head === "b2r_bits.of_bits" && e.args.length === 2 &&
        (e.args[1]!.args.length > 0 || !/^\d+$/.test(e.args[1]!.head))) return true;
    return e.args.some((a) => hasFloatBitsExpr(a as typeof e));
  };
  const hasFloatBitsClaim = (claim: typeof statement.says): boolean =>
    claim.op === "⊎" ? claim.parts.some(hasFloatBitsClaim) : claim.sides.some(hasFloatBitsExpr);
  const hasBendFloatBits = (node: unknown): boolean => {
    if (!node || typeof node !== "object") return false;
    if ("$" in node && node.$ === "Ref" && "k" in node && node.k === "F32.bits") return true;
    return Object.values(node).some(hasBendFloatBits);
  };
  if (hasFloatBitsClaim(statement.says) ||
      statement.given.some((g) => "op" in g && hasFloatBitsClaim(g)) ||
      hasBendFloatBits(JSON.parse(bend.term_key(bend.term_lower(decl.T))))) {
    throw new NaNPayload(NAN_PAYLOAD_REASON);
  }
  const open = (t: Open) => bend.term_wnf(book, t) as Open;
  const names: string[] = [];
  const show = (t: Open) => catalog.source.show(bend.term_lower(t, names.length), names);
  const rtValues = statement.given.filter((g): g is { name: string; type: string } => !("op" in g));
  let valueIdx = 0;
  let less: string | undefined;

  const compare = (type: string, equation: boolean) => {
    for (const f of catalog.inside(type, names)) {
      if (f.type.startsWith("@") || io(f.type)) less ??= `Rattle does not have every ${f.type}`;
      else if (equation && f.type === "F32") less ??= "Rattle has one NaN, and Bend has many";
      else if (equation && f.erased && !f.proof) less ??= `Rattle does not have ${f.name}, which is a part of ${type}`;
    }
  };

  const denied = (t: Open) => {
    if (t.$ !== "All") return;
    const [from, to] = [open(t.A), open(t.B({ $: "Var", k: "_", i: names.length }))];
    return from.$ === "Eql" && to.$ === "ADT" && to.k === "Empty" ? from : undefined;
  };
  const isClaim = (t: Open): boolean => {
    if (t.$ === "Eql" || denied(t) !== undefined) return true;
    if (t.$ === "ADT" && t.k === "Either") return t.x.slice(-2).every((x) => isClaim(open(x)));
    if (t.$ === "ADT" && t.k === "Sigma") {
      const a = open(t.x[2]!);
      const bLam = bend.term_force(t.x[3]!) as { $: string; f?: (v: object) => Open };
      if (!isClaim(a) || bLam?.$ !== "Lam" || typeof bLam.f !== "function") return false;
      return isClaim(open(bLam.f({ $: "Var", k: "_", i: names.length })));
    }
    return false;
  };
  const inspectClaim = (t: Open) => {
    const eq = denied(t) ?? t;
    if (eq.$ === "Eql") { compare(show(eq.T), true); return; }
    if (t.$ === "ADT" && t.k === "Either") {
      for (const arm of t.x.slice(-2)) inspectClaim(open(arm));
      return;
    }
    if (t.$ === "ADT" && t.k === "Sigma") {
      inspectClaim(open(t.x[2]!));
      const bLam = bend.term_force(t.x[3]!) as { f: (v: object) => Open };
      inspectClaim(open(bLam.f({ $: "Var", k: "_", i: names.length })));
    }
  };

  const validateValueType = (shown: string, t: Open) => {
    compare(shown, false);
    if (["Nat", "U32", "Char", "Bool", "F32"].includes(shown)) {
      const next = rtValues[valueIdx];
      const expected = shown === "Bool" ? "Bool" : shown === "F32" ? "b2r_float.Float" : "ℕ";
      if (next && next.type === expected) valueIdx++;
      return;
    }
    const next = rtValues[valueIdx];
    const adt = t.$ === "ADT" ? book.tlds[t.k] : undefined;
    if (adt?.$ === "ADT") {
      const targetName = next?.type;
      const matchesDirectly = targetName !== undefined && targetName === catalog.target(shown);
      if (matchesDirectly) {
        // Validate ADT registration and constructor/field shapes against specs/Lib.antt
        // (catches unchecked-law-adt and type-name-collision).
        catalog.register(shown, targetName);
        const vs = catalog.variants(shown, targetName);
        // Recursively validate element ADTs of List/Maybe/Pair if present in specs.
        for (const v of vs) {
          for (const f of v.fields) {
            if (!f.erased && !f.proof && !["Nat", "U32", "Char", "Bool", "F32"].includes(f.type)) {
              const ft = catalog.target(f.type);
              if (catalog.data.has(ft) && f.type !== shown) {
                catalog.register(f.type, ft);
                catalog.variants(f.type, ft);
              }
            }
          }
        }
        valueIdx++;
        return;
      }
      // Single-constructor record unpacked into its live fields in src/laws.rt (e.g. Booking).
      if (adt.c.length === 1) {
        const ctor = adt.c[0]!;
        let f = open(t.x.reduce<Open>((T, x) => open(T).B(x), ctor.T as Open));
        while (f.$ === "All") {
          const fa = open(f.A);
          if (isClaim(fa)) inspectClaim(fa);
          else validateValueType(show(f.A), fa);
          f = open(f.B({ $: "Var", k: f.k, i: names.length }));
        }
        return;
      }
      if (targetName) {
        catalog.register(shown, targetName);
        catalog.variants(shown, targetName);
      }
    }
  };

  let cur = open(decl.T as Open);
  while (cur.$ === "All" && !denied(cur)) {
    const a = open(cur.A);
    if (isClaim(a)) inspectClaim(a);
    else validateValueType(show(cur.A), a);
    const i = names.push(cur.k) - 1;
    cur = open(cur.B({ $: "Var", k: cur.k, i }));
  }
  inspectClaim(cur);
  return { less };
}

// ===========================================================================
// 3. Extract verbatim law blocks, predicates, proof records, literals
// ===========================================================================

function extractRtBlocks(text: string): Map<string, { full: string; s1: string; s2: string; label?: string; body: string; s3: string }> {
  // Use the exact same Rust lexical stripping as contracts.ts so inline `//`
  // comments, block comments, raw strings, and string literals can never diverge.
  const normalized = text.replace(/\r\n/g, "\n");
  const expected = lawItemBodies(normalized);
  const clean = stripRustCode(normalized);
  const out = new Map<string, { full: string; s1: string; s2: string; label?: string; body: string; s3: string }>();
  const re = /#\[total\]([ \n]+)pub fn (\w+)\(\)([ \n]+)ensures (?:(\w+) )?\{([^{}]*)\}([ \n]*)\{[ \n]*\}/g;
  for (const m of clean.matchAll(re)) {
    const name = m[2]!;
    if (out.has(name)) reject(`duplicate law ${name}`);
    const body = m[5]!;
    const canonical = expected.get(name);
    if (canonical === undefined || body.replace(/\s+/g, " ").trim() !== canonical) {
      reject(`law block ${name} does not match parsed Rust contract`);
    }
    out.set(name, { full: m[0], s1: m[1]!, s2: m[3]!, label: m[4], body, s3: m[6]! });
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
  const visitTerm = (t: RtTerm, bound: ReadonlySet<string>) => {
    if (t.tag === "Nm") {
      if (!bound.has(t.s) && t.s !== "[]") refs.add(t.s);
    } else if (t.tag === "Ap") {
      visitTerm(t.f, bound);
      visitTerm(t.x, bound);
    } else if (t.tag === "Pa") {
      visitTerm(t.t, bound);
    } else if (t.tag === "Op") {
      visitTerm(t.x, bound);
      visitTerm(t.y, bound);
    }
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
  "K", "Nat", "Bool", "String", "List", "Maybe", "Char", "U32", "F32",
  "Pair", "Either", "Word", "Array", "Empty", "Equal", "Cmp", "Result",
]);

function collectBendUses(trees: readonly BendLaw[]) {
  const found = new Map<string, readonly string[]>();
  const annotations = new Set<string>();
  const checkQual = (s: string) => {
    for (const m of s.matchAll(/(?<![\w.])([A-Za-z_]\w*)\./g)) {
      if (!CORE_QUALIFIERS.has(m[1]!)) fallback(`non-K module qualifier ${m[1]}`);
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
      case "BPPred": visitBt(p.args); break;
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
  readonly rtFull: string;
  readonly bend: BendLaw;
  readonly bendFull: string;
}

function rtHasPlusOne(t: RtBody | RtClaim | RtTerm): boolean {
  switch (t.tag) {
    case "Op": return (t.o === "+" && t.y.tag === "Nu" && t.y.s === "1") || rtHasPlusOne(t.x) || rtHasPlusOne(t.y);
    case "Ap": return rtHasPlusOne(t.f) || rtHasPlusOne(t.x);
    case "Pa": return rtHasPlusOne(t.t);
    case "Nm": case "Nu": return false;
    case "CEq": case "CNe": return rtHasPlusOne(t.l) || rtHasPlusOne(t.r);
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
  lawPairs: readonly LawPair[],
): { source: string; used: string[]; lawTexts: Map<string, string> } {
  const { helperDefs, preds, proofRecords } = extractLawsHelpers(lawsText);

  // Find every AnTT name and type referenced across the laws to check.
  const usedRtRefs = new Set<string>();
  const usedRtTypes = new Set<string>();
  for (const p of lawPairs) collectRtNames(p.rt.body, usedRtRefs, usedRtTypes);

  const stripSpecs = (s: string) => (s.startsWith("specs.") ? s.slice(6) : s);
  const qualifiedRefs = new Set([...usedRtRefs].filter((s) => s.startsWith("specs.")));
  const qualifiedTypes = new Set([...usedRtTypes].filter((s) => s.startsWith("specs.")));
  const usedNames = new Set([...usedRtRefs, ...usedRtTypes].map(stripSpecs));
  // The law in Bend has to keep its meaning if the statement of Rattle names something else.
  for (const { bendFull } of lawPairs) {
    const called = new Set([...bendFull.matchAll(/([A-Za-z][\w.]*)\(/g)].map((m) => m[1]!.replace(/^K\./, "")));
    for (const [antt, bend] of manifestDefs) if (called.has(bend)) usedNames.add(antt);
    for (const [, name] of bendFull.matchAll(/\bK\.(\w+)\{/g)) {
      for (const [tname, ctors] of spec.data) {
        for (const c of ctors.keys()) {
          if (c === name || c === `Mk${name}` || catalog.ctorBendName(tname, c) === name) usedNames.add(c);
        }
      }
    }
  }
  const { tplCalls, annotations } = collectBendUses(lawPairs.map((p) => p.bend));

  // Keep the original spelling for the exact printer, but look up the
  // quantity Bend assigned to List<T>, +List<T> and explicit forms alike.
  const spellings = new Map<string, string>();
  for (const ty of annotations) {
    if (/^\+?(List|Maybe)</.test(ty)) spellings.set(ty, source.normalize(ty, []));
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
  const batchTypes = [...signatureTypes(catalog, usedNames), ...[...annotations].map((t) => spellings.get(t) ?? t)];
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
    } else if (kernelAdts.has(bendAdt)) {
      const code = makeCode(tname);
      tyByAntt.set(tname, code);
      types.set(code, { code, antt: tname, bend: `K.${bendAdt}`, el: `K.${bendAdt}`, realEl: `K.${bendAdt}`, kind: "kernel" });
    } else if (proofRecords.has(tname)) {
      const code = makeCode(tname);
      tyByAntt.set(tname, code);
      types.set(code, {
        code, antt: tname, bend: tname, el: `Ops_${tname}(ops)`, realEl: `L.${tname}`,
        kind: "proof_record", rec: proofRecords.get(tname)!,
      });
    } else if (lawsAdts.has(bendAdt)) {
      const code = makeCode(tname);
      tyByAntt.set(tname, code);
      types.set(code, { code, antt: tname, bend: bendAdt, el: `L.${bendAdt}`, realEl: `L.${bendAdt}`, kind: "laws_adt" });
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
        const bend = container(tname, "List", types.get(elemCode)!.el);
        const code = makeCode(tname);
        tyByAntt.set(tname, code);
        types.set(code, {
          code, antt: tname, bend, el: bend, realEl: bend, kind: "list", elem: elemCode,
        });
        listTypes.push({ code, elem: elemCode, nilC: nilC[0]![0], conC: conC[0]![0] });
        progress = true;
      } else if (entries.length === 2 && nilC.length === 1 && someC.length === 1) {
        const elemCode = tyByAntt.get(someC[0]![1][0]!);
        if (!elemCode) continue;
        const bend = container(tname, "Maybe", types.get(elemCode)!.el);
        const code = makeCode(tname);
        tyByAntt.set(tname, code);
        types.set(code, {
          code, antt: tname, bend, el: bend, realEl: bend, kind: "maybe", elem: elemCode,
        });
        maybeTypes.push({ code, elem: elemCode, noneC: nilC[0]![0], someC: someC[0]![0] });
        progress = true;
      } else if (entries.length === 1 && entries[0]![0].startsWith("Tuple") && entries[0]![1].length === 2) {
        const c0 = tyByAntt.get(entries[0]![1][0]!);
        const c1 = tyByAntt.get(entries[0]![1][1]!);
        if (!c0 || !c1) continue;
        const b0 = types.get(c0)!.bend;
        const b1 = types.get(c1)!.bend;
        spellings.set(`${b0} & ${b1}`, `Pair(${b0}, ${b1})`);
        const code = makeCode(tname);
        tyByAntt.set(tname, code);
        types.set(code, {
          code, antt: tname, bend: `Pair(${b0}, ${b1})`, el: `Pair(${b0}, ${b1})`,
          realEl: `Pair(${b0}, ${b1})`, kind: "pair",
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
        const bname = catalog.ctorBendName(tname, cname) ?? (cname === `Mk${bendAdt}` && kadts.includes(bendAdt) ? bendAdt : cname);
        const decl = source.book.tlds[`K:${bendAdt}`];
        const ctor = decl?.$ === "ADT" ? decl.c.find((c) => c.k === `K:${bname}`) : undefined;
        // Skip constructors with erased Bend fields not present in AnTT.
        if (ctor && ctor.n !== fcodes.length) continue;
        ctrs.set(cname, { bname: `K.${bname}`, args: fcodes, ret: code, kind: "plain" });
        bendCtrs.set(`K.${bname}`, { bname: `K.${bname}`, args: fcodes, ret: code });
      } else if (info.kind === "laws_adt") {
        const bendAdt = catalog.adtBend.get(tname) ?? tname;
        const ladts = lawsAdts.get(bendAdt)!;
        const bname = catalog.ctorBendName(tname, cname) ?? (cname === `Mk${bendAdt}` && ladts.includes(bendAdt) ? bendAdt : cname);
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

  // Classify used specs.defs into string literals and functions.
  const literals = new Map<string, { valStr: string; rhs: string; tree: RtTerm }>();
  const funcs = new Map<string, FuncEntry>();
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
    const argTs = def.types.slice(0, -1);
    const retT = def.types[def.types.length - 1]!;
    if (litEqs.has(anttName) && argTs.length === 0 && retT === "Text") {
      const rhs = litEqs.get(anttName)!;
      const next = /\blit_\w+\b/.exec(rhs)?.[0];
      if (next && !names.includes(next)) names.push(next);
      const { toks } = lexWs(rhs);
      literals.set(anttName, { valStr: litText(anttName), rhs, tree: parseRtTerm(toks) });
      continue;
    }
    const acodes = argTs.map((t) => tyByAntt.get(t)!);
    const rcode = tyByAntt.get(retT)!;
    const bname = manifestDefs.get(anttName) ?? (helperDefs.has(anttName) ? anttName : undefined);
    if (!bname) fallback(`no Bend mapping for ${anttName}`);
    let bendKey: string;
    let realExpr: string;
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
      bendKey = `K.${bname}`;
      realExpr = `K.${bname}`;
    }
    const usesPr = acodes.some((c) => types.get(c)!.kind === "proof_record") || types.get(rcode)!.kind === "proof_record";
    funcs.set(anttName, { antt: anttName, field: `f_${anttName}`, args: acodes, ret: rcode, bendKey, realExpr, usesPr });
  }

  // ---- Emit Bend code ----
  const imports = ["import Base"];
  for (const imp of source.imports) if (imp !== "import Base") imports.push(imp);
  imports.push("import ./laws_core.bend as C");

  const out: string[] = [imports.join("\n"), "", RULE, "# Crate table (abstract Ops, types, and trie-dispatched name lookup).", RULE];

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
    const predArg = pm[2]!;
    const pred = preds.get(predName);
    if (!pred || pred.params.length !== 1) fallback(`unsupported predicate ${predName}`);
    const [pvar, pty] = pred.params[0]!;
    const callMap = new Map<string, string>([
      ["Nat.is_le", "p_leb"], ["Nat.is_lt", "p_ltb"], ["Nat.is_eq", "p_eqb"], ["Bool.not", "p_not"],
      ...plainFuncs.map((f): [string, string] => [f.bendKey, f.field]),
    ]);
    const usedFields: string[] = [];
    const opsPredBody = pred.body.replace(/([A-Za-z_][A-Za-z0-9_.]*)\(/g, (m, fn: string) => {
      const fld = callMap.get(fn);
      if (!fld) return m;
      if (!usedFields.includes(fld)) usedFields.push(fld);
      return `${fld}(`;
    });
    const mkParams = [...usedFields.map((fld) => `-${fld}: ${sigByField.get(fld)!}`), `-${pvar}: ${pty}`].join(", ");
    out.push(`def mk_${predName}(${mkParams}) -> Type:\n  ${opsPredBody}\n`);
    const liveS = rec.live.map(([fn, ft]) => `${fn}: ${ft}`).join(", ");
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

  // AddOne(ops) for `x + 1` <-> `1n+x`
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
  out.push(`def bad(-ops: Ops) -> C.Val<Ty, El(ops)>:\n  C.Val{Bad{}, Unit{}}\n`);
  out.push(`def mk_num(-ops: Ops, n: Nat) -> C.Val<Ty, El(ops)>:\n  C.Val{Num{}, n}\n`);
  out.push(`def bend_succ(-ops: Ops, v: C.Val<Ty, El(ops)>) -> C.Val<Ty, El(ops)>:\n  match v:\n    case C.Val{Num{}, n}: C.Val{Num{}, 1n+n}\n    case _: bad(ops)\n`);

  // rt_type_of / bend_type_of (via trie)
  const rtTyEntries: [string, string][] = [];
  for (const c of codes) {
    const antt = types.get(c)!.antt;
    rtTyEntries.push([antt, `${c}{}`]);
    if (qualifiedTypes.has(`specs.${antt}`)) rtTyEntries.push([`specs.${antt}`, `${c}{}`]);
  }
  emitTrieDispatch(out, "rt_type_of", "Ty", "", "", "Bad{}", rtTyEntries);
  const bendTypes = new Map([...types.values()].map((t) => [t.bend, `${t.code}{}`]));
  for (const [spelling, canonical] of spellings) {
    const code = bendTypes.get(canonical);
    if (code) bendTypes.set(spelling, code);
  }
  emitTrieDispatch(out, "bend_type_of", "Ty", "", "", "Bad{}", [...bendTypes]);

  // same_val, diff_val, same_val_at, diff_val_at (returning Empty on Bad{} or mismatched tag)
  for (const [mode, opSym] of [["same", "=="], ["diff", "!="]] as const) {
    for (const c of codes) {
      const el = types.get(c)!.el;
      out.push(`def ${mode}_${c}(-ops: Ops, -x: ${el}, v: C.Val<Ty, El(ops)>) -> Type:\n  match v:\n    case C.Val{${c}{}, y}: {x ${opSym} y : ${el}}\n    case _: Empty\n`);
    }
    out.push(
      `def ${mode}_val(-ops: Ops, u: C.Val<Ty, El(ops)>, v: C.Val<Ty, El(ops)>) -> Type:\n  match u:\n` +
      codes.map((c) => `    case C.Val{${c}{}, x}: ${mode}_${c}(ops, x, v)`).join("\n") +
      `\n    case _: Empty\n`,
    );
    for (const c of codes) {
      out.push(`def ${mode}_at_${c}(-ops: Ops, u: C.Val<Ty, El(ops)>, v: C.Val<Ty, El(ops)>) -> Type:\n  match u:\n    case C.Val{${c}{}, x}: ${mode}_${c}(ops, x, v)\n    case _: Empty\n`);
    }
    out.push(
      `def ${mode}_val_at(-ops: Ops, ty: Ty, u: C.Val<Ty, El(ops)>, v: C.Val<Ty, El(ops)>) -> Type:\n  match ty:\n` +
      codes.map((c) => `    case ${c}{}: ${mode}_at_${c}(ops, u, v)`).join("\n") +
      `\n    case Bad{}: Empty\n`,
    );
  }

  // Constructors, literals, functions
  const listPat = (acodes: readonly string[]) => {
    let pat = "Nil{}";
    for (let i = acodes.length - 1; i >= 0; i--) pat = `Con{C.Val{${acodes[i]!}{}, a${i}}, ${pat}}`;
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
      ? `C.Val{${c.ret}{}, SCon{Char.from_u32(U32.from_nat(a0)), a1}}`
      : `C.Val{${c.ret}{}, ${c.bname}{${fieldsS(c.args.length)}}}`;
    out.push(`def ${hname}(-ops: Ops, xs: List<&2, C.Val<Ty, El(ops)>>) -> C.Val<Ty, El(ops)>:\n  match xs:\n    case ${listPat(c.args)}: ${body}\n    case _: bad(ops)\n`);
    addRtEntry(anttC, hname);
  }

  for (const [litName, { valStr }] of literals) {
    const hname = `l_${litName}`;
    out.push(`def ${hname}(-ops: Ops, xs: List<&2, C.Val<Ty, El(ops)>>) -> C.Val<Ty, El(ops)>:\n  match xs:\n    case Nil{}: C.Val{${textCode!}{}, ${quote(valStr)}}\n    case _: bad(ops)\n`);
    addRtEntry(litName, hname);
  }

  for (const [bendC, c] of bendCtrs) {
    const hname = `bc_${bendC.replace(/\W/g, "_")}`;
    out.push(`def ${hname}(-ops: Ops, xs: List<&2, C.Val<Ty, El(ops)>>) -> C.Val<Ty, El(ops)>:\n  match xs:\n    case ${listPat(c.args)}: C.Val{${c.ret}{}, ${c.bname}{${fieldsS(c.args.length)}}}\n    case _: bad(ops)\n`);
    bendCtrEntries.push([bendC, `${hname}(ops, xs)`]);
  }

  const emitOpsFn = (hname: string, fld: string, acodes: readonly string[], rcode: string, swap = false) => {
    const callExpr = acodes.length === 0 ? "fn" : swap ? "fn(a1, a0)" : `fn(${fieldsS(acodes.length)})`;
    if (grouped) {
      const { g, idx } = fieldLoc.get(fld)!;
      const gPat = `OpsG${g}{${groups[g]!.map((_, i) => (i === idx ? "fn" : "_")).join(", ")}}`;
      const oPat = `Ops{${groups.map((_, i) => (i === g ? "gg" : "_")).join(", ")}}`;
      out.push(
        `def ${hname}_g(-ops: Ops, gg: OpsG${g}, xs: List<&2, C.Val<Ty, El(ops)>>) -> C.Val<Ty, El(ops)>:\n` +
        `  match gg xs:\n` +
        `    case ${gPat} ${listPat(acodes)}: C.Val{${rcode}{}, ${callExpr}}\n` +
        `    case _ _: bad(ops)\n`,
      );
      out.push(
        `def ${hname}(ops: Ops, xs: List<&2, C.Val<Ty, El(ops)>>) -> C.Val<Ty, El(ops)>:\n` +
        `  match ops:\n` +
        `    case ${oPat}: ${hname}_g(ops, gg, xs)\n`,
      );
    } else {
      out.push(
        `def ${hname}(ops: Ops, xs: List<&2, C.Val<Ty, El(ops)>>) -> C.Val<Ty, El(ops)>:\n` +
        `  match ops xs:\n` +
        `    case ${flatPat({ [fld]: "fn" })} ${listPat(acodes)}: C.Val{${rcode}{}, ${callExpr}}\n` +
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
    out, "name_val_t", "C.Val<Ty, El(ops)>",
    "+ops: Ops, +xs: List<&2, C.Val<Ty, El(ops)>>", "ops, xs", "bad(ops)", rtEntries,
  );
  out.push(`def name_val(+ops: Ops, +s: String, +xs: List<&2, C.Val<Ty, El(ops)>>) -> C.Val<Ty, El(ops)>:\n  name_val_t(ops, xs, s)\n`);

  // call_name (CPS for proof records)
  const prCtrs = [...ctrs.entries()].filter(([, c]) => c.kind === "proof_record");
  if (!prCtrs.length) {
    out.push(`def call_name(+ops: Ops, +s: String, +xs: List<&2, C.Val<Ty, El(ops)>>, k: C.Val<Ty, El(ops)> -> Type) -> Type:\n  k(name_val(ops, s, xs))\n`);
  } else {
    if (prCtrs.length > 1) fallback("multiple proof records in laws");
    const [anttC, c] = prCtrs[0]!;
    const tname = c.bname;
    const h = prHelpers.get(tname)!;
    const pat = flatPat(Object.fromEntries(h.usedFields.map((fld) => [fld, fld])));
    const liveNames = h.rec.live.map(([fn]) => fn);
    let lpat = "Nil{}";
    for (let i = c.args.length - 1; i >= 0; i--) lpat = `Con{C.Val{${c.args[i]!}{}, ${liveNames[i]!}}, ${lpat}}`;
    const predExpr = `mk_${h.predName}(${h.usedFields.join(", ")}, ${h.predArg})`;
    out.push(
      `def mk_${anttC}(ops: Ops, xs: List<&2, C.Val<Ty, El(ops)>>, k: C.Val<Ty, El(ops)> -> Type) -> Type:\n` +
      `  match ops xs:\n` +
      `    case ${pat} ${lpat}:\n` +
      `      C.epair(${predExpr}, @-real: ${predExpr} -> k(C.Val{${c.ret}{}, P_${tname}{${liveNames.join(", ")}, real}}))\n` +
      `    case _ _: k(bad(ops))\n`,
    );
    out.push(
      `def call_name_go(hit: Bool, +ops: Ops, +s: String, +xs: List<&2, C.Val<Ty, El(ops)>>, k: C.Val<Ty, El(ops)> -> Type) -> Type:\n` +
      `  match hit:\n` +
      `    case True{}: mk_${anttC}(ops, xs, k)\n` +
      `    case False{}: k(name_val(ops, s, xs))\n`,
    );
    const hitCond = qualifiedRefs.has(`specs.${anttC}`)
      ? `Bool.or(String.eq(s, ${quote(anttC)}), String.eq(s, ${quote(`specs.${anttC}`)}))`
      : `String.eq(s, ${quote(anttC)})`;
    out.push(
      `def call_name(+ops: Ops, +s: String, +xs: List<&2, C.Val<Ty, El(ops)>>, k: C.Val<Ty, El(ops)> -> Type) -> Type:\n` +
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
        `def do_${fld}_g(-ops: Ops, gg: OpsG${g}, x: C.Val<Ty, El(ops)>, y: C.Val<Ty, El(ops)>) -> C.Val<Ty, El(ops)>:\n` +
        `  match gg x y:\n` +
        `    case ${gPat} C.Val{${acode}{}, a0} C.Val{${acode}{}, a1}: C.Val{${rcode}{}, fn(a0, a1)}\n` +
        `    case _ _ _: bad(ops)\n`,
      );
      out.push(
        `def do_${fld}(ops: Ops, x: C.Val<Ty, El(ops)>, y: C.Val<Ty, El(ops)>) -> C.Val<Ty, El(ops)>:\n` +
        `  match ops:\n` +
        `    case ${oPat}: do_${fld}_g(ops, gg, x, y)\n`,
      );
    } else {
      out.push(
        `def do_${fld}(ops: Ops, x: C.Val<Ty, El(ops)>, y: C.Val<Ty, El(ops)>) -> C.Val<Ty, El(ops)>:\n` +
        `  match ops x y:\n` +
        `    case ${flatPat({ [fld]: "fn" })} C.Val{${acode}{}, a0} C.Val{${acode}{}, a1}: C.Val{${rcode}{}, fn(a0, a1)}\n` +
        `    case _ _ _: bad(ops)\n`,
      );
    }
  }
  let opChain = "bad(ops)";
  for (const [sign, [, , , fld]] of Object.entries(ANTT_OPS).reverse()) {
    opChain = `Bool.pick(C.Val<Ty, El(ops)>, String.eq(o, ${quote(sign)}), do_${fld}(ops, x, y), ${opChain})`;
  }
  out.push(`def op_val(+ops: Ops, +o: String, +x: C.Val<Ty, El(ops)>, +y: C.Val<Ty, El(ops)>) -> C.Val<Ty, El(ops)>:\n  ${opChain}\n`);

  // Bend helpers: bend_str, bend_cons, bend_list, bend_ctr, bend_call, bend_pred
  out.push(textCode
    ? `def bend_str(-ops: Ops, s: String) -> C.Val<Ty, El(ops)>:\n  C.Val{${textCode}{}, s}\n`
    : `def bend_str(-ops: Ops, s: String) -> C.Val<Ty, El(ops)>:\n  bad(ops)\n`);

  if (listTypes.length) {
    const { code: lc, elem: ec } = listTypes[0]!;
    out.push(
      `def bend_cons(-ops: Ops, h: C.Val<Ty, El(ops)>, tl: C.Val<Ty, El(ops)>) -> C.Val<Ty, El(ops)>:\n` +
      `  match h tl:\n` +
      `    case C.Val{${ec}{}, x} C.Val{${lc}{}, xs}: C.Val{${lc}{}, Con{x, xs}}\n` +
      `    case _ _: bad(ops)\n`,
    );
    out.push(
      `def bend_list(-ops: Ops, xs: List<&2, C.Val<Ty, El(ops)>>) -> C.Val<Ty, El(ops)>:\n` +
      `  match xs:\n` +
      `    case Nil{}: C.Val{${lc}{}, Nil{}}\n` +
      `    case Con{h, r}: bend_cons(ops, h, bend_list(ops, r))\n`,
    );
  } else {
    out.push(`def bend_cons(-ops: Ops, h: C.Val<Ty, El(ops)>, tl: C.Val<Ty, El(ops)>) -> C.Val<Ty, El(ops)>:\n  bad(ops)\n`);
    out.push(`def bend_list(-ops: Ops, xs: List<&2, C.Val<Ty, El(ops)>>) -> C.Val<Ty, El(ops)>:\n  bad(ops)\n`);
  }

  emitTrieDispatch(
    out, "bend_ctr_t", "C.Val<Ty, El(ops)>",
    "+ops: Ops, +xs: List<&2, C.Val<Ty, El(ops)>>", "ops, xs", "bad(ops)", bendCtrEntries,
  );
  out.push(`def bend_ctr(+ops: Ops, +s: String, +xs: List<&2, C.Val<Ty, El(ops)>>) -> C.Val<Ty, El(ops)>:\n  bend_ctr_t(ops, xs, s)\n`);

  emitTrieDispatch(
    out, "bend_call_t", "C.Val<Ty, El(ops)>",
    "+ops: Ops, +xs: List<&2, C.Val<Ty, El(ops)>>", "ops, xs", "bad(ops)", bendCallEntries,
  );
  out.push(`def bend_call(+ops: Ops, +s: String, +xs: List<&2, C.Val<Ty, El(ops)>>) -> C.Val<Ty, El(ops)>:\n  bend_call_t(ops, xs, s)\n`);

  // Named predicates (e.g. Real)
  const usedPreds = [...preds.entries()].filter(([pname]) => [...prHelpers.values()].some((h) => h.predName === pname));
  // Also include predicates used directly in any law even without a proof record.
  for (const [pname, pinfo] of preds) {
    if (usedPreds.some(([k]) => k === pname)) continue;
    if (pinfo.params.length === 1 && [...types.values()].some((ti) => ti.bend === pinfo.params[0]![1])) {
      // Emit standalone Ops_<pname> if not already emitted for a proof record
      const [pvar, pty] = pinfo.params[0]!;
      const callMap = new Map<string, string>([
        ["Nat.is_le", "p_leb"], ["Nat.is_lt", "p_ltb"], ["Nat.is_eq", "p_eqb"], ["Bool.not", "p_not"],
        ...plainFuncs.map((f): [string, string] => [f.bendKey, f.field]),
      ]);
      const usedFields: string[] = [];
      const opsPredBody = pinfo.body.replace(/([A-Za-z_][A-Za-z0-9_.]*)\(/g, (m, fn: string) => {
        const fld = callMap.get(fn);
        if (!fld) return m;
        if (!usedFields.includes(fld)) usedFields.push(fld);
        return `${fld}(`;
      });
      const mkParams = [...usedFields.map((fld) => `-${fld}: ${sigByField.get(fld)!}`), `-${pvar}: ${pty}`].join(", ");
      out.push(`def mk_${pname}(${mkParams}) -> Type:\n  ${opsPredBody}\n`);
      const pat = flatPat(Object.fromEntries(usedFields.map((fld) => [fld, fld])));
      out.push(`def Ops_${pname}(ops: Ops, -${pvar}: ${pty}) -> Type:\n  match ops:\n    case ${pat}: mk_${pname}(${usedFields.join(", ")}, ${pvar})\n`);
      usedPreds.push([pname, pinfo]);
    }
  }
  if (!usedPreds.length) {
    out.push(`def bend_pred(+ops: Ops, +s: String, +xs: List<&2, C.Val<Ty, El(ops)>>) -> Type:\n  Empty\n`);
  } else {
    if (usedPreds.length > 1) fallback("multiple predicates in laws");
    const [pname, pinfo] = usedPreds[0]!;
    const pcode = [...types.values()].find((ti) => ti.bend === pinfo.params[0]![1])!.code;
    out.push(
      `def pred_${pname}(+ops: Ops, xs: List<&2, C.Val<Ty, El(ops)>>) -> Type:\n` +
      `  match xs:\n` +
      `    case Con{C.Val{${pcode}{}, a0}, Nil{}}: Ops_${pname}(ops, a0)\n` +
      `    case _: Empty\n` +
      `def bend_pred_go(hit: Bool, +ops: Ops, xs: List<&2, C.Val<Ty, El(ops)>>) -> Type:\n` +
      `  match hit:\n` +
      `    case True{}: pred_${pname}(ops, xs)\n` +
      `    case False{}: Empty\n` +
      `def bend_pred(+ops: Ops, +s: String, +xs: List<&2, C.Val<Ty, El(ops)>>) -> Type:\n` +
      `  bend_pred_go(String.eq(s, ${quote(pname)}), ops, xs)\n`,
    );
  }

  // Thin wrappers instantiating the standalone core templates ONCE for this crate!
  out.push(
    `def eval_lit(+ops: Ops, t: C.T, +xs: List<&2, C.Val<Ty, El(ops)>>) -> C.Val<Ty, El(ops)>:\n` +
    `  C.eval_lit(~Ops, ~Ty, ~El, ~bad, ~mk_num, ~name_val, ~op_val, ops, t, xs)\n`,
  );
  out.push(
    `def says_rt(+ops: Ops, r: C.RtLaw, qs: List<&2, Bool>) -> Type:\n` +
    `  C.says_rt(~Ops, ~Ty, ~El, ~is_bad, ~bad, ~mk_num, ~rt_type_of, ~same_val, ~diff_val, ~call_name, ~op_val, ops, r, qs)\n`,
  );
  out.push(
    `def says_bend(+ops: Ops, b: C.BendLaw) -> Type:\n` +
    `  C.says_bend(~Ops, ~Ty, ~El, ~is_bad, ~bad, ~mk_num, ~bend_succ, ~bend_type_of, ~same_val_at, ~diff_val_at, ~bend_str, ~bend_cons, ~bend_list, ~bend_ctr, ~bend_call, ~bend_pred, ops, b)\n`,
  );

  // ---- Emit string literal proofs ----
  if (literals.size) {
    out.push("", RULE, "# String literal definitions from specs/Lib.antt.", RULE);
    for (const [litName, { valStr, rhs, tree }] of literals) {
      out.push(`def t_${litName}() -> C.T:\n  ${emitRtTerm(tree)}\n`);
      out.push(`law text_${litName}:\n  {C.cat(["${litName} = ", C.show_t(t_${litName}())]) == ${quote(`${litName} = ${rhs}`)} : String}\ndef text_${litName}():\n  {==}\n`);
      out.push(`law reads_${litName}:\n  {C.term_reads(t_${litName}(), 0n) == True{} : Bool}\ndef reads_${litName}():\n  {==}\n`);
      out.push(`law mean_${litName}:\n  {eval_lit(real_ops(), t_${litName}(), Nil{}) == C.Val{${textCode!}{}, ${quote(valStr)}} : C.Val<Ty, El(real_ops())>}\ndef mean_${litName}():\n  {==}\n`);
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
      case "BCon": return `${lawsAdts.has(t.name) || [...lawsAdts.values()].some((cs) => cs.includes(t.name)) ? `L.${t.name}` : t.name}{${qualBt(t.args)}}`;
      case "BCall": {
        const nm = helperDefs.has(t.name) ? `L.${t.name}` : t.name;
        const tpls = t.tpls.map((x) => `~${x}, `).join("");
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
        const ty = helperTypes.has(p.ty) ? `L.${p.ty}` : p.ty;
        return `{${qualBt(p.l)} ${p.tag === "BPEq" ? "==" : "!="} ${qualBt(p.r)} : ${ty}}`;
      }
      case "BPAnd": return `Pair(${qualBp(p.a)}, ${qualBp(p.b)})`;
      case "BPOrBar": case "BPOrCall": return `Or(${qualBp(p.a)}, ${qualBp(p.b)})`;
      case "BPPred": return `${helperDefs.has(p.name) ? `L.${p.name}` : p.name}(${qualBt(p.args)})`;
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
  for (const { name, rt, rtFull, bend, bendFull } of lawPairs) {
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
      isBendData(catalog, spellings.get(b.ty!) ?? (helperTypes.has(b.ty!) ? `L.${b.ty}` : b.ty!))));

    const qsFlags: boolean[] = [];
    let rcur = rt.body;
    while (rcur.tag !== "LClaim") {
      if (rcur.tag === "LCond") qsFlags.push(false);
      rcur = rcur.rest;
    }
    const hasPr = bendBinders.some((b) => b.kind === "pr");
    if (hasPr) for (let i = 0; i < qsFlags.length; i++) qsFlags[i] = true;
    const qsExpr = qsFlags.some(Boolean) ? `[${qsFlags.map((q) => (q ? "True{}" : "False{}")).join(", ")}]` : "Nil{}";

    const usesSucc = bendHasSucc(bend) && rtHasPlusOne(rt.body);
    const hasAnd = bendBinders.some((b) => b.kind === "and");
    const usedGs = opsGroupsUsed(bend);

    out.push(`# --- ${name} ---`);
    out.push(`def rt_${name}() -> C.RtLaw:\n  ${emitRtLaw(rt)}\n`);
    out.push(`law text_rt_${name}:\n  {C.show_rt(rt_${name}()) == ${quote(rtFull)} : String}\ndef text_rt_${name}():\n  {==}\n`);
    out.push(`law reads_rt_${name}:\n  {C.rt_reads(rt_${name}()) == True{} : Bool}\ndef reads_rt_${name}():\n  {==}\n`);
    out.push(`def bend_${name}() -> C.BendLaw:\n  ${emitBendLaw(bend)}\n`);
    out.push(`law text_bend_${name}:\n  {C.show_bend(bend_${name}()) == ${quote(bendFull)} : String}\ndef text_bend_${name}():\n  {==}\n`);
    out.push(`law reads_bend_${name}:\n  {C.bend_reads(bend_${name}()) == True{} : Bool}\ndef reads_bend_${name}():\n  {==}\n`);

    if (!hasPr && !hasAnd && !usesSucc) {
      const vlist = bendBinders.map((_, i) => `v${i}`);
      const bodyP = vlist.length ? `${vlist.join(" => ")} => proved(${vlist.join(", ")})` : "proved";
      const bodyG = vlist.length ? `${vlist.join(" => ")} => given(${vlist.join(", ")})` : "given";
      out.push(
        `law from_rattle_${name}:\n  for +ops: Ops\n  for proved: says_rt(ops, rt_${name}(), ${qsExpr})\n  says_bend(ops, bend_${name}())\n` +
        `def from_rattle_${name}(ops, proved):\n${wrapMatchOps(usedGs, bodyP)}\n`,
      );
      out.push(
        `law to_rattle_${name}:\n  for +ops: Ops\n  for given: says_bend(ops, bend_${name}())\n  says_rt(ops, rt_${name}(), ${qsExpr})\n` +
        `def to_rattle_${name}(ops, given):\n${wrapMatchOps(usedGs, bodyG)}\n`,
      );
    } else if (hasAnd) {
      const pParams: string[] = [], pCalls: string[] = [], gParams: string[] = [], gCalls: string[] = [];
      const andVars: string[] = [];
      bendBinders.forEach((b, i) => {
        if (b.kind === "and") {
          andVars.push(`v${i}`);
          pParams.push(`v${i}`);
          pCalls.push(`v${i}_a`, `v${i}_b`);
          gParams.push(`v${i}_a`, `v${i}_b`);
          gCalls.push(`Tuple{v${i}_a, v${i}_b}`);
        } else {
          pParams.push(`v${i}`);
          pCalls.push(`v${i}`);
          gParams.push(`v${i}`);
          gCalls.push(`v${i}`);
        }
      });
      const andMatch = `match ${andVars.join(" ")}:\n      case ${andVars.map((v) => `Tuple{${v}_a, ${v}_b}`).join(" ")}:\n        proved(${pCalls.join(", ")})`;
      out.push(
        `law from_rattle_${name}:\n  for +ops: Ops\n  for proved: says_rt(ops, rt_${name}(), ${qsExpr})\n  says_bend(ops, bend_${name}())\n` +
        `def from_rattle_${name}(ops, proved, ${pParams.join(", ")}):\n${wrapMatchOps(usedGs, andMatch)}\n`,
      );
      out.push(
        `law to_rattle_${name}:\n  for +ops: Ops\n  for given: says_bend(ops, bend_${name}())\n  says_rt(ops, rt_${name}(), ${qsExpr})\n` +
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
          case "BCon": return `${t.name}{${btOps(t.args)}}`;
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
      const conclTy = bendConcl.ty === tname ? `P_${tname}<mk_${h.predName}(${h.usedFields.join(", ")})>` : bendConcl.ty;
      const bodyProp = `{${btOps(bendConcl.l)} ${opSym} ${btOps(bendConcl.r)} : ${conclTy}}`;
      if (prCount !== 1) fallback(`proof-record binder used ${prCount} times in ${name}`);
      let goalProp = bodyProp.replaceAll(`P_${tname}{${liveNames.join(", ")}, rr0}`, "b");
      const unwrap = `C.epair_val(${predExpr}, @-rr0: ${predExpr} -> ${bodyProp}, proved(${liveNames.join(", ")}, r))(r)`;
      const wrapTo = `C.EPair{h, rr0 => given(P_${tname}{${liveNames.join(", ")}, rr0})}`;
      out.push(
        `law from_rattle_${name}_go:\n` +
        opsFields.map((f) => `  for -${f.name}: ${f.sig}\n`).join("") +
        `  for proved: says_rt(${allOpsPat}, rt_${name}(), ${qsExpr})\n` +
        `  for b: P_${tname}<mk_${h.predName}(${h.usedFields.join(", ")})>\n` +
        `  ${goalProp}\n` +
        `def from_rattle_${name}_go(${opsFields.map((f) => f.name).join(", ")}, proved, b):\n` +
        `  match b:\n` +
        `    case P_${tname}{${liveNames.map((n) => `+${n}`).join(", ")}, r}:\n` +
        `      ${unwrap}\n`,
      );
      out.push(
        `law from_rattle_${name}:\n  for +ops: Ops\n  for proved: says_rt(ops, rt_${name}(), ${qsExpr})\n  says_bend(ops, bend_${name}())\n` +
        `def from_rattle_${name}(ops, proved):\n  match ops:\n    case ${allOpsPat}: from_rattle_${name}_go(${opsFields.map((f) => f.name).join(", ")}, proved)\n`,
      );
      out.push(
        `law to_rattle_${name}:\n  for +ops: Ops\n  for given: says_bend(ops, bend_${name}())\n  says_rt(ops, rt_${name}(), ${qsExpr})\n` +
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
      out.push(
        `law from_rattle_${name}:\n  for +ops: Ops\n  for add1: AddOne(ops)\n  for proved: says_rt(ops, rt_${name}(), ${qsExpr})\n  says_bend(ops, bend_${name}())\n` +
        `def from_rattle_${name}(ops, add1, proved, ${vlist.join(", ")}):\n` +
        matchAll(`%add1(${innerS}) : {${lhsS} == _ : Nat}\n          proved(${vlist.join(", ")})`) + "\n",
      );
      out.push(
        `law to_rattle_${name}:\n  for +ops: Ops\n  for add1: AddOne(ops)\n  for given: says_bend(ops, bend_${name}())\n  says_rt(ops, rt_${name}(), ${qsExpr})\n` +
        `def to_rattle_${name}(ops, add1, given, ${vlist.join(", ")}):\n` +
        matchAll(`%Equal.sym(Nat, o_add(${innerS}, 1n), 1n+${innerS}, add1(${innerS})) : {${lhsS} == _ : Nat}\n          given(${vlist.join(", ")})`) + "\n",
      );
    }

    // ---- Concrete grounding at real_ops() ----
    const cBinders: [string, string, string][] = [];
    let cCur = bend.body;
    while (cCur.tag !== "BLawEnd") {
      const q = cCur.q === "BQ0" ? "-" : cCur.q === "BQ2" ? "+" : "";
      if (cCur.tag === "BLawForVal") {
        cBinders.push([q, cCur.name, helperTypes.has(cCur.ty) ? `L.${cCur.ty}` : cCur.ty]);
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
        `law real_from_rattle_${name}:\n  for proved: says_rt(real_ops(), rt_${name}(), ${qsExpr})\n${cForLines}  ${cConcl}\n` +
        `def real_from_rattle_${name}(proved, ${bn}):\n  match ${bn}:\n    case L.${h.rec.ctr}{${lv}, r}: from_rattle_${name}(real_ops(), proved, P_${tname}{${lv}, r})\n`,
      );
      out.push(
        `law real_to_rattle_${name}:\n  for given: ${cArrow}\n  says_rt(real_ops(), rt_${name}(), ${qsExpr})\n` +
        `def real_to_rattle_${name}(given):\n  to_rattle_${name}(real_ops(), b => given(of_P_${tname}(b)))\n`,
      );
    } else if (usesSucc) {
      const cLhs = cConcl.slice(1).split(" == ", 1)[0]!;
      const cRhsInner = cConcl.split(" == 1n+", 2)[1]!.split(" : ", 1)[0]!;
      const cArgsS = cVnames.join(", ");
      // succ consumes its operand, and the law is applied to the same
      // variables. So both directions take what can be shared as `+`.
      const goFor = cBinders.map(([q, nm, ty], i) => `  for ${shared[i] ? "+" : q}${nm}: ${ty}\n`).join("");
      out.push(
        `law real_from_rattle_${name}_go:\n  for proved: says_rt(real_ops(), rt_${name}(), ${qsExpr})\n${goFor}  ${cConcl}\n` +
        `def real_from_rattle_${name}_go(proved, ${cArgsS}):\n  %C.succ(${cRhsInner}) : {${cLhs} == _ : Nat}\n  proved(${cArgsS})\n`,
      );
      out.push(
        `law real_from_rattle_${name}:\n  for proved: says_rt(real_ops(), rt_${name}(), ${qsExpr})\n${cForLines}  ${cConcl}\n` +
        `def real_from_rattle_${name}(proved, ${cArgsS}):\n  real_from_rattle_${name}_go(proved, ${cArgsS})\n`,
      );
      out.push(
        `law real_to_rattle_${name}_go:\n  for given: ${cArrow}\n${goFor}  {${cLhs} == Nat.add(${cRhsInner}, 1n) : Nat}\n` +
        `def real_to_rattle_${name}_go(given, ${cArgsS}):\n  %Equal.sym(Nat, Nat.add(${cRhsInner}, 1n), 1n+${cRhsInner}, C.succ(${cRhsInner})) : {${cLhs} == _ : Nat}\n  given(${cArgsS})\n`,
      );
      out.push(
        `law real_to_rattle_${name}:\n  for given: ${cArrow}\n  says_rt(real_ops(), rt_${name}(), ${qsExpr})\n` +
        `def real_to_rattle_${name}(given, ${cArgsS}):\n  real_to_rattle_${name}_go(given, ${cArgsS})\n`,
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
            fromArgs.push(`C.cast_ge_to_le(${a}, ${b}, ${rhsC}, ${nm})`);
            toArgs.push(`C.cast_le_to_ge(${a}, ${b}, ${rhsC}, ${nm})`);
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
        fromSteps.push(`  %Equal.sym(Bool, Nat.is_ge(${a}, ${b}), Nat.is_le(${b}, ${a}), C.ge_eq_le(${a}, ${b})) : ${before}_${after}`);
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
        toSteps.push(`  %C.ge_eq_le(${a}, ${b}) : ${tb}_${ta}`);
        curT = `${tb}Nat.is_ge(${a}, ${b})${ta}`;
      }
      const cArgsS = cVnames.join(", ");
      out.push(
        `law real_from_rattle_${name}_go:\n  for proved: says_rt(real_ops(), rt_${name}(), ${qsExpr})\n${goForFrom.join("")}  ${cConcl}\n` +
        `def real_from_rattle_${name}_go(proved, ${cArgsS}):\n${fromSteps.length ? fromSteps.join("\n") + "\n" : ""}  from_rattle_${name}(real_ops(), proved, ${fromArgs.join(", ")})\n`,
      );
      out.push(
        `law real_from_rattle_${name}:\n  for proved: says_rt(real_ops(), rt_${name}(), ${qsExpr})\n${cForLines}  ${cConcl}\n` +
        `def real_from_rattle_${name}(proved, ${cArgsS}):\n  real_from_rattle_${name}_go(proved, ${cArgsS})\n`,
      );
      out.push(
        `law real_to_rattle_${name}_go:\n  for given: ${cArrow}\n${goForTo.join("")}  ${leConcl}\n` +
        `def real_to_rattle_${name}_go(given, ${cArgsS}):\n${toSteps.length ? toSteps.join("\n") + "\n" : ""}  given(${toArgs.join(", ")})\n`,
      );
      out.push(
        `law real_to_rattle_${name}:\n  for given: ${cArrow}\n  says_rt(real_ops(), rt_${name}(), ${qsExpr})\n` +
        `def real_to_rattle_${name}(given, ${cArgsS}):\n  real_to_rattle_${name}_go(given, ${cArgsS})\n`,
      );
    } else {
      const callArgs = cVnames.length ? `, ${cVnames.join(", ")}` : "";
      out.push(
        `law real_from_rattle_${name}:\n  for proved: says_rt(real_ops(), rt_${name}(), ${qsExpr})\n${cForLines}  ${cConcl}\n` +
        `def real_from_rattle_${name}(proved${callArgs}):\n  from_rattle_${name}(real_ops(), proved${callArgs})\n`,
      );
      const gWrap = cVnames.length ? `${cVnames.join(" => ")} => given(${cVnames.join(", ")})` : "given";
      out.push(
        `law real_to_rattle_${name}:\n  for given: ${cArrow}\n  says_rt(real_ops(), rt_${name}(), ${qsExpr})\n` +
        `def real_to_rattle_${name}(given):\n  to_rattle_${name}(real_ops(), ${gWrap})\n`,
      );
    }
  }

  return { source: out.join("\n") + "\n", used: [...literals.keys()], lawTexts };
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
      laws?: { name: string; placement: string; rattle_fn: string }[];
    };

    // Extract verbatim #[total] pub fn blocks from src/laws.rt (and src/kernel.rt if needed).
    const rtBlockFiles = new Map<string, ReturnType<typeof extractRtBlocks>>();
    const getRtBlocks = (path: string) => {
      let m = rtBlockFiles.get(path);
      if (!m) { m = extractRtBlocks(read(path)); rtBlockFiles.set(path, m); }
      return m;
    };
    const rtByLaw = new Map<string, { full: string; s1: string; s2: string; label?: string; body: string; s3: string; fn: string }>();
    for (const entry of manifestObj.laws ?? []) {
      const path = entry.placement === "laws_module" ? "src/laws.rt" : "src/kernel.rt";
      const fn = entry.rattle_fn.replace(/^laws::/, "");
      const blk = getRtBlocks(path).get(fn) ?? reject(`no verbatim law block ${fn} in ${path}`);
      rtByLaw.set(entry.name, { ...blk, fn });
    }

    // Verify exact law-set parity between LAWS.bend and Rattle crate.
    for (const [key, d] of Object.entries(source.book.tlds)) {
      if (key.startsWith("L:") && d.$ === "Def" && d.l && !statements.has(key.slice(2))) {
        errors.push({ name: key.slice(2), reason: "Rattle does not prove it" });
      }
    }
    for (const name of statements.keys()) {
      const d = source.book.tlds[`L:${name}`];
      if (!d || d.$ !== "Def" || !d.l) errors.push({ name, reason: "LAWS.bend does not have it" });
    }

    // Per-law pre-check (ADT validation + less/outside + exact parsing).
    // Iterate every law in statements (not only regex-matched `order`), so nothing is ever skipped.
    const allNames = [...new Set([...order.filter((n) => statements.has(n)), ...statements.keys()])];
    const pairs: LawPair[] = [];
    for (const name of allNames) {
      if (errors.some((e) => e.name === name)) continue;
      const statement = statements.get(name)!;
      try {
        const { less } = checkLawAgainstBook(catalog, name, statement);
        if (less && !opts?.proved) {
          outside.push({ name, reason: less });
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
        const rt = parseRtLaw(rtInfo.fn, rtInfo.s1, rtInfo.s2, rtInfo.body, rtInfo.s3, rtInfo.label);
        if (/\bSCon\s+\(*[^\s(\d]/.test(rtInfo.body)) fallback(`a character that is not a literal in ${name}`);
        if (showRtLaw(rt) !== rtInfo.full) fallback(`rt verbatim mismatch on ${name}`);
        const bend = parseBendLaw(bendFull, new Set(preds.keys()));
        if (/\bNat\.is_gt\(/.test(bendFull)) fallback(`Nat.is_gt in ${name}`);
        if (showBendLaw(bend) !== bendFull) fallback(`bend verbatim mismatch on ${name}`);
        pairs.push({ name, rt, rtFull: rtInfo.full, bend, bendFull });
      } catch (e) {
        if (e instanceof Fallback) fb.push({ name, reason: e.message });
        else errors.push({ name, reason: message(e) });
      }
    }

    if (!pairs.length) return { checked, fallback: fb, outside, errors, used: [...used] };

    const manifestDefs = new Map(rows.rows.map((r) => [r.antt_name, r.bend_name]));
    copyFileSync(CORE_PATH, join(dirname(proofPath), "laws_core.bend"));

    const build = (batch: readonly LawPair[]) => {
      try {
        return buildLawsCoreSource(source, catalog, spec, specText, manifestDefs, lawsText, batch);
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
      const path = files ? join(dirname(proofPath), `LawsCore${files + 1}.bend`) : proofPath;
      writeFileSync(path, built.source);
      const book = forkBook(engine.base);
      try {
        await engine.bend.book_load(book, path, "", new Map(engine.seen));
        engine.bend.book_valid(book, engine.base.order.length);
        if (book.hols !== 0) reject("unfinished proof file");
        for (const [k, d] of Object.entries(book.tlds)) {
          if (d.$ === "Def" && d.u && !(k in engine.base.tlds)) reject(`unsafe definition in proof file: ${k}`);
        }
        for (const { name } of batch) {
          for (const prefix of ["text_rt_", "reads_rt_", "text_bend_", "reads_bend_", "from_rattle_", "to_rattle_", "real_from_rattle_", "real_to_rattle_"]) {
            if (!(prefix + name in book.tlds)) reject(`missing theorem ${prefix}${name}`);
          }
        }
      } catch (e) {
        // A refused proof is an error, and never a reason to try the reader.
        // The other laws are checked again only to name the one at fault.
        const reason = source.explain(e);
        const loc = /Location:\s+(?:text_rt_|reads_rt_|text_bend_|reads_bend_|from_rattle_|to_rattle_|real_from_rattle_|real_to_rattle_)(\w+)/.exec(reason);
        const failing = batch.find((p) => p.name === loc?.[1]) ?? batch.find((p) => `${p.name}_go` === loc?.[1]) ??
          (batch.length === 1 ? batch[0] : undefined);
        if (!failing) return halves(batch);
        errors.push({ name: failing.name, reason });
        if (batch.length > 1 && batch.length <= 10) await verifyBatch(batch.filter((p) => p !== failing));
        return;
      }
      files++;
      for (const p of batch) {
        const decl = source.book.tlds[`L:${p.name}`];
        const cLawText = built.lawTexts.get(p.name)!;
        let matches = false;
        try {
          matches = decl?.$ === "Def" && source.agree(source.states(cLawText, []), decl.T, 0, catalog.omitted);
        } catch {
          matches = false;
        }
        if (!matches) {
          errors.push({ name: p.name, reason: `core law ${p.name} does not match L.${p.name} in LAWS.bend` });
          continue;
        }
        checked.push(p.name);
      }
      for (const u of built.used) used.add(u);
    };
    if (able.length) await verifyBatch(able);
    return { checked, fallback: fb, outside, errors, used: [...used], proofFile: files ? proofPath : undefined };
  } catch (e) {
    errors.push({ name: "crate", reason: message(e) });
    return { checked, fallback: fb, outside, errors, used: [] };
  }
}
