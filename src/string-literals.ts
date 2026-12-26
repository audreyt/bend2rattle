import type { ListLiteral, LTerm } from "./loader.ts";
import type { IrDef, IrExpr, IrType } from "./ir.ts";
import { literalName, type Names } from "./names.ts";
import { mentions } from "./mentions.ts";
import type { StructuralTypes } from "./structural.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

/** The word inside a `U32` literal, or inside an `F32` one. */
export function decodeU32Lit(word: LTerm | undefined, ctor: "U32" | "F32" = "U32"): number | null {
  if (word?.$ !== "Ctr" || word.k !== ctor || word.x.length !== 1) return null;
  let [cur] = word.x;
  let value = 0;
  let shift = 0;
  while (cur?.$ === "Ctr" && cur.k === "WCon" && cur.x.length === 2) {
    const [bit, tail] = cur.x;
    if (bit?.$ !== "Ctr" || shift >= 32) return null;
    if (bit.k === "True") value += 2 ** shift;
    else if (bit.k !== "False") return null;
    shift++;
    cur = tail;
  }
  return cur?.$ === "Ctr" && cur.k === "WNil" && cur.x.length === 0 ? value : null;
}

function decodeCharLit(term: LTerm, ctx: string): string | null {
  if (term.$ !== "Ctr" || term.k !== "Chr" || term.x.length !== 1) return null;
  const cp = decodeU32Lit(term.x[0]);
  if (cp === null) return null;
  // Validate each Bend Char before JS can fuse two surrogates or UTF-8 can replace one.
  if (cp > 0x10ffff || (cp >= 0xd800 && cp <= 0xdfff)) {
    throw new Bend2RattleUnsupportedError(ctx, `not a Unicode scalar: U+${cp.toString(16)}`);
  }
  return String.fromCodePoint(cp);
}

export function decodeStringLit(term: LTerm, ctx: string): string | null {
  const chars: string[] = [];
  let cur = term;
  while (cur.$ === "Ctr" && cur.k === "SCon" && cur.x.length === 2) {
    const [head, tail] = cur.x;
    if (!head || !tail) return null;
    const ch = decodeCharLit(head, ctx);
    if (ch === null) return null;
    chars.push(ch);
    cur = tail;
  }
  return cur.$ === "Ctr" && cur.k === "SNil" && cur.x.length === 0 ? chars.join("") : null;
}

// Bend and Rust share these escapes, not JSON's \u0000, \b or \f.
// Escape raw characters once: the six characters \u0000 must stay six.
export function quoteString(s: string): string {
  let escaped = "";
  for (const ch of s) {
    switch (ch) {
      case '"': escaped += '\\"'; break;
      case "\\": escaped += "\\\\"; break;
      case "\0": escaped += "\\0"; break;
      case "\n": escaped += "\\n"; break;
      case "\r": escaped += "\\r"; break;
      case "\t": escaped += "\\t"; break;
      default:
        // Rattle takes no control characters, and nobody could see the others.
        escaped += /[\p{Cc}\p{Cf}\p{Zl}\p{Zp}]/u.test(ch) ? `\\u{${ch.codePointAt(0)!.toString(16)}}` : ch;
    }
  }
  return `"${escaped}"`;
}

export function utf8ByteList(s: string): string {
  const bytes = Buffer.from(s, "utf8");
  if (bytes.length === 0) return "[]";
  return `[ ${[...bytes].join(", ")} ]`;
}

// Build short, independently checked definitions, tail first. Neither
// target has to read a constructor expression as deep as the whole text.
export const LITERAL_PART = 24;
const TABLE_PART = 64;

type Series = Extract<LTerm, { $: "Text" }> | ListLiteral;

function item(kind: ListLiteral["element"], n: number): IrExpr {
  switch (kind) {
    case "Nat": return { kind: "NatLit", value: BigInt(n) };
    case "F32": return { kind: "F32Lit", bits: n };
    case "Char":
    case "U32": return { kind: "U32Lit", value: n };
  }
}

export class LiteralPool {
  private readonly entries = new Map<string, { key: string; type: IrType; term: Series }>();
  private readonly tables: Omit<IrDef, "rustName" | "anttName">[] = [];

  constructor(private readonly types: StructuralTypes) {}

  private chain(type: IrType, items: IrExpr[], next?: string): IrExpr {
    const text = type.kind === "Adt" && this.types.adtByName.get(type.name)?.fullName === "String";
    const { adt, ctor } = this.types.ctor(type, text ? "SNil" : "Nil", "literal");
    const cons = this.types.ctor(type, text ? "SCon" : "Con", "literal").ctor;
    const tail: IrExpr = next ? { kind: "Call", fn: next, args: [] }
      : { kind: "Ctor", adt: adt.shortName, ctor: ctor.shortName, args: [] };
    return items.reduceRight<IrExpr>((rest, head) => ({
      kind: "Ctor", adt: adt.shortName, ctor: cons.shortName, args: [head, rest],
    }), tail);
  }

  use(term: Series, calls: Set<string>): { type: IrType; expr: IrExpr } {
    const type = this.types.resolve(term.$ === "Text" ? { $: "Ref", k: "String" }
      : { $: "ADT", k: "List", x: [{ $: "Qua", q: { $: "Many" } }, { $: "Ref", k: term.element }], r: [] }, "literal");
    if (term.$ === "Text") {
      const c = term.value.codePointAt(0);
      if (c === undefined) return { type, expr: this.chain(type, []) };
      if (term.value.length === (c > 0xffff ? 2 : 1)) return { type, expr: this.chain(type, [item("Char", c)]) };
    }
    const id = JSON.stringify(term);
    const fn = this.entries.get(id)?.key ?? `literal value ${this.entries.size}`;
    this.entries.set(id, { key: fn, type, term });
    calls.add(fn);
    return { type, expr: { kind: "Call", fn, args: [] } };
  }

  // A hundred tests fit in one proof; a single proof of 500 ran out of
  // steps. Cut only pure tables whose sole input is the number being tested.
  cases(rows: readonly { cond: IrExpr; thenBranch: IrExpr }[], fallback: IrExpr, resultType: IrType, calls: Set<string>): IrExpr {
    const first = rows[0]?.cond;
    const x = first?.kind === "Prim" && first.args[0];
    const usesOther = (e: IrExpr) => e.kind === "Call" || (e.kind === "Var" && (!x || x.kind !== "Var" || e.name !== x.name));
    const split = rows.length > 100 && x && x.kind === "Var" &&
      !rows.some((row) => mentions(row.cond, usesOther) || mentions(row.thenBranch, usesOther)) && !mentions(fallback, usesOther);
    let next: string | undefined;
    const result = rows.reduceRight<IrExpr>((elseBranch, row, i) => {
      const body: IrExpr = { kind: "If", resultType, ...row, elseBranch, literal: true };
      if (!split || i === 0 || i % TABLE_PART !== 0) return body;
      const shortName = `literal table ${this.tables.length}`;
      const type: IrType = { kind: first.op === "Nat.is_eq" ? "Nat" : "U32" };
      this.tables.push({
        fullName: shortName, shortName, returnType: resultType, body, recursive: false,
        params: [{ name: x.name, rustName: x.name, quant: "Many", type }], calls: new Set(next ? [next] : []),
        literal: `Literal cases from row ${i + 1}.`,
      });
      next = shortName;
      return { kind: "Call", fn: shortName, args: [x] };
    }, fallback);
    if (next) calls.add(next);
    return result;
  }

  /** Its definitions come last, when every other name is known. */
  defines(fn: string): boolean {
    return this.tables.some((t) => t.shortName === fn) || [...this.entries.values()].some((e) => e.key === fn);
  }

  definitions(names: Names): IrDef[] {
    const defs: IrDef[] = [];
    for (const table of this.tables) {
      const name = names.claim("lit_table");
      defs.push({ ...table, rustName: name, anttName: name });
    }
    for (const { key, type, term } of this.entries.values()) {
      const values = term.$ === "Text" ? [...term.value].map((c) => c.codePointAt(0)!) : term.values;
      const base = names.claim(term.$ === "Text" ? literalName(term.value).replace("lit_empty", "lit_text").slice(0, 36) : `lit_list_${term.element.toLowerCase()}`);
      let next: string | undefined;
      for (let i = Math.floor((values.length - 1) / LITERAL_PART); i >= 0; i--) {
        const start = i * LITERAL_PART;
        const name = i === 0 ? base : names.claim(`${base}_part${i + 1}`);
        const shortName = i === 0 ? key : `${key} part ${i + 1}`;
        const part = values.slice(start, start + LITERAL_PART);
        const items = part.map((n) => item(term.$ === "Text" ? "Char" : term.element, n));
        defs.push({
          fullName: shortName, shortName, rustName: name, anttName: name, params: [], returnType: type,
          body: this.chain(type, items, next), calls: new Set(next ? [next] : []), recursive: false,
          literal: term.$ === "Text" ? quoteString(String.fromCodePoint(...part) + (next ? "..." : ""))
            : `[${part.join(", ")}${next ? ", ..." : ""}]`,
        });
        next = shortName;
      }
    }
    return defs;
  }
}
