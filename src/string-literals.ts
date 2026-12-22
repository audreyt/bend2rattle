import type { LTerm } from "./loader.ts";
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
      default: {
        const unit = ch.charCodeAt(0);
        escaped += unit < 32 ? `\\u{${unit.toString(16)}}` : ch;
      }
    }
  }
  return `"${escaped}"`;
}

export function utf8ByteList(s: string): string {
  const bytes = Buffer.from(s, "utf8");
  if (bytes.length === 0) return "[]";
  return `[ ${[...bytes].join(", ")} ]`;
}
