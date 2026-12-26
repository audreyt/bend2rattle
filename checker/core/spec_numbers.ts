import { splitCommas } from "./spec_common.ts";

// A primitive propagates Big from its operands. A table call, in contrast,
// decodes the operands and returns the declared type. Searching for a large
// numeral anywhere inside that call would lift the caller's arithmetic too.
export function binaryResult(expression: string, mapped: (callee: string) => boolean): boolean {
  if (/^\d{5,}n$/.test(expression) || expression.startsWith("B.bin_to_nat(")) return true;
  const m = /^(Nat\.(?:add|sub|mul|div|mod|min|max)|U32\.to_nat|Bool\.pick)\((.*)\)$/.exec(expression);
  if (!m || !m[1] || !m[2] || mapped(m[1])) return false;
  if (m[1] === "U32.to_nat") return true;
  const args = splitCommas(m[2]);
  return args.slice(m[1] === "Bool.pick" ? 2 : 0).some(x => binaryResult(x, mapped));
}

// parse_num returns Num for up to four digits. A subtree choosing between
// such literals stays a Nat even inside an expression that returns U32.
// Rejoin those choices after lowering U32 operations. Bend checks the two
// literal conversions and the direction of every move through Bool.pick.
type Call = (s: string, name: string) => [string, string[], string] | null;
export function smallChoices(rhs: string, call: Call, rewrite: (proof: string, context: string) => void): string {
  const nat = (s: string) => {
    const small = /^B\.u32_to_bin\((\d{1,4})\)$/.exec(s);
    if (small) return `${small[1]}n`;
    const nested = call(s, "B.nat_to_bin");
    if (nested && !nested[0] && !nested[2] && nested[1][0]?.startsWith("Bool.pick(Nat, ")) return nested[1][0];
  };
  let result = rhs;
  let end = result.length;
  for (let count = 0; count < 16; count++) {
    const at = result.lastIndexOf("Bool.pick(B.Bin, ", end);
    if (at < 0) break;
    end = at - 1;
    const hit = call(result.slice(at), "Bool.pick");
    if (!hit || hit[0]) break;
    const [, [, condition, a, b], after] = hit;
    if (!condition || !a || !b) break;
    const x = nat(a);
    const y = nat(b);
    if (!x || !y) continue;
    const before = result.slice(0, at);
    const joined = `B.nat_to_bin(Bool.pick(Nat, ${condition}, ${x}, ${y}))`;
    const split = `Bool.pick(B.Bin, ${condition}, B.nat_to_bin(${x}), B.nat_to_bin(${y}))`;
    rewrite(`sym(B.Bin, ${split}, ${joined}, pick(Nat, B.Bin, ${condition}, B.nat_to_bin, ${x}, ${y}))`, `${before}_${after}`);
    result = `${before}${joined}${after}`;
  }
  return result;
}
