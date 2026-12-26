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
