// Turn a generated kernel into ordinary Rust, to run it without Rattle. Drop
// the contracts and models, and stand in for the parts of Rattle's library
// that Rust does not have. Rust's `f32` already behaves like a MaybeNan<f32>.
const CASTS = `trait FloatCast<T> { fn cast(self) -> T; }
impl FloatCast<f32> for u32 { fn cast(self) -> f32 { self as f32 } }
impl FloatCast<f32> for u64 { fn cast(self) -> f32 { self as f32 } }
impl FloatCast<u32> for f32 { fn cast(self) -> u32 { self as u32 } }
impl FloatCast<f32> for f64 { fn cast(self) -> f32 { self as f32 } }
`;

// Strip a brace-balanced Rattle item/clause (ghost block or contract clause)
// at any indentation, including multiline blocks and nested braces.
function stripBalanced(text: string, pattern: RegExp, semicolon: boolean): string {
  let out = "";
  let pos = 0;
  for (;;) {
    pattern.lastIndex = pos;
    const m = pattern.exec(text);
    if (!m) return out + text.slice(pos);
    let i = m.index + m[0].length;
    let depth = 1;
    let inString = false;
    while (i < text.length && depth > 0) {
      const ch = text[i]!;
      if (inString) {
        if (ch === "\\" && i + 1 < text.length) { i += 2; continue; }
        if (ch === "\"") inString = false;
      } else if (ch === "\"") {
        inString = true;
      } else if (ch === "{") {
        depth++;
      } else if (ch === "}") {
        depth--;
      }
      i++;
    }
    if (depth !== 0) return out + text.slice(pos);
    if (semicolon) {
      while (i < text.length && (text[i] === " " || text[i] === "\t")) i++;
      if (text[i] !== ";") {
        out += text.slice(pos, m.index + m[0].length);
        pos = m.index + m[0].length;
        continue;
      }
      i++;
    }
    while (i < text.length && (text[i] === " " || text[i] === "\t")) i++;
    if (text[i] === "\n") i++;
    out += text.slice(pos, m.index);
    pos = i;
  }
}

export function plainRust(kernel: string): string {
  let out = kernel
    .replace(/^#!\[dialect\(Rust\)\]\n/, "")
    .replace(/^use core::convert::Infallible;\n/m, "use ::core::convert::Infallible;\n")
    .replace(/^use core::marker::Model;\n/m, "")
    .replace(/^use core::num::MaybeNan;\nuse core::num::casts::FloatCast;\n/m, CASTS)
    .replace(/\bMaybeNan::<f(?:32|64)>::new\(/g, "(")
    .replace(/\bMaybeNan::<f64>::from\(/g, "f64::from(")
    .replace(/\bMaybeNan<f32>/g, "f32")
    .replace(/^impl(?:<[^>]+>)? Model for \w+(?:<[^>]+>)? \{\n(?:    ghost .*\n)+\}\n/gm, "");
  out = stripBalanced(out, /^[ \t]*ghost[ \t]*\{/gm, true);
  out = out
    .replace(/^[ \t]*ghost .+\n/gm, "")
    .replace(/^ *#\[total\]\n/gm, "")
    .replace(/^#\[derive\(Clone, Drop\)\]$/gm, "#[derive(Clone)]")
    .replace(/^#\[derive\(Drop\)\]\n/gm, "");
  return stripBalanced(out, /^[ \t]*(?:requires|ensures|invariant|decreases)(?:[ \t]+\w+)?[ \t]*\{/gm, false);
}
