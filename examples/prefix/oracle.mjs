import { writeFileSync } from "node:fs";
import K from "./kernel.bend";

const long = "a".repeat(256);
const texts = [
  "", "a", "A", "ab", "abc", "bc", "b", "cab", "ab ", "a\n", "\n", "\r\n",
  "\0", "\0x", "ab\0", "ab\0c", "ab\0cd", "ab\0x", "a\\u0000", "\"\\\t",
  "水", "水🦀", "水🦀\n", "水🦀\n\0", "水🦀\n\0後", "水🦁", "🦀",
  "é", "e", "e\u0301", long, long + "x", long + "y",
];
// A single corpus for both executables. Newlines and NUL are payload.
if (texts.some(s => s.includes("\x1f"))) throw new RangeError("reserved separator");
writeFileSync(process.argv[2], texts.join("\x1f"));

function row(actual, expected, input) {
  if (actual.some((v, i) => v !== expected[i])) {
    throw new RangeError(`${JSON.stringify(input)}: Bend ${actual}, expected ${expected}`);
  }
  console.log(actual.join(" "));
}

row([K.literal()], [false], []);
for (const s of texts) {
  row([K.marked(s), K.fits(s)], [s.startsWith("水🦀\n\0"), "ab\0cd".startsWith(s)], [s]);
  for (const p of texts) {
    const prefix = s.startsWith(p);
    row([K.begins(s, p), K.proper(s, p)], [prefix, prefix && s !== p], [s, p]);
  }
}
