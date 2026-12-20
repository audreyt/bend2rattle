// Independent evaluator of the source compiler, via the locked Bend loader.
import compiler from "./compiler.bend";
import { readFileSync } from "node:fs";

let mode = "start";
const chunks = [];
const lines = readFileSync(0, "utf8").split(/\r?\n/);
if (lines.at(-1) === "") lines.pop();
for (const text of [...lines, ""]) {
  if (Buffer.byteLength(text) > 1024) throw new RangeError("line too long");
  const chars = Array.from(text).reduceRight(
    (tail, head) => ({ $: "Con", head, tail }), { $: "Nil" },
  );
  const next = compiler.line(chars, mode, false);
  chunks.push(next === "expr" ? compiler.signature(chars) : compiler.line(chars, mode, true));
  mode = next;
  if (mode === "ERROR") throw new SyntaxError("unterminated literal");
}
if (mode !== "start" || !chunks.length) throw new SyntaxError("incomplete source");
process.stdout.write(chunks.join(""));
