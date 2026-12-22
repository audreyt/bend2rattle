#!/usr/bin/env bun
// A comment before a block in the README names the file that it comes from:
//   <!-- from examples/transfer/kernel.bend -->
//   <!-- from transfer/src/laws.rt -->     (generated)
// Check the blocks of one example against its files.
import { join } from "node:path";

const [example, out] = process.argv.slice(2);
if (!example || !out) throw new TypeError("usage: bun scripts/readme.ts EXAMPLE GENERATED");
const readme = await Bun.file("README.md").text();
let checked = 0;
for (const [, path, code] of readme.matchAll(/<!-- from (\S+) -->\n```\w*\n([\s\S]*?)```/g)) {
  const generated = path!.startsWith(`${example}/`);
  if (!generated && !path!.startsWith(`examples/${example}/`)) continue;
  const file = generated ? join(out, path!.slice(example.length + 1)) : path!;
  if (!(await Bun.file(file).text()).includes(code!)) throw new Error(`the README shows something else than ${path}`);
  checked++;
}
if (!checked) throw new Error(`the README shows nothing of ${example}`);
console.log(`README example=${example} blocks=${checked}`);
