import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const [stage, out] = process.argv.slice(2);
if (!stage || !out) throw new TypeError("usage: bun scripts/rust-view.ts STAGE OUT");
mkdirSync(out);
const source = (name: string) => readFileSync(join(stage, `src/${name}.rt`), "utf8");
const kernel = source("kernel")
  .replace(/^#!\[dialect\(Rust\)\]\n/, "")
  .replace(/^use core::marker::Model;\n/m, "")
  .replace(/^impl Model for \w+ \{\n(?:    ghost .*\n)+\}\n/gm, "")
  .replace(/^#\[total\]\n/gm, "")
  .replace(/^    (?:requires|ensures)(?: \w+)? \{ .+ \}\n/gm, "");
const wire = source("wire").replace(/^#!\[dialect\(Rust\)\]\n/, "").replace(/^#\[unconfined\]\n/m, "");
writeFileSync(join(out, "kernel.rs"), kernel);
writeFileSync(join(out, "wire.rs"), wire);
writeFileSync(join(out, "main.rs"), "pub mod kernel;\nmod wire;\nfn main() { std::process::exit(i32::from(wire::run())); }\n");
