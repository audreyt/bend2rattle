import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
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
  .replace(/^#\[derive\(Clone, Drop\)\]$/gm, "#[derive(Clone)]")
  .replace(/^    (?:requires|ensures)(?: \w+)? \{ .+ \}\n/gm, "");
const dialect = (name: string) => source(name).replace(/^#!\[dialect\(Rust\)\]\n/, "").replace(/^#\[unconfined\]\n/gm, "");
const callbacks = existsSync(join(stage, "src/callbacks.rt"));
if (callbacks) writeFileSync(join(out, "callbacks.rs"), dialect("callbacks"));
writeFileSync(join(out, "kernel.rs"), kernel);
writeFileSync(join(out, "wire.rs"), dialect("wire"));
writeFileSync(join(out, "main.rs"), (callbacks ? "mod callbacks;\n" : "") +
  "pub mod kernel;\nmod wire;\nfn main() { std::process::exit(i32::from(wire::run())); }\n");
