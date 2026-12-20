import { loadVerifiedBendBundle } from "../src/loader.ts";

const [kernelPath, lawsPath] = process.argv.slice(2);
if (!kernelPath) throw new TypeError("usage: bun scripts/dump-ir.ts KERNEL [LAWS]");
const bundle = await loadVerifiedBendBundle({
  compilerLockPath: new URL("../bend-compiler.lock.json", import.meta.url).pathname,
  kernelPath,
  lawsPath,
  allowUnprovedLaws: true,
});
for (const name of bundle.book.order) {
  if (bundle.baseNames.has(name)) continue;
  const tld = bundle.book.tlds[name];
  if (!tld) continue;
  console.log(`=== ${name} ($${tld.$})`);
  if (tld.$ === "Def") {
    console.log("T:", bundle.bend.term_show(bundle.bend.term_lower(tld.T, 0)));
    if (tld.v) console.log("V:", bundle.bend.term_show(bundle.bend.term_lower(tld.v, 0)));
  } else if (tld.$ === "ADT") {
    for (const c of tld.c) {
      console.log(`ctor ${c.k}:`, bundle.bend.term_show(bundle.bend.term_lower(c.T, 0)));
    }
  }
}
