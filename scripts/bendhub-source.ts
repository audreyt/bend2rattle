// Internal bounded worker. Check the original sources even when structural translation fails.
import { defaultLock, loadVerifiedBendBundle } from "../src/loader.ts";

async function main() {
  const [kernel, laws, proof] = process.argv.slice(2);
  if (!kernel) throw new Error("Missing kernel");
  const b = await loadVerifiedBendBundle({
    compilerLockPath: defaultLock, kernelPath: kernel, lawsPath: laws, proofPath: proof, structural: true,
    allowUnprovedLaws: false,
  });
  const ns = b.lawsNamespace ?? b.kernelNamespace;
  const names: string[] = [];
  for (const [key, d] of Object.entries(b.book.tlds)) {
    if (b.baseNames.has(key) || d.$ !== "Def") continue;
    if (d.u || d.i !== undefined) throw new Error(`Unsafe/foreign source definition: ${key}`);
    const colon = key.lastIndexOf(":");
    if (key.slice(0, Math.max(0, colon)) !== ns || !d.l) continue;
    if (d.v === null) throw new Error(`Open source law: ${key}`);
    names.push(key.slice(colon + 1));
  }
  if (!b.lawsProved || (proof && !b.proofVerified)) throw new Error("Incomplete source proof");
  console.log(JSON.stringify({ lock: b.lockSha256, fileProof: b.proofVerified, laws: names.sort() }));
}

if (import.meta.main) main().catch((e: unknown) => {
  console.error(e instanceof Error ? e.message : String(e));
  process.exitCode = 1;
});
