import { expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { loadVerifiedBendBundle } from "./loader.ts";
import { extractIrModule } from "./ir.ts";

const compilerLockPath = join(import.meta.dir, "../bend-compiler.lock.json");

test("a proof that never imports the requested law cannot attest it", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-disconnected-"));
  try {
    const kernelPath = join(dir, "kernel.bend");
    const lawsPath = join(dir, "laws.bend");
    const proofPath = join(dir, "proof.bend");
    writeFileSync(kernelPath, "import Base\ndef identity(x: Bool) -> Bool:\n  x\n");
    writeFileSync(lawsPath, `import Base
import ./kernel.bend as K
law false_claim:
  {K.identity(True{}) == False{} : Bool}
`);
    writeFileSync(proofPath, "import Base\nimport ./kernel.bend as K\n");
    await expect(loadVerifiedBendBundle({ compilerLockPath, kernelPath, lawsPath, proofPath }))
      .rejects.toThrow(/missing.*laws.bend/i);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test("List.contains must not silently replace a custom predicate with equality", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-equality-"));
  try {
    const kernelPath = join(dir, "kernel.bend");
    writeFileSync(kernelPath, `import Base
def never(x: String, y: String) -> Bool:
  False{}
def search(xs: List<&2, String>, x: String) -> Bool:
  List.contains(~String, ~never, xs, x)
`);
    const lawsPath = join(dir, "laws.bend");
    writeFileSync(lawsPath, `import Base
import ./kernel.bend as K
law empty_search:
  {K.search([], "") == False{} : Bool}
`);
    const proofPath = join(dir, "proof.bend");
    writeFileSync(proofPath, "import Base\nimport ./laws.bend as L\ndef L.empty_search():\n  {==}\n");
    const bundle = await loadVerifiedBendBundle({ compilerLockPath, kernelPath, lawsPath, proofPath });
    expect(() => extractIrModule(bundle)).toThrow(/List.contains requires String.eq/);
  } finally {
    rmSync(dir, { recursive: true });
  }
});
