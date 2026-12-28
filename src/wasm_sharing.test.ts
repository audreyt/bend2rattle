import { expect, test } from "bun:test";
import { mkdtempDisposableSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { extractIrModule } from "./ir.ts";
import { defaultLock, loadVerifiedBendBundle } from "./loader.ts";
import { emitRattleCrate } from "./emit_rattle.ts";
import { wasmModule } from "./wasm.ts";

test("only the executable projection shares recursive children; the proof crate keeps its owned representation", async () => {
  using dir = mkdtempDisposableSync(join(tmpdir(), "b2r-edge-"));
  const kernelPath = join(dir.path, "kernel.bend");
  writeFileSync(kernelPath, `import Base
type Tree is Data:
  Leaf{n: Nat}
  Fork{left: Tree, right: Tree}

def twice(+tree: Tree) -> Tree:
  Fork{tree,tree}
`);
  const bundle = await loadVerifiedBendBundle({ compilerLockPath: defaultLock, kernelPath, structural: true });
  const ir = extractIrModule(bundle, { structural: true });
  const proof = emitRattleCrate(bundle, ir, { crateName: "edges" });
  const wasm = wasmModule(bundle, ir);
  const target = proof.files.find(f => f.relPath === "src/kernel.rt")?.content;
  expect(target).toContain("Box<Tree>");
  expect(target).not.toContain("::rc::Rc");
  expect(wasm.files.find(f => f.relPath === "wasm/kernel.rs")?.content).toContain("::std::rc::Rc<Tree>");
});
