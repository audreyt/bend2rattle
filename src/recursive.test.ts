import { expect, test } from "bun:test";
import { join } from "node:path";
import { emitRattleCrate } from "./emit_rattle.ts";
import { extractIrModule } from "./ir.ts";
import { loadVerifiedBendBundle } from "./loader.ts";

const example = join(import.meta.dir, "../examples/recursive");

// The Rust projection discards all three of these target interfaces.
test("AnTT counts both subtrees, excluding scalar payloads, for each recursive contract", async () => {
  const bundle = await loadVerifiedBendBundle({
    compilerLockPath: join(import.meta.dir, "../bend-compiler.lock.json"),
    kernelPath: join(example, "kernel.bend"),
    lawsPath: join(example, "LAWS.bend"),
    proofPath: join(example, "PROOF.bend"),
  });
  const ir = extractIrModule(bundle, { recursive: true });
  const { files, manifest } = emitRattleCrate(bundle, ir, { crateName: "trees" });
  const file = (path: string) => files.find(f => f.relPath === path)?.content;
  const specs = file("specs/Lib.antt");
  expect(specs).toContain("Apply : Gate → Expr → Expr → Expr");
  expect(specs).toContain("b2r_size_Expr (Bit _) = 1");
  expect(specs).toContain("b2r_size_Expr (Apply _ child1 child2) = 1 + (b2r_size_Expr child1) + (b2r_size_Expr child2)");
  expect(specs).toContain("b2r_size_Code (Negate child0) = 1 + (b2r_size_Code child0)");
  const sizes = file("proofs/Invariants.antt")?.split("\n").filter(line => line.startsWith("kernel-"));
  expect(sizes?.sort()).toEqual([
    "kernel-compile-size e = specs.b2r_size_Expr e",
    "kernel-depth-size p = specs.b2r_size_Code p",
    "kernel-eval-size e = specs.b2r_size_Expr e",
    "kernel-execute-size p = specs.b2r_size_Code p",
  ]);
  expect(file("src/kernel.rt")).toContain("ensures tree_preservation { ((specs.execute (result)) ≡ (specs.eval (e))) }");
  expect(manifest.bend_proof_verified).toBe(true);
  expect(file("BUILD.bazel")).toContain('"//library/std"');
});
