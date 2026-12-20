import { expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { emitRattleCrate } from "./emit_rattle.ts";
import { extractIrModule } from "./ir.ts";
import { loadVerifiedBendBundle } from "./loader.ts";
import { validateScalars } from "./validate.ts";

const compilerLockPath = join(import.meta.dir, "../bend-compiler.lock.json");
const example = join(import.meta.dir, "../examples/higher");

test("the closure application carries its Nat bound into Rattle", async () => {
  const bundle = await loadVerifiedBendBundle({
    compilerLockPath, kernelPath: join(example, "kernel.bend"),
    lawsPath: join(example, "LAWS.bend"), proofPath: join(example, "PROOF.bend"),
  });
  const output = emitRattleCrate(bundle, extractIrModule(bundle), { crateName: "higher" });
  const source = output.files.find(f => f.relPath === "src/kernel.rt")?.content;
  expect(source).toContain("requires { specs.plus (k) (x) < 2 ^ 64 }");
  expect(output.manifest.laws.map(l => l.name).sort()).toEqual(["composition", "nested_result", "selection"]);
});

async function compile(source: string) {
  const directory = mkdtempSync(join(tmpdir(), "higher-"));
  try {
    const kernelPath = join(directory, "kernel.bend");
    writeFileSync(kernelPath, `import Base\n${source}\n`);
    return extractIrModule(await loadVerifiedBendBundle({ compilerLockPath, kernelPath }));
  } finally {
    rmSync(directory, { recursive: true });
  }
}

test("a concrete helper cannot mask an unrelated open callback", async () => {
  await expect(compile(`def act(f: Bool -> Bool, x: Bool) -> Bool:
  f(x)
def unused(f: Nat -> Nat, x: Nat) -> Nat:
  f(x)
def ok(x: Bool) -> Bool:
  act(Bool.not, x)`)).rejects.toThrow(/unused.*no concrete caller/);
});

test("the Bend checker rejects reuse of an affine closure before inlining", async () => {
  await expect(compile(`def twice(f: Bool -> Bool, x: Bool) -> Bool:
  f(f(x))
def bad(x: Bool) -> Bool:
  twice(Bool.not, x)`)).rejects.toThrow(/consumed more than once/);
});

test("a locally bound partial application does not require a global higher-order helper", async () => {
  const ir = await compile(`def local(k: Nat, x: Nat) -> Bool:
  test = Nat.is_lt(k)
  test(x)`);
  expect(ir.defByName.get("local")?.body).toEqual({
    kind: "Prim", op: "Nat.is_lt",
    args: [{ kind: "Var", name: "k" }, { kind: "Var", name: "x" }],
  });
});

test("translation validation rejects a captured comparison with operands swapped", async () => {
  const kernel = join(example, "kernel.bend");
  const bundle = await loadVerifiedBendBundle({ compilerLockPath, kernelPath: kernel });
  const ir = extractIrModule(bundle);
  const digest = bundle.inputHashes["kernel.bend"];
  const entry = ir.defByName.get("poly_number");
  if (!digest || entry?.body.kind !== "Prim") throw new TypeError("missing comparison");
  const source = { kernel, digest };
  const valid = await validateScalars(ir, source, { compilerLockPath });
  expect(valid.checked).toContain("poly_number");
  entry.body.args.reverse();
  await expect(validateScalars(ir, source, { compilerLockPath })).rejects.toThrow(/Location: check_ir/);
});
