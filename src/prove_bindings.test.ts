import { expect, onTestFinished, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT } from "./antt_lock.ts";
import { runBend2Rattle } from "./cli.ts";
import { defaultLock } from "./loader.ts";
import { formatProveResult, proveCrate } from "./prove.ts";

const hasAnTT = Boolean(resolveAnTT());
const binding = { file: "Client.antt", theorem: "keep-id", law: "Keep.Id" } as const;
const imports = `from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌
from std.Path use refl, ◌≡◌
from specs use keep
`;
const identity = `pub keep-id : (x : ℕ) → keep x ≡ x
unfolding keep
keep-id x = refl
`;

async function fixture(client = identity, extraLaw = "") {
  const root = mkdtempSync(join(tmpdir(), "b2r-bindings-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const laws = join(root, "LAWS.bend");
  const dir = join(root, "out");
  const file = join(root, binding.file);
  writeFileSync(kernel, "import Base\ndef keep(n: Nat) -> Nat: n\n");
  writeFileSync(laws, `import Base
import ./kernel.bend as K
law Keep.Id:
  for +n: Nat
  {K.keep(n) == n : Nat}
law zero:
  {K.keep(0n) == 0n : Nat}
${extraLaw}`);
  writeFileSync(file, `${imports}\n${client}`);
  await runBend2Rattle({
    kernel, laws, out: dir, compilerLock: defaultLock, crateName: "kernel",
    structural: true, lawsModule: true, allowUnprovedLaws: true, check: false,
  });
  return { kernel, laws, dir, proofs: [file] };
}

test.if(hasAnTT)("explicit witnesses discharge only mapped laws against fresh Bend signatures, without editing the crate", async () => {
  const input = await fixture(`${identity}
pub next : (x : ℕ) → (y : ℕ) × (keep x ≡ y - 1)
unfolding keep
next x = (x + 1, grind)
`, `law witness:
  for +n: Nat
  exs m: Nat
  {K.keep(n) == Nat.sub(m, 1n) : Nat}
`);
  const path = join(input.dir, "proofs/Lib.antt");
  const original = readFileSync(path);
  const baseline = await proveCrate(input);
  expect(baseline.laws.map(row => row.status), formatProveResult(baseline)).toEqual(["proved", "proved", "not found"]);

  const bindings = [binding, { ...binding, theorem: "next", law: "witness" }];
  const result = await proveCrate({ ...input, bindings, noCache: true });
  expect(result.exitCode, formatProveResult(result)).toBe(0);
  expect(result.source).toMatchObject({ checkedSpec: true, checkedLaws: true });
  expect(result.trust).toMatchObject({ axioms: [], holes: 0, cacheUsed: false });
  expect(result.laws.map(row => [row.name, row.status])).toEqual([
    ["Keep.Id", "proved"], ["zero", "proved"], ["witness", "proved"],
  ]);
  expect(result.theorems.map(row => [row.file, row.declName, row.status])).toEqual([
    [binding.file, "keep-id", "proved"], [binding.file, "next", "proved"],
  ]);
  expect(readFileSync(path)).toEqual(original);
}, 20_000);

for (const [reason, client] of [
  ["another true statement", "pub keep-id : (x : ℕ) → x ≡ x\nkeep-id x = refl\n"],
  ["an extra premise", "pub keep-id : (x : ℕ) → keep x ≡ x → keep x ≡ x\nkeep-id x h = h\n"],
] as const) {
  test.if(hasAnTT)(`a proven client with ${reason} cannot replace a successful generated proof`, async () => {
    const input = await fixture(client);
    const other = join(input.dir, "Other.antt");
    writeFileSync(other, imports + identity);
    const result = await proveCrate({ ...input, proofs: [other, ...input.proofs], bindings: [binding] });
    expect(result.theorems).toMatchObject([
      { file: "Other.antt", declName: binding.theorem, status: "proved" },
      { file: binding.file, declName: binding.theorem, status: "proved" },
    ]);
    expect(result.exitCode).toBe(1);
    expect(result.laws).toMatchObject([{ name: "Keep.Id", status: "unproved" }, { name: "zero", status: "proved" }]);
  }, 15_000);
}

for (const [reason, client] of [
  ["missing declaration", identity.replaceAll("keep-id", "keep-id-other")],
  ["hole", "pub keep-id : (x : ℕ) → keep x ≡ x\nkeep-id x = ?\n"],
  ["axiom", "axiom cheat : (x : ℕ) → keep x ≡ x\npub keep-id : (x : ℕ) → keep x ≡ x\nkeep-id = cheat\n"],
] as const) {
  test.if(hasAnTT)(`the mapped law gets no credit for a client with ${reason}`, async () => {
    const input = await fixture(client);
    const result = await proveCrate({ ...input, bindings: [binding] });
    expect(result.exitCode).toBe(1);
    expect(result.laws.find(row => row.name === binding.law)?.status).toBe("unproved");
  }, 15_000);
}

test.if(hasAnTT)("an imported proof of the right type must be a declaration in the named file, not a re-export", async () => {
  const input = await fixture("pub from std.Path use refl as keep-id\n", `law reflexive:
  {K.keep(0n) == K.keep(0n) : Nat}
`);
  const result = await proveCrate({ ...input, bindings: [{ ...binding, law: "reflexive" }] });
  expect(result.exitCode, formatProveResult(result)).toBe(1);
  expect(result.laws.find(row => row.name === "reflexive")).toMatchObject({
    status: "unproved", detail: expect.stringContaining("Client.antt:keep-id"),
  });
}, 15_000);

test.if(hasAnTT)("binding a law cannot hide a weakened on-disk statement", async () => {
  const input = await fixture();
  const path = join(input.dir, "proofs/Lib.antt");
  const original = readFileSync(path, "utf8");
  const weakened = original.replace(/law-keep_id : .*/, "law-keep_id : (n : ℕ) → n ≡ n");
  expect(weakened).not.toBe(original);
  writeFileSync(path, weakened);
  const result = await proveCrate({ ...input, bindings: [binding] });
  expect(result.exitCode, formatProveResult(result)).toBe(1);
  expect(result.laws.find(row => row.name === binding.law)?.status).toBe("unproved");
}, 15_000);

test.if(hasAnTT)("an unlisted law in the generated project cannot join the fresh inventory", async () => {
  const input = await fixture();
  const path = join(input.dir, "proofs/Lib.antt");
  writeFileSync(path, `${readFileSync(path, "utf8")}\nlaw-extra : true ≡ true\nlaw-extra = grind\n`);
  const legacy = await proveCrate(input);
  expect(legacy.exitCode, formatProveResult(legacy)).toBe(0);
  const result = await proveCrate({ ...input, bindings: [binding] });
  expect(result.exitCode, formatProveResult(result)).not.toBe(0);
  expect(result.message).toMatch(/inventory/);
}, 15_000);

test.if(hasAnTT)("bindings require fresh inputs, unique short law names and explicit, unambiguous clients", async () => {
  const input = await fixture();
  const other = join(input.dir, binding.file);
  writeFileSync(other, imports + identity);
  const requested = { ...input, bindings: [binding] };
  for (const invalid of [
    { laws: undefined }, { kernel: undefined, laws: undefined }, { proofs: [] },
    { proofs: [...input.proofs, other] }, { proofs: [input.dir] },
    { bindings: [] }, { bindings: [binding, binding] },
    { bindings: [{ ...binding, file: "../Client.antt" }] },
    { bindings: [{ ...binding, law: "law-keep_id" }] },
    { bindings: [{ ...binding, theorem: "keep-id --" }] },
  ]) {
    const result = await proveCrate({ ...requested, ...invalid });
    expect(result.exitCode, JSON.stringify(invalid)).toBe(2);
    expect(result.message).toMatch(/binding/i);
  }
  mkdirSync(join(input.dir, "theorems"));
  writeFileSync(join(input.dir, "theorems/Auto.antt"), imports + identity);
  const automatic = await proveCrate({ ...input, bindings: [{ ...binding, file: "theorems/Auto.antt" }] });
  expect(automatic.exitCode).toBe(2);
  writeFileSync(input.laws, `${readFileSync(input.laws, "utf8")}\n# changed\n`);
  const stale = await proveCrate(requested);
  expect(stale.exitCode).toBe(1);
  expect(stale.message).toMatch(/stale specification/);
}, 20_000);
