import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler } from "../checker/book.ts";
import { roundtrip } from "../checker/roundtrip.ts";
import { resolveAnTT } from "./antt_lock.ts";
import { runBend2Rattle } from "./cli.ts";
import { defaultLock } from "./loader.ts";
import { proveCrate } from "./prove.ts";

const kernelText = `import Base
def Code() -> Data: U32
def keep(n: Code()) -> Code(): n
type Pixel is Data:
  Pixel{channel: U32}
def same(a, -A: Kind(a), x: A) -> A:
  x
def channel(p: Pixel) -> U32:
  match p:
    case Pixel{x}: x
`;
const lawsText = `import Base
import ./kernel.bend as K

law Box.Both:
  for -a: Quant
  for -A: Kind(a)
  for x: A
  for +n: K.Code()
  {K.same(a, A, x) == x : A} & {U32.is_le(K.keep(n), 4294967295) == True{} : Bool}

law some:
  for +p: K.Pixel
  exs m: K.Code()
  {K.channel(p) == m : U32} & {m == K.channel(p) : U32}

law at_max:
  exs m: U32
  {m == 4294967295 : U32}
`;

test("generic and existential laws keep their domains through read-back and AnTT", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-host-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const out = join(dir, "crate");
    writeFileSync(kernel, kernelText);
    writeFileSync(laws, lawsText);
    await runBend2Rattle({
      compilerLock: defaultLock, kernel, laws, out, crateName: "hosts",
      structural: true, lawsModule: true, allowUnprovedLaws: true, check: false,
    });
    const path = join(out, "src/laws.rt");
    const text = readFileSync(path, "utf8");
    const engine = await compiler();
    const check = () => roundtrip(engine, kernel, out, { laws });
    expect(await check()).toMatchObject({ laws: 3, unread: [], outside: [] });
    expect(text).toContain("leb n 4294967295 ≡ true →");
    expect(text).toContain("(m : ℕ) × (leb m 4294967295 ≡ true × m ≡ 4294967295)");
    expect(readFileSync(join(out, "roundtrip/Back.bend"), "utf8")).toContain("LL.lim_u32_le_max(x)");
    for (const cap of ["4294967294", "4294967296"]) {
      const changed = text.replace("leb m 4294967295", `leb m ${cap}`);
      expect(changed).not.toBe(text);
      writeFileSync(path, changed);
      const bad = await check();
      expect(bad.laws).toBe(2);
      expect(bad.unread).toContainEqual({ name: "law some", reason: "wrong or missing U32 domain for law.m" });
    }
    writeFileSync(path, text);
    if (resolveAnTT()) {
      const result = await proveCrate({ dir: out, kernel, laws });
      expect(result.exitCode, JSON.stringify(result)).toBe(0);
      expect(result.source.checkedLaws).toBe(true);
      expect(result.laws.map((l) => [l.name, l.status])).toEqual([
        ["Box.Both", "proved"], ["some", "proved"], ["at_max", "proved"],
      ]);
      const proof = join(out, "proofs/Lib.antt");
      const original = readFileSync(proof, "utf8");
      const changed = original.replace("leb (m) (4294967295)", "leb (m) (4294967296)");
      expect(changed).not.toBe(original);
      writeFileSync(proof, changed);
      const forged = await proveCrate({ dir: out, kernel, laws });
      expect(forged.exitCode).toBe(1);
      expect(forged.laws.find((l) => l.name === "some")?.detail).toContain("does not match law");
      expect(forged.laws.find((l) => l.name === "Box.Both")?.status).toBe("proved");
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 15_000);

test("a polymorphic record retains its U32 field in a witness host", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-poly-domain-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const out = join(dir, "crate");
    writeFileSync(kernel, `import Base
type Packet<-A: Data> is Data:
  Packet{value: A, code: U32}
def keep(-A: Data, p: Packet<A>) -> Packet<A>: p
def law_packet(n: Nat) -> Nat: n
`);
    writeFileSync(laws, `import Base
import ./kernel.bend as K
law packet:
  for -A: Data
  for +p: K.Packet<A>
  exs q: K.Packet<A>
  {K.keep(A, p) == q : K.Packet<A>}
`);
    await runBend2Rattle({
      compilerLock: defaultLock, kernel, laws, out, crateName: "packet",
      structural: true, lawsModule: false, allowUnprovedLaws: true, check: false,
    });
    const specs = readFileSync(join(out, "specs/Lib.antt"), "utf8");
    const proofs = readFileSync(join(out, "proofs/Lib.antt"), "utf8");
    expect(specs).toContain("b2r_in_Packet : (A : Type 0) → Packet A → Bool");
    expect(proofs).toContain("specs.b2r_in_Packet A (p)");
    expect(proofs).toContain("specs.b2r_in_Packet A (q)");
    expect(proofs).toContain("kernel-law_packet_2-returns-clause-packet known = law-packet");
    const engine = await compiler();
    const result = await roundtrip(engine, kernel, out, { laws });
    expect(result).toMatchObject({ laws: 1, unread: [], outside: [] });
    if (resolveAnTT()) {
      const proved = await proveCrate({ dir: out, kernel, laws });
      expect(proved.exitCode, JSON.stringify(proved)).toBe(0);
      expect(proved.source.checkedLaws).toBe(true);
    }
    const wrongEquality = specs.replace("= text_eq a b", "= text_eq a a");
    expect(wrongEquality).not.toBe(specs);
    writeFileSync(join(out, "specs/Lib.antt"), wrongEquality);
    const invalid = await roundtrip(engine, kernel, out, { laws });
    expect(invalid.unread).toContainEqual({ name: "whole-file", reason: "invalid string helpers" });
    expect(invalid.confirmed).toBe(0);

    const changed = specs.replace(/\(leb \(v\d+\) \(4294967295\)\)/, "true");
    expect(changed).not.toBe(specs);
    writeFileSync(join(out, "specs/Lib.antt"), changed);
    const forged = await roundtrip(engine, kernel, out, { laws });
    expect(forged.laws).toBe(0);
    expect(forged.unread.find((p) => p.name === "law packet")?.reason).toContain("missing U32 domain");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 15_000);

test("generic induction passes type arguments before a reordered recursive binder", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-poly-ind-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const out = join(dir, "crate");
    writeFileSync(kernel, `import Base
def repeat(-A: Data, +x: A, n: Nat) -> A:
  match n:
    case 0n: x
    case 1n+p: repeat(A, x, p)
`);
    writeFileSync(laws, `import Base
import ./kernel.bend as K
law repeat_id:
  for -A: Data
  for +x: A
  for n: Nat
  {K.repeat(A, x, n) == x : A}
`);
    await runBend2Rattle({
      compilerLock: defaultLock, kernel, laws, out, crateName: "induction",
      structural: true, lawsModule: true, allowUnprovedLaws: true, check: false, readBack: true,
    });
    const proofs = readFileSync(join(out, "proofs/Lib.antt"), "utf8");
    expect(proofs).toContain("laws-repeat_id-returns known = λ A x n. law-repeat_id A n x");
    if (resolveAnTT()) {
      const proved = await proveCrate({ dir: out, kernel, laws });
      expect(proved.exitCode, JSON.stringify(proved)).toBe(0);
      expect(proved.source.checkedLaws).toBe(true);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 15_000);

test("recursive predicates read U32 fields, and quantified premises can be instantiated", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-predicate-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const out = join(dir, "crate");
    writeFileSync(kernel, `import Base
def keep(xs: List<&2, U32>) -> List<&2, U32>: xs
def all_zero(xs: List<&2, U32>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{h, t}: {h == 0 : U32} & all_zero(t)
`);
    writeFileSync(laws, `import Base
import ./kernel.bend as K
law preserves:
  for +xs: List<&2, U32>
  for h: K.all_zero(xs)
  K.all_zero(K.keep(xs))
law empty:
  K.all_zero(Nil{})
law quantified:
  for +n: Nat
  for h: @m: Nat -> {Nat.add(m, n) == m : Nat}
  {n == 0n : Nat}
`);
    await runBend2Rattle({
      compilerLock: defaultLock, kernel, laws, out, crateName: "predicate",
      structural: true, lawsModule: true, allowUnprovedLaws: true, check: false,
    });
    const engine = await compiler();
    const check = () => roundtrip(engine, kernel, out, { laws });
    expect(await check()).toMatchObject({ laws: 3, unread: [], outside: [] });
    if (resolveAnTT()) {
      const result = await proveCrate({ dir: out, kernel, laws });
      expect(result.exitCode, JSON.stringify(result)).toBe(0);
      expect(result.source.checkedLaws).toBe(true);
    }
    const file = join(out, "specs/Lib.antt");
    const specs = readFileSync(file, "utf8");
    const changed = specs.replace("≡ 0", "≡ 1");
    expect(changed).not.toBe(specs);
    writeFileSync(file, changed);
    expect((await check()).unread.find((p) => p.name === "predicate all_zero")?.reason).toContain("pred_all_zero_1");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 15_000);
