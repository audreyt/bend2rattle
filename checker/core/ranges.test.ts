import { afterAll, beforeAll, describe, expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { checkSpecCore } from "./spec.ts";
import { parseExprTree, renderTree } from "./spec_common.ts";

const REPO = resolve(import.meta.dir, "../..");
const engine = await compiler();

/** Generate and check the unmodified proof before posing additional queries. */
async function prepareProof(kernelCode: string, check: typeof checkSpecCore) {
  const root = mkdtempSync(join(tmpdir(), "b2r-core-ranges-"));
  try {
    const [kernel, crate, workDir] = [join(root, "numbers.bend"), join(root, "crate"), join(root, "work")];
    mkdirSync(workDir);
    writeFileSync(kernel, `import Base\n\n${kernelCode}`);
    const made = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "numbers", "--kernel", kernel, "--out", crate], { cwd: REPO, stderr: "pipe" });
    if (made.exitCode) throw new Error(made.stderr.toString());
    const honest = await check(engine, kernel, crate, { workDir });
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    const ask = async (file: string) => {
      const path = join(workDir, "Asked.bend");
      writeFileSync(path, file);
      await new Source(engine, kernel).checkFile(path);
    };
    return {
      proof: readFileSync(honest.proofFile!, "utf8"), ask,
      dispose: () => rmSync(root, { recursive: true, force: true }),
    };
  } catch (e) {
    rmSync(root, { recursive: true, force: true });
    throw e;
  }
}

async function withProof(kernelCode: string, check: typeof checkSpecCore, fn: (proof: string, ask: (file: string) => Promise<void>) => Promise<void>) {
  const fixture = await prepareProof(kernelCode, check);
  try {
    await fn(fixture.proof, fixture.ask);
  } finally {
    fixture.dispose();
  }
}

/** Laws that Bend settles by computing: whether each equation keeps its numbers in range. */
function answers(rows: readonly (readonly [boolean, string, string])[]): string {
  return rows.map(([ok, left, right], i) => {
    const name = left.split(" ")[0]!;
    return `def asked_${i}() -> {rg_def(Rd{"${name}", [Eq{${renderTree(parseExprTree(left))}, ${renderTree(parseExprTree(right))}}]}) == ${ok ? "True" : "False"}{} : Bool}:\n  {==}\n`;
  }).join("");
}

const numbers = `def half(x: U32) -> U32:
  U32.shr(x)

def largest() -> U32:
  half(4294967295)

def sum(a: U32, b: U32) -> U32:
  half(U32.add(a, b))

def twice(n: Nat) -> Nat:
  Nat.min(n, 9n)

def first(s: String) -> U32:
  match s:
    case SNil{}: 0
    case SCon{c, r}: Char.to_u32(c)

def text() -> U32:
  first("ab")

def flip(w: Word(3n)) -> Word(3n):
  Word.not(3n, w)

def flips(n: Nat, w: Word(n)) -> Word(n):
  Word.not(n, w)
`;

test("Bend refuses a number that does not fit its place, without the generator in front", async () => {
  await withProof(numbers, checkSpecCore, async (proof, ask) => {
    const literal = (n: string) => proof.replaceAll("4294967295", n).replaceAll(`K.half(${n})`, "K.half(4294967295)");
    expect(proof).toContain('Nu{"4294967295"}');
    await ask(proof);
    await expect(ask(literal("4294967296"))).rejects.toThrow(/file_ranges_ok/);
    await expect(ask(literal("8589934591"))).rejects.toThrow(/file_ranges_ok/);

    await ask(proof + answers([
      [true, "largest", "(half (4294967295))"],
      [false, "largest", "(half (4294967296))"],
      [true, "sum a b", "(half ((((a) + (b)) % 4294967296)))"],
      [false, "sum a b", "(half (((a) + (b))))"],
      [false, "sum a b", "(half (((a) * (b))))"],
      [false, "sum a b", "(half ((((a) + (b)) % 8589934592)))"],
      [false, "sum a b", "((half (((a) + (b)))) % 4294967296)"],
      [true, "sum a b", "(half ((cond (ltb (a) (b)) (a) (b))))"],
      [false, "sum a b", "(half ((cond (ltb (a) (b)) (a) (((a) + (b))))))"],
      [true, "sum a b", "(half (((a) / (b))))"],
      [false, "sum a b", "let c = ((a) + (b)) in (half (c))"],
      [false, "twice n", "(half (n))"],
      [false, "twice (suc n)", "(half (n))"],
      [true, "text", "(first ((SCon (97) (SNil))))"],
      [false, "text", "(first ((SCon (4294967296) (SNil))))"],
      [true, "first (SCon c r)", "(first ((SCon (c) (r))))"],
      [false, "first (SCon c r)", "(first ((SCon (((c) + (1))) (r))))"],
      [false, "first s", "(elim (s) [ SNil ↦ 0 | SCon c r ↦ (half (((c) + (c)))) ])"],
      [false, "largest", "(unknown (1))"],
      [false, "largest", "(half)"],
    ]));
  });
}, 60_000);

test("Bend compares the kind of each number in the table with the original module", async () => {
  await withProof(`def half(x: U32) -> U32:
  U32.shr(x)
`, checkSpecCore, async (proof, ask) => {
    const row = "Some{Rgs{[Low{}], [], Low{}}}";
    expect(proof.split(row)).toHaveLength(2);
    const lie = (kind: string) => proof.replace(row, `Some{Rgs{[${kind}{}], [], Low{}}}`);
    await ask(proof);
    await expect(ask(lie("Free"))).rejects.toThrow(/file_ranges_ok/);
    await expect(ask(lie("Whole"))).rejects.toThrow(/typed_half/);
    await expect(ask(proof.replace(row, "Some{Rgs{[Low{}], [], Whole{}}}"))).rejects.toThrow(/typed_half/);
  });
  await withProof(`type Box is Data:
  Box{n: U32}

def open(b: Box) -> U32:
  match b:
    case Box{n}: n
`, checkSpecCore, async (proof, ask) => {
    const row = "Some{Rgs{[Low{}], [Low{}], Free{}}}";
    expect(proof.split(row)).toHaveLength(2);
    await ask(proof);
    await expect(ask(proof.replace(row, "Some{Rgs{[Whole{}], [Low{}], Free{}}}"))).rejects.toThrow(/file_ranges_ok/);
    await expect(ask(proof.replace(row, "Some{Rgs{[Whole{}], [Whole{}], Free{}}}"))).rejects.toThrow(/typed_/);
  });
}, 60_000);

test("Bend refuses a word of another width", async () => {
  await withProof(numbers, checkSpecCore, async (proof, ask) => {
    await ask(proof + answers([
      [true, "flip w", "(Word_not (3) (w))"],
      [false, "flip w", "(Word_not (2) (w))"],
      [false, "flip w", "(Word_not (4) (w))"],
      [true, "flip w", "(Word_not (3) ((WCon (true) ((WCon (true) ((WCon (true) (WNil))))))))"],
      [false, "flip w", "(Word_not (3) ((WCon (true) (WNil))))"],
      [true, "flips n w", "(Word_not (n) (w))"],
      [false, "flips n w", "(Word_not ((suc n)) (w))"],
      [true, "flips (suc n) (WCon b w)", "(Word_not (n) (w))"],
      [false, "flips n w", "let n = 3 in (Word_not (n) (w))"],
      [true, "flips n w", "(elim (n) [ zero ↦ WNil | suc p ↦ (Word_not ((suc p)) (w)) ])"],
      [false, "flips n w", "(elim (n) [ zero ↦ WNil | suc p ↦ (Word_not (p) (w)) ])"],
      [false, "flips n n", "(Word_not (n) (n))"],
    ]));
  });
}, 60_000);

test("Bend checks the width of a Word field when building and opening a record", async () => {
  await withProof(`type Packet is Data:
  Packet{bits: Word(3n)}

def keep(p: Packet) -> Packet: p
`, checkSpecCore, async (proof, ask) => {
    await ask(proof + answers([
      [true, "keep (MkPacket w)", "(MkPacket (w))"],
      [false, "keep (MkPacket w)", "(MkPacket ((WCon (true) (w))))"],
      [false, "keep p", "(MkPacket (WNil))"],
    ]));
  });
}, 15_000);

test("Bend refuses a large number in an IO request, and an argument of another case", async () => {
  await withProof(`type T is Data:
  A{}

def stop(x: U32) -> IO(Unit):
  IO.exit(x)

def Pick(b: Bool) -> Data:
  match b:
    case True{}: Nat
    case False{}: Bool

def use(b: Bool, x: Pick(b)) -> Nat:
  match b:
    case True{}: x
    case False{}: Bool.pick(Nat, x, 1n, 0n)

def one() -> Nat:
  use(True{}, 1n)
`, checkEffectsCore as typeof checkSpecCore, async (proof, ask) => {
    await ask(proof + answers([
      [true, "stop x", "(ExitUnit (x))"],
      [false, "stop x", "(ExitUnit (((x) + (1))))"],
    ]) + `def other_case() -> {f_k_use([Ok{Boo{}, True{}}, Ok{T_Pick{}, M_PickBool{True{}}}]) == Bad{} : Val}:\n  {==}\n`);
  });
}, 60_000);

describe("unpacking a U32", () => {
  let fixture: Awaited<ReturnType<typeof prepareProof>>;
  beforeAll(async () => {
    fixture = await prepareProof(`def larger(a: U32, b: U32) -> U32:
  U32.max(a, b)
`, checkSpecCore);
  });
  afterAll(() => fixture?.dispose());
  test("takes a Nat width but only a 32-bit value", async () => {
    await fixture.ask(fixture.proof + answers([
      [true, "larger a b", "(U32_to_word (32) (4294967295))"],
      [false, "larger a b", "(U32_to_word (32) (4294967296))"],
    ]));
  });
});

test("ranges.bend never swaps sentinel widths (?, '', *) or widens * across branches", async () => {
  const kernel = `def make(n: Nat) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p: WCon{True{}, make(p)}

def is_nonempty(w: Word(0n)) -> Bool:
  match w:
    case WNil{}: False{}

def caller() -> Bool:
  is_nonempty(make(0n))

def use_zero(m: Maybe<&2, Word(0n)>) -> Bool:
  match m:
    case None{}: False{}
    case Some{w}: is_nonempty(w)
`;
  await withProof(kernel, checkSpecCore, async (proof, ask) => {
    // Finding 08: elim (0 * 0) must not swap sentinel "?" to 0n and retype make(1 * 1) as Word(0n).
    await ask(proof + answers([
      [false, "caller", "let w = (make (1 * 1)) in (elim (0 * 0) [ zero ↦ (is_nonempty (w)) | suc p ↦ false ])"],
      // Relative: elim 0 [ zero ↦ ... | suc p ↦ ... ] must not swap concrete "" to Wd{p, 1n}.
      [false, "caller", "let w = (make (1)) in (elim (zero) [ zero ↦ false | suc p ↦ (is_nonempty (w)) ])"],
      // Relative: cond between NoneWord ("*") and SomeWord (WCon true WNil) (width 1) must have width 1, never "*" fitting Word(0n)!
      [false, "caller", "(use_zero ((cond (false) (NoneWord) ((SomeWord ((WCon (true) (WNil))))))))"],
      // Relative: cond between NoneWord ("*") and SomeWord (make (1 * 1)) (unknown "?") must NOT fit Word(0n)!
      [false, "caller", "(use_zero ((cond (false) (NoneWord) ((SomeWord ((make (1 * 1))))))))"],
      // Positive control: cond between NoneWord ("*") and NoneWord ("*") still fits Word(0n).
      [true, "caller", "(use_zero ((cond (false) (NoneWord) (NoneWord))) )"],
      // Positive control: cond between NoneWord ("*") and SomeWord (WNil) (width 0) still fits Word(0n).
      [true, "caller", "(use_zero ((cond (false) (NoneWord) ((SomeWord (WNil))))))"],
    ]));
  });
}, 60_000);

test("ranges.bend checks every definition of spec() and refuses wildcard or unknown width escapes", async () => {
  await withProof(`def half(x: U32) -> U32:
  U32.shr(x)

def bad() -> U32:
  half(12345)

def take0(w: Word(0n)) -> Word(0n):
  w

def flips(n: Nat, w: Word(n)) -> Word(n):
  Word.not(n, w)
`, checkSpecCore, async (proof, ask) => {
    // 1. Forging `half 4294979641` is refused by ranges_ok(spec()) directly (no def list to omit).
    const forgedBig = proof
      .replaceAll("12345", "4294979641")
      .replaceAll("K.half(4294979641)", "K.half(12345)");
    expect(forgedBig).not.toBe(proof);
    expect(proof).toContain("ranges_ok(spec())");
    await expect(ask(forgedBig), "ranges_ok(spec()) must refuse large literal").rejects.toThrow(/file_ranges_ok/);

    // 2. Wildcard width `*` joined with concrete/unknown width must not fit a different width.
    // 3. `elim` on an unknown width (`?`) must not rewrite `?` in env into `0` or `p+1`.
    await ask(proof + `
def att_wild_3_fits_2() -> {rg_fits(rg_both(Wide{Wd{"*", 0n}}, Wide{Wd{"", 3n}}), Wide{Wd{"", 2n}}) == False{} : Bool}:
  {==}
def att_wild_unknown_fits_2() -> {rg_fits(rg_both(Wide{Wd{"*", 0n}}, Wide{Wd{"?", 0n}}), Wide{Wd{"", 2n}}) == False{} : Bool}:
  {==}
def att_rg_chosen_unknown() -> {rg_term(
  Le{"n", None{}, Nu{"0"}, El{Op{"-", Nu{"0"}, Nu{"0"}}, Ar{"zero", [], Ap{Nm{"take0"}, Nm{"w"}}, Ar{"suc", ["p"], Nm{"WNil"}, No{}}}}},
  [Bd{"n", Whole{}}, Bd{"w", Wide{Wd{"n", 0n}}}],
  Nil{}
) == None{} : Maybe<&2, Rg>}:
  {==}
`);
  });
}, 60_000);

test("ranges_ok checks lexicographic -calls termination helpers", async () => {
  await withProof(`def ack(+m: Nat, +n: Nat) -> Nat:
  match m n:
    case 0n n: Nat.add(n, 1n)
    case 1n+p 0n: ack(p, 1n)
    case 1n+p 1n+q: ack(p, ack(1n+p, q))
`, checkSpecCore, async (proof, ask) => {
    expect(proof).toContain("ack-calls");
    await ask(proof);
  });
}, 60_000);
