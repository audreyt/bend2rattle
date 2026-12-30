// not Bend: Bun integration tests of the hints in proofs/Lib.antt, checked by AnTT.
//
// Each kernel is small and has one law that AnTT proves only with the hint in question, next to
// a false law that takes the same path and must stay without a proof.
import { describe, expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { ANTT_LOCK_PATH, resolveAnTT } from "./antt_lock.ts";
import { runBend2Rattle } from "./cli.ts";
import { proveCrate } from "./prove.ts";

const LOCK = join(resolve(import.meta.dir, ".."), "bend-compiler.lock.json");

interface Source {
  readonly name: string;
  readonly kernel: string;
  readonly laws: string;
}

/** Translate, change the proofs if asked, and let AnTT say what holds. */
async function outcomes({ name, kernel, laws }: Source, change: (proofs: string) => string = (p) => p) {
  const dir = mkdtempSync(join(tmpdir(), `b2r-hints-${name}-`));
  try {
    const out = join(dir, "out");
    writeFileSync(join(dir, "kernel.bend"), `import Base\n${kernel}`);
    writeFileSync(join(dir, "LAWS.bend"), `import Base\nimport ./kernel.bend as K\n${laws}`);
    await runBend2Rattle({
      compilerLock: LOCK, kernel: join(dir, "kernel.bend"), laws: join(dir, "LAWS.bend"), out, crateName: name,
      allowUnprovedLaws: true, check: false, structural: true, lawsModule: true,
    });
    const path = join(out, "proofs/Lib.antt");
    const proofs = change(readFileSync(path, "utf8"));
    writeFileSync(path, proofs);
    const result = await proveCrate({ dir: out, noCache: true });
    return { proofs, status: Object.fromEntries(result.laws.map((l) => [l.name, l.status])) };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const refused = expect.stringMatching(/^(refuted|not found)$/);

const DEAL: Source = {
  name: "deal",
  kernel: `def deal(k: Nat, extra: Nat, +q: Nat) -> List<&2, Nat>:
  match k extra:
    case 0n _:
      []
    case 1n+p 0n:
      q <> deal(p, 0n, q)
    case 1n+p 1n+e:
      Con{1n+q, deal(p, e, q)}
`,
  laws: `law one_share_too_many:
  for +k: Nat
  for +extra: Nat
  for +q: Nat
  {List.length(&2, Nat, K.deal(k, extra, q)) == 1n+k : Nat}
law every_slot_gets_a_share:
  for +k: Nat
  for +extra: Nat
  for +q: Nat
  {List.length(&2, Nat, K.deal(k, extra, q)) == k : Nat}
`,
};

const FLAG: Source = {
  name: "flag",
  kernel: `def zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      False{}
def holds(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(zero(x), holds(rest))
def seen(xs: List<&2, Nat>, found: Bool) -> Bool:
  match xs:
    case Nil{}:
      found
    case Con{x, rest}:
      seen(rest, Bool.or(found, zero(x)))
`,
  laws: `law nothing_is_ever_seen:
  for +xs: List<&2, Nat>
  {K.seen(xs, False{}) == False{} : Bool}
law nothing_is_seen_without_a_zero:
  for +xs: List<&2, Nat>
  for +h: {K.holds(xs) == False{} : Bool}
  {K.seen(xs, False{}) == False{} : Bool}
`,
};

// The generalization fails only for a row that is not empty, so the values have to reach the number inside.
const ROWS: Source = {
  name: "rows",
  kernel: `type Cell is Data:
  Cell{n: Nat}
type Box is Data:
  Box{cell: Cell}
type Shelf is Data:
  Shelf{box: Box}
type Row is Data:
  Row{shelf: Shelf}
def row(n: Nat) -> Row:
  Row{Shelf{Box{Cell{n}}}}
def inside(r: Row) -> Nat:
  match r:
    case Row{Shelf{Box{Cell{n}}}}:
      n
def times(xs: List<&2, Nat>, best: Row) -> Row:
  match xs:
    case Nil{}:
      best
    case Con{x, rest}:
      times(rest, row(Nat.mul(inside(best), x)))
`,
  laws: `law one_stays_one:
  for +xs: List<&2, Nat>
  {K.inside(K.times(xs, K.row(1n))) == 1n : Nat}
law nothing_comes_from_zero:
  for +xs: List<&2, Nat>
  {K.inside(K.times(xs, K.row(0n))) == 0n : Nat}
`,
};

const TAGS: Source = {
  name: "tags",
  kernel: `type Mode is Data:
  Alpha{}
  Beta{}
type Tagged is Data:
  Tagged{m: Mode, n: Nat}
def flip(m: Mode, n: Nat) -> Mode:
  match n:
    case 0n:
      Beta{}
    case 1n+p:
      m
def tags(xs: List<&2, Nat>, +m: Mode) -> List<&2, Tagged>:
  match xs:
    case Nil{}:
      []
    case Con{+x, rest}:
      Tagged{flip(m, x), x} <> tags(rest, flip(m, x))
def has(xs: List<&2, Nat>, +n: Nat) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(Nat.is_eq(x, n), has(rest, n))
def tagged(ts: List<&2, Tagged>, +n: Nat) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{Tagged{m, x}, rest}:
      Bool.or(Nat.is_eq(x, n), tagged(rest, n))
def judge(xs: List<&2, Nat>, +n: Nat) -> Bool:
  tagged(tags(xs, Alpha{}), n)
`,
  laws: `law a_flip_changes_nothing:
  for +m: K.Mode
  for +n: Nat
  {K.flip(m, n) == m : K.Mode}
law what_is_missing_gets_no_tag:
  for +xs: List<&2, Nat>
  for +n: Nat
  for +h: {K.has(xs, n) == False{} : Bool}
  {K.judge(xs, n) == False{} : Bool}
law nothing_gets_a_tag:
  for +xs: List<&2, Nat>
  for +n: Nat
  {K.judge(xs, n) == False{} : Bool}
`,
};

const SIZED: Source = {
  name: "sized",
  kernel: `type Sized is Data:
  Sized{n: Nat, bits: Word(n), tag: U32}
def turn(xs: List<&2, Sized>, out: List<&2, Sized>) -> List<&2, Sized>:
  match xs:
    case Nil{}:
      out
    case Con{x, rest}:
      turn(rest, x <> out)
def size(xs: List<&2, Sized>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      1n+size(rest)
`,
  laws: `law turning_loses_nothing:
  for +xs: List<&2, K.Sized>
  for +out: List<&2, K.Sized>
  {K.size(K.turn(xs, out)) == Nat.add(K.size(xs), K.size(out)) : Nat}
`,
};

const MOVE: Source = {
  name: "move",
  kernel: `def snoc(xs: List<&2, U32>, x: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      [x]
    case Con{y, rest}:
      y <> snoc(rest, x)
def size(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      1n+size(rest)
def move(xs: List<&2, U32>, +key: U32, out: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      out
    case Con{x, rest}:
      move(rest, key, snoc(out, U32.xor(x, key)))
`,
  laws: `law one_more_at_the_end:
  for +xs: List<&2, U32>
  for +x: U32
  {K.size(K.snoc(xs, x)) == 1n+K.size(xs) : Nat}
law moving_adds_one:
  for +xs: List<&2, U32>
  for +key: U32
  for +out: List<&2, U32>
  {K.size(K.move(xs, key, out)) == 1n+Nat.add(K.size(xs), K.size(out)) : Nat}
law moving_loses_nothing:
  for +xs: List<&2, U32>
  for +key: U32
  for +out: List<&2, U32>
  {K.size(K.move(xs, key, out)) == Nat.add(K.size(xs), K.size(out)) : Nat}
`,
};

const CUT: Source = {
  name: "cut",
  kernel: `type Cut is Data:
  Cut{left: List<&2, U32>, right: List<&2, U32>}
def left(c: Cut) -> List<&2, U32>:
  match c:
    case Cut{left, right}:
      left
def size(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      1n+size(rest)
def total(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      Nat.add(U32.to_nat(x), total(rest))
def part(xs: List<&2, U32>, a: List<&2, U32>, b: List<&2, U32>) -> Cut:
  match xs:
    case Nil{}:
      Cut{a, b}
    case Con{x, rest}:
      part(rest, b, x <> a)
def again(n: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      xs
    case 1n+p:
      again(p, left(part(xs, [], [])))
`,
  laws: `law a_total_is_within_reach:
  for +xs: List<&2, U32>
  {Nat.is_le(K.total(xs), Nat.mul(4294967295n, K.size(xs))) == True{} : Bool}
law nothing_is_ever_left:
  for +n: Nat
  for +xs: List<&2, U32>
  {K.total(K.again(n, xs)) == 0n : Nat}
law the_total_stays_within_reach:
  for +n: Nat
  for +xs: List<&2, U32>
  {Nat.is_le(K.total(K.again(n, xs)), Nat.mul(4294967295n, K.size(K.again(n, xs)))) == True{} : Bool}
`,
};

const PICK: Source = {
  name: "pick",
  kernel: `def small(xs: List<&2, Nat>, +k: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.and(Nat.is_le(x, k), small(rest, k))
def keep(ok: Bool, x: Nat, rest: List<&2, Nat>) -> List<&2, Nat>:
  match ok:
    case True{}:
      x <> rest
    case False{}:
      rest
def pick(xs: List<&2, Nat>, +k: Nat, best: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      best
    case Con{+x, rest}:
      pick(rest, k, keep(Nat.is_le(x, k), x, best))
def chosen(xs: List<&2, Nat>, +k: Nat) -> List<&2, Nat>:
  pick(xs, k, [])
`,
  laws: `def fine(xs: List<&2, Nat>, +k: Nat) -> Bool:
  K.small(xs, k)
law an_empty_list_is_fine:
  for +k: Nat
  {fine([], k) == True{} : Bool}
law picking_keeps_it_fine:
  for +xs: List<&2, Nat>
  for +k: Nat
  for +best: List<&2, Nat>
  for +h: {fine(best, k) == True{} : Bool}
  {fine(K.pick(xs, k, best), k) == True{} : Bool}
law what_is_fine_is_small:
  for +xs: List<&2, Nat>
  for +k: Nat
  for +h: {fine(xs, k) == True{} : Bool}
  {K.small(xs, k) == True{} : Bool}
law nothing_is_chosen:
  for +xs: List<&2, Nat>
  for +k: Nat
  {K.chosen(xs, k) == [] : List<&2, Nat>}
law what_is_chosen_is_small:
  for +xs: List<&2, Nat>
  for +k: Nat
  {K.small(K.chosen(xs, k), k) == True{} : Bool}
`,
};

// A test that is skipped shows as skipped: without AnTT nothing here is checked.
describe.skipIf(!resolveAnTT(ANTT_LOCK_PATH))("hints that AnTT needs", () => {
  test("a split of two arguments has the law for the one that gets smaller", async () => {
    const { status } = await outcomes(DEAL);
    expect(status).toEqual({ one_share_too_many: refused, every_slot_gets_a_share: "proved" });
  }, 60_000);

  test("a generalization that is false on small values is not stated", async () => {
    const { proofs, status } = await outcomes(FLAG);
    expect(status).toEqual({ nothing_is_ever_seen: refused, nothing_is_seen_without_a_zero: "proved" });
    expect(proofs).not.toMatch(/__sgen|^ {4}go :/m);
  }, 60_000);

  test("small values reach into records of records", async () => {
    const { status } = await outcomes(ROWS);
    expect(status).toEqual({ one_stays_one: refused, nothing_comes_from_zero: "proved" });
  }, 60_000);

  test("a generalization that can hold is still stated, and a false law among its hints costs nothing", async () => {
    const { proofs, status } = await outcomes(TAGS);
    expect(status).toEqual({ a_flip_changes_nothing: refused, what_is_missing_gets_no_tag: "proved", nothing_gets_a_tag: refused });
    expect(proofs).toMatch(/^b2r_law_what_is_missing_gets_no_tag__sgen .*law-a_flip_changes_nothing/m);
  }, 60_000);

  test("no range lemma is stated for a type whose predicate ties two fields together", async () => {
    const { proofs, status } = await outcomes(SIZED);
    expect(status).toEqual({ turning_loses_nothing: "proved" });
    expect(proofs).not.toContain("law-in_range-");
  }, 60_000);

  test("the premise of a hypothesis is shown for a computed text or number", async () => {
    const { proofs, status } = await outcomes(MOVE);
    expect(status).toEqual({ one_more_at_the_end: "proved", moving_adds_one: refused, moving_loses_nothing: "proved" });
    expect(proofs.match(/^law-\w+_range-\S+(?= :)/gm)).toEqual(["law-in_range-snoc", "law-word_range-xor", "law-in_range-move"]);
  }, 60_000);

  test("a record that no law binds gets its range in the proofs and not in the specs", async () => {
    const { proofs, status } = await outcomes(CUT);
    expect(status).toEqual({ a_total_is_within_reach: "proved", nothing_is_ever_left: refused, the_total_stays_within_reach: "proved" });
    expect(proofs).toContain("abbrev b2r_range_of_Cut : specs.Cut → Bool\n");
  }, 60_000);

  test("an earlier law about a function that only other laws mention is offered last", async () => {
    const { proofs, status } = await outcomes(PICK);
    expect(status).toEqual({
      an_empty_list_is_fine: "proved", picking_keeps_it_fine: "proved", what_is_fine_is_small: "proved",
      nothing_is_chosen: refused, what_is_chosen_is_small: "proved",
    });
    const attempts = proofs.split("\n").filter((l) => /^law-what_is_chosen_is_small .* = /.test(l))
      .map((l) => [...l.matchAll(/grind \(([^()]*)\)/g)].map((m) => m[1]!.split(", ")));
    expect(attempts.length).toBeGreaterThan(0);
    for (const clause of attempts) {
      const without = clause.slice(0, -1);
      const last = clause.at(-1)!;
      expect(without.flat()).not.toContain("law-an_empty_list_is_fine");
      expect(last).toContain("law-an_empty_list_is_fine");
      // An instance of a hypothesis brings terms on which grind can reach its limit.
      const hypotheses = last.filter((h) => h.startsWith("law-what_is_chosen_is_small "));
      expect(hypotheses.length).toBeLessThanOrEqual(1);
    }
  }, 60_000);

  test("a range lemma without a proof costs no law that does without it", async () => {
    const { status } = await outcomes(MOVE, (proofs) => {
      const broken = proofs.replace(/^(law-in_range-snoc : .*) true\)$/m, "$1 false)");
      expect(broken).not.toBe(proofs);
      return broken;
    });
    expect(status).toEqual({ one_more_at_the_end: "proved", moving_adds_one: refused, moving_loses_nothing: refused });
  }, 60_000);

  test("a law does not follow from a false law before it", async () => {
    const { status } = await outcomes({
      ...DEAL,
      laws: `${DEAL.laws}law a_share_for_nobody:
  for +extra: Nat
  for +q: Nat
  {List.length(&2, Nat, K.deal(0n, extra, q)) == 1n : Nat}
`,
    });
    expect(status).toEqual({ one_share_too_many: refused, every_slot_gets_a_share: "proved", a_share_for_nobody: refused });
  }, 60_000);
});
