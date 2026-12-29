// not Bend: drive the real b2r translator and mutate emitted contracts or proof copies for Bend to reject.
import { afterAll, expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkLawsCore } from "./laws.ts";

const engine = await compiler();
const scratch = mkdtempSync(join(tmpdir(), "laws-forms-"));
afterAll(() => rmSync(scratch, { recursive: true, force: true }));

interface Example {
  readonly kernel: string;
  readonly laws: string;
  readonly mutations: readonly (readonly [string, string, string])[];
  readonly forgeries?: readonly {
    readonly edits: readonly (readonly [string, string])[];
    readonly rejectedAt: RegExp;
  }[];
}

// Use the real translator, then alter only the target contract. In particular,
// a different argument to a constant function can compute the same result.
function example(name: string, input: Example) {
  test(`core checks ${name} and refuses changed contracts without a reader retry`, async () => {
    const dir = mkdtempSync(join(scratch, "case-"));
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const crate = join(dir, "crate");
    writeFileSync(kernel, `import Base\n\n${input.kernel}\n`);
    writeFileSync(laws, `import Base\nimport ./kernel.bend as R\n\nlaw claim:\n${input.laws}\n`);
    const proc = Bun.spawn(["bun", resolve(import.meta.dir, "../../src/cli.ts"),
      "--structural", "--laws-module", "--allow-unproved-laws", "--crate-name", "forms",
      "--kernel", kernel, "--laws", laws, "--out", crate], { stdout: "ignore", stderr: "pipe" });
    const [exit, err] = await Promise.all([proc.exited, new Response(proc.stderr).text()]);
    expect(exit, err).toBe(0);

    const report = await roundtrip(engine, kernel, crate, { laws });
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.lawsCheckedBy, JSON.stringify(report.fallback)).toEqual({ claim: "core" });
    for (const { edits, rejectedAt } of input.forgeries ?? []) {
      const work = join(crate, "roundtrip");
      let proof = readFileSync(join(work, "LawsCore.bend"), "utf8");
      for (const [from, to] of edits) {
        const changed = proof.replace(from, to);
        expect(changed, from).not.toEqual(proof);
        proof = changed;
      }
      const forged = join(work, "Forged.bend");
      writeFileSync(forged, proof);
      await expect(new Source(engine, kernel, laws).checkFile(forged)).rejects.toThrow(rejectedAt);
    }
    const path = join(crate, "src/laws.rt");
    const honest = readFileSync(path, "utf8");
    for (const [label, from, to] of input.mutations) {
      expect(honest, label).toContain(from);
      writeFileSync(path, honest.replace(from, to));
      const bad = await checkLawsCore(engine, kernel, laws, crate);
      expect(bad.checked, label).toEqual([]);
      expect(bad.fallback, label).toEqual([]);
      expect(bad.errors, label).toEqual([
        { name: "claim", reason: expect.stringMatching(/Location:\s+(from|to)_rattle_claim\b/) },
      ]);
    }
  }, 60_000);
}

example("lawlocal: sequential shared terms under an addition", {
  kernel: `def framed(+n: Nat) -> Nat:
  Nat.add(1n, Nat.mul(2n, Nat.add(1n+n, 1n+n)))`,
  laws: `  for +n: Nat
  {R.framed(n) == Nat.add(1n,
    (+piece = Nat.add(1n, n);
     +pair = Nat.add(piece, piece);
     Nat.add(pair, pair))) : Nat}`,
  mutations: [
    // At n = 0 the honest value is 5, not 9 or 3.
    ["wrong initializer", "1 + n", "2 + n"],
    ["outer input instead of second local", "b2r_local5 + b2r_local5", "b2r_local5 + n"],
    ["ill-typed unused initializer", "let b2r_local4 : ℕ", "let unused : ℕ = false in let b2r_local4 : ℕ"],
  ],
});

example("lawlocal: a closed shared string proposition", {
  kernel: `def echo(s: String) -> String:
  s`,
  laws: `  +tag = R.echo("ab")
  {R.echo(tag) == tag : String}`,
  mutations: [
    ["false conclusion", "≡ echo lit_ab", "≢ echo lit_ab"],
    ["drop an identity call", "echo (echo lit_ab)", "echo lit_ab"],
  ],
});

example("lawlocal: a shared string proposition under binders", {
  kernel: `def choose(s: String, other: String) -> String:
  match s:
    case SNil{}: other
    case SCon{c, rest}: SCon{c, rest}`,
  laws: `  for s: String
  for other: String
  +tag = R.choose(s, "a")
  {R.choose(tag, other) == tag : String}`,
  mutations: [
    ["use the fallback instead of the local", "≡ choose s (SCon 97 SNil)", "≡ other"],
  ],
});

const guarded = `def gate(-slot: Nat, -ok: {Nat.is_lt(slot, 3n) == True{} : Bool}, flag: Bool, bit: Bool) -> Bool:
  match flag:
    case False{}: False{}
    case True{}: bit`;

example("an erased index and its witness leave the premise and live order intact", {
  kernel: guarded,
  laws: `  for n: Nat
  for x: Bool
  for y: Bool
  for valid: {Nat.is_lt(n, 3n) == True{} : Bool}
  {R.gate(n, valid, x, y) == Bool.and(x, y) : Bool}`,
  mutations: [
    ["change the domain", "ltb n 3", "ltb n 2"],
    ["false at n=0, x=true, y=false", "gate x y", "gate x true"],
    ["different call even though and commutes", "gate x y", "gate y x"],
  ],
  forgeries: [{
    edits: [["K.gate(0n, index_witness_gate(), v0, v1)", "K.gate(0n, index_witness_gate(), v1, v0)"]],
    rejectedAt: /Location:\s+real_index_gate\b/,
  }],
});

example("an erased literal with reflexivity still checks the live signal", {
  kernel: guarded,
  laws: `  for x: Bool
  {R.gate(1n, {==}, True{}, x) == x : Bool}`,
  mutations: [
    ["false at x=true", "gate true x", "gate false x"],
  ],
});

example("different lists and options in the fields of one argument", {
  kernel: `type Inputs is Data:
  Both{a: List<&2, Maybe<&2, Nat>>, b: List<&2, Maybe<&2, Bool>>}

def accept(x: Inputs) -> Bool:
  True{}`,
  laws: `  for +n: Nat
  for +bs: List<&2, Maybe<&2, Bool>>
  {R.accept(R.Both{[Some{n}, None{}], Some{False{}} <> None{} <> bs}) == R.accept(R.Both{[], Nil{}}) : Bool}`,
  mutations: [
    ["other payload under Some", "SomeBool false", "SomeBool true"],
    ["wrong empty list instance", "NilMaybeNat NilMaybeBool", "NilMaybeBool NilMaybeNat"],
  ],
});

example("linear and shared list calls with distinct specializations", {
  kernel: `type Item is Data:
  Token{n: Nat}

def size(xs: List<Nat>) -> Nat:
  List.length(&1, Nat, xs)`,
  laws: `  for a: List<Nat>
  for b: List<Nat>
  for +xs: +List<R.Item>
  for +n: Nat
  for fits: {List.take(&2, R.Item, xs, n) == xs : +List<R.Item>}
  {List.length(&1, Nat, List.append(&1, Nat, a, b)) == List.length(&2, R.Item, List.append(&2, R.Item, xs, [R.Token{n}])) : Nat}`,
  mutations: [
    ["change linear append order", "List_append_Nat a b", "List_append_Nat b a"],
    ["wrong length instance", "List_length_Nat (", "List_length_Item ("],
    ["change shared element", "Token n", "Token 0"],
    ["change take bound in hypothesis", "List_take_Item xs n", "List_take_Item xs 0"],
  ],
  forgeries: [
    // Change the literal and the tree together: the text and parse proofs
    // still hold, but the typed call in the hypothesis must no longer work.
    {
      edits: [
        ['ListOf{Em{}, True{}, Sp{1n}, "R.Item"}', 'ListOf{Em{}, False{}, Sp{1n}, "R.Item"}'],
        ["List.take(&2, R.Item", "List.take(&1, R.Item"],
      ],
      rejectedAt: /Location:\s+from_rattle_claim\b/,
    },
    {
      edits: [
        ['ListOf{Em{}, True{}, Sp{1n}, "R.Item"}', 'ListOf{Em{}, True{}, Sp{1n}, "Nat"}'],
        ["List.take(&2, R.Item", "List.take(&2, Nat"],
      ],
      rejectedAt: /Location:\s+from_rattle_claim\b/,
    },
    {
      edits: [["List.take(&2, K.Item, v0, v1)", "List.drop(&2, K.Item, v0, v1)"]],
      rejectedAt: /Location:\s+real_from_rattle_claim\b/,
    },
  ],
});

example("nested list type arguments and a linear take", {
  kernel: `def size(xs: List<&2, List<&2, Nat>>) -> Nat:
  List.length(&2, List<&2, Nat>, xs)`,
  laws: `  for +xs: List<&2, List<&2, Nat>>
  for ys: List<&1, Bool>
  for n: Nat
  {R.size(List.append(&2, List<&2, Nat>, xs, [[]])) == List.length(&1, Bool, List.take(&1, Bool, ys, n)) : Nat}`,
  mutations: [
    ["drop an inner empty list", "ConListNat NilNat NilListNat", "NilListNat"],
    ["change linear take", "List_take_Bool ys n", "List_take_Bool ys 1"],
  ],
});

example("successors inside conditions, constructors and other successors", {
  kernel: `type Span is Data:
  At{pos: Nat, size: Nat}

def same(s: Span, n: Nat) -> Bool:
  True{}`,
  laws: `  for n: Nat
  for +m: Nat
  for bound: {Nat.is_lt(m, 1n+n) == True{} : Bool}
  for seen: {R.same(R.At{1n+n, 1n+1n+m}, 1n+Nat.add(n, m)) == True{} : Bool}
  {R.same(R.At{1n+Nat.min(n, m), 1n+m}, 1n+1n+n) == True{} : Bool}`,
  mutations: [
    ["change first condition", "ltb m (n + 1)", "ltb m (n + 2)"],
    ["remove inner successor in second condition", "((m + 1) + 1)", "(m + 1)"],
    ["swap operands under successor", "(n + m) + 1", "(m + n) + 1"],
    ["change constructor position", "(min n m + 1)", "(min m n + 1)"],
    ["remove outer successor in conclusion", "((n + 1) + 1)", "(n + 1)"],
  ],
  forgeries: [
    {
      edits: [["v0 => v1 => Nat.add(v0, v1)", "v0 => v1 => Nat.sub(v0, v1)"]],
      rejectedAt: /Location:\s+real_succ\b/,
    },
    {
      edits: [["cast_succ_to_add(n, b2r_pivot", "cast_succ_to_add(m, b2r_pivot"]],
      rejectedAt: /Location:\s+real_from_rattle_claim_go\b/,
    },
  ],
});

example("successors on both sides and under reversed comparisons", {
  kernel: `def id(n: Nat) -> Nat:
  n`,
  laws: `  for +x: Nat
  for +y: Nat
  for h: {Nat.is_ge(1n+x, 1n+y) == True{} : Bool}
  {1n+R.id(x) != 1n+y : Nat}`,
  mutations: [
    ["flip comparison", "leb (y + 1) (x + 1)", "leb (x + 1) (y + 1)"],
    ["remove successor on left", "(id x + 1)", "id x"],
  ],
});

example("strict comparisons in a paired hypothesis and a choice over nested successors", {
  kernel: `def id(n: Nat) -> Nat:
  n`,
  laws: `  for +x: Nat
  for +y: Nat
  for h: {Nat.is_gt(x, y) == True{} : Bool} & {Nat.is_ge(x, y) == True{} : Bool}
  {R.id(x) == Bool.pick(Nat, Nat.is_gt(1n+1n+x, 1n+y), x, y) : Nat}`,
  mutations: [
    ["swap the hypothesis", "ltb y x", "ltb x y"],
    ["weaken the hypothesis", "ltb y x", "leb y x"],
    ["swap the selector", "ltb (y + 1) ((x + 1) + 1)", "ltb ((x + 1) + 1) (y + 1)"],
    ["weaken the selector", "ltb (y + 1)", "leb (y + 1)"],
    ["lose an inner successor", "((x + 1) + 1)", "(x + 1)"],
  ],
  forgeries: [
    // Keep the printed Bend hypothesis and its tree in agreement. Only
    // the comparison with the Rattle interpretation should now fail.
    {
      edits: [
        ['BTMore{Em{}, BVar{"x"}, BTOne{Sp{1n}, BVar{"y"}}}', 'BTMore{Em{}, BVar{"y"}, BTOne{Sp{1n}, BVar{"x"}}}'],
        ["Nat.is_gt(x, y)", "Nat.is_gt(y, x)"],
      ],
      rejectedAt: /Location:\s+from_rattle_claim\b/,
    },
    {
      edits: [
        ['BCall{"Nat.is_gt"', 'BCall{"Nat.is_ge"'],
        ["Nat.is_gt(x, y)", "Nat.is_ge(x, y)"],
      ],
      rejectedAt: /Location:\s+from_rattle_claim\b/,
    },
    {
      edits: [["BL.nat_is_gt_lt(x, y)", "BL.nat_is_gt_lt(y, x)"]],
      rejectedAt: /Location:\s+real_from_rattle_claim_go\b/,
    },
    {
      edits: [["cast_cmp_back(Nat.is_gt(x, y)", "cast_cmp_back(Nat.is_ge(x, y)"]],
      rejectedAt: /Location:\s+real_to_rattle_claim_go\b/,
    },
  ],
});

example("successors over two linear list arguments and a dependent condition", {
  kernel: `def size(xs: List<Nat>) -> Nat:
  List.length(&1, Nat, xs)`,
  laws: `  for xs: List<Nat>
  for ys: List<&1, Nat>
  for +n: Nat
  for h: {Nat.is_le(1n+R.size(xs), n) == True{} : Bool}
  {1n+List.length(&1, Nat, List.append(&1, Nat, xs, ys)) == Nat.add(1n+R.size(xs), R.size(ys)) : Nat}`,
  mutations: [
    ["change the linear assumption", "size xs + 1", "size ys + 1"],
    ["reverse linear inputs", "List_append_Nat xs ys", "List_append_Nat ys xs"],
  ],
});

example("typed choices in a hypothesis, an unused branch and a list", {
  kernel: `type Mark is Data:
  On{}
  Off{}

def accept(m: Mark, n: Nat, xs: +List<Mark>) -> Bool:
  True{}`,
  laws: `  for +b: Bool
  for +n: Nat
  for +xs: +List<R.Mark>
  for enabled: {Bool.pick(Bool, b, True{}, False{}) == True{} : Bool}
  {R.accept(Bool.pick(R.Mark, b, R.On{}, R.Off{}), Bool.pick(Nat, True{}, 1n+n, n), Bool.pick(+List<R.Mark>, b, [], xs)) == True{} : Bool}`,
  mutations: [
    ["reverse the condition", "cond b true false", "cond b false true"],
    ["swap ADT branches", "cond b On Off", "cond b Off On"],
    ["change even the unselected value", "cond true (n + 1) n", "cond true (n + 1) 0"],
    ["mismatch branch types", "cond true (n + 1) n", "cond true (n + 1) false"],
    ["change list decision", "cond b NilMark xs", "cond true NilMark xs"],
  ],
  forgeries: [
    {
      edits: [
        ['PickOf{Em{}, "Bool"}', 'PickOf{Em{}, "Nat"}'],
        ["Bool.pick(Bool, b, True{}, False{})", "Bool.pick(Nat, b, True{}, False{})"],
      ],
      rejectedAt: /Location:\s+from_rattle_claim\b/,
    },
    {
      edits: [["b => x => y => Bool.pick(Nat, b, x, y)", "b => x => y => Bool.pick(Nat, b, y, x)"]],
      rejectedAt: /Location:\s+real_pick_Num\b/,
    },
  ],
});
