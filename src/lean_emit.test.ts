import { describe, expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { Bend2RattleUnsupportedError, extractIrModule, type IrModule } from "./ir.ts";
import { emitLean } from "./lean.ts";
import { defaultLock, loadVerifiedBendBundle } from "./loader.ts";

const REPO_ROOT = resolve(import.meta.dir, "..");
const ALLOWED_LEAN_AXIOMS: ReadonlySet<string> = new Set([
  "propext",
  "Classical.choice",
  "Quot.sound",
]);
const LEAN_TIMEOUT_MS = 20_000;

function detectLean(): string | null {
  const candidates = [
    Bun.which("lean"),
    join(homedir(), ".elan", "toolchains", "leanprover--lean4---v4.37.1", "bin", "lean"),
    join(homedir(), ".elan", "bin", "lean"),
  ].filter((c): c is string => typeof c === "string" && c.length > 0);

  for (const bin of candidates) {
    try {
      const res = Bun.spawnSync([bin, "--version"], {
        stdin: "ignore",
        stdout: "pipe",
        stderr: "pipe",
        timeout: 5_000,
      });
      if (res.exitCode === 0 && res.stdout.toString("utf8").includes("Lean (version")) {
        return bin;
      }
    } catch {
      // Binary not executable or blocked by sandbox; try next candidate.
    }
  }
  return null;
}

const LEAN_BIN = detectLean();

interface LeanRunResult {
  readonly exitCode: number;
  readonly stdout: string;
  readonly stderr: string;
  readonly timedOut: boolean;
}

function runLeanCheck(leanSource: string): LeanRunResult {
  if (!LEAN_BIN) {
    throw new Error("runLeanCheck called when LEAN_BIN is unavailable");
  }
  const dir = mkdtempSync(join(tmpdir(), "b2r-lean-test-"));
  try {
    const file = join(dir, "B2R.lean");
    writeFileSync(file, leanSource, "utf8");
    const res = Bun.spawnSync([LEAN_BIN, file], {
      cwd: dir,
      stdin: "ignore",
      stdout: "pipe",
      stderr: "pipe",
      timeout: LEAN_TIMEOUT_MS,
    });
    return {
      exitCode: res.exitCode ?? (res.signalCode ? 124 : 1),
      stdout: res.stdout.toString("utf8"),
      stderr: res.stderr.toString("utf8"),
      timedOut: Boolean(res.signalCode),
    };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/**
 * Verify static module hygiene: only `import Std`, `namespace B2R`, `end B2R`,
 * `#print axioms B2R.<theorem>` per actual law, and zero forbidden tokens or directives.
 */
function assertLeanModuleHygiene(leanSource: string, expectedLawCount: number): string[] {
  const lines = leanSource.split("\n");
  expect(lines[0]).toBe("import Std");
  expect(lines).toContain("namespace B2R");
  expect(lines).toContain("end B2R");

  const importLines = lines.filter((l) => /^\s*import\b/.test(l));
  expect(importLines).toEqual(["import Std"]);

  const hashLines = lines.filter((l) => l.trimStart().startsWith("#"));
  const theoremNames: string[] = [];
  for (const l of lines) {
    const m = /^theorem ([A-Za-z][A-Za-z0-9_]*)\b/.exec(l);
    if (m) theoremNames.push(m[1]!);
  }
  expect(theoremNames.length).toBe(expectedLawCount);
  expect(hashLines).toEqual(theoremNames.map((t) => `#print axioms B2R.${t}`));

  const forbiddenPatterns = [
    /\bsorry\b/i,
    /\badmit\b/i,
    /\baxiom\b/,
    /\bunsafe\b/,
    /\bpartial\b/,
    /\bnative_decide\b/,
    /\bset_option\b/,
    /\bimplemented_by\b/,
    /\bopaque\b/,
    /\bextern\b/,
    /\bnoncomputable\b/,
    /^\s*open\b/m,
    /^\s*attribute\b/m,
    /^\s*macro\b/m,
    /^\s*elab\b/m,
    /^\s*syntax\b/m,
  ];
  for (const pat of forbiddenPatterns) {
    expect(leanSource).not.toMatch(pat);
  }
  return theoremNames;
}

/**
 * Parse Lean `#print axioms` output and verify every theorem elaborated with
 * exitCode 0 and depends only on Lean's standard logical axioms (no sorryAx,
 * no Lean.ofReduceBool, no Lean.trustCompiler, no custom axioms).
 */
function assertLeanProvesCleanly(
  leanSource: string,
  expectedTheorems: readonly string[],
  requireZeroWarnings = false,
): void {
  if (!LEAN_BIN) return;
  const run = runLeanCheck(leanSource);
  expect(run.timedOut).toBe(false);
  expect(run.exitCode, `Lean failed:\nSTDOUT:\n${run.stdout}\nSTDERR:\n${run.stderr}`).toBe(0);
  if (requireZeroWarnings) {
    expect(run.stdout).not.toContain("warning:");
    expect(run.stderr).not.toContain("warning:");
  }

  const combined = `${run.stdout}\n${run.stderr}`;
  for (const thm of expectedTheorems) {
    const fullName = `B2R.${thm}`;
    const noAxioms = `'${fullName}' does not depend on any axioms`;
    const depMatch = new RegExp(`'${fullName}' depends on axioms: \\[([^\\]]*)\\]`).exec(combined);
    if (combined.includes(noAxioms)) continue;
    expect(depMatch, `Missing axiom audit line for ${fullName} in:\n${combined}`).not.toBeNull();
    const axioms = depMatch![1]!
      .split(",")
      .map((s) => s.trim())
      .filter((s) => s.length > 0);
    for (const ax of axioms) {
      expect(ALLOWED_LEAN_AXIOMS.has(ax), `Disallowed axiom '${ax}' on ${fullName}`).toBe(true);
    }
  }
}

async function loadIr(opts: {
  kernelPath: string;
  lawsPath?: string;
  proofPath?: string;
  structural?: boolean;
  allowUnprovedLaws?: boolean;
}): Promise<IrModule> {
  const structural = opts.structural ?? true;
  const bundle = await loadVerifiedBendBundle({
    compilerLockPath: defaultLock,
    kernelPath: opts.kernelPath,
    lawsPath: opts.lawsPath,
    proofPath: opts.proofPath,
    allowUnprovedLaws: opts.allowUnprovedLaws ?? (!opts.proofPath && Boolean(opts.lawsPath)),
    structural,
  });
  return extractIrModule(bundle, { structural });
}

async function withTempBend(
  files: Record<string, string>,
  fn: (dir: string) => Promise<void>,
): Promise<void> {
  const dir = mkdtempSync(join(tmpdir(), "b2r-bend-lean-"));
  try {
    for (const [rel, content] of Object.entries(files)) {
      const full = join(dir, rel);
      const parent = resolve(full, "..");
      if (parent !== dir) {
        const { mkdirSync } = await import("node:fs");
        mkdirSync(parent, { recursive: true });
      }
      writeFileSync(full, content, "utf8");
    }
    await fn(dir);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

describe("emitLean primary controls", () => {
  test("examples/transfer emits deterministic Lean module and proves transfer_keeps_total", async () => {
    const dir = join(REPO_ROOT, "examples", "transfer");
    const irUnproved = await loadIr({
      kernelPath: join(dir, "kernel.bend"),
      lawsPath: join(dir, "LAWS.bend"),
      allowUnprovedLaws: true,
      structural: true,
    });
    const irWithProof = await loadIr({
      kernelPath: join(dir, "kernel.bend"),
      lawsPath: join(dir, "LAWS.bend"),
      proofPath: join(dir, "PROOF.bend"),
      structural: true,
    });

    const lean1 = emitLean(irUnproved);
    const lean2 = emitLean(irUnproved);
    const leanWithProof = emitLean(irWithProof);
    expect(lean1).toBe(lean2);
    expect(lean1).toBe(leanWithProof);

    const theorems = assertLeanModuleHygiene(lean1, 1);
    expect(theorems).toEqual(["law_transfer_keeps_total"]);
    assertLeanProvesCleanly(lean1, theorems, true);
  });

  test("examples/permissions emits valid Lean in both structural and default IR modes", async () => {
    const dir = join(REPO_ROOT, "examples", "permissions");
    for (const structural of [true, false]) {
      const ir = await loadIr({
        kernelPath: join(dir, "kernel.bend"),
        lawsPath: join(dir, "LAWS.bend"),
        proofPath: join(dir, "PROOF.bend"),
        structural,
      });
      const lean = emitLean(ir);
      expect(lean).toBe(emitLean(ir));
      expect(lean).toContain("def fn_decide ");

      const theorems = assertLeanModuleHygiene(lean, 3);
      expect(theorems).toEqual([
        "law_no_send_without_approval",
        "law_wait_stays_put",
        "law_approved_send",
      ]);
      assertLeanProvesCleanly(lean, theorems, true);
    }
  });

  test("false transfer with balance check removed is rejected by Lean", async () => {
    await withTempBend(
      {
        "kernel.bend": `import Base

def transfer(+amount: Nat, +payer: Nat, +payee: Nat) -> Nat & Nat:
  (Nat.sub(payer, amount), Nat.add(payee, amount))

def sum(accounts: Nat & Nat) -> Nat:
  (a, b) = accounts
  Nat.add(a, b)
`,
        "LAWS.bend": `import Base
import ./kernel.bend as K

law transfer_keeps_total:
  for +amount: Nat
  for +payer: Nat
  for +payee: Nat
  {K.sum(K.transfer(amount, payer, payee)) == Nat.add(payer, payee) : Nat}
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          lawsPath: join(dir, "LAWS.bend"),
          allowUnprovedLaws: true,
          structural: true,
        });
        const lean = emitLean(ir);
        const theorems = assertLeanModuleHygiene(lean, 1);
        expect(theorems).toEqual(["law_transfer_keeps_total"]);
        if (LEAN_BIN) {
          const run = runLeanCheck(lean);
          expect(run.timedOut).toBe(false);
          expect(run.exitCode).not.toBe(0);
        }
      },
    );
  });

  test("mutated program and mutated law statements are rejected by Lean", async () => {
    await withTempBend(
      {
        "kernel.bend": `import Base

type Proposal is Data:
  SuggestWait{}
  SuggestSend{}

type Approval is Data:
  Pending{}
  Approved{}

type Decision is Data:
  Hold{}
  PermitSend{}

def decide(proposal: Proposal, approval: Approval) -> Decision:
  match proposal:
    case SuggestWait{}:
      Hold{}
    case SuggestSend{}:
      match approval:
        case Pending{}:
          PermitSend{}
        case Approved{}:
          PermitSend{}
`,
        "LAWS.bend": `import Base
import ./kernel.bend as K

law no_send_without_approval:
  for proposal: K.Proposal
  {K.decide(proposal, K.Pending{}) == K.Hold{} : K.Decision}
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          lawsPath: join(dir, "LAWS.bend"),
          allowUnprovedLaws: true,
          structural: true,
        });
        const lean = emitLean(ir);
        assertLeanModuleHygiene(lean, 1);
        if (LEAN_BIN) {
          const run = runLeanCheck(lean);
          expect(run.timedOut).toBe(false);
          expect(run.exitCode).not.toBe(0);
        }
      },
    );

    await withTempBend(
      {
        "kernel.bend": `import Base

def transfer(+amount: Nat, +payer: Nat, +payee: Nat) -> Nat & Nat:
  Bool.pick(Nat & Nat, Nat.is_le(amount, payer),
    (Nat.sub(payer, amount), Nat.add(payee, amount)),
    (payer, payee))

def sum(accounts: Nat & Nat) -> Nat:
  (a, b) = accounts
  Nat.add(a, b)
`,
        "LAWS.bend": `import Base
import ./kernel.bend as K

law transfer_double_counts_payer:
  for +amount: Nat
  for +payer: Nat
  for +payee: Nat
  {K.sum(K.transfer(amount, payer, payee)) == Nat.add(payer, payer) : Nat}
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          lawsPath: join(dir, "LAWS.bend"),
          allowUnprovedLaws: true,
          structural: true,
        });
        const lean = emitLean(ir);
        assertLeanModuleHygiene(lean, 1);
        if (LEAN_BIN) {
          const run = runLeanCheck(lean);
          expect(run.timedOut).toBe(false);
          expect(run.exitCode).not.toBe(0);
        }
      },
    );
  });
});

describe("emitLean language surface, hypotheses, arithmetic, and naming", () => {
  test("examples/laws (hypotheses, !=, Or, And, proof-bearing record) elaborates cleanly", async () => {
    const dir = join(REPO_ROOT, "examples", "laws");
    const ir = await loadIr({
      kernelPath: join(dir, "kernel.bend"),
      lawsPath: join(dir, "LAWS.bend"),
      allowUnprovedLaws: true,
      structural: true,
    });
    const lean = emitLean(ir);
    const theorems = assertLeanModuleHygiene(lean, 5);
    expect(theorems).toEqual([
      "law_clash_both_ways",
      "law_clash_same",
      "law_no_clash_after",
      "law_no_clash_differs",
      "law_booking_has_hours",
    ]);
    assertLeanProvesCleanly(lean, theorems, true);
  });

  test("examples/recursive (recursive ADTs and inductive laws) elaborates cleanly", async () => {
    const dir = join(REPO_ROOT, "examples", "recursive");
    const ir = await loadIr({
      kernelPath: join(dir, "kernel.bend"),
      lawsPath: join(dir, "LAWS.bend"),
      allowUnprovedLaws: true,
      structural: true,
    });
    const lean = emitLean(ir);
    const theorems = assertLeanModuleHygiene(lean, 2);
    expect(theorems).toEqual(["law_lowers", "law_tree_preservation"]);
    assertLeanProvesCleanly(lean, theorems);
  });

  test("examples/lists proves the original laws over native lists and a binary tree", async () => {
    const dir = join(REPO_ROOT, "examples", "lists");
    const ir = await loadIr({ kernelPath: join(dir, "kernel.bend"), lawsPath: join(dir, "LAWS.bend") });
    const lean = emitLean(ir);
    const theorems = assertLeanModuleHygiene(lean, 13);
    expect(theorems).toEqual(ir.laws.map((law) => `law_${law.shortName}`));
    // Independent client: e.g. a constant count, identity mirror or always-true
    // ordering test could satisfy the corresponding preservation law.
    assertLeanProvesCleanly(lean + `
example : B2R.reverse_onto [2, 5] [3, 4] = [5, 2, 3, 4] := rfl
example : B2R.count [4, 1, 4] = 3 := rfl
example : B2R.sorted [4, 1, 4] = false := rfl
example : B2R.sort [4, 1, 4, 0] = [0, 1, 4, 4] := rfl
example : B2R.times 4 (B2R.sort [4, 1, 4, 0]) = 2 := rfl
example : B2R.mirror (.Node .Leaf 7 (.Node .Leaf 2 .Leaf)) =
    .Node (.Node .Leaf 2 .Leaf) 7 .Leaf := rfl
example (x : Nat) (xs : List Nat) (h : B2R.sorted xs = true) :
    B2R.sorted (B2R.insert x xs) = true := B2R.law_insert_sorted x xs h
`, theorems, true);
  });

  test("induction generalizes a law's first binder when the second Bool list decreases", async () => {
    await withTempBend({
      "kernel.bend": `import Base

def move(bits: List<&2, Bool>, acc: List<&2, Bool>) -> List<&2, Bool>:
  match bits:
    case Nil{}:
      acc
    case bit <> rest:
      move(rest, bit <> acc)

def size(bits: List<&2, Bool>) -> Nat:
  match bits:
    case Nil{}:
      0n
    case bit <> rest:
      1n+size(rest)

def wrap(bits: List<&2, Bool>) -> List<&2, List<&2, Bool>>:
  bits <> Nil{}
`,
      "LAWS.bend": `import Base
import ./kernel.bend as K

law movement:
  for +start: List<&2, Bool>
  for +input: List<&2, Bool>
  {K.size(K.move(input, start)) == Nat.add(K.size(start), K.size(input)) : Nat}
`,
    }, async (dir) => {
      const ir = await loadIr({ kernelPath: join(dir, "kernel.bend"), lawsPath: join(dir, "LAWS.bend") });
      const lean = emitLean(ir);
      const theorems = assertLeanModuleHygiene(lean, 1);
      assertLeanProvesCleanly(lean + `
example : B2R.wrap (B2R.move [true, false] [true]) = [[false, true, true]] := rfl
`, theorems, true);
    });
  });

  test("Nat truncated subtraction, comparison argument order, and preserved hypotheses", async () => {
    await withTempBend(
      {
        "kernel.bend": `import Base

def diff(a: Nat, b: Nat) -> Nat:
  Nat.sub(a, b)

def gt_check(a: Nat, b: Nat) -> Bool:
  Nat.is_gt(a, b)

def ge_check(a: Nat, b: Nat) -> Bool:
  Nat.is_ge(a, b)

def min_max_sum(+a: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.min(a, b), Nat.max(a, b))
`,
        "LAWS.bend": `import Base
import ./kernel.bend as K

law sub_order_non_negative:
  {K.diff(5n, 2n) == 3n : Nat}

law sub_truncates_at_zero:
  {K.diff(2n, 5n) == 0n : Nat}

law sub_add_requires_hyp:
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_le(b, a) == True{} : Bool}
  {Nat.add(K.diff(a, b), b) == a : Nat}

law gt_matches_lt_flipped:
  for +a: Nat
  for +b: Nat
  {K.gt_check(a, b) == Nat.is_lt(b, a) : Bool}

law ge_matches_le_flipped:
  for +a: Nat
  for +b: Nat
  {K.ge_check(a, b) == Nat.is_le(b, a) : Bool}

law min_plus_max:
  for +a: Nat
  for +b: Nat
  {K.min_max_sum(a, b) == Nat.add(a, b) : Nat}
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          lawsPath: join(dir, "LAWS.bend"),
          allowUnprovedLaws: true,
          structural: true,
        });
        const lean = emitLean(ir);
        expect(lean).toContain("(h_0 : ");
        const theorems = assertLeanModuleHygiene(lean, 6);
        assertLeanProvesCleanly(lean, theorems, true);
      },
    );

    // Without the hypothesis, Nat.add(Nat.sub(a, b), b) == a is false when b > a.
    await withTempBend(
      {
        "kernel.bend": `import Base

def diff(a: Nat, b: Nat) -> Nat:
  Nat.sub(a, b)
`,
        "LAWS.bend": `import Base
import ./kernel.bend as K

law sub_add_without_hyp_is_false:
  for +a: Nat
  for +b: Nat
  {Nat.add(K.diff(a, b), b) == a : Nat}
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          lawsPath: join(dir, "LAWS.bend"),
          allowUnprovedLaws: true,
          structural: true,
        });
        const lean = emitLean(ir);
        assertLeanModuleHygiene(lean, 1);
        if (LEAN_BIN) {
          const run = runLeanCheck(lean);
          expect(run.timedOut).toBe(false);
          expect(run.exitCode).not.toBe(0);
        }
      },
    );
  });

  test("matches is syntax, even when the neutral local is already taken", async () => {
    await withTempBend({
      "kernel.bend": `import Base

def compare_bits(matches: Bool, v: Bool) -> Bool:
  Bool.and(matches, v)
`,
      "LAWS.bend": `import Base
import ./kernel.bend as K

law gate_ok:
  for +matches: Bool
  for +v: Bool
  {K.compare_bits(matches, v) == Bool.and(matches, v) : Bool}
`,
    }, async (dir) => {
      const ir = await loadIr({
        kernelPath: join(dir, "kernel.bend"),
        lawsPath: join(dir, "LAWS.bend"),
        allowUnprovedLaws: true,
        structural: true,
      });
      const lean = emitLean(ir);
      const thms = assertLeanModuleHygiene(lean, 1);
      assertLeanProvesCleanly(lean, thms);
    });
  });

  test("neutral safe names handle reserved Lean keywords, audit words, and duplicate ADT names", async () => {
    await withTempBend(
      {
        "a.bend": `type State is Data:
  On{}
  Off{}
`,
        "b.bend": `type State is Data:
  On{}
  Off{}
`,
        "kernel.bend": `import Base
import ./a.bend as A
import ./b.bend as B

type State is Data:
  On{}
  Off{}

def sorry(theorem: A.State, by: B.State, end: State, axiom: Nat, partial: Nat) -> Nat:
  match theorem:
    case A.On{}:
      match by:
        case B.On{}:
          match end:
            case On{}:
              Nat.sub(axiom, partial)
            case Off{}:
              axiom
        case B.Off{}:
          axiom
    case A.Off{}:
      partial
`,
        "LAWS.bend": `import Base
import ./a.bend as A
import ./b.bend as B
import ./kernel.bend as K

law sorry:
  for end: K.State
  for +axiom: Nat
  for +partial: Nat
  {K.sorry(A.Off{}, B.On{}, end, axiom, partial) == partial : Nat}

law axiom:
  for +theorem: Nat
  {K.sorry(A.On{}, B.On{}, K.On{}, theorem, theorem) == 0n : Nat}
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          lawsPath: join(dir, "LAWS.bend"),
          allowUnprovedLaws: true,
          structural: true,
        });
        const lean = emitLean(ir);
        const theorems = assertLeanModuleHygiene(lean, 2);
        assertLeanProvesCleanly(lean, theorems);
      },
    );

    // Module without Base defining its own Nat and Bool ADTs (colliding with Lean prelude).
    await withTempBend(
      {
        "kernel.bend": `type Nat is Data:
  Z{}
  S{p: Nat}

type Bool is Data:
  F{}
  T{}

def is_zero(n: Nat) -> Bool:
  match n:
    case Z{}:
      T{}
    case S{p}:
      F{}
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          structural: true,
        });
        const lean = emitLean(ir);
        expect(lean).not.toMatch(/^\s*inductive Nat\b/m);
        expect(lean).not.toMatch(/^\s*inductive Bool\b/m);
        const theorems = assertLeanModuleHygiene(lean, 0);
        assertLeanProvesCleanly(lean, theorems, true);
      },
    );
  });

  test("kernel-only module without laws emits zero #print axioms and elaborates cleanly", async () => {
    const dir = join(REPO_ROOT, "examples", "transfer");
    const ir = await loadIr({
      kernelPath: join(dir, "kernel.bend"),
      structural: true,
    });
    const lean = emitLean(ir);
    const theorems = assertLeanModuleHygiene(lean, 0);
    assertLeanProvesCleanly(lean, theorems, true);
  });

  test("nested pairs, Nat recursion, wildcard match, Let, div/mod/mul/cmp, and logical connectives", async () => {
    await withTempBend(
      {
        "kernel.bend": `import Base

type Mode is Data:
  Fast{}
  Safe{}
  Custom{bonus: Nat}

def mode_bonus(m: Mode) -> Nat:
  match m:
    case Custom{bonus}:
      bonus
    case _:
      0n

def sum_nested(p: (Nat & Nat) & Nat) -> Nat:
  (ab, c) = p
  (a, b) = ab
  s = Nat.add(a, b)
  Nat.add(s, c)

def add_rec(a: Nat, b: Nat) -> Nat:
  match a:
    case 0n:
      b
    case 1n+p:
      1n+add_rec(p, b)

def mul_swap(a: Nat, b: Nat) -> Nat:
  Nat.mul(a, b)

def div_zero(a: Nat) -> Nat:
  Nat.div(a, 0n)

def mod_zero(a: Nat) -> Nat:
  Nat.mod(a, 0n)

def cmp_self(+a: Nat) -> Bool:
  Cmp.is_eq(Nat.cmp(a, a))
`,
        "LAWS.bend": `import Base
import ./kernel.bend as K

law wildcard_fast:
  {K.mode_bonus(K.Fast{}) == 0n : Nat}

law nested_pair_comm:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {K.sum_nested(((a, b), c)) == K.sum_nested(((c, b), a)) : Nat}

law add_rec_zero_right:
  for +n: Nat
  {K.add_rec(n, 0n) == n : Nat}

law mul_comm_law:
  for +a: Nat
  for +b: Nat
  {K.mul_swap(a, b) == K.mul_swap(b, a) : Nat}

law div_mod_zero_law:
  for +a: Nat
  {K.div_zero(a) == 0n : Nat} & {K.mod_zero(a) == a : Nat}

law cmp_self_eq:
  for +a: Nat
  {K.cmp_self(a) == True{} : Bool}

law absurd_lt_zero:
  for +x: Nat
  for h: {Nat.is_lt(x, 0n) == True{} : Bool}
  {x == 99n : Nat}

law exists_hyp_law:
  for +a: Nat
  for +b: Nat
  for h: Exists(Nat, k => {Nat.add(a, k) == b : Nat})
  {Nat.is_le(a, b) == True{} : Bool}

law implies_concl_law:
  for +a: Nat
  for +b: Nat
  {Nat.is_le(a, b) == True{} : Bool} -> {Nat.is_le(a, Nat.add(b, 1n)) == True{} : Bool}
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          lawsPath: join(dir, "LAWS.bend"),
          allowUnprovedLaws: true,
          structural: true,
        });
        const lean = emitLean(ir);
        const theorems = assertLeanModuleHygiene(lean, 9);
        assertLeanProvesCleanly(lean, theorems);
      },
    );
  });

  test("nested limbs: compose quotient monotonicity without assuming that remainder is monotone", async () => {
    // A wide sum exceeded 200000 heartbeats even though its summands all
    // use the same decoder. Check the sum without any earlier law to reuse.
    const total = Array.from({ length: 44 }, (_, i) => `sample(f, Nat.mul(n, ${i + 1}n))`)
      .reduce((a, b) => `Nat.add(${a}, ${b})`);
    const ordered = (name: string, a: string, b: string) => `law ${name}:
  for +f: K.Frame
  for +m: Nat
  for +n: Nat
  for +h: {Nat.is_le(m, n) == True{} : Bool}
  {Nat.is_le(${a}, ${b}) == True{} : Bool}
`;
    const imports = "import Base\nimport ./kernel.bend as K\n\n";
    await withTempBend({
      "kernel.bend": `import Base

type Packet is Data:
  Parts{high: Nat, low: Nat}

type Frame is Data:
  Pair{left: Packet, right: Packet}

def unpack(p: Packet) -> Nat:
  match p:
    case Parts{a, b}: Nat.add(Nat.mul(65536n, a), b)

def decode(f: Frame) -> Nat:
  match f:
    case Pair{a, b}:
      Nat.add(Nat.mul(65536n, Nat.mul(65536n, unpack(a))), unpack(b))

def chunk(+n: Nat) -> Packet:
  Parts{Nat.div(n, 65536n), Nat.mod(n, 65536n)}

def lift(+n: Nat) -> Frame:
  high = Nat.div(Nat.div(n, 65536n), 65536n)
  mid = Nat.mod(Nat.div(n, 65536n), 65536n)
  Pair{chunk(high), Parts{mid, Nat.mod(n, 65536n)}}

def sample(f: Frame, n: Nat) -> Nat:
  x = unpack(chunk(Nat.mul(decode(f), n)))
  decode(lift(Nat.div(x, 17n)))

def total(+f: Frame, +n: Nat) -> Nat:
  ${total}

def reverse_digits(f: Frame, n: Nat) -> Nat:
  +x = Nat.mul(decode(f), n)
  Nat.add(Nat.mod(x, 65536n), Nat.mul(Nat.div(x, 65536n), 65536n))
`,
      "laws.bend": imports + [
        ordered("wide", "K.total(f, m)", "K.total(f, n)"),
        ordered("single", "K.sample(f, m)", "K.sample(f, n)"),
        ordered("digits", "K.reverse_digits(f, m)", "K.reverse_digits(f, n)"),
      ].join("\n"),
      "wrong.bend": imports + ordered("backwards", "K.sample(f, n)", "K.sample(f, m)"),
      "mod.bend": imports + ordered("remainder", "Nat.mod(m, 65536n)", "Nat.mod(n, 65536n)"),
    }, async dir => {
      const generate = async (file: string) => emitLean(await loadIr({
        kernelPath: join(dir, "kernel.bend"), lawsPath: join(dir, file),
      }));
      const lean = await generate("laws.bend");
      const names = assertLeanModuleHygiene(lean, 3);
      expect(lean).toContain("have step_le");
      assertLeanProvesCleanly(lean + `
open B2R
example : ∀ f m n, Nat.ble m n = true → Nat.ble (total f m) (total f n) = true := law_wide
example : sample (.Pair (.Parts 0 0) (.Parts 0 17)) 1 = 1 := by decide
example : sample (.Pair (.Parts 0 0) (.Parts 0 17)) 0 = 0 := by decide
example : 65535 % 65536 > 65536 % 65536 := by decide
`, names, true);
      if (!LEAN_BIN) return;
      for (const file of ["wrong.bend", "mod.bend"]) {
        const bad = runLeanCheck(await generate(file));
        expect(bad.timedOut).toBe(false);
        expect(bad.exitCode).toBe(1);
        expect(bad.stdout).toContain("unsolved goals");
        expect(bad.stdout).not.toMatch(/maximum recursion depth|heartbeats/);
      }
    });
  }, 60_000);

  test("duplicate sanitized ADT names and ADT/def/law name collisions stay disjoint and valid", async () => {
    const dir = join(REPO_ROOT, "examples", "permissions");
    const baseIr = await loadIr({
      kernelPath: join(dir, "kernel.bend"),
      structural: true,
    });
    const adt1 = {
      fullName: "mod1:Flag",
      shortName: "a.Flag",
      kind: "enum" as const,
      ctors: [{ fullName: "mod1:On", shortName: "On", fields: [] }],
    };
    const adt2 = {
      fullName: "mod2:Flag",
      shortName: "a_Flag",
      kind: "enum" as const,
      ctors: [{ fullName: "mod2:On", shortName: "On", fields: [] }],
    };
    const def1 = {
      fullName: "a.Flag",
      shortName: "a.Flag",
      rustName: "a_flag",
      anttName: "a_Flag",
      params: [
        { name: "a.Flag", rustName: "p1", quant: "Lone" as const, type: { kind: "Adt" as const, name: "a.Flag" } },
        { name: "a_Flag", rustName: "p2", quant: "Lone" as const, type: { kind: "Adt" as const, name: "a_Flag" } },
      ],
      returnType: { kind: "Nat" as const },
      body: {
        kind: "Match" as const,
        scrutinee: { kind: "Var" as const, name: "p1" },
        arms: [
          {
            pattern: { kind: "Ctor" as const, adt: "a.Flag", ctor: "On", binds: [] },
            body: {
              kind: "Match" as const,
              scrutinee: { kind: "Var" as const, name: "p2" },
              arms: [
                {
                  pattern: { kind: "Ctor" as const, adt: "a_Flag", ctor: "On", binds: [] },
                  body: { kind: "NatLit" as const, value: 7n },
                },
              ],
            },
          },
        ],
      },
      calls: new Set<string>(),
      recursive: false,
    };
    const ir: IrModule = {
      ...baseIr,
      adts: [adt1, adt2],
      adtByName: new Map([
        [adt1.shortName, adt1],
        [adt2.shortName, adt2],
      ]),
      ctorToAdt: new Map([
        ["mod1:On", { adt: adt1, ctor: adt1.ctors[0]! }],
        ["mod2:On", { adt: adt2, ctor: adt2.ctors[0]! }],
      ]),
      defs: [def1],
      defByName: new Map([[def1.shortName, def1]]),
      laws: [
        {
          fullName: "a.Flag",
          shortName: "a.Flag",
          binders: [
            { name: "x", type: { kind: "Adt", name: "a.Flag" } },
            { name: "y", type: { kind: "Adt", name: "a_Flag" } },
          ],
          hypotheses: [],
          conclusion: {
            kind: "Eq",
            lhs: {
              kind: "Call",
              fn: "a.Flag",
              args: [
                { kind: "Var", name: "x" },
                { kind: "Var", name: "y" },
              ],
            },
            rhs: { kind: "NatLit", value: 7n },
            eqType: { kind: "Nat" },
          },
        },
      ],
    };

    const lean = emitLean(ir);
    const theorems = assertLeanModuleHygiene(lean, 1);
    assertLeanProvesCleanly(lean, theorems, true);
  });
});

describe("emitLean intentionally rejects unsupported inputs", () => {
  test("rejects U32 in kernel and laws", async () => {
    await withTempBend(
      {
        "kernel.bend": `import Base

def bump(x: U32) -> U32:
  U32.add(x, 1)
`,
        "LAWS.bend": `import Base
import ./kernel.bend as K

law bump_zero:
  {K.bump(0) == 1 : U32}
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          lawsPath: join(dir, "LAWS.bend"),
          allowUnprovedLaws: true,
          structural: true,
        });
        expect(() => emitLean(ir)).toThrow(Bend2RattleUnsupportedError);
      },
    );
  });

  test("rejects Word(n) in kernel and laws", async () => {
    await withTempBend(
      {
        "kernel.bend": `import Base

def id_word(w: Word(4n)) -> Word(4n):
  w
`,
        "LAWS.bend": `import Base
import ./kernel.bend as K

law id_word_same:
  for +w: Word(4n)
  {K.id_word(w) == w : Word(4n)}
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          lawsPath: join(dir, "LAWS.bend"),
          allowUnprovedLaws: true,
          structural: true,
        });
        expect(() => emitLean(ir)).toThrow(Bend2RattleUnsupportedError);
      },
    );
  });

  test("rejects Char in kernel and laws", async () => {
    await withTempBend(
      {
        "kernel.bend": `import Base

def id_char(c: Char) -> Char:
  c
`,
        "LAWS.bend": `import Base
import ./kernel.bend as K

law id_char_same:
  for +c: Char
  {K.id_char(c) == c : Char}
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          lawsPath: join(dir, "LAWS.bend"),
          allowUnprovedLaws: true,
          structural: true,
        });
        expect(() => emitLean(ir)).toThrow(Bend2RattleUnsupportedError);
      },
    );
  });

  test("rejects F32 in kernel", async () => {
    await withTempBend(
      {
        "kernel.bend": `import Base

def id_f32(x: F32) -> F32:
  x
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          structural: true,
        });
        expect(() => emitLean(ir)).toThrow(Bend2RattleUnsupportedError);
      },
    );
  });

  test("rejects String collection (examples/brackets)", async () => {
    const dir = join(REPO_ROOT, "examples", "brackets");
    const ir = await loadIr({
      kernelPath: join(dir, "kernel.bend"),
      lawsPath: join(dir, "LAWS.bend"),
      allowUnprovedLaws: true,
      structural: true,
    });
    expect(() => emitLean(ir)).toThrow(Bend2RattleUnsupportedError);
  });

  test.each(["String", "Char", "U32", "F32", "Word(4n)", "Array<Nat>", "Map<&2, Nat>", "List<&2, String>"])(
    "a list does not admit unsupported element type %s",
    async (element) => {
      const list = `List<${element === "Array<Nat>" ? "&1" : "&2"}, ${element}>`;
      await withTempBend({
        "kernel.bend": `import Base

def keep(xs: ${list}) -> ${list}:
  xs
`,
      }, async (dir) => {
        const ir = await loadIr({ kernelPath: join(dir, "kernel.bend") });
        expect(() => emitLean(ir)).toThrow(Bend2RattleUnsupportedError);
      });
    },
  );

  test("rejects Array and Map collections", async () => {
    await withTempBend(
      {
        "kernel.bend": `import Base

def id_arr(xs: Array<Nat>) -> Array<Nat>:
  xs
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          structural: true,
        });
        expect(() => emitLean(ir)).toThrow(Bend2RattleUnsupportedError);
      },
    );

    await withTempBend(
      {
        "kernel.bend": `import Base

def id_map(m: Map<&2, Nat>) -> Map<&2, Nat>:
  m
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          structural: true,
        });
        expect(() => emitLean(ir)).toThrow(Bend2RattleUnsupportedError);
      },
    );
  });

  test("rejects IO programs and effects", async () => {
    await withTempBend(
      {
        "kernel.bend": `import Base

def main() -> IO(Nat):
  IO.pure(Nat, 1n)
`,
      },
      async (dir) => {
        const ir = await loadIr({
          kernelPath: join(dir, "kernel.bend"),
          structural: true,
        });
        expect(() => emitLean(ir)).toThrow(Bend2RattleUnsupportedError);
      },
    );
  });

  test("rejects malformed or unregistered IR (unregistered call, unbound var, duplicate ADT shortName, Impossible)", async () => {
    const dir = join(REPO_ROOT, "examples", "transfer");
    const baseIr = await loadIr({
      kernelPath: join(dir, "kernel.bend"),
      lawsPath: join(dir, "LAWS.bend"),
      allowUnprovedLaws: true,
      structural: true,
    });

    // Unregistered function call in law
    const badCallIr: IrModule = {
      ...baseIr,
      laws: [
        {
          fullName: "bad_call",
          shortName: "bad_call",
          binders: [{ name: "x", type: { kind: "Nat" } }],
          hypotheses: [],
          conclusion: {
            kind: "Eq",
            lhs: { kind: "Call", fn: "unregistered_fn", args: [{ kind: "Var", name: "x" }] },
            rhs: { kind: "Var", name: "x" },
            eqType: { kind: "Nat" },
          },
        },
      ],
    };
    expect(() => emitLean(badCallIr)).toThrow(Bend2RattleUnsupportedError);

    // Unbound variable in law
    const unboundVarIr: IrModule = {
      ...baseIr,
      laws: [
        {
          fullName: "bad_var",
          shortName: "bad_var",
          binders: [],
          hypotheses: [],
          conclusion: {
            kind: "Eq",
            lhs: { kind: "Var", name: "ghost_var" },
            rhs: { kind: "NatLit", value: 0n },
            eqType: { kind: "Nat" },
          },
        },
      ],
    };
    expect(() => emitLean(unboundVarIr)).toThrow(Bend2RattleUnsupportedError);

    // Duplicate ADT shortName in ir.adts
    const dupAdtIr: IrModule = {
      ...baseIr,
      adts: [...baseIr.adts, baseIr.adts[0]!],
    };
    expect(() => emitLean(dupAdtIr)).toThrow(Bend2RattleUnsupportedError);

    // Impossible branch in def body
    const impossibleIr: IrModule = {
      ...baseIr,
      defs: [
        {
          fullName: "bad_imp",
          shortName: "bad_imp",
          rustName: "bad_imp",
          anttName: "bad_imp",
          params: [],
          returnType: { kind: "Nat" },
          body: {
            kind: "Impossible",
            value: { kind: "NatLit", value: 0n },
            resultType: { kind: "Nat" },
          },
          calls: new Set(),
          recursive: false,
        },
      ],
      defByName: new Map([
        [
          "bad_imp",
          {
            fullName: "bad_imp",
            shortName: "bad_imp",
            rustName: "bad_imp",
            anttName: "bad_imp",
            params: [],
            returnType: { kind: "Nat" },
            body: {
              kind: "Impossible",
              value: { kind: "NatLit", value: 0n },
              resultType: { kind: "Nat" },
            },
            calls: new Set(),
            recursive: false,
          },
        ],
      ]),
      laws: [],
    };
    expect(() => emitLean(impossibleIr)).toThrow(Bend2RattleUnsupportedError);
  });
});
