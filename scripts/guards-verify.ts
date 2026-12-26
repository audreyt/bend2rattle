#!/usr/bin/env bun
/** Self-translation and AnTT verification of the Bend guard-derivation pass
 * (`src/guards/preconditions.bend`).
 *
 *   1. Verifies `src/guards/PROOF.bend` (zero holes, zero @unsafe) and confirms
 *      `src/guards/preconditions.mjs` matches fresh compilation (`build-guards.ts --check`).
 *   2. Translates `src/guards/preconditions.bend` with
 *      `b2r --structural --read-back` (plus `--check`), asserting that
 *      every function and equation is confirmed in the Bend `core` checker.
 *   3. When pinned AnTT is available (or required without `--if-available`),
 *      runs AnTT on the unchanged generated `specs/Lib.antt`, proving closed
 *      equalities against `src/guards/preconditions.mjs` by `refl`, and confirms
 *      AnTT rejects three mutated copies of `specs/Lib.antt`.
 *
 * Usage: bun scripts/guards-verify.ts [--if-available]
 */
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import G, { type BendDef, type BendExpr, type BendGuardDef, type BendList, type BendNatTree } from "../src/guards/preconditions.mjs";
import { ANTT_LOCK_PATH, resolveAnTT, runAnTTBatch, setupAnTTDeps, type BatchModule } from "./antt-lock.ts";

const REPO = resolve(import.meta.dir, "..");
const KERNEL = join(REPO, "src/guards/preconditions.bend");

function list<T>(xs: readonly T[]): BendList<T> {
  let out: BendList<T> = { $: "Nil" };
  for (let i = xs.length - 1; i >= 0; i--) out = { $: "Con", head: xs[i]!, tail: out };
  return out;
}

function textAnTT(s: string): string {
  return [...s].reduceRight((acc, ch) => `(S.SCon ${ch.codePointAt(0)} ${acc})`, "S.SNil");
}

function natTreeAnTT(t: BendNatTree): string {
  return t.$ === "NTip"
    ? "S.NTip"
    : `(S.NNode ${t.c.$ === "Red" ? "S.Red" : "S.Blk"} ${natTreeAnTT(t.l)} ${t.k} ${natTreeAnTT(t.r)})`;
}

function listTextAnTT(xs: BendList<string>): string {
  return xs.$ === "Nil" ? "S.NilText" : `(S.ConText ${textAnTT(xs.head)} ${listTextAnTT(xs.tail)})`;
}

function exprAnTT(e: BendExpr): string {
  switch (e.$) {
    case "BoolVal": return `(S.BoolVal ${e.val ? "true" : "false"})`;
    case "NatVal": return `(S.NatVal ${e.val})`;
    case "Pow2": return `(S.Pow2 ${e.bits})`;
    case "Leaf": return `(S.Leaf ${e.id})`;
    case "Add": return `(S.Add ${e.id} ${exprAnTT(e.a)} ${exprAnTT(e.b)})`;
    case "Mul": return `(S.Mul ${e.id} ${exprAnTT(e.a)} ${exprAnTT(e.b)})`;
    case "Lt": return `(S.Lt ${exprAnTT(e.a)} ${exprAnTT(e.b)})`;
    case "And": return `(S.And ${exprAnTT(e.a)} ${exprAnTT(e.b)})`;
    case "OpApp": return `(S.OpApp ${e.id} ${exprAnTT(e.args)})`;
    case "Call": return `(S.Call ${e.id} ${e.fn} ${exprAnTT(e.args)})`;
    case "DerivedCall": return `(S.DerivedCall ${e.id} ${e.fn} ${exprAnTT(e.args)})`;
    case "Impossible": return `(S.Impossible ${e.id})`;
    case "If": return `(S.If ${e.id} ${exprAnTT(e.cond)} ${exprAnTT(e.yes)} ${exprAnTT(e.no)})`;
    case "Let": return `(S.Let ${e.id} ${e.var_id} ${exprAnTT(e.val)} ${exprAnTT(e.body)})`;
    case "ParLet": return `(S.ParLet ${e.id} ${exprAnTT(e.binds)} ${exprAnTT(e.body)})`;
    case "Match": return `(S.Match ${e.id} ${exprAnTT(e.scrut)} ${exprAnTT(e.arms)})`;
    case "SeqNil": return "S.SeqNil";
    case "SeqCons": return `(S.SeqCons ${exprAnTT(e.head)} ${exprAnTT(e.tail)})`;
    case "BindNil": return "S.BindNil";
    case "BindCons": return `(S.BindCons ${e.bind_id} ${e.var_id} ${exprAnTT(e.val)} ${exprAnTT(e.rest)})`;
    case "ArmNil": return "S.ArmNil";
    case "ArmCons": return `(S.ArmCons ${e.arm_id} ${e.tag} ${exprAnTT(e.body)} ${exprAnTT(e.rest)})`;
  }
}

function defAnTT(d: BendDef): string {
  return `(S.MkDef ${d.fn} ${textAnTT(d.antt_name)} ${exprAnTT(d.body)})`;
}

function listDefAnTT(xs: BendList<BendDef>): string {
  return xs.$ === "Nil" ? "S.NilDef" : `(S.ConDef ${defAnTT(xs.head)} ${listDefAnTT(xs.tail)})`;
}

function guardDefAnTT(g: BendGuardDef): string {
  return `(S.MkGuardDef ${g.fn} ${textAnTT(g.antt_name)} ${exprAnTT(g.body)})`;
}

function listGuardDefAnTT(xs: BendList<BendGuardDef>): string {
  return xs.$ === "Nil" ? "S.NilGuardDef" : `(S.ConGuardDef ${guardDefAnTT(xs.head)} ${listGuardDefAnTT(xs.tail)})`;
}

function unfoldableNames(specText: string): string[] {
  const names: string[] = [];
  for (const m of specText.matchAll(/^unfoldable pub ([A-Za-z0-9_]+)\s*:/gm)) {
    names.push(m[1]!);
  }
  return names;
}

function buildVerifyModule(batchName: string, id: string, specText: string): { content: string; cases: number } {
  const leaf = (n: number): BendExpr => ({ $: "Leaf", id: n });
  const seq = (...items: BendExpr[]): BendExpr =>
    items.reduceRight<BendExpr>((tail, head) => ({ $: "SeqCons", head, tail }), { $: "SeqNil" });
  const addExpr: BendExpr = { $: "Add", id: 1, a: leaf(1), b: leaf(2) };
  const mulExpr: BendExpr = { $: "Mul", id: 2, a: addExpr, b: leaf(3) };
  const impExpr: BendExpr = { $: "Impossible", id: 3 };
  const ifSafe: BendExpr = { $: "If", id: 4, cond: leaf(1), yes: leaf(2), no: leaf(3) };
  const ifUnsafe: BendExpr = { $: "If", id: 5, cond: leaf(1), yes: addExpr, no: leaf(3) };
  const letSafe: BendExpr = { $: "Let", id: 6, var_id: 1, val: addExpr, body: leaf(1) };
  const letUnsafe: BendExpr = { $: "Let", id: 7, var_id: 1, val: leaf(1), body: mulExpr };
  const parLetExpr: BendExpr = {
    $: "ParLet",
    id: 8,
    binds: {
      $: "BindCons",
      bind_id: 1,
      var_id: 1,
      val: addExpr,
      rest: { $: "BindCons", bind_id: 2, var_id: 2, val: leaf(4), rest: { $: "BindNil" } },
    },
    body: { $: "Call", id: 9, fn: 1, args: seq(leaf(1), leaf(2)) },
  };
  const matchSafe: BendExpr = {
    $: "Match",
    id: 10,
    scrut: leaf(1),
    arms: { $: "ArmCons", arm_id: 1, tag: 1, body: leaf(2), rest: { $: "ArmNil" } },
  };
  const matchUnsafe: BendExpr = {
    $: "Match",
    id: 11,
    scrut: leaf(1),
    arms: {
      $: "ArmCons",
      arm_id: 1,
      tag: 1,
      body: impExpr,
      rest: { $: "ArmCons", arm_id: 2, tag: 2, body: leaf(2), rest: { $: "ArmNil" } },
    },
  };
  const recBody: BendExpr = {
    $: "If",
    id: 12,
    cond: leaf(1),
    yes: leaf(2),
    no: { $: "Call", id: 13, fn: 5, args: seq(leaf(1)) },
  };

  // Multi-function program with pure fn (4), direct overflow (1), 2-hop transitive (2 -> 1, 3 -> 2), and collision (1's name is "f" with "f_fits" taken).
  const progDefs = list<BendDef>([
    { $: "Def", fn: 1, antt_name: "f", body: addExpr },
    { $: "Def", fn: 2, antt_name: "g", body: { $: "Call", id: 20, fn: 1, args: seq(leaf(1)) } },
    { $: "Def", fn: 3, antt_name: "h", body: { $: "Call", id: 21, fn: 2, args: seq(leaf(1)) } },
    { $: "Def", fn: 4, antt_name: "pure", body: leaf(1) },
  ]);
  const taken = list(["f", "g", "h", "pure", "f_fits"]);
  const needed = [1, 2, 3].reduce<BendNatTree>((t, n) => G.nat_ins(t, n), { $: "NTip" });

  const cases: { name: string; lhs: string; rhs: string }[] = [
    {
      name: "compute_needed_transitive",
      lhs: `(S.compute_needed ${listDefAnTT(progDefs)})`,
      rhs: natTreeAnTT(G.compute_needed(progDefs)),
    },
    {
      name: "fits_leaf",
      lhs: `(S.fits_expr ${exprAnTT(leaf(1))} ${natTreeAnTT(needed)})`,
      rhs: exprAnTT(G.fits_expr(leaf(1), needed)),
    },
    {
      name: "fits_add",
      lhs: `(S.fits_expr ${exprAnTT(addExpr)} ${natTreeAnTT(needed)})`,
      rhs: exprAnTT(G.fits_expr(addExpr, needed)),
    },
    {
      name: "fits_mul_nested",
      lhs: `(S.fits_expr ${exprAnTT(mulExpr)} ${natTreeAnTT(needed)})`,
      rhs: exprAnTT(G.fits_expr(mulExpr, needed)),
    },
    {
      name: "fits_impossible",
      lhs: `(S.fits_expr ${exprAnTT(impExpr)} ${natTreeAnTT(needed)})`,
      rhs: exprAnTT(G.fits_expr(impExpr, needed)),
    },
    {
      name: "fits_if_safe_pruned",
      lhs: `(S.fits_expr ${exprAnTT(ifSafe)} ${natTreeAnTT(needed)})`,
      rhs: exprAnTT(G.fits_expr(ifSafe, needed)),
    },
    {
      name: "fits_if_unsafe",
      lhs: `(S.fits_expr ${exprAnTT(ifUnsafe)} ${natTreeAnTT(needed)})`,
      rhs: exprAnTT(G.fits_expr(ifUnsafe, needed)),
    },
    {
      name: "fits_let_safe_body",
      lhs: `(S.fits_expr ${exprAnTT(letSafe)} ${natTreeAnTT(needed)})`,
      rhs: exprAnTT(G.fits_expr(letSafe, needed)),
    },
    {
      name: "fits_let_unsafe_body",
      lhs: `(S.fits_expr ${exprAnTT(letUnsafe)} ${natTreeAnTT(needed)})`,
      rhs: exprAnTT(G.fits_expr(letUnsafe, needed)),
    },
    {
      name: "fits_parlet_call",
      lhs: `(S.fits_expr ${exprAnTT(parLetExpr)} ${natTreeAnTT(needed)})`,
      rhs: exprAnTT(G.fits_expr(parLetExpr, needed)),
    },
    {
      name: "fits_match_safe_pruned",
      lhs: `(S.fits_expr ${exprAnTT(matchSafe)} ${natTreeAnTT(needed)})`,
      rhs: exprAnTT(G.fits_expr(matchSafe, needed)),
    },
    {
      name: "fits_match_unsafe",
      lhs: `(S.fits_expr ${exprAnTT(matchUnsafe)} ${natTreeAnTT(needed)})`,
      rhs: exprAnTT(G.fits_expr(matchUnsafe, needed)),
    },
    {
      name: "call_count_leaf",
      lhs: `(S.call_count_body ${exprAnTT(leaf(1))} 5)`,
      rhs: exprAnTT(G.call_count_body(leaf(1), 5)),
    },
    {
      name: "call_count_recursive_if",
      lhs: `(S.call_count_body ${exprAnTT(recBody)} 5)`,
      rhs: exprAnTT(G.call_count_body(recBody, 5)),
    },
    {
      name: "fresh_fits_name_no_collision",
      lhs: `(S.fresh_fits_name ${listTextAnTT(taken)} ${textAnTT("g")})`,
      rhs: textAnTT(G.fresh_fits_name(taken, "g")),
    },
    {
      name: "fresh_fits_name_collision",
      lhs: `(S.fresh_fits_name ${listTextAnTT(taken)} ${textAnTT("f")})`,
      rhs: textAnTT(G.fresh_fits_name(taken, "f")),
    },
    {
      name: "derive_preconditions_full",
      lhs: `(S.derive_preconditions ${listDefAnTT(progDefs)} ${listTextAnTT(taken)})`,
      rhs: listGuardDefAnTT(G.derive_preconditions(progDefs, taken)),
    },
  ];

  const unfolds = unfoldableNames(specText).map((n) => `S.${n}`);
  const lines = [
    "from std.Path use refl, ◌≡◌",
    `use ${batchName}.Spec_${id} as S`,
    "from RattleGenerated.Prelude use false, true",
    "",
    "mod _ where",
    `  unfolding ${unfolds.join(" ")}`,
    ...cases.flatMap((c) => [`  ${c.name} : ${c.lhs} ≡ ${c.rhs}`, `  ${c.name} = refl`]),
    "",
  ];
  return { content: lines.join("\n"), cases: cases.length };
}

async function runCmd(cmd: string[], cwd = REPO): Promise<{ stdout: string; stderr: string; exitCode: number }> {
  const proc = Bun.spawn(cmd, { cwd, env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 180_000 });
  const [stdout, stderr, exitCode] = await Promise.all([
    new Response(proc.stdout).text(),
    new Response(proc.stderr).text(),
    proc.exited,
  ]);
  return { stdout, stderr, exitCode };
}

async function main(): Promise<void> {
  const ifAvailable = process.argv.includes("--if-available");

  // 1. Verify Bend proofs & byte-identical preconditions.mjs
  const buildCheck = await runCmd(["bun", "scripts/build-guards.ts", "--check"]);
  if (buildCheck.exitCode !== 0) {
    throw new Error(`build-guards --check failed:\n${buildCheck.stdout}\n${buildCheck.stderr}`);
  }
  process.stdout.write(buildCheck.stdout);

  // 2. Self-translate preconditions.bend with --structural --read-back + --check
  const work = mkdtempSync(join(tmpdir(), "b2r-guards-verify-"));
  try {
    const outDir = join(work, "guards_pass");
    const cliArgs = [
      "bun", "src/cli.ts",
      "--structural", "--read-back",
      "--kernel", KERNEL,
      "--crate-name", "guards_pass",
      "--out", outDir,
    ];
    const emit = await runCmd(cliArgs);
    if (emit.exitCode !== 0) {
      throw new Error(`self-translation failed (exit ${emit.exitCode}):\n${emit.stdout}\n${emit.stderr}`);
    }
    const rtMatch = /ROUNDTRIP functions=(\d+) equations=(\d+) confirmed=(\d+) core=(\d+) reader=(\d+) outside=(\d+) unread=(\d+)/.exec(emit.stdout);
    if (!rtMatch) {
      throw new Error(`missing ROUNDTRIP line in self-translation output:\n${emit.stdout}`);
    }
    const [, fns, eqs, conf, core, reader, outside, unread] = rtMatch;
    if (fns !== core || eqs !== conf || reader !== "0" || outside !== "0" || unread !== "0") {
      throw new Error(`self-translation did not confirm 100% in Bend core: ${rtMatch[0]}`);
    }
    const recheck = await runCmd([...cliArgs, "--check"]);
    if (recheck.exitCode !== 0) {
      throw new Error(`self-translation --check failed:\n${recheck.stdout}\n${recheck.stderr}`);
    }

    // 3. AnTT evaluation of generated specs/Lib.antt + mutation checks
    const resolved = resolveAnTT(ANTT_LOCK_PATH);
    if (!resolved) {
      if (ifAvailable) {
        console.log(`GUARDS_SELF functions=${fns} equations=${eqs} core=${core} antt=skipped`);
        return;
      }
      throw new Error("AnTT is not available; run `bun run setup:antt` or pass --if-available");
    }

    const specText = readFileSync(join(outDir, "specs/Lib.antt"), "utf8");
    const depsDir = join(work, "antt-deps");
    const batchDir = join(work, "antt-batch");
    setupAnTTDeps(depsDir, resolved);

    const batchName = "guards_verify";
    const honestVerify = buildVerifyModule(batchName, "honest", specText);

    // Mutate 1: change overflow bit width 64 -> 63 in fits_go
    const mutBoundSpec = specText.replace("(Pow2 (64))", "(Pow2 (63))");
    if (mutBoundSpec === specText) throw new Error("failed to apply Pow2(64)->Pow2(63) mutation to Lib.antt");
    const mutBoundVerify = buildVerifyModule(batchName, "mut_bound", mutBoundSpec);

    // Mutate 2: flip is_true (BoolVal true) from true to false
    const mutTrueSpec = specText.replace("[ true ↦ true | false ↦ false ]", "[ true ↦ false | false ↦ false ]");
    if (mutTrueSpec === specText) throw new Error("failed to apply is_true mutation to Lib.antt");
    const mutTrueVerify = buildVerifyModule(batchName, "mut_true", mutTrueSpec);

    // Mutate 3: drop +1 in call_count_body
    const mutCountSpec = specText.replace("(Add (0) ((NatVal (1))) ((count_expr", "(Add (0) ((NatVal (0))) ((count_expr");
    if (mutCountSpec === specText) throw new Error("failed to apply call_count_body mutation to Lib.antt");
    const mutCountVerify = buildVerifyModule(batchName, "mut_count", mutCountSpec);

    const modules: BatchModule[] = [
      { id: "honest", specContent: specText, verifyContent: honestVerify.content },
      { id: "mut_bound", specContent: mutBoundSpec, verifyContent: mutBoundVerify.content },
      { id: "mut_true", specContent: mutTrueSpec, verifyContent: mutTrueVerify.content },
      { id: "mut_count", specContent: mutCountSpec, verifyContent: mutCountVerify.content },
    ];

    const batch = await runAnTTBatch(depsDir, batchDir, batchName, modules, resolved, { jobs: 4, memoryLimit: "2GiB" });
    const honest = batch.results.get("honest");
    const mutBound = batch.results.get("mut_bound");
    const mutTrue = batch.results.get("mut_true");
    const mutCount = batch.results.get("mut_count");

    if (!honest?.ok || honest.verifyAdmitted !== honestVerify.cases || honest.specRejected !== 0 || honest.verifyRejected !== 0 || honest.verifyHoles !== 0) {
      throw new Error(`AnTT rejected honest guards spec:\n${JSON.stringify(honest, null, 2)}\n${batch.rawStderr}`);
    }
    const refused = [
      !mutBound?.ok && (mutBound?.verifyRejected ?? 0) > 0,
      !mutTrue?.ok && (mutTrue?.verifyRejected ?? 0) > 0,
      !mutCount?.ok && (mutCount?.verifyRejected ?? 0) > 0,
    ];
    if (!refused.every(Boolean)) {
      throw new Error(
        `AnTT failed to reject mutated guards spec:\nmut_bound=${JSON.stringify(mutBound)}\nmut_true=${JSON.stringify(mutTrue)}\nmut_count=${JSON.stringify(mutCount)}`,
      );
    }

    console.log(
      `GUARDS_SELF functions=${fns} equations=${eqs} core=${core} reader=${reader} antt_spec_admitted=${honest.specAdmitted} antt_answers=${honest.verifyAdmitted}/${honestVerify.cases} antt_mutations_refused=3/3 antt_sec=${batch.elapsedSec.toFixed(2)}`,
    );
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
}

await main().catch((error: unknown) => {
  console.error(error instanceof Error ? error.message : String(error));
  process.exitCode = 1;
});
