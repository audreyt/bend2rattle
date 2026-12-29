// not Bend: b2r's own integration harness emits crates and mutates AnTT for Bend to check.
import { expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { MAX_CORE_SPEC_BYTES } from "./spec_common.ts";
import { roundtrip } from "../roundtrip.ts";

const REPO = resolve(import.meta.dir, "../..");
const engine = await compiler();

function emitCrate(name: string, kernelPath: string, outDir: string, strict: boolean): void {
  const args = [
    "bun",
    join(REPO, "src/cli.ts"),
    "--structural",
    ...(strict ? ["--read-back", "--require-core"] : []),
    "--compiler-lock",
    join(REPO, "bend-compiler.lock.json"),
    "--crate-name",
    name,
    "--kernel",
    kernelPath,
    "--out",
    outDir,
  ];
  const res = Bun.spawnSync(args, { cwd: REPO, env: process.env, stderr: "pipe", stdout: "pipe" });
  if (res.exitCode !== 0) {
    throw new Error(`cli.ts failed for ${name}: ${res.stderr.toString()}`);
  }
}

async function withInlineCrate(
  name: string,
  kernelCode: string,
  fn: (crateDir: string, kernelPath: string, workDir: string) => Promise<void>,
  strict = false,
) {
  const root = mkdtempSync(join(tmpdir(), `b2r-eff-core-${name}-`));
  try {
    const kernelPath = join(root, `${name}.bend`);
    const crateDir = join(root, "crate");
    const workDir = join(root, "work");
    mkdirSync(workDir, { recursive: true });
    writeFileSync(kernelPath, kernelCode, "utf8");
    emitCrate(name, kernelPath, crateDir, strict);
    await fn(crateDir, kernelPath, workDir);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

// ---------------------------------------------------------------------------
// 1. Simple IO (IO.print twice): honest passes; mutated string & resume refused.
// ---------------------------------------------------------------------------

test("verifies simple IO sequence and refuses mutated string or resume_After", async () => {
  const kernel = `import Base

def probe() -> IO(Unit):
  do IO<Unit>:
    IO.print("a")
    IO.print("b")
`;
  await withInlineCrate("io_print2", kernel, async (crateDir, kernelPath) => {
    const specPath = join(crateDir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");

    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.errors).toEqual([]);
    expect(honest.checked).toContain("probe");
    expect(honest.checked).toContain("resume_AfterUnitInUnit");

    // Mutate "b" (98) -> "c" (99) inside resume_AfterUnitInUnit -> refused.
    const badChar = honestSpec.replace("SCon (98)", "SCon (99)");
    expect(badChar).not.toBe(honestSpec);
    writeFileSync(specPath, badChar, "utf8");
    const r1 = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r1.errors.length).toBeGreaterThan(0);

    // Mutate resume_AfterUnitInUnit to drop the second IO.print -> refused.
    const badResume = honestSpec.replace(
      "AfterUnitInUnit1 ↦ (IOPrintUnit ((SCon (98) (SNil))) (AfterUnitInUnit0))",
      "AfterUnitInUnit1 ↦ (EmitUnit (b2r_answer))",
    );
    expect(badResume).not.toBe(honestSpec);
    writeFileSync(specPath, badResume, "utf8");
    const r2 = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r2.errors.length).toBeGreaterThan(0);
  });
});

// For every a,b: print according to b, then emit 4 if a, 6 otherwise.
// Capturing b instead of a for the last pick agrees on both diagonal inputs.
test("proves both Bool choices across a request and rejects a different captured flag", async () => {
  const kernel = `import Base

def probe(+a: Bool, b: Bool) -> IO(Nat):
  do IO<Nat>:
    x : Nat <- Bool.pick(IO(Nat), a, IO.pure(Nat, 1n), IO.pure(Nat, 2n))
    u : Unit <- Bool.pick(IO(Unit), b, IO.print("yes"), IO.print("no"))
    y : Nat <- Bool.pick(IO(Nat), a, IO.pure(Nat, 3n), IO.pure(Nat, 4n))
    IO.pure(Nat, Nat.add(x, y))
`;
  const other = kernel.replace("+a: Bool, b:", "a: Bool, +b:").replace("a, IO.pure(Nat, 3n)", "b, IO.pure(Nat, 3n)");
  await withInlineCrate("choices", kernel, async (crate, source) => {
    const report = await roundtrip(engine, source, crate);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.checkedBy?.probe).toBe("core");
    expect(report.fallback ?? []).toEqual([]);
    expect(report.equations).toBe(4);
    expect(report.confirmed).toBe(report.equations);

    const path = join(crate, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    const wrongText = spec.replace("SCon (121)", "SCon (120)");
    expect(wrongText).not.toBe(spec);
    writeFileSync(path, wrongText);
    const text = await checkEffectsCore(engine, source, crate);
    expect(text.errors.length).toBeGreaterThan(0);
    expect(text.fallback).toEqual([]);
    expect(text.errors.some(e => /Bend rejected back_probe_|mean_probe/.test(e.reason))).toBe(true);

    // Use a coherent second translation, including its guards and runtime.
    await withInlineCrate("choices", other, async (changed, second, workDir) => {
      const honest = await checkEffectsCore(engine, second, changed, { workDir });
      expect(honest.errors).toEqual([]);
      expect(honest.fallback).toEqual([]);
      expect(honest.outside).toEqual([]);
      expect(honest.wholeFileChecked).toBe(true);
      expect(honest.checked).toEqual(expect.arrayContaining(["probe", "probe_then", "probe_then_2", "resume_AfterUnitInNat"]));
      const wrong = await checkEffectsCore(engine, source, changed);
      expect(wrong.errors.length).toBeGreaterThan(0);
      expect(wrong.fallback).toEqual([]);
      expect(wrong.errors.some(e => /Bend rejected back_probe_|mean_probe/.test(e.reason))).toBe(true);

      // Independently of hint discovery, Bend must refuse the same proof
      // against the original program at the universal meaning law.
      const original = new Source(engine, source);
      if (!honest.proofFile) throw new Error("missing proof for alternative capture");
      await original.load(honest.proofFile);
      await expect(original.checkFile(honest.proofFile)).rejects.toThrow(/mean_probe/);
    });
  });
  const third = kernel.replace("+a: Bool, b: Bool", "a: Bool, b: Bool, c: Bool")
    .replace("a, IO.pure(Nat, 3n)", "c, IO.pure(Nat, 3n)");
  await withInlineCrate("choices", third, async (crate, source) => {
    const result = await checkEffectsCore(engine, source, crate, { deferWholeFile: true });
    expect(result.errors).toEqual([]);
    expect(result.checked).toEqual([]);
    expect(result.fallback).toContainEqual({ name: "probe", reason: "branching .then IO continuation" });
  });
}, 30_000);

// ---------------------------------------------------------------------------
// 2. Recursive IO + Frames*: honest passes; mutated resume_Frames* refused.
// ---------------------------------------------------------------------------

test("a deferred IO call keeps Nat fuel and a binary U32 index distinct", async () => {
  // Both parameters print as ℕ. A five-digit literal selects the binary
  // table without needing a wrap operation or running an effect.
  await withInlineCrate("io_deferred_index", `import Base

def probe(n: Nat, i: U32) -> IO(U32):
  match n:
    case 0n: IO.pure(U32, i)
    case 1n+p: probe(p, 10000)
`, async (crate, kernel, workDir) => {
    const good = await checkEffectsCore(engine, kernel, crate, { workDir });
    expect(good.errors).toEqual([]);
    expect(good.fallback).toEqual([]);
    expect(good.outside).toEqual([]);
    expect(good.wholeFileChecked).toBe(true);
    expect(good.checked).toContain("probe");

    const proof = readFileSync(join(workDir, "EffectsCore.bend"), "utf8");
    expect(proof).toContain("MkCall_probe{a0: Nat, a1: B.Bin}");
    const lost = proof.replace("MkCall_probe{a0, a1}", "MkCall_probe{a0, B.bin_zero()}");
    expect(lost).not.toBe(proof);
    const copy = join(workDir, "LostIndex.bend");
    writeFileSync(copy, lost);
    await expect(new Source(engine, kernel).checkFile(copy)).rejects.toThrow(/mean_probe/);
  });
}, 30_000);

test("verifies recursive IO with Frames* and refuses mutated resume_Frames*", async () => {
  const kernel = `import Base

def all(xs: List<String>) -> IO(Nat):
  match xs:
    case Nil{}:
      IO.pure(Nat, 0n)
    case x <> rest:
      do IO<Nat>:
        IO.print(x)
        n : Nat <- all(rest)
        IO.pure(Nat, 1n+n)

def probe(xs: List<String>) -> IO(Nat):
  all(xs)
`;
  await withInlineCrate("io_frames", kernel, async (crateDir, kernelPath) => {
    const specPath = join(crateDir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");

    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.errors).toEqual([]);
    expect(honest.checked).toContain("all");
    expect(honest.checked).toContain("probe");
    expect(honest.checked).toContain("all_into_Nat");
    expect(honest.checked).toContain("resume_FramesNatInNat");
    expect(honest.checked).toContain("resume_AfterUnitInNat");

    // Mutate 1 -> 2 in resume_FramesNatInNat base frame -> refused.
    const badBase = honestSpec.replace(
      /resume_FramesNatInNat FramesNatInNat0 b2r_answer = .*/,
      "resume_FramesNatInNat FramesNatInNat0 b2r_answer = (let b2r_local8 : ℕ = ((b2r_answer) + (2)) in (EmitNat (b2r_local8)))",
    );
    expect(badBase).not.toBe(honestSpec);
    writeFileSync(specPath, badBase, "utf8");
    const r1 = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r1.errors.length).toBeGreaterThan(0);

    // Mutate 1 -> 2 in resume_FramesNatInNat recursive frame -> refused.
    const badRec = honestSpec.replace(
      /resume_FramesNatInNat \(FramesNatInNat1 b2r_local9\) b2r_answer = .*/,
      "resume_FramesNatInNat (FramesNatInNat1 b2r_local9) b2r_answer = (let b2r_local19 : ℕ = ((b2r_answer) + (2)) in (resume_FramesNatInNat (b2r_local9) (b2r_local19)))",
    );
    expect(badRec).not.toBe(honestSpec);
    writeFileSync(specPath, badRec, "utf8");
    const r2 = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r2.errors.length).toBeGreaterThan(0);
  });
});

// ---------------------------------------------------------------------------
// 3. Host callback handles (Call*), IO resource handles, and Hidden across IO.
// ---------------------------------------------------------------------------

test("an App passed as data preserves both opaque callbacks without running either", async () => {
  const kernel = `import Base

def probe(x: App<Nat>) -> App<Nat>:
  x
`;
  await withInlineCrate("oneapp", kernel, async (crate, path, workDir) => {
    const core = await checkEffectsCore(engine, path, crate, { workDir });
    expect(core.errors).toEqual([]);
    expect(core.outside).toEqual([]);
    expect(core.fallback).toEqual([]);
    expect(core.wholeFileChecked).toBe(true);
    expect(core.checked).toContain("probe");

    // Each wrong slot must fail even with the original equations and the
    // original mean_probe. Replay separate claims, leaving the proof intact.
    const proof = readFileSync(join(workDir, "EffectsCore.bend"), "utf8");
    expect(proof).toContain("law preserve_probe:");
    const claim = proof.split("\n").find(line => line.startsWith("  {restore_probe(x, "))!;
    const slots = [...claim.matchAll(/Handle\{0n\}/g)];
    expect(slots).toHaveLength(2);
    for (const [i, slot] of slots.entries()) {
      const at = slot.index!;
      const wrong = claim.slice(0, at) + "Handle{1n}" + claim.slice(at + slot[0].length);
      const mutant = join(workDir, `WrongSlot${i}.bend`);
      writeFileSync(mutant, proof.replace(claim, wrong));
      await expect(new Source(engine, path).checkFile(mutant)).rejects.toThrow(/represent_probe/);
    }
  }, true);
});

test("verifies host callback handle and refuses mutated resume_After", async () => {
  const kernel = `import Base

type F is Type:
  F{f: Nat -> Nat}

def probe(f: F, x: Nat) -> Nat:
  match f:
    case F{g}:
      g(x)
`;
  await withInlineCrate("cb_handle", kernel, async (crateDir, kernelPath) => {
    const specPath = join(crateDir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");

    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.errors).toEqual([]);
    expect(honest.checked).toContain("probe");
    expect(honest.checked).toContain("resume_AfterNatInNat");

    // Mutate resume_AfterNatInNat to ignore callback reply -> refused.
    const badResume = honestSpec.replace("EmitNat (b2r_answer)", "EmitNat (0)");
    expect(badResume).not.toBe(honestSpec);
    writeFileSync(specPath, badResume, "utf8");
    const r = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r.errors.length).toBeGreaterThan(0);
  });
});

test("App.step dispatch proves the view input and the three frame captures before drawing", async () => {
  const kernel = `import Base

def probe(x0: App<Nat>, x1: Window, x2: Nat, x3: @_:Window -> @_:Nat -> IO(Unit)) -> IO(Unit):
  App.step(Nat, x0, x1, x2, x3)
`;
  await withInlineCrate("view_step", kernel, async (crate, source, work) => {
    const result = await checkEffectsCore(engine, source, crate, { workDir: work });
    expect(result.errors).toEqual([]);
    expect(result.outside).toEqual([]);
    expect(result.wholeFileChecked).toBe(true);
    // A checked request alone cannot earn the entry or a resume attribution.
    if (result.fallback.length) expect(result.checked).toEqual([]);
    else expect(result.checked).toEqual(expect.arrayContaining(["probe", "resume_AfterPairNatImageInUnit"]));
    const proof = readFileSync(join(work, "EffectsCore.bend"), "utf8");
    expect(proof).toContain("law view_dispatch:");
    expect(proof).toContain("law view_request:");
    // All four handle ids have type Nat. A check with only id zero would
    // miss a substituted id. Keep the specification and reader unchanged.
    for (const [from, to] of [["{ri}", "{ti}"], [", state, M_", ", 0n, M_"]] as const) {
      const changed = proof.replace(/law view_request:[\s\S]*?def view_request/, law => {
        const rhs = law.indexOf(" == ");
        return law.slice(0, rhs) + law.slice(rhs).replace(from, to);
      });
      expect(changed).not.toBe(proof);
      const path = join(work, "WrongDispatch.bend");
      writeFileSync(path, changed);
      await expect(new Source(engine, source).checkFile(path)).rejects.toThrow(/view_request/);
    }
  });
});

test("App.step proves the nested frame reply with independent window and callback IDs", async () => {
  const kernel = `import Base

def probe(x0: App<Nat>, x1: Window, x2: Nat, x3: @_:Window -> @_:Nat -> IO(Unit)) -> IO(Unit):
  App.step(Nat, x0, x1, x2, x3)
`;
  await withInlineCrate("step_frame", kernel, async (crate, source) => {
    // Strict read-back must publish the complete core proof, not a checked
    // view_request prefix or reader equations.
    const dir = join(crate, "roundtrip");
    const proof = readFileSync(join(dir, "Back.bend"), "utf8");
    for (const law of [
      "view_dispatch", "view_request", "file_handle_opaque", "mean_probe",
      "step_frame_request", "step_tick_request", "step_close_request", "step_rest_request", "step_unit_reply",
      ...["PairNatImage", "PairWindowPairImageListEvent", "MaybeNat", "Unit"].flatMap(answer => {
        const after = `After${answer}InUnit`;
        return (answer === "Unit" ? [0, 1] : [0]).map(i => `mean_resume_${after}_${after}${i}`);
      }),
    ]) expect(proof).toContain(`law ${law}:`);

    // Both IDs are Nat. Reusing the rest ID for the returned window
    // would pass a test confined to the decoder's canonical zeros.
    const aliased = proof.replace(/law step_tick_request:[\s\S]*?def step_tick_request/, law => {
      const rhs = law.indexOf(" == ");
      return law.slice(0, rhs) + law.slice(rhs).replace("{returned}", "{ri}");
    });
    for (const [label, changed, failure] of [
      ["AliasedWindow", aliased, /step_tick_request/],
      ["LostWindow", proof.replace("Some{reply_handle}", "None{}"), /mean_resume_AfterPairWindow/],
    ] as const) {
      expect(changed, label).not.toBe(proof);
      const bad = join(dir, `${label}.bend`);
      writeFileSync(bad, changed);
      await expect(new Source(engine, source).checkFile(bad)).rejects.toThrow(failure);
    }
  }, true);
}, 30_000);

test("the core follows a list of callbacks in order and resumes on the entire tail with the reply", async () => {
  const kernel = `import Base

def probe(fs: List<&1, Nat -> Nat>, n: Nat) -> Nat:
  match fs:
    case Nil{}:
      n
    case f <> rest:
      probe(rest, f(n))
`;
  await withInlineCrate("callback_list", kernel, async (crateDir, kernelPath, workDir) => {
    const honest = await checkEffectsCore(engine, kernelPath, crateDir, { workDir });
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.checked).toEqual(expect.arrayContaining(["probe", "resume_AfterNatInNat"]));
    const report = await roundtrip(engine, kernelPath, crateDir);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.checkedBy?.probe).toBe("core");
    expect(report.confirmed).toBe(report.equations);

    // Leave both the spec and reader hints honest. Bend itself must reject a
    // deferred-call table that silently resets the accumulator.
    const proof = readFileSync(join(workDir, "EffectsCore.bend"), "utf8");
    const forged = proof.replace("MkCall_probe{a0, a1}", "MkCall_probe{a0, 0n}");
    expect(forged).not.toBe(proof);
    const path = join(workDir, "LostReply.bend");
    writeFileSync(path, forged);
    await expect(new Source(engine, kernelPath).checkFile(path)).rejects.toThrow(/mean_resume_AfterNatInNat/);

    const specPath = join(crateDir, "specs/Lib.antt");
    const spec = readFileSync(specPath, "utf8");
    for (const [label, replacement] of [
      ["discard remaining callbacks", "(probe (NilFnNatToNat) ($2))"],
      ["discard callback reply", "(probe ($1) (0))"],
    ] as const) {
      const changed = spec.replace(/\(probe \((\w+)\) \((\w+)\)\)/, replacement);
      expect(changed, label).not.toBe(spec);
      writeFileSync(specPath, changed);
      const bad = await checkEffectsCore(engine, kernelPath, crateDir);
      expect(bad.errors.length, label).toBeGreaterThan(0);
    }
  });
}, 30_000);

// For every pair of host functions the second receives the first's exact
// text. The print must preserve both the reply and the original fallback.
// A literal isolates this law from Nat.show's separate U32 wrap obligation.
test("passes a pure callback's text to an IO callback before printing and defaulting", async () => {
  const kernel = `import Base

def lookup(key: Nat -> String, fetch: String -> IO(Maybe<&2, Nat>), +n: Nat) -> IO(Nat):
  do IO<Nat>:
    answer : Maybe<&2, Nat> <- fetch(key(n))
    IO.print("!")
    IO.pure(Nat, Maybe.default(&2, Nat, answer, n))
`;
  await withInlineCrate("callback_text", kernel, async (dir, source, workDir) => {
    const path = join(dir, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    const honest = await checkEffectsCore(engine, source, dir, { workDir });
    expect(honest.errors).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.fallback).toEqual([]);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.checked).toEqual(expect.arrayContaining([
      "lookup", "Maybe_default_Nat", "resume_AfterTextInNat", "resume_AfterMaybeNatInNat", "resume_AfterUnitInNat",
    ]));

    // Replay the old reflexivity-only proof, with the same target and hints.
    if (!honest.proofFile) throw new Error("missing checked text handoff proof");
    const proof = readFileSync(honest.proofFile, "utf8");
    const old = proof.replace(/(def mean_lookup\([^\n]*\n)[ \t]+%dec_enc_Text[^\n]*\n\s*/, "$1  ");
    expect(old).not.toBe(proof);
    const pathWithoutRewrite = join(workDir, "MissingHandoff.bend");
    writeFileSync(pathWithoutRewrite, old);
    await expect(new Source(engine, source).checkFile(pathWithoutRewrite)).rejects.toThrow(/mean_lookup/);

    for (const [fault, pattern, replacement] of [
      ["drop the key", /(CallFnText\w+ \(\w+\) )\(b2r_answer\)/, "$1(SNil)"],
      ["change the print", /SCon \(33\)/, "SCon (63)"],
      ["discard the reply", /(AfterUnitInNat\d+ \(\w+\) )\(b2r_answer\)/, "$1(NoneNat)"],
      ["lose the fallback", /(Maybe_default_Nat \(\w+\) )\(\w+\)/, "$1(0)"],
    ] as const) {
      const changed = original.replace(pattern, replacement);
      expect(changed, fault).not.toBe(original);
      writeFileSync(path, changed);
      const bad = await checkEffectsCore(engine, source, dir);
      expect(bad.errors, fault).toContainEqual(expect.objectContaining({
        name: "lookup", reason: expect.stringMatching(/^Bend rejected back_lookup_1/),
      }));
    }
  }, true);
}, 30_000);

test("passes a Bool callback's text to an IO callback with reordered parameters and a separate fallback", async () => {
  await withInlineCrate("callback_bool", `import Base

def ask(fetch: String -> IO(Maybe<&2, Nat>), flag: Bool, key: Bool -> String, fallback: Nat) -> IO(Nat):
  do IO<Nat>:
    answer : Maybe<&2, Nat> <- fetch(key(flag))
    IO.print("!")
    IO.pure(Nat, Maybe.default(&2, Nat, answer, fallback))
`, async (dir, source) => {
    const good = await checkEffectsCore(engine, source, dir);
    expect(good).toMatchObject({ errors: [], outside: [], fallback: [], wholeFileChecked: true });
    expect(good.checked).toEqual(expect.arrayContaining([
      "ask", "Maybe_default_Nat", "resume_AfterTextInNat", "resume_AfterMaybeNatInNat", "resume_AfterUnitInNat",
    ]));
    const path = join(dir, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    const wrong = original.replace(/(CallFnBoolToText\w+ \(\w+\) )\(flag\)/, "$1(false)");
    expect(wrong).not.toBe(original);
    writeFileSync(path, wrong);
    const bad = await checkEffectsCore(engine, source, dir);
    expect(bad.errors).toContainEqual(expect.objectContaining({
      name: "ask", reason: expect.stringMatching(/^Bend rejected back_ask_1/),
    }));
  }, true);
}, 30_000);

for (const by of ["core", "reader"] as const) test(`${by}: proves the callback with Nat.show and rejects a lost key, wrong printed number or discarded reply`, async () => {
  await withInlineCrate("callback_show", `import Base

def probe(name: Nat -> String, ask: String -> IO(Maybe<&2, Nat>), +n: Nat) -> IO(Nat):
  do IO<Nat>:
    answer : Maybe<&2, Nat> <- ask(name(n))
    IO.print(Nat.show(n))
    IO.pure(Nat, Maybe.default(&2, Nat, answer, n))
`, async (dir, source) => {
    const path = join(dir, "specs/Lib.antt");
    const emitted = readFileSync(path, "utf8");
    const original = by === "core" ? emitted : emitted.replace(/^from .+\n/gm, "");
    if (by === "reader") {
      expect(original).not.toBe(emitted);
      writeFileSync(path, original);
    }
    const good = await roundtrip(engine, source, dir);
    expect(good).toMatchObject({ unread: [], outside: [], functions: 6, equations: 11, confirmed: 11 });
    expect(good.fallback ?? []).toEqual([]);
    expect(good.checkedBy).toEqual({
      probe: by, Maybe_default_Nat: by, Nat_show_put: by,
      Nat_show_go: by, Nat_show_fin: by, Nat_show: by,
    });
    for (const [fault, wrong] of [
      ["drop the key", original.replace(/(CallFnText\w+ \(\w+\) )\(b2r_answer\)/, "$1(SNil)")],
      ["print zero", original.replace("Nat_show (n)", "Nat_show (0)")],
      ["discard the reply", original.replace(/(AfterUnitInNat\d+ \(\w+\) )\(b2r_answer\)/, "$1(NoneNat)")],
      ["lose the fallback", original.replace(/(Maybe_default_Nat \(\w+\) )\(n\)/, "$1(0)")],
    ] as const) {
      expect(wrong, fault).not.toBe(original);
      writeFileSync(path, wrong);
      const bad = await roundtrip(engine, source, dir);
      if (by === "core") {
        expect(bad.confirmed, fault).toBe(0);
        expect(bad.unread.find(p => p.name === "probe")?.reason, fault).toMatch(/^Bend rejected back_probe_1(?:_\w+)*:/);
      } else {
        expect(bad.unread.find(p => p.name === "back_probe_1")?.reason, fault).toMatch(/^Bend rejected back_probe_1/);
      }
    }
  });
}, 30_000);

test("the printed fallback is independent of the key index and the inlined decimal step preserves its fuel", async () => {
  await withInlineCrate("key_decimal", `import Base

def lookup(fetch: String -> IO(Maybe<&2, Nat>), index: Nat, key: Nat -> String, +amount: Nat) -> IO(Nat):
  do IO<Nat>:
    answer : Maybe<&2, Nat> <- fetch(key(index))
    IO.print(Nat.show(amount))
    IO.pure(Nat, Maybe.default(&2, Nat, answer, amount))
`, async (dir, source) => {
    const work = join(dir, "roundtrip");
    const proof = readFileSync(join(work, "Back.bend"), "utf8");
    // Keep both the spec and the source intact. The first corruption changes
    // only the call table. The second changes only the inlining witness.
    const reset = proof.replace("enc_Text(Nat.show(a0))", "enc_Text(Nat.show(0n))");
    const wrongFuel = proof.replace(/law inline_Nat_show_go:[\s\S]*?def inline_Nat_show_go/,
      law => law.replace("Ok{Num{}, g}", "Ok{Num{}, 0n}"));
    for (const [label, changed, error] of [
      ["ResetPrint", reset, /mean_lookup/],
      ["ResetFuel", wrongFuel, /inline_Nat_show_go/],
    ] as const) {
      expect(changed, label).not.toBe(proof);
      const path = join(work, `${label}.bend`);
      writeFileSync(path, changed);
      await expect(new Source(engine, source).checkFile(path)).rejects.toThrow(error);
    }
    // Neither the program nor its read-back equation changes when the
    // target stops propagating the print's precondition.
    const path = join(dir, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    const missing = spec.replace(/^(resume_AfterMaybeNatInNat_fits \w+ \w+ = ).+$/m, "$1true");
    expect(missing).not.toBe(spec);
    writeFileSync(path, missing);
    const bad = await checkEffectsCore(engine, source, dir);
    expect(bad.checked).toEqual([]);
    expect(bad.fallback).toEqual([]);
    expect(bad.errors[0]?.reason).toMatch(/Location: show_print_guard/);
  }, true);
}, 30_000);

test("App.turn checks both replies and forwards the original Window and the new state", async () => {
  const kernel = `import Base

def probe(x0: Pair(Window, Pair(Image, List<&1, Event>)), x1: @_:List<&1, Event> -> @_:Nat -> IO(Maybe<&1, Nat>), x2: Nat, x3: @_:Window -> @_:Nat -> IO(Unit)) -> IO(Unit):
  App.turn(Nat, x0, x1, x2, x3)
`;
  // Only emit and check equations. No main, host, or window is run.
  await withInlineCrate("app_turn", kernel, async (crate, path, workDir) => {
    const honest = await checkEffectsCore(engine, path, crate, { workDir });
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.checked).toEqual(expect.arrayContaining([
      "Image_sink", "Image_drop_join", "Image_free", "Image_drop", "probe",
      "resume_AfterMaybeNatInUnit", "resume_AfterUnitInUnit",
    ]));

    // Keep the input and reader hints intact. The caller must pass the
    // original events, and each final action must match its own branch.
    const proof = readFileSync(join(workDir, "EffectsCore.bend"), "utf8");
    for (const [label, from, to, reason] of [
      ["Events", "cb(dec_ListEvent(a0), a1)", "cb(Nil{}, a1)", /mean_probe/],
      ["Close", "Window.close(hv_0)", "IO.pure(Unit, Unit{})", /mean_resume_AfterMaybeNatInUnit/],
      ["State", "cb(ah_0, a1)", "cb(ah_0, 0n)", /mean_resume_AfterMaybeNatInUnit/],
    ] as const) {
      const changed = proof.replace(from, to);
      expect(changed, label).not.toBe(proof);
      const forged = join(workDir, `${label}.bend`);
      writeFileSync(forged, changed);
      await expect(new Source(engine, path).checkFile(forged)).rejects.toThrow(reason);
    }

    const file = join(crate, "specs/Lib.antt");
    const spec = readFileSync(file, "utf8");
    const invented = spec.replace(/\bWindowCloseUnit \(\w+\)/, "WindowCloseUnit ((WindowHandle (0)))");
    expect(invented).not.toBe(spec);
    writeFileSync(file, invented);
    const bad = await checkEffectsCore(engine, path, crate);
    expect(bad.errors.length).toBeGreaterThan(0);
    expect(bad.checked).toEqual([]);
  }, true);
}, 30_000);

test("verifies IO.try and refuses mutated IO.try halt", async () => {
  const tryKernel = `import Base

def probe(x0: IO(Result<&1, &1, Pair(U32, String), Nat>)) -> IO(Nat):
  IO.try(Nat, x0)
`;
  await withInlineCrate("io_try", tryKernel, async (crateDir, kernelPath) => {
    const specPath = join(crateDir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");

    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.errors).toEqual([]);

    // Mutate HaltNat exit code in resume_After -> refused.
    const badHalt = honestSpec.replace("HaltNat (b2r_local7)", "HaltNat (99)");
    expect(badHalt).not.toBe(honestSpec);
    writeFileSync(specPath, badHalt, "utf8");
    const r = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r.errors.length).toBeGreaterThan(0);
  });
});

test("two calls through IO.try preserve both replies in order and halt with the supplied error", async () => {
  const kernel = `import Base

def ask(name: String) -> IO(Result<&1, &1, U32 & String, String>):
  do IO<Result<&1, &1, U32 & String, String>>:
    IO.write("> ")
    IO.get_env(name)
def probe(first: String, second: String) -> IO(String & String):
  do IO<String & String>:
    a : String <- IO.try(String, ask(first))
    b : String <- IO.try(String, ask(second))
    IO.pure(String & String, (a, b))
`;
  await withInlineCrate("two_replies", kernel, async (crate, path) => {
    const honest = await roundtrip(engine, path, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.fallback ?? []).toEqual([]);
    expect(honest.checkedBy).toEqual({ ask: "core", probe: "core" });
    expect(honest.equations).toBeGreaterThan(0);
    expect(honest.confirmed).toBe(honest.equations);

    const spec = join(crate, "specs/Lib.antt");
    const original = readFileSync(spec, "utf8");
    const swapped = original.replace(/TupleTextText \((\w+)\) \((\w+)\)/, "TupleTextText ($2) ($1)");
    expect(swapped).not.toBe(original);
    writeFileSync(spec, swapped);
    const wrongOrder = await checkEffectsCore(engine, path, crate);
    expect(wrongOrder.errors.length).toBeGreaterThan(0);
    expect(wrongOrder.errors[0]?.reason).toMatch(/Bend rejected back_probe_/);

    // Change one field at one site only, always starting from the honest target.
    const halts = [...original.matchAll(/\bHaltPairTextText \((\w+)\) \((\w+)\)/g)];
    expect(halts).toHaveLength(2);
    for (const halt of halts) {
      for (const [why, replacement] of [
        ["lost error code", `HaltPairTextText (99) (${halt[2]})`],
        ["lost error message", `HaltPairTextText (${halt[1]}) (SNil)`],
      ] as const) {
        const changed = original.slice(0, halt.index) + replacement + original.slice(halt.index + halt[0].length);
        expect(changed, why).not.toBe(original);
        writeFileSync(spec, changed);
        const bad = await checkEffectsCore(engine, path, crate);
        expect(bad.errors.length, why).toBeGreaterThan(0);
      }
    }
  });
}, 30_000);

test("channel payloads keep their quantity across a poll on a different channel", async () => {
  const kernel = `import Base

def probe(cancel: Chan(Unit), value: Maybe<&1, Nat>) -> IO(Unit):
  do IO<Unit>:
    result : Chan(Maybe<&1, Nat>) <- Chan.new(Maybe<&1, Nat>, 1)
    Poll<&1, &1, Maybe<&1, Unit>, Unit> <- Chan.try_recv(Unit, cancel, 7)
    Result<&1, &1, Maybe<&1, Nat>, Unit> <- Chan.send(Maybe<&1, Nat>, result, value)
    return Unit{}
`;
  await withInlineCrate("channel_payload", kernel, async (crate, path, workDir) => {
    const honest = await checkEffectsCore(engine, path, crate, { workDir });
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.checked).toContain("probe");

    // Keep the source, spec and reader hints intact. Losing the actual value
    // in the Step decoder must invalidate the meaning proof.
    const proof = readFileSync(join(workDir, "EffectsCore.bend"), "utf8");
    const lost = proof.replace(/(Chan\.send\(Maybe<&1,\s*Nat>, \w+, )dec_MaybeNat\(\w+\)/, "$1None{}");
    expect(lost).not.toBe(proof);
    const forged = join(workDir, "LostPayload.bend");
    writeFileSync(forged, lost);
    await expect(new Source(engine, path).checkFile(forged)).rejects.toThrow(/mean_probe/);
  }, true);
}, 30_000);

test("channel and poll cannot assign incompatible quantities to the same Maybe label", async () => {
  const kernel = `import Base

def probe(result: Chan(Maybe<&1, Nat>), got: Poll<&1, &1, Maybe<&2, Nat>, Unit>) -> IO(Poll<&1, &1, Maybe<&2, Nat>, Unit>):
  do IO<Poll<&1, &1, Maybe<&2, Nat>, Unit>>:
    Chan.close(Maybe<&1, Nat>, result)
    return got
`;
  await withInlineCrate("channel_collision", kernel, async (crate, path) => {
    const conflict = await checkEffectsCore(engine, path, crate);
    expect(conflict.errors).toEqual([]);
    expect(conflict.checked).toEqual([]);
    expect(conflict.fallback.find(f => f.name === "probe")?.reason).toContain("different Bend types for MaybeNat");
    expect(conflict.fallback.find(f => f.name === "probe")?.reason).toContain("mixed-linearity Maybe in Poll/Chan");
  });
});

test("verifies File.open across IO", async () => {
  const fileKernel = `import Base

def probe(x0: String, x1: String) -> IO(Result<&1, &1, Pair(U32, String), File>):
  File.open(x0, x1)
`;
  await withInlineCrate("file_open", fileKernel, async (crateDir, kernelPath) => {
    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.errors).toEqual([]);
  });

});

test("hiding list elements preserves length and every checked successor in the core", async () => {
  const kernel = `import Base

type Pack is Type:
  Pack{-A: Type, x: List<A>}
def count(p: Pack) -> Nat:
  match p:
    case Pack{A, xs}:
      List.length(&1, A, xs)
def probe(xs: List<Bool>) -> Nat:
  count(Pack{Bool, xs})
`;
  await withInlineCrate("hidden_length", kernel, async (crate, path) => {
    const file = join(crate, "specs/Lib.antt");
    const spec = readFileSync(file, "utf8");
    const core = await checkEffectsCore(engine, path, crate);
    expect(core.errors).toEqual([]);
    expect(core.fallback).toEqual([]);
    expect(core.outside).toEqual([]);
    expect(core.wholeFileChecked).toBe(true);
    expect(core.checked).toEqual(expect.arrayContaining([
      "hide_ListBool_as_ListHidden", "List_length_Hidden", "count", "probe",
      "List_length_Hidden_fits", "count_fits", "probe_fits",
    ]));
    const report = await roundtrip(engine, path, crate);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.confirmed).toBe(report.equations);
    expect(report.checkedBy).toEqual({ List_length_Hidden: "core", count: "core", probe: "core" });

    for (const [label, from, to, reason] of [
      ["count twice per cons", /^(List_length_Hidden .* = .* \+ )\(1\)/m, "$1(2)", /Bend rejected back_List_length_Hidden/],
      ["drop the packed spine", /^(hide_ListBool_as_ListHidden \(ConBool .*?\) = ).+$/m, "$1NilHidden", /changed packing/],
      ["forget the successor bound", /^(List_length_Hidden_fits \(ConHidden .*?\) = ).+$/m, "$1true", /Location: hl_guard/],
      ["skip the tail guard", /^(List_length_Hidden_fits .* = )\(.* && (.*)\)$/m, "$1$2", /Location: hl_guard/],
      ["forget the consumer guard", /^(count_fits \w+ = ).+$/m, "$1true", /Location: hl_consume_guard/],
      ["forget to propagate the guard", /^(probe_fits \w+ = ).+$/m, "$1true", /Location: hl_caller_guard/],
    ] as const) {
      const changed = spec.replace(from, to);
      expect(changed, label).not.toBe(spec);
      writeFileSync(file, changed);
      const bad = await checkEffectsCore(engine, path, crate);
      expect(bad.errors[0]?.reason, label).toMatch(reason);
    }
    writeFileSync(file, spec);
    const rt = join(crate, "src/kernel.rt");
    const original = readFileSync(rt, "utf8");
    const removed = original.replace(/^    requires fits \{ specs\.count_fits .*\}\n/m, "");
    expect(removed).not.toBe(original);
    writeFileSync(rt, removed);
    const missing = await checkEffectsCore(engine, path, crate);
    expect(missing.errors[0]?.reason).toMatch(/Location: hl_required/);
  });
}, 30_000);

test("a list of hidden values: take preserves each opaque head, not just the length", async () => {
  const kernel = `import Base

type Pack is Type:
  Pack{-A: Type, x: List<A>}
def probe(p: Pack) -> Pack:
  match p:
    case Pack{A, xs}:
      Pack{A, List.take(&1, A, xs, 2n)}
`;
  await withInlineCrate("hidden_prefix", kernel, async (crate, path, workDir) => {
    const honest = await checkEffectsCore(engine, path, crate, { workDir });
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.checked).toEqual(expect.arrayContaining(["List_take_Hidden", "probe"]));
    const report = await roundtrip(engine, path, crate);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.confirmed).toBe(report.equations);
    expect(report.checkedBy).toEqual({ List_take_Hidden: "core", probe: "core" });

    // A single slot for every cell would preserve length but lose the second value.
    if (!honest.proofFile) throw new Error("missing hidden prefix proof");
    const proof = readFileSync(honest.proofFile, "utf8");
    const collapsed = proof.replace("M_HiddenHandle{i}", "M_HiddenHandle{0n}");
    expect(collapsed).not.toBe(proof);
    const forged = join(workDir, "Collapsed.bend");
    writeFileSync(forged, collapsed);
    await expect(new Source(engine, path).checkFile(forged)).rejects.toThrow(/hv_restore/);

    // Leave the reader's equations intact but break the evaluator's call table.
    const reset = proof.replace("hv_take(a0, a1)", "hv_take(a0, 0n)");
    expect(reset).not.toBe(proof);
    const wrongCall = join(workDir, "Reset.bend");
    writeFileSync(wrongCall, reset);
    await expect(new Source(engine, path).checkFile(wrongCall)).rejects.toThrow(/mean_List_take_Hidden|hv_handles/);

    const specPath = join(crate, "specs/Lib.antt");
    const spec = readFileSync(specPath, "utf8");
    for (const [why, rx, replacement] of [
      ["shorter prefix", /(\bList_take_Hidden\s+\(\w+\)\s+)\(2\)/, "$1(1)"],
      ["stop after the first cell", /(\bList_take_Hidden\s+\(\w+\)\s+)\([a-zA-Z_]\w*\)/, "$1(0)"],
    ] as const) {
      const changed = spec.replace(rx, replacement);
      expect(changed, why).not.toBe(spec);
      writeFileSync(specPath, changed);
      const bad = await checkEffectsCore(engine, path, crate);
      expect(bad.errors.length, why).toBeGreaterThan(0);
      expect(bad.checked, why).toEqual([]);
    }
  }, true);
}, 30_000);

test("a fallible open hands the returned file to close before propagating the write result", async () => {
  const kernel = `import Base

def release(reply: File & Result<&1, &1, U32 & String, Unit>) -> IO(Unit):
  (handle, status) = reply
  do IO<Unit>:
    File.close(handle)
    IO.pass(Unit, status)

def save(path: String, data: String) -> IO(Unit):
  do IO<Unit>:
    handle : File <- IO.try(File, File.open(path, "w"))
    reply : File & Result<&1, &1, U32 & String, Unit> <- File.write(handle, data)
    release(reply)
`;
  await withInlineCrate("file_reply", kernel, async (crate, source) => {
    const honest = await roundtrip(engine, source, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.fallback ?? []).toEqual([]);
    expect(honest.equations).toBeGreaterThan(0);
    expect(honest.confirmed).toBe(honest.equations);
    expect(honest.checkedBy).toEqual({ release: "core", save: "core" });

    // A reader check cannot detect a wrong slot in the independent decoder.
    const proof = readFileSync(join(crate, "roundtrip/Back.bend"), "utf8");
    const wrongSlot = proof.replace(/MkCall_release\{M_\w+\{M_FileHandle\{0n/, (s) => s.replace("0n", "1n"));
    expect(wrongSlot).not.toBe(proof);
    const forged = join(crate, "roundtrip/WrongSlot.bend");
    writeFileSync(forged, wrongSlot);
    await expect(new Source(engine, source).checkFile(forged)).rejects.toThrow(/mean_resume_AfterPairFile/);

    const path = join(crate, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    // Even the right slot number must come from the reply, not a literal.
    const invented = spec.replace(/\bFileCloseUnit \(\w+\)/, "FileCloseUnit ((FileHandle (0)))");
    expect(invented).not.toBe(spec);
    writeFileSync(path, invented);
    expect((await roundtrip(engine, source, crate)).unread.length).toBeGreaterThan(0);

    // Law: both failure paths preserve the original code, including after close.
    // Change each independently to report a constant while keeping its message.
    const halts = [...spec.matchAll(/\bHaltUnit \(\w+\)/g)];
    expect(halts).toHaveLength(2);
    for (const halt of halts) {
      const changed = spec.slice(0, halt.index) + "HaltUnit (99)" + spec.slice(halt.index + halt[0].length);
      expect(changed).not.toBe(spec);
      writeFileSync(path, changed);
      const bad = await roundtrip(engine, source, crate);
      expect(bad.unread.length).toBeGreaterThan(0);
    }
  });
}, 30_000);

test("draw keeps the input image and the returned window separate across frame and tick", async () => {
  const kernel = `import Base

def probe(x0: Window, x1: Pair(Nat, Image), x2: @_:List<&1, Event> -> @_:Nat -> IO(Maybe<&1, Nat>), x3: @_:Window -> @_:Nat -> IO(Unit)) -> IO(Unit):
  App.draw(Nat, x0, x1, x2, x3)
`;
  await withInlineCrate("draw_frame", kernel, async (crate, path, workDir) => {
    const honest = await checkEffectsCore(engine, path, crate, { workDir });
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.checked).toEqual(expect.arrayContaining([
      "probe", "Image_sink", "Image_drop_join", "Image_free", "Image_drop",
      "resume_AfterPairWindowPairImageListEventInUnit", "resume_AfterMaybeNatInUnit", "resume_AfterUnitInUnit",
    ]));

    // The reader and the actual equations stay honest. Corrupt one side
    // of each interface in the proof generator's output, without running IO.
    const proof = readFileSync(join(workDir, "EffectsCore.bend"), "utf8");
    for (const [label, from, to, law] of [
      ["LostImage", "Window.frame(hv_0, dec_Image(a1))", "Window.frame(hv_0, Pix{0})", /mean_probe/],
      ["LostWindow", "Some{reply_handle}", "None{}", /mean_resume_AfterPairWindow/],
      ["LostState", "cb(ah_0, a1)", "cb(ah_0, 0n)", /mean_resume_AfterMaybeNat/],
    ] as const) {
      const changed = proof.replace(from, to);
      expect(changed, label).not.toBe(proof);
      const bad = join(workDir, `${label}.bend`);
      writeFileSync(bad, changed);
      await expect(new Source(engine, path).checkFile(bad)).rejects.toThrow(law);
    }

    const specPath = join(crate, "specs/Lib.antt");
    const spec = readFileSync(specPath, "utf8");
    const forged = spec.replace(/\bWindowCloseUnit \(\w+\)/, "WindowCloseUnit ((WindowHandle (0)))");
    expect(forged).not.toBe(spec);
    writeFileSync(specPath, forged);
    const bad = await checkEffectsCore(engine, path, crate);
    expect(bad.errors.length).toBeGreaterThan(0);
    expect(bad.checked).toEqual([]);
  }, true);
}, 30_000);

test("verifies Hidden across IO", async () => {
  const hiddenKernel = `import Base

type Pack is Type:
  Pack{-A: Type, x: A}

def probe(p: Pack) -> IO(Pack):
  match p:
    case Pack{A, x}:
      do IO<Pack>:
        IO.print("ok")
        IO.pure(Pack, Pack{A, x})
`;
  await withInlineCrate("hidden_io", hiddenKernel, async (crateDir, kernelPath) => {
    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.errors).toEqual([]);
  });
});

// ---------------------------------------------------------------------------
// 4. start_* + start_*_fits (excluding *Handle): dropping exclusion is refused.
// ---------------------------------------------------------------------------

test("verifies start_* + start_*_fits and refuses dropping *Handle exclusion", async () => {
  const kernel = `import Base

def probe(b: Bool) -> IO(Unit):
  IO.spawn(Bool, IO.pure(Bool, Bool.not(b)))
`;
  await withInlineCrate("start_fits", kernel, async (crateDir, kernelPath) => {
    const specPath = join(crateDir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");

    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.errors).toEqual([]);
    expect(honest.checked).toContain("start_IOBool");
    expect(honest.checked).toContain("start_IOBool_fits");

    // Drop IOBoolHandle exclusion in start_IOBool_fits (false -> true) -> refused.
    const badGuard = honestSpec.replace(
      "IOBoolHandle b2r_unused ↦ false",
      "IOBoolHandle b2r_unused ↦ true",
    );
    expect(badGuard).not.toBe(honestSpec);
    writeFileSync(specPath, badGuard, "utf8");
    const r = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r.errors.length).toBeGreaterThan(0);
  });
});

// ---------------------------------------------------------------------------
// 5. Closures (stored lambda + recursive closure): mutated apply_Fn* refused.
// ---------------------------------------------------------------------------

test("core proves the stored match on both Bool inputs and refuses either changed dispatch arm", async () => {
  const kernel = `import Base

type Wrap is Type:
  Hold{f: Bool -> Bool}
def choose(f: Bool -> Bool, x: Bool) -> Bool:
  match x:
    case True{}:
      False{}
    case False{}:
      True{}
def probe() -> Wrap:
  Hold{choose(x => x)}
`;
  await withInlineCrate("stored_match", kernel, async (crateDir, kernelPath) => {
    const path = join(crateDir, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    const honest = await roundtrip(engine, kernelPath, crateDir);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.checkedBy).toEqual({ probe: "core" });
    expect(honest.confirmed).toBe(honest.equations);
    expect(honest.expanded?.map((p) => p.name)).toContain("K.choose");

    // mean_apply must prove run(apply, [b, tag]) = Ok(Boo, dec(tag)(b)) for every b.
    for (const [from, to] of [["true ↦ false", "true ↦ true"], ["false ↦ true", "false ↦ false"]] as const) {
      const changed = spec.replace(from, to);
      expect(changed).not.toBe(spec);
      writeFileSync(path, changed, "utf8");
      const bad = await roundtrip(engine, kernelPath, crateDir);
      expect(bad.confirmed).toBe(0);
      expect(bad.unread.some((p) => p.reason.includes("mean_apply_FnBoolToBool"))).toBe(true);
    }
  });
});

test("verifies stored lambda and recursive closure, and refuses mutated apply_Fn*", async () => {
  const storedKernel = `import Base

type Wrap is Type:
  Hold{f: Nat -> Nat}

def probe() -> Wrap:
  Hold{x => x}
`;
  await withInlineCrate("closure_stored", storedKernel, async (crateDir, kernelPath) => {
    const specPath = join(crateDir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");

    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.errors).toEqual([]);
    expect(honest.checked).toContain("probe");
    expect(honest.checked).toContain("apply_FnNatToNat");

    // Mutate apply_FnNatToNat body (b2r_arg0 -> 0) -> refused.
    const badApply = honestSpec.replace("FnNatToNat1 ↦ b2r_arg0", "FnNatToNat1 ↦ 0");
    expect(badApply).not.toBe(honestSpec);
    writeFileSync(specPath, badApply, "utf8");
    const r = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r.errors.length).toBeGreaterThan(0);
  });

  const recClosureKernel = `import Base

def sum(xs: List<Nat>, k: Nat -> Nat) -> Nat:
  match xs:
    case Nil{}:
      k(0n)
    case x <> rest:
      sum(rest, n => k(Nat.add(n, x)))

def probe(xs: List<Nat>) -> Nat:
  sum(xs, n => n)
`;
  await withInlineCrate("closure_rec", recClosureKernel, async (crateDir, kernelPath) => {
    const specPath = join(crateDir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");

    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.errors).toEqual([]);
    expect(honest.checked).toContain("sum");
    expect(honest.checked).toContain("probe");
    expect(honest.checked).toContain("apply_FnNatToNat");

    // Mutate apply_FnNatToNat base closure (b2r_arg0 -> 1) -> refused.
    const badBase = honestSpec.replace(
      "apply_FnNatToNat FnNatToNat1 b2r_arg0 = b2r_arg0",
      "apply_FnNatToNat FnNatToNat1 b2r_arg0 = 1",
    );
    expect(badBase).not.toBe(honestSpec);
    writeFileSync(specPath, badBase, "utf8");
    const r1 = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r1.errors.length).toBeGreaterThan(0);

    // Mutate apply_FnNatToNat recursive closure (drop addition) -> refused.
    const badStep = honestSpec.replace(
      /apply_FnNatToNat \(FnNatToNat2 (\S+) (\S+)\) b2r_arg0 = .*/,
      "apply_FnNatToNat (FnNatToNat2 $1 $2) b2r_arg0 = (apply_FnNatToNat ($1) (b2r_arg0))",
    );
    expect(badStep).not.toBe(honestSpec);
    writeFileSync(specPath, badStep, "utf8");
    const r2 = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r2.errors.length).toBeGreaterThan(0);
  });
});

// ---------------------------------------------------------------------------
// 6. Indexed & dependent types (Vec<n>, Wrap<Pick>, PairNatEqProof).
// ---------------------------------------------------------------------------

test("verifies indexed Vec<n> and refuses mutated branch", async () => {
  const kernel = `import Base

type Vec<-n: Nat> is Data:
  VNil{e: {n == 0n : Nat}}
  VCon{-m: Nat, h: Nat, t: Vec<m>, e: {n == 1n+m : Nat}}

def probe(-n: Nat, v: Vec<n>) -> Nat:
  match v:
    case VNil{e}:
      0n
    case VCon{m, h, t, e}:
      h
`;
  await withInlineCrate("indexed_vec", kernel, async (crateDir, kernelPath) => {
    const specPath = join(crateDir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");

    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.errors).toEqual([]);
    expect(honest.checked).toContain("probe");

    // Mutate VCon branch to return 0 instead of head -> refused.
    const badBranch = honestSpec.replace(/VCon (\S+) (\S+) ↦ \1/, "VCon $1 $2 ↦ 0");
    expect(badBranch).not.toBe(honestSpec);
    writeFileSync(specPath, badBranch, "utf8");
    const r = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r.errors.length).toBeGreaterThan(0);
  });
});

test("verifies dependent Wrap<Pick> and refuses mutated branch or weakened read_fits", async () => {
  const kernel = `import Base

type Wrap<-F: Bool -> Type> is Type:
  Hold{b: Bool, x: F(b)}

def Pick(b: Bool) -> Type:
  match b:
    case True{}:
      Nat
    case False{}:
      Bool

def make(b: Bool) -> Wrap<Pick>:
  match b:
    case True{}:
      Hold{True{}, 3n}
    case False{}:
      Hold{False{}, False{}}

def read(w: Wrap<Pick>) -> Nat:
  match w:
    case Hold{True{}, x}:
      x
    case Hold{False{}, b}:
      Bool.pick(Nat, b, 0n, 1n)

def probe(b: Bool) -> Nat:
  read(make(b))
`;
  await withInlineCrate("dep_wrap_pick", kernel, async (crateDir, kernelPath) => {
    const specPath = join(crateDir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");

    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.errors).toEqual([]);
    expect(honest.checked).toContain("make");
    expect(honest.checked).toContain("read");
    expect(honest.checked).toContain("read_fits");
    expect(honest.checked).toContain("probe");

    // Mutate read True branch -> refused.
    const badRead = honestSpec.replace("PickNat b2r_value0 ↦ b2r_value0", "PickNat b2r_value0 ↦ 0");
    expect(badRead).not.toBe(honestSpec);
    writeFileSync(specPath, badRead, "utf8");
    const r1 = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r1.errors.length).toBeGreaterThan(0);

    // Weaken read_fits to accept mismatched tag (PickBool on True) -> refused.
    const badFits = honestSpec.replace("PickBool b2r_unused ↦ false", "PickBool b2r_unused ↦ true");
    expect(badFits).not.toBe(honestSpec);
    writeFileSync(specPath, badFits, "utf8");
    const r2 = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(r2.errors.length).toBeGreaterThan(0);
  });
});

// ---------------------------------------------------------------------------
// 7. Forged AST inside EffectsCore.bend: refused by file_reads_ok / file_text.
// ---------------------------------------------------------------------------

test("refuses lost_parentheses AST forgery inside EffectsCore.bend", async () => {
  const kernel = `import Base

def probe(x: Nat) -> IO(Nat):
  IO.pure(Nat, Nat.mul(Nat.add(x, 1n), 2n))
`;
  await withInlineCrate("forged_io_ast", kernel, async (crateDir, kernelPath, workDir) => {
    const honest = await checkEffectsCore(engine, kernelPath, crateDir, { workDir });
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.errors).toEqual([]);
    expect(honest.proofFile).toBeDefined();

    const proofText = readFileSync(honest.proofFile!, "utf8");
    const sum = 'Op{"+", Pa{Nm{"x"}}, Pa{Nu{"1"}}}';
    const oldExpr = `Pa{Op{"*", Pa{Pa{${sum}}}, Pa{Nu{"2"}}}}`;
    const newExpr = `Pa{Op{"*", ${sum}, Pa{Nu{"2"}}}}`;
    expect(proofText).toContain(oldExpr);

    // Drop parens in BOTH AST and expected text (probe line only) -> Bend refuses at file_reads_ok.
    const probeLine = "probe x = (let b2r_local1 : ℕ = ((((x) + (1))) * (2)) in (EmitNat (b2r_local1)))";
    const forgedLine = "probe x = (let b2r_local1 : ℕ = ((x) + (1) * (2)) in (EmitNat (b2r_local1)))";
    expect(proofText).toContain(probeLine);
    const forgedProof = proofText
      .replace(oldExpr, newExpr)
      .replaceAll(probeLine, forgedLine);
    const forgedPath = join(workDir, "ForgedLostParens.bend");
    writeFileSync(forgedPath, forgedProof, "utf8");
    const src = new Source(engine, kernelPath);
    await expect(src.checkFile(forgedPath)).rejects.toThrow(/file_reads_ok/);

    // Mutate AST without changing expected text -> Bend refuses at file_text.
    const badTextAst = proofText.replace('Nu{"2"}', 'Nu{"3"}');
    expect(badTextAst).not.toBe(proofText);
    const badAstPath = join(workDir, "ForgedAstMismatch.bend");
    writeFileSync(badAstPath, badTextAst, "utf8");
    await expect(src.checkFile(badAstPath)).rejects.toThrow(/file_text/);
  });
});

test("verifies IO kernels with Chinese characters, emoji, and five-digit U32 literals in the core", async () => {
  const kernel = `import Base

def greeting() -> String:
  "中文。😀"

def is_big(x: U32) -> Bool:
  U32.is_eq(x, 65537)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(greeting())
    IO.print(Bool.show(is_big(65537)))
`;
  await withInlineCrate("cjk_and_big_u32", kernel, async (crateDir, kernelPath) => {
    const specPath = join(crateDir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");

    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.fallback).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.errors).toEqual([]);
    expect(honest.checked).toContain("greeting");
    expect(honest.checked).toContain("is_big");
    expect(honest.checked).toContain("main");

    for (const [label, from, to] of [
      ["off-by-1 in Chinese period codepoint", "12290", "12291"],
      ["off-by-1 in five-digit U32 constant", "65537", "65538"],
    ] as const) {
      expect(honestSpec, label).toContain(from);
      writeFileSync(specPath, honestSpec.replace(from, to), "utf8");
      const bad = await checkEffectsCore(engine, kernelPath, crateDir);
      expect(bad.errors.length, `${label} must be refused`).toBeGreaterThan(0);
    }
  });
}, 30_000);

test("proves a divmod argument to a quotient consumer in IO, including zero and the input guard", async () => {
  const kernel = `import Base

def parity(p: Nat & Nat) -> Nat:
  (q, r) = p
  Nat.mod(q, 2n)

def answer(+x: Nat, +d: Nat) -> IO(Nat):
  IO.pure(Nat, parity(Nat.divmod(1n+x, d)))
`;
  await withInlineCrate("divmod_argument", kernel, async (crateDir, kernelPath) => {
    const path = join(crateDir, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    const honest = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.checked).toEqual(expect.arrayContaining(["Nat_mod_go", "Nat_mod", "parity", "answer", "answer_fits"]));

    for (const [label, from, to] of [
      ["remainder instead of quotient", /(TupleNatNat (\w+) (\w+) ↦ \(Nat_mod )\(\2\)/, "$1($3)"],
      ["changed modulus", /(\(Nat_mod \(\w+\) )\(2\)/, "$1(3)"],
      ["lost remainder at zero", "(TupleNatNat (0) (a))", "(TupleNatNat (0) (0))"],
      ["zero case also used at one", "(eqb (d) (0))", "(leb (d) (1))"],
      ["unguarded division", "((eqb (d) (0)))", "(false)"],
      ["unguarded successor", "answer_fits x d = (ltb (((x) + (1)))", "answer_fits x d = (ltb (x)"],
      ["one-past-end sum allowed", "answer_fits x d = (ltb ", "answer_fits x d = (leb "],
    ] as const) {
      const changed = spec.replace(from, to);
      expect(changed, label).not.toBe(spec);
      writeFileSync(path, changed);
      const bad = await checkEffectsCore(engine, kernelPath, crateDir);
      expect(bad.errors.length, label).toBeGreaterThan(0);
    }
  });
}, 30_000);

test("deferWholeFile skips only the direct effects proof; roundtrip validates the file and source", async () => {
  const kernel = `import Base

def main(x: U32) -> IO(Unit):
  IO.print(U32.show(U32.add(x, 1)))
`;
  await withInlineCrate("defer_whole_file", kernel, async (crateDir, kernelPath) => {
    const res = await checkEffectsCore(engine, kernelPath, crateDir, { deferWholeFile: true });
    expect(res.errors).toEqual([]);
    expect(res.fallback.length).toBeGreaterThan(0);
    expect(res.wholeFileChecked).toBe(false);
    // Without deferWholeFile, direct callers still check the whole file in syntax.bend.
    const direct = await checkEffectsCore(engine, kernelPath, crateDir);
    expect(direct.errors).toEqual([]);
    expect(direct.wholeFileChecked).toBe(true);

    const honest = await roundtrip(engine, kernelPath, crateDir);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.checkedBy?.main).toBe("reader");

    // The equation reader never uses this helper. Only the whole-file proof
    // checks its definition against the required text comparison.
    const path = join(crateDir, "specs/Lib.antt");
    const text = readFileSync(path, "utf8");
    const forged = text.replace("= text_eq a b", "= text_eq a a");
    expect(forged).not.toBe(text);
    writeFileSync(path, forged);
    const invalid = await roundtrip(engine, kernelPath, crateDir);
    expect(invalid.confirmed).toBe(0);
    expect(invalid.unread).toContainEqual({ name: "whole-file", reason: expect.stringContaining("file_str_helpers_ok") });

    // Crossing the semantic core cutoff must not suppress exact text
    // validation. parseSpecs ignores extra blank lines and the final LF.
    const padded = text.trimEnd().replace("\n\n", "\n".repeat(MAX_CORE_SPEC_BYTES + 1));
    expect(padded.length).toBeGreaterThan(MAX_CORE_SPEC_BYTES);
    writeFileSync(path, padded);
    const oversized = await roundtrip(engine, kernelPath, crateDir);
    expect(oversized.confirmed).toBe(0);
    expect(oversized.unread.some((p) => p.reason.includes("line normalization mismatch"))).toBe(true);

    writeFileSync(path, text);
    writeFileSync(kernelPath, kernel.replace("U32.add(x, 1)", "U32.add(x, 2)"));
    const different = await roundtrip(engine, kernelPath, crateDir);
    expect(different.unread.some((p) => p.reason.includes("Bend rejected back_main"))).toBe(true);
  });
}, 30_000);
