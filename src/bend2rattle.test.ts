import { describe, expect, test } from "bun:test";
import { existsSync, lstatSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { emitRattleCrate } from "./emit_rattle.ts";
import { Bend2RattleUnsupportedError, extractIrModule } from "./ir.ts";
import { linkFixture } from "./link-fixture.test.ts";
import { loadVerifiedBendBundle } from "./loader.ts";
import { runBend2Rattle } from "./cli.ts";
import { commitOutputFiles } from "./out.ts";
import { plainRust } from "./plain-rust.ts";

const REPO_ROOT = resolve(import.meta.dir, "..");
const EXAMPLE = join(REPO_ROOT, "examples", "press");
const COMPILER_LOCK = join(REPO_ROOT, "bend-compiler.lock.json");
const PRESS_KERNEL = join(EXAMPLE, "press_kernel.bend");
const PRESS_LAWS = join(EXAMPLE, "LAWS.bend");
const PRESS_PROOF = join(EXAMPLE, "PROOF.bend");
const PRESS_WIRE = join(EXAMPLE, "wire.rt");

function withTempDir<T>(fn: (dir: string) => Promise<T> | T): Promise<T> {
  const dir = mkdtempSync(join(tmpdir(), "bend2rattle-test-"));
  return Promise.resolve()
    .then(() => fn(dir))
    .finally(async () => {
      // Windows on Arm can keep an exited x64 image mapped for several
      // seconds. Retry only removal of this test's own scratch directory.
      for (let attempt = 0; ; attempt++) {
        try {
          return rmSync(dir, { recursive: true, force: true });
        } catch (error) {
          if (process.platform !== "win32" || attempt >= 6 || !(error instanceof Error) ||
              !("code" in error) || error.code !== "EPERM") throw error;
          await Bun.sleep(100 * 2 ** attempt);
        }
      }
    });
}

describe("Bend2Rattle compiler", () => {
  test("compiles press_kernel.bend + LAWS.bend + PROOF.bend deterministically with all 98 laws", async () => {
    const bundle = await loadVerifiedBendBundle({
      compilerLockPath: COMPILER_LOCK,
      kernelPath: PRESS_KERNEL,
      lawsPath: PRESS_LAWS,
      proofPath: PRESS_PROOF,
    });
    const ir = extractIrModule(bundle);
    expect(ir.adts.length).toBe(11);
    expect(ir.defs.length).toBe(66);
    expect(ir.erasedTypeDefs).toEqual(["Bool.disc", "Cmp.disc", "Nat.disc", "String.disc"]);
    expect(ir.laws.length).toBe(98);
    expect(ir.usesListLastStr).toBe(true);
    expect(ir.usesListContainsStr).toBe(true);

    const wireSource = readFileSync(PRESS_WIRE, "utf8");
    const first = emitRattleCrate(bundle, ir, { crateName: "press_gen", wireSource });
    const second = emitRattleCrate(bundle, ir, { crateName: "press_gen", wireSource });
    expect(first.files).toEqual(second.files);

    const expectedLawNames = [...readFileSync(PRESS_LAWS, "utf8").matchAll(/^law ([a-z0-9_]+):/gm)]
      .map((m) => m[1]!)
      .sort();
    const manifestLawNames = first.manifest.laws.map((l) => l.name).sort();
    expect(manifestLawNames).toEqual(expectedLawNames);
    expect(first.manifest.bend_proof_verified).toBe(true);
    expect(first.manifest.assumptions.nat_representation).toBe("u64");
    expect(first.manifest.assumptions.nat_safe_upper_bound).toBe("9007199254740991");

    const kernelRt = first.files.find((f) => f.relPath === "src/kernel.rt")!.content;
    for (const lawName of expectedLawNames) {
      expect(kernelRt).toContain(`ensures ${lawName} {`);
    }
    expect(kernelRt).not.toContain("unsafe ");
    expect(kernelRt).not.toContain("extern ");
    expect(kernelRt).not.toContain("axiom ");
  });

  test("CLI emits crate and passes --check byte-for-byte", async () => {
    await withTempDir(async (dir) => {
      const outDir = join(dir, "out_crate");
      const emitted = await runBend2Rattle({
        compilerLock: COMPILER_LOCK,
        kernel: PRESS_KERNEL,
        laws: PRESS_LAWS,
        proof: PRESS_PROOF,
        out: outDir,
        crateName: "press_gen",
        wire: PRESS_WIRE,
        allowUnprovedLaws: false,
        check: false,
      });
      expect(emitted.lawCount).toBe(98);
      expect(emitted.adtCount).toBe(11);
      expect(emitted.defCount).toBe(66);

      const checked = await runBend2Rattle({
        compilerLock: COMPILER_LOCK,
        kernel: PRESS_KERNEL,
        laws: PRESS_LAWS,
        proof: PRESS_PROOF,
        out: outDir,
        crateName: "press_gen",
        wire: PRESS_WIRE,
        allowUnprovedLaws: false,
        check: true,
      });
      expect(checked).toEqual(emitted);
    });
  });

  test("compiles a standalone minimal Bend kernel + law without press_kernel names", async () => {
    await withTempDir(async (dir) => {
      const kPath = join(dir, "gate.bend");
      const lPath = join(dir, "laws.bend");
      writeFileSync(
        kPath,
        [
          "import Base",
          "type Signal is Data:",
          "  Go{}",
          "  Hold{}",
          "def choose(ok: Bool, limit: Nat) -> Signal:",
          "  Bool.pick(Signal, Bool.and(ok, Nat.is_ge(limit, 1n)), Go{}, Hold{})",
        ].join("\n") + "\n",
      );
      writeFileSync(
        lPath,
        [
          "import Base",
          "import ./gate.bend as G",
          "law zero_holds:",
          "  for ok: Bool",
          "  {G.choose(ok, 0n) == G.Hold{} : G.Signal}",
        ].join("\n") + "\n",
      );
      const bundle = await loadVerifiedBendBundle({
        compilerLockPath: COMPILER_LOCK,
        kernelPath: kPath,
        lawsPath: lPath,
        allowUnprovedLaws: true,
      });
      const ir = extractIrModule(bundle);
      const emitted = emitRattleCrate(bundle, ir, { crateName: "mini_gate" });
      expect(emitted.manifest.adts.map((a) => a.name)).toEqual(["Signal"]);
      expect(emitted.manifest.laws).toEqual([
        {
          name: "zero_holds",
          placement: "direct_ensures",
          rattle_fn: "choose",
          clause_name: "zero_holds",
        },
      ]);
      const kernelRt = emitted.files.find((f) => f.relPath === "src/kernel.rt")!.content;
      expect(kernelRt).toContain("pub enum Signal");
      expect(kernelRt).toContain("ensures zero_holds { (limit ≡ 0) → (result ≡ specs.Hold) }");
      const specsAntt = emitted.files.find((f) => f.relPath === "specs/Lib.antt")!.content;
      expect(specsAntt).not.toContain("list_last_str");
      expect(specsAntt).not.toContain("list_contains_str");
      const buildBazel = emitted.files.find((f) => f.relPath === "BUILD.bazel")!.content;
      expect(buildBazel).toContain('rattle_library(');
      expect(buildBazel).not.toContain("//library/core");
    });
  });

  test("fails closed on @unsafe Bend definitions", async () => {
    await withTempDir(async (dir) => {
      const kPath = join(dir, "bad_unsafe.bend");
      writeFileSync(
        kPath,
        [
          "import Base",
          "@unsafe def spin(n: Nat) -> Nat:",
          "  spin(n)",
        ].join("\n") + "\n",
      );
      await expect(
        loadVerifiedBendBundle({
          compilerLockPath: COMPILER_LOCK,
          kernelPath: kPath,
        }),
      ).rejects.toThrow(/unsafe/i);
    });
  });

  test("does not count a proof that relies on @unsafe", async () => {
    await withTempDir(async (dir) => {
      const write = (name: string, text: string) => {
        writeFileSync(join(dir, name), `import Base\nimport ./kernel.bend as K\n${text}`);
        return join(dir, name);
      };
      const kernelPath = join(dir, "kernel.bend");
      writeFileSync(kernelPath, "import Base\ndef twice(+n: Nat) -> Nat:\n  Nat.add(n, n)\n");
      const lawsPath = write("LAWS.bend", "law wrong:\n  for +n: Nat\n  {K.twice(n) == n : Nat}\n");
      const proofPath = write("PROOF.bend", "import ./LAWS.bend as L\n@unsafe def lie(+n: Nat) -> {K.twice(n) == n : Nat}:\n  lie(n)\ndef L.wrong(n):\n  lie(n)\n");
      const load = (allowUnprovedLaws: boolean) =>
        loadVerifiedBendBundle({ compilerLockPath: COMPILER_LOCK, kernelPath, lawsPath, proofPath, structural: true, allowUnprovedLaws });
      await expect(load(false)).rejects.toThrow("relies on @unsafe");
      expect(await load(true)).toMatchObject({ proofVerified: false, lawsProved: false });
    });
  });

  test("fails closed on Bend holes", async () => {
    await withTempDir(async (dir) => {
      const kPath = join(dir, "bad_hole.bend");
      writeFileSync(
        kPath,
        [
          "import Base",
          "def unfinished(x: Bool) -> Bool:",
          "  ?todo",
        ].join("\n") + "\n",
      );
      await expect(
        loadVerifiedBendBundle({
          compilerLockPath: COMPILER_LOCK,
          kernelPath: kPath,
        }),
      ).rejects.toThrow(/\?todo|hole/i);
    });
  });

  test("fails closed on higher-order function parameters", async () => {
    await withTempDir(async (dir) => {
      const kPath = join(dir, "bad_hof.bend");
      writeFileSync(
        kPath,
        [
          "import Base",
          "def apply_once(f: Bool -> Bool, x: Bool) -> Bool:",
          "  f(x)",
        ].join("\n") + "\n",
      );
      const bundle = await loadVerifiedBendBundle({
        compilerLockPath: COMPILER_LOCK,
        kernelPath: kPath,
      });
      expect(() => extractIrModule(bundle)).toThrow(Bend2RattleUnsupportedError);
    });
  });

  test("accepts structural recursion on Nat and marks the def recursive", async () => {
    await withTempDir(async (dir) => {
      const kPath = join(dir, "rec.bend");
      writeFileSync(
        kPath,
        [
          "import Base",
          "def is_even(n: Nat) -> Bool:",
          "  match n:",
          "    case 0n:",
          "      True{}",
          "    case 1n+p:",
          "      Bool.not(is_even(p))",
        ].join("\n") + "\n",
      );
      const bundle = await loadVerifiedBendBundle({
        compilerLockPath: COMPILER_LOCK,
        kernelPath: kPath,
      });
      const ir = extractIrModule(bundle);
      expect(ir.defs.length).toBe(1);
      expect(ir.defs[0]!.recursive).toBe(true);
      expect(ir.recursiveGroups).toEqual([["is_even"]]);
    });
  });

  test("fails closed on recursive user ADTs", async () => {
    await withTempDir(async (dir) => {
      const kPath = join(dir, "bad_rec_adt.bend");
      writeFileSync(
        kPath,
        [
          "import Base",
          "type Peano is Data:",
          "  Z{}",
          "  S{ p: Peano }",
        ].join("\n") + "\n",
      );
      const bundle = await loadVerifiedBendBundle({
        compilerLockPath: COMPILER_LOCK,
        kernelPath: kPath,
      });
      expect(() => extractIrModule(bundle)).toThrow(Bend2RattleUnsupportedError);
    });
  });

  test("lowers Nat literals above 256 and rejects U32.to_nat of a variable", async () => {
    await withTempDir(async (dir) => {
      const lower = async (name: string, lines: string[]) => {
        const kernelPath = join(dir, name);
        writeFileSync(kernelPath, ["import Base", ...lines].join("\n") + "\n");
        return extractIrModule(await loadVerifiedBendBundle({ compilerLockPath: COMPILER_LOCK, kernelPath }));
      };
      for (const n of [256n, 257n, 1440n, 4294967295n]) {
        const ir = await lower(`lit_${n}.bend`, ["def below(n: Nat) -> Bool:", `  Nat.is_lt(n, ${n}n)`]);
        expect(ir.defs[0]!.body).toMatchObject({ op: "Nat.is_lt", args: [{}, { kind: "NatLit", value: n }] });
      }
      await expect(lower("word.bend", ["def widen(n: U32) -> Nat:", "  U32.to_nat(n)"]))
        .rejects.toThrow(Bend2RattleUnsupportedError);
    });
  });

  test("--read-back writes nothing unless Bend confirms the specs", async () => {
    await withTempDir(async (dir) => {
      const translate = async (name: string, source: string) => {
        const kernel = join(dir, `${name}.bend`);
        writeFileSync(kernel, `import Base\n\n${source}\n`);
        await runBend2Rattle({ compilerLock: COMPILER_LOCK, kernel, out: join(dir, name), crateName: "tiny",
          allowUnprovedLaws: false, check: false, structural: true, readBack: true });
      };
      await translate("plain", "def bump(n: Nat) -> Nat:\n  1n+n");
      expect(readFileSync(join(dir, "plain/roundtrip/Back.bend"), "utf8")).toContain("law back_bump_1:");
      // Bend declares F32.show and has no definition to compare with.
      await expect(translate("shown", "def text(x: F32) -> String:\n  F32.show(x)")).rejects.toThrow("F32.show");
      expect(existsSync(join(dir, "shown"))).toBe(false);
    });
  });

  test("--read-back covers the functions of LAWS.bend", async () => {
    await withTempDir(async (dir) => {
      const write = (folder: string, name: string, source: string) => {
        mkdirSync(join(dir, folder), { recursive: true });
        writeFileSync(join(dir, folder, name), `import Base\n${source}`);
        return join(dir, folder, name);
      };
      write("src", "part.bend", "\ndef more(n: Nat) -> Nat:\n  1n+n\n");
      const kernel = write("src", "kernel.bend", "import ./part.bend as P\n\ndef two_more(n: Nat) -> Nat:\n  P.more(P.more(n))\n");
      const laws = write("laws", "LAWS.bend", "import ../src/kernel.bend as K\n\ndef add_two(n: Nat) -> Nat:\n  2n+n\n\n" +
        "law same:\n  for n: Nat\n  {K.two_more(n) == add_two(n) : Nat}\n");
      await runBend2Rattle({ compilerLock: COMPILER_LOCK, kernel, laws, out: join(dir, "out"), crateName: "tiny",
        allowUnprovedLaws: true, check: false, structural: true, readBack: true });
      expect(readFileSync(join(dir, "out/roundtrip/Back.bend"), "utf8")).toContain("{L.add_two(n) == ");
      const manifest = JSON.parse(readFileSync(join(dir, "out/bend2rattle.manifest.json"), "utf8"));
      expect(Object.keys(manifest.inputs).sort()).toEqual(["laws/LAWS.bend", "src/kernel.bend", "src/part.bend"]);
      expect(Object.keys(manifest.generated_files)).toContain("roundtrip/Back.bend");
    });
  });

  test("--laws-module keeps comments, order and meaning in one file", async () => {
    await withTempDir(async (dir) => {
      const write = (name: string, lines: string[]) => {
        writeFileSync(join(dir, name), lines.join("\n") + "\n");
        return join(dir, name);
      };
      const kernelPath = write("k.bend", ["import Base", "", "def pick(a: Bool, max: Bool) -> Bool:", "  Bool.and(a, max)"]);
      const lawsPath = write("LAWS.bend", ["# About pick.", "", "import Base", "import ./k.bend as K", "",
        "# Section.", "", "# Off means off.", "law off:", "  for max: Bool", "  {K.pick(False{}, max) == False{} : Bool}", "",
        "law on:", "  {Bool.not(K.pick(True{}, True{})) == False{} : Bool}"]);
      const proofPath = write("PROOF.bend", ["import Base", "import ./LAWS.bend as L", "", "def L.off(max):", "  {==}", "", "def L.on():", "  {==}"]);
      const bundle = await loadVerifiedBendBundle({ compilerLockPath: COMPILER_LOCK, kernelPath, lawsPath, proofPath });
      const ir = extractIrModule(bundle);
      const source = readFileSync(lawsPath, "utf8");
      const emitted = emitRattleCrate(bundle, ir, { crateName: "tiny", lawsSource: source });
      const text = (path: string) => emitted.files.find((f) => f.relPath === path)!.content;
      const laws = text("src/laws.rt");
      expect(laws).toContain([
        "// Section.", "", "// Off means off.", "#[total]", "pub fn off()", "    ensures {",
        // The frontend renames binders that clash with a target builtin.
        "        (k_max : Bool) →", "        pick false k_max ≡ false", "    }", "{}", "",
        "#[total]", "pub fn on()", "    ensures {", "        not (pick true true) ≡ false",
      ].join("\n"));
      expect(text("src/kernel.rt")).toContain("ensures def_eq");
      expect(text("src/kernel.rt")).not.toContain("ensures off");
      expect(text("src/lib.rt")).toContain("pub mod laws;");
      expect(emitted.manifest.laws.map((l) => [l.name, l.placement])).toEqual([["off", "laws_module"], ["on", "laws_module"]]);
      expect(() => emitRattleCrate(bundle, ir, { crateName: "tiny", lawsSource: source.replace("law on:", "law gone:") })).toThrow("gone");
    });
  });

  test("fails closed on unsupported Nat.div in runtime functions", async () => {
    await withTempDir(async (dir) => {
      const kPath = join(dir, "bad_div.bend");
      writeFileSync(
        kPath,
        [
          "import Base",
          "def halve(n: Nat) -> Nat:",
          "  Nat.div(n, 2n)",
        ].join("\n") + "\n",
      );
      const bundle = await loadVerifiedBendBundle({
        compilerLockPath: COMPILER_LOCK,
        kernelPath: kPath,
      });
      expect(() => extractIrModule(bundle)).toThrow(Bend2RattleUnsupportedError);
    });
  });

  test("fails closed on nonlocal/hub imports", async () => {
    await withTempDir(async (dir) => {
      const kPath = join(dir, "bad_import.bend");
      writeFileSync(
        kPath,
        [
          "import Base",
          "import 0xdeadbeef/foo.bend as F",
          "def id(x: Bool) -> Bool:",
          "  x",
        ].join("\n") + "\n",
      );
      await expect(
        loadVerifiedBendBundle({
          compilerLockPath: COMPILER_LOCK,
          kernelPath: kPath,
        }),
      ).rejects.toThrow(/Disallowed nonlocal\/hub\/foreign/i);
    });
  });

  test("default mode avoids all binder capture between laws, function params, and local binders", async () => {
    await withTempDir(async (dir) => {
      const emitDefault = async (tag: string, kernel: string, laws: string) => {
        const sub = join(dir, tag);
        mkdirSync(sub, { recursive: true });
        const kPath = join(sub, "kernel.bend");
        const lPath = join(sub, "LAWS.bend");
        writeFileSync(kPath, `import Base\n\n${kernel}\n`);
        writeFileSync(lPath, `import Base\nimport ./kernel.bend as K\n\n${laws}\n`);
        const bundle = await loadVerifiedBendBundle({
          compilerLockPath: COMPILER_LOCK,
          kernelPath: kPath,
          lawsPath: lPath,
          allowUnprovedLaws: true,
        });
        const ir = extractIrModule(bundle);
        const emitted = emitRattleCrate(bundle, ir, { crateName: `cap_${tag}` });
        return emitted.files.find((f) => f.relPath === "src/kernel.rt")!.content;
      };

      // Finding 04: extraQuantifier `a` must not capture function param `a` (bound to law var `b`).
      const rt04 = await emitDefault(
        "extra",
        "def f(a: Nat) -> Nat:\n  0n",
        "law lie:\n  for a: Nat\n  for b: Nat\n  for h: {Nat.is_eq(a, b) == False{} : Bool}\n  {K.f(b) == 999n : Nat}",
      );
      expect(rt04).not.toContain("((eqb (a) (a)) ≡ false)");
      expect(rt04).toContain("(a_2 : ℕ) → ((eqb (a_2) (a)) ≡ false) → (result ≡ 999)");

      // Relative 1: extraQuantifier `a` must not capture argEqualityPremises param `a`.
      const rtArgEq = await emitDefault(
        "argeq",
        "def f(a: Nat) -> Nat:\n  0n",
        "law const_arg:\n  for a: Nat\n  {K.f(0n) == a : Nat}",
      );
      expect(rtArgEq).not.toContain("(a : ℕ) → (a ≡ 0) → (result ≡ a)");
      expect(rtArgEq).toContain("(a_2 : ℕ) → (a ≡ 0) → (result ≡ a_2)");

      // Relative 2: duplicate law binder names in default mode must stay distinct.
      const rtDup = await emitDefault(
        "dup",
        "def f(x: Nat) -> Nat:\n  0n",
        "law dup_binder:\n  for x: Nat\n  for h: {x == 0n : Nat}\n  for x: Nat\n  {K.f(x) == 999n : Nat}",
      );
      expect(rtDup).not.toMatch(/ensures dup_binder \{ \(x ≡ 0\) → \(result ≡ 999\) \}/);
      expect(rtDup).toMatch(/ensures dup_binder \{ \(x_2 : ℕ\) → \(x_2 ≡ 0\) → \(result ≡ 999\)|ensures dup_binder \{ \(x_2 : ℕ\) → \(x_2 ≡ 0\) →/);

      // Relative 3: Let binder in law must not capture substituted function param `a`.
      const rtLet = await emitDefault(
        "letcap",
        "def h(x: Nat) -> Nat:\n  x\n\ndef f(a: Nat) -> Nat:\n  0n",
        "law let_cap:\n  for +b: Nat\n  {K.f(b) == (a : Nat = K.h(b); Nat.add(a, b)) : Nat}",
      );
      expect(rtLet).not.toContain("let a = ");
      expect(rtLet).toContain("(let a_2 = (specs.h (a)) in ((a_2) + (a)))");

      // Relative 4: Match wildcard binder (`opt_v`) in law must not capture substituted function param `opt_v`.
      const rtMatch = await emitDefault(
        "matchcap",
        "def h(x: Maybe<&2, Nat>) -> Maybe<&2, Nat>:\n  x\n\ndef f(opt_v: Nat) -> Nat:\n  0n",
        "law match_cap:\n  for +b: Nat\n  for x: Maybe<&2, Nat>\n  {K.f(b) == ({\\{None: 0n; _ => b} : Maybe<&2, Nat> -> Nat})(K.h(x)) : Nat}",
      );
      expect(rtMatch).not.toContain("Some opt_v ↦ opt_v");
      expect(rtMatch).toContain("Some opt_v_2 ↦ opt_v");

      // Relative 5: Call under a shadowing Let must not be replaced by `result`.
      const rtShadowCall = await emitDefault(
        "shadowcall",
        "def h(x: Nat) -> Nat:\n  x\n\ndef f(b: Nat) -> Nat:\n  b",
        "law shadow_call:\n  for +b: Nat\n  {K.f(b) == (b : Nat = K.h(1n); K.f(b)) : Nat}",
      );
      expect(rtShadowCall).not.toMatch(/result ≡ \(let b(?:_\d+)? = \(specs\.h \(1\)\) in result\)/);
      expect(rtShadowCall).toContain("specs.f (");

      // Relative 6: Executable witness params colliding after toSnakeIdent must stay distinct.
      const rtWitness = await emitDefault(
        "witness",
        "def g(x: Nat) -> Nat:\n  x",
        "law camel_clash:\n  for fooBar: Nat\n  for foo_bar: Nat\n  {K.g(K.g(fooBar)) == foo_bar : Nat}",
      );
      expect(rtWitness).not.toContain("(foo_bar: u64, foo_bar: u64)");
      expect(rtWitness).toContain("foo_bar: u64, foo_bar_2: u64");
      expect(rtWitness).toContain("(result ≡ foo_bar_2)");
    });
  });


  test("does not shadow user variables named s, v, or b2r_* in Rust output", async () => {
    await withTempDir(async (dir) => {
      const kPath = join(dir, "shadow.bend");
      writeFileSync(
        kPath,
        [
          "import Base",
          "def join_s(a: String, s: String) -> String:",
          "  String.append(a, s)",
          "def cons_v(v: Nat, xs: List<&1, Nat>) -> List<&1, Nat>:",
          "  v <> xs",
          "def cat_v(v: List<&1, Nat>, w: List<&1, Nat>) -> List<&1, Nat>:",
          "  List.append(&1, Nat, v, w)",
          "def keep_b2r(b2r_local0: Nat, b2r_s: Nat, rt_list_get_nat: Nat) -> Nat:",
          "  Nat.add(b2r_local0, Nat.add(b2r_s, rt_list_get_nat))",
        ].join("\n") + "\n",
      );
      const bundle = await loadVerifiedBendBundle({ compilerLockPath: COMPILER_LOCK, kernelPath: kPath });
      const ir = extractIrModule(bundle);
      const kernel = emitRattleCrate(bundle, ir, { crateName: "shadow" }).files.find((f) => f.relPath === "src/kernel.rt")!.content;
      expect(kernel).toContain("let mut b2r_s =");
      expect(kernel).toContain("b2r_s.push_str(String::from(s).as_str())");
      expect(kernel).toContain("let mut b2r_v = Vec::new();");
      expect(kernel).toContain("b2r_v.push(v);");
      expect(kernel).toContain("b2r_v.extend_from_slice(&(v));");
      expect(kernel).toContain("b_b2r_local0");
      expect(kernel).toContain("b_b2r_s");
      expect(kernel).toContain("b_rt_list_get_nat");
    });
  });

  test("rejects boot-mode user types that collide with Rust prelude or support code", async () => {
    await withTempDir(async (dir) => {
      const kPath = join(dir, "vec_boot.bend");
      writeFileSync(kPath, "import Base\ntype Vec is Data:\n  Vec{x: Nat}\ndef f(v: Vec) -> Nat:\n  match v:\n    case Vec{x}: x\n");
      const bundle = await loadVerifiedBendBundle({ compilerLockPath: COMPILER_LOCK, kernelPath: kPath });
      expect(() => extractIrModule(bundle)).toThrow("type name collides with Rust's prelude or support code");
    });
  });


  test("default mode compiles every accepted type and operation with valid specs and saturating Nat.sub", async () => {
    const cases: readonly (readonly [string, string])[] = [
      // Scalar, borrowed, container, and user ADT parameter/return types
      ["id_bool", "def id(x: Bool) -> Bool:\n  x"],
      ["id_nat", "def id(x: Nat) -> Nat:\n  x"],
      ["id_string", "def id(s: String) -> String:\n  s"],
      ["pick_string_two", "def pick(b: Bool, a: String, c: String) -> String:\n  Bool.pick(String, b, a, c)"],
      ["id_maybe_bool", "def id(x: Maybe<&2, Bool>) -> Maybe<&2, Bool>:\n  x"],
      ["id_maybe_nat", "def id(x: Maybe<&2, Nat>) -> Maybe<&2, Nat>:\n  x"],
      ["id_maybe_str", "def id(x: Maybe<&2, String>) -> Maybe<&2, String>:\n  x"],
      ["id_maybe_adt", "type A is Data:\n  A1{}\n  A2{}\ndef id(x: Maybe<&2, A>) -> Maybe<&2, A>:\n  x"],
      ["id_list_bool", "def id(xs: List<&2, Bool>) -> List<&2, Bool>:\n  xs"],
      ["id_list_nat", "def id(xs: List<&2, Nat>) -> List<&2, Nat>:\n  xs"],
      ["id_list_str", "def id(xs: List<&2, String>) -> List<&2, String>:\n  xs"],
      ["id_list_adt", "type A is Data:\n  A1{}\n  A2{}\ndef id(xs: List<&2, A>) -> List<&2, A>:\n  xs"],
      ["struct_adt", "type P is Data:\n  Mk{a: Nat, b: Bool}\ndef f(p: P) -> P:\n  match p:\n    case Mk{a, b}: Mk{Nat.add(a, 1n), Bool.not(b)}"],
      ["enum_adt", "type E is Data:\n  E0{}\n  E1{x: Nat}\ndef f(e: E) -> Nat:\n  match e:\n    case E0{}: 0n\n    case E1{x}: x"],
      // Literals, constructors, Bool/Nat/String/List primitives
      ["bool_prims", "def f(+a: Bool, +b: Bool) -> Bool:\n  Bool.or(Bool.and(a, b), Bool.not(a))"],
      ["nat_cmp_minmax", "def f(+a: Nat, +b: Nat) -> Bool:\n  Bool.and(Nat.is_eq(Nat.max(a, b), Nat.min(a, b)), Bool.and(Nat.is_lt(a, b), Bool.and(Nat.is_le(a, b), Bool.and(Nat.is_gt(a, b), Nat.is_ge(a, b)))))"],
      ["nat_add_sub_succ", "def f(+a: Nat, +b: Nat) -> Nat:\n  Nat.add(1n+a, Nat.sub(0n, b))"],
      ["nat_show", "def f(n: Nat) -> String:\n  Nat.show(n)"],
      ["str_prims", "def f(+a: String, +b: String) -> Bool:\n  Bool.and(String.eq(a, b), Bool.and(String.is_empty(a), String.starts_with(a, b)))"],
      ["str_append", "def f(a: String, b: String) -> String:\n  String.append(a, b)"],
      ["list_len_str", "def f(xs: List<&2, String>) -> Nat:\n  List.length(&2, String, xs)"],
      ["list_empty_str", "def f(xs: List<&2, String>) -> Bool:\n  List.is_empty(&2, String, xs)"],
      ["list_get_nat", "def f(xs: List<&2, Nat>, i: Nat) -> Maybe<&2, Nat>:\n  List.get(&2, Nat, xs, i)"],
      ["list_get_str", "def f(xs: List<&2, String>, i: Nat) -> Maybe<&2, String>:\n  List.get(&2, String, xs, i)"],
      ["list_head_str", "def f(xs: List<&2, String>) -> Maybe<&2, String>:\n  List.head(&2, String, xs)"],
      ["list_append_str", "def f(xs: List<&2, String>, ys: List<&2, String>) -> List<&2, String>:\n  List.append(&2, String, xs, ys)"],
      ["list_cons_str", "def f(s: String, xs: List<&2, String>) -> List<&2, String>:\n  s <> xs"],
      ["list_last_str", "def f(xs: List<&2, String>) -> Maybe<&2, String>:\n  List.last(&2, String, xs)"],
      ["list_contains_str", "def f(xs: List<&2, String>, s: String) -> Bool:\n  List.contains(String, String.eq, xs, s)"],
      ["maybe_some_str", "def f(s: String) -> Maybe<&2, String>:\n  Some{s}"],
      ["match_nat", "def f(n: Nat) -> Nat:\n  match n:\n    case 0n: 0n\n    case 1n+p: p"],
      ["match_maybe_str", "def f(m: Maybe<&2, String>) -> String:\n  match m:\n    case None{}: \"\"\n    case Some{s}: s"],
      ["match_list_str", "def f(xs: List<&2, String>) -> String:\n  match xs:\n    case []: \"\"\n    case h <> t: h"],
      // Snake-case collision edge cases
      ["dup_struct_fields", "type P is Data:\n  Mk{aB: Nat, a_b: Nat}\ndef get(p: P) -> Nat:\n  match p:\n    case Mk{aB, a_b}: Nat.add(aB, a_b)"],
      ["dup_enum_fields", "type E is Data:\n  Mk{aB: Nat, a_b: Nat}\n  Empty{}\ndef get(e: E) -> Nat:\n  match e:\n    case Mk{aB, a_b}: Nat.add(aB, a_b)\n    case Empty{}: 0n"],
      ["dup_lets_shadow", "def f(+x: Nat) -> Nat:\n  +aB = Nat.add(x, 1n)\n  +a_b = Nat.add(x, 2n)\n  Nat.add(aB, a_b)"],
    ];

    await withTempDir(async (dir) => {
      for (const [name, body] of cases) {
        const kPath = join(dir, `${name}.bend`);
        writeFileSync(kPath, `import Base\n\n${body}\n`);
        const bundle = await loadVerifiedBendBundle({ compilerLockPath: COMPILER_LOCK, kernelPath: kPath });
        const ir = extractIrModule(bundle);
        const emitted = emitRattleCrate(bundle, ir, { crateName: `d_${name}` });
        const kernel = emitted.files.find((f) => f.relPath === "src/kernel.rt")!.content;
        const specs = emitted.files.find((f) => f.relPath === "specs/Lib.antt")!.content;

        // Every specs.<ident> mentioned in src/kernel.rt must be defined in specs/Lib.antt.
        const defined = new Set<string>();
        for (const m of specs.matchAll(/^(?:abbrev|unfoldable|pub data)\s+(?:pub\s+)?([\w-]+)/gm)) defined.add(m[1]!);
        for (const m of specs.matchAll(/^\s+([A-Za-z_]\w*)\s*:/gm)) defined.add(m[1]!);
        const missing = [...kernel.matchAll(/\bspecs\.([\w-]+)/g)].map((m) => m[1]!).filter((s) => !defined.has(s));
        expect(missing, `${name} undefined specs`).toEqual([]);

        // Compile emitted Rust with rustc.
        const rs = join(dir, `${name}.rs`);
        const rlib = join(dir, `${name}.rlib`);
        writeFileSync(rs, plainRust(kernel));
        const built = Bun.spawnSync(["rustc", "--edition=2021", "--crate-type", "lib", rs, "-o", rlib], { stderr: "pipe" });
        expect(built.exitCode, `${name} rustc failed:\n${built.stderr.toString()}`).toBe(0);
      }

      // Runtime check: Nat.sub(0n, 1n) saturates to 0 and colliding let bindings stay distinct.
      const subRs = join(dir, "run_sub.rs");
      writeFileSync(
        subRs,
        readFileSync(join(dir, "nat_add_sub_succ.rs"), "utf8") +
          "\nfn main() { assert_eq!(f(0, 1), 1); assert_eq!(f(0, 99), 1); }\n",
      );
      expect(Bun.spawnSync(["rustc", "--edition=2021", subRs, "-o", join(dir, "run_sub")]).exitCode).toBe(0);
      expect(Bun.spawnSync([join(dir, "run_sub")]).exitCode).toBe(0);

      const letRs = join(dir, "run_let.rs");
      writeFileSync(
        letRs,
        readFileSync(join(dir, "dup_lets_shadow.rs"), "utf8") +
          "\nfn main() { assert_eq!(f(10), 23); }\n",
      );
      expect(Bun.spawnSync(["rustc", "--edition=2021", letRs, "-o", join(dir, "run_let")]).exitCode).toBe(0);
      expect(Bun.spawnSync([join(dir, "run_let")]).exitCode).toBe(0);
    });
  }, 60_000);

  test("default mode refuses owned String/List operations combined with List.last or List.contains", async () => {
    await withTempDir(async (dir) => {
      for (const [name, src] of [
        ["last_owned", "def f(xs: List<&2, String>) -> Maybe<&2, String>:\n  List.last(&2, String, xs)\ndef g(a: String, b: String) -> String:\n  String.append(a, b)"],
        ["contains_owned", "def f(xs: List<&2, String>, s: String) -> Bool:\n  List.contains(String, String.eq, xs, s)\ndef g(a: String, b: String) -> String:\n  String.append(a, b)"],
      ] as const) {
        const kPath = join(dir, `${name}.bend`);
        writeFileSync(kPath, `import Base\n\n${src}\n`);
        const bundle = await loadVerifiedBendBundle({ compilerLockPath: COMPILER_LOCK, kernelPath: kPath });
        expect(() => extractIrModule(bundle)).toThrow(/--structural/);
      }
    });
  });

  test("README front-page transfer example runs verbatim with --structural --read-back", async () => {
    const readme = readFileSync(join(REPO_ROOT, "README.md"), "utf8");
    const match = readme.match(/<!-- from examples\/transfer\/kernel\.bend -->\n```python\n([\s\S]*?)```/);
    expect(match).not.toBeNull();
    const snippet = match![1]!;
    expect(snippet).toContain("import Base");

    await withTempDir(async (dir) => {
      const kPath = join(dir, "transfer_copy.bend");
      const outDir = join(dir, "out");
      writeFileSync(kPath, snippet);
      const cli = join(REPO_ROOT, "src", "cli.ts");
      const res = Bun.spawnSync(
        ["bun", cli, "--structural", "--read-back", "--kernel", kPath, "--out", outDir],
        { cwd: REPO_ROOT, stdout: "pipe", stderr: "pipe" },
      );
      expect(res.exitCode, res.stderr.toString()).toBe(0);
      const out = res.stdout.toString();
      expect(out).toContain("ROUNDTRIP functions=2 equations=2 confirmed=2 core=2 reader=0 outside=0 unread=0");
      expect(out).toContain("Bend2Rattle EMITTED crate=transfer_copy");
    });
  }, 30_000);

  test("CLI help, crate-name defaults, actionable errors, mode checks, and clean --out", async () => {
    const cli = join(REPO_ROOT, "src", "cli.ts");
    const runCli = (args: string[]) =>
      Bun.spawnSync(["bun", cli, ...args], { cwd: REPO_ROOT, stdout: "pipe", stderr: "pipe" });

    // UX-1: bare CLI, -h, --help exit 0 with usage; positional arg gives guidance
    for (const args of [[], ["-h"], ["--help"]]) {
      const r = runCli(args);
      expect(r.exitCode, `args=${args.join(" ")}`).toBe(0);
      expect(r.stdout.toString()).toMatch(/^usage: b2r setup\b/);
      expect(r.stdout.toString()).toContain("alias bend2rattle");
    }
    expect(runCli(["-V"]).exitCode).toBe(0);
    const pos = runCli(["foo.bend"]);
    expect(pos.exitCode).toBe(1);
    expect(pos.stderr.toString()).toContain("--kernel FILE.bend --out DIR");
    expect(pos.stderr.toString()).toContain("b2r --help");

    await withTempDir(async (dir) => {
      const kTransfer = join(dir, "transfer.bend");
      writeFileSync(
        kTransfer,
        "import Base\ndef transfer(+a: Nat, +b: Nat) -> Nat & Nat:\n  (a, b)\n",
      );
      const kNoBase = join(dir, "no_base.bend");
      writeFileSync(kNoBase, "def id(x: Nat) -> Nat:\n  x\n");
      const kHello = join(dir, "my-hello.bend");
      writeFileSync(kHello, "import Base\ndef id(x: Nat) -> Nat:\n  x\n");
      const kLaws = join(dir, "laws.bend");
      writeFileSync(kLaws, "import Base\nimport ./my-hello.bend as K\nlaw id_id:\n  for x: Nat\n  {K.id(x) == x : Nat}\n");
      const kProof = join(dir, "proof.bend");
      writeFileSync(kProof, "import Base\nimport ./my-hello.bend as K\nimport ./laws.bend as L\ndef L.id_id(x):\n  {==}\n");

      // UX-2 & UX-3: missing import Base hints import Base; default mode hints --structural
      const rNoBase = runCli(["--structural", "--kernel", kNoBase, "--out", join(dir, "o_nb")]);
      expect(rNoBase.exitCode).toBe(1);
      expect(rNoBase.stderr.toString()).toContain('add "import Base"');

      const rDefault = runCli(["--kernel", kTransfer, "--out", join(dir, "o_def")]);
      expect(rDefault.exitCode).toBe(1);
      expect(rDefault.stderr.toString()).toContain("--structural");
      expect(rDefault.stderr.toString()).not.toContain("AST node 'App'");

      // UX-4: crate name defaults from --kernel (never press_gen); invalid name suggests a valid one
      const outDir = join(dir, "o_clean");
      const rDefCrate = runCli(["--structural", "--kernel", kHello, "--laws", kLaws, "--laws-module", "--allow-unproved-laws", "--out", outDir]);
      expect(rDefCrate.exitCode, rDefCrate.stderr.toString()).toBe(0);
      expect(rDefCrate.stdout.toString()).toContain("crate=my_hello");
      expect(rDefCrate.stdout.toString()).not.toContain("press_gen");
      expect(existsSync(join(outDir, "src", "laws.rt"))).toBe(true);

      const rBadCrate = runCli(["--structural", "--kernel", kHello, "--crate-name", "my-app", "--out", join(dir, "o_bad")]);
      expect(rBadCrate.exitCode).toBe(1);
      expect(rBadCrate.stderr.toString()).toContain("my_app");

      // UX-5: --closures/--dependent refuse --laws accurately (never blame --validate-scalars or silently ignore)
      for (const mode of ["--closures", "--dependent"]) {
        const rUnproved = runCli([mode, "--kernel", kHello, "--laws", kLaws, "--allow-unproved-laws", "--out", join(dir, "o_c1")]);
        expect(rUnproved.exitCode).toBe(1);
        expect(rUnproved.stderr.toString()).toContain("--structural --laws");
        expect(rUnproved.stderr.toString()).not.toContain("--validate-scalars");

        const rProved = runCli([mode, "--kernel", kHello, "--laws", kLaws, "--proof", kProof, "--out", join(dir, "o_c2")]);
        expect(rProved.exitCode).toBe(1);
        expect(rProved.stderr.toString()).toContain("--structural --laws");
      }

      // UX-6: re-emitting into outDir removes stale src/laws.rt while keeping unrelated user files
      writeFileSync(join(outDir, "notes.txt"), "keep me\n");
      const rReemit = runCli(["--structural", "--kernel", kHello, "--out", outDir]);
      expect(rReemit.exitCode, rReemit.stderr.toString()).toBe(0);
      expect(existsSync(join(outDir, "src", "laws.rt"))).toBe(false);
      expect(readFileSync(join(outDir, "notes.txt"), "utf8")).toBe("keep me\n");

      // UX-6 safety: a user's source file inside --out/src is preserved untouched
      const overlapDir = join(dir, "overlap");
      mkdirSync(join(overlapDir, "src"), { recursive: true });
      const innerKernel = join(overlapDir, "src", "k.bend");
      writeFileSync(innerKernel, "import Base\ndef id(x: Nat) -> Nat:\n  x\n");
      const rOverlap = runCli(["--structural", "--kernel", innerKernel, "--out", overlapDir]);
      expect(rOverlap.exitCode, rOverlap.stderr.toString()).toBe(0);
      expect(readFileSync(innerKernel, "utf8")).toBe("import Base\ndef id(x: Nat) -> Nat:\n  x\n");
    });
  }, 30_000);

  test("--out preserves user files, symlinks, and edited generated files; removes stale files and rolls back atomically", async () => {
    const cli = join(REPO_ROOT, "src", "cli.ts");
    const runCli = (args: string[]) =>
      Bun.spawnSync(["bun", cli, ...args], { cwd: REPO_ROOT, stdout: "pipe", stderr: "pipe" });

    await withTempDir(async (dir) => {
      const kPath = join(dir, "kernel.bend");
      writeFileSync(kPath, "import Base\ndef id(x: Nat) -> Nat:\n  x\n");
      const lPath = join(dir, "LAWS.bend");
      writeFileSync(lPath, "import Base\nimport ./kernel.bend as K\nlaw id_id:\n  for x: Nat\n  {K.id(x) == x : Nat}\n");

      // 1. User project files in --out/src and --out/proofs must survive intact.
      const mine = join(dir, "mine");
      mkdirSync(join(mine, "src"), { recursive: true });
      mkdirSync(join(mine, "proofs"), { recursive: true });
      const userMain = "fn main() { /* a week of my work */ }\n";
      const userProof = "my own proof\n";
      writeFileSync(join(mine, "src", "main.rs"), userMain);
      writeFileSync(join(mine, "proofs", "mine.txt"), userProof);

      // 2. A symlink in --out/src pointing elsewhere must never be removed or followed.
      const outside = join(dir, "outside");
      mkdirSync(outside, { recursive: true });
      const secretPath = join(outside, "secret.txt");
      writeFileSync(secretPath, "do not touch\n");
      const extraLink = join(mine, "src", "link.rs");
      linkFixture(secretPath, extraLink);

      const r1 = runCli(["--structural", "--kernel", kPath, "--laws", lPath, "--laws-module", "--allow-unproved-laws", "--crate-name", "t", "--out", mine]);
      expect(r1.exitCode, r1.stderr.toString()).toBe(0);
      expect(readFileSync(join(mine, "src", "main.rs"), "utf8")).toBe(userMain);
      expect(readFileSync(join(mine, "proofs", "mine.txt"), "utf8")).toBe(userProof);
      expect(lstatSync(extraLink).isSymbolicLink()).toBe(true);
      expect(readFileSync(secretPath, "utf8")).toBe("do not touch\n");
      expect(existsSync(join(mine, "src", "laws.rt"))).toBe(true);

      // 3. Re-running without --laws removes unmodified stale src/laws.rt while keeping user files and symlinks.
      const r2 = runCli(["--structural", "--kernel", kPath, "--crate-name", "t", "--out", mine]);
      expect(r2.exitCode, r2.stderr.toString()).toBe(0);
      expect(existsSync(join(mine, "src", "laws.rt"))).toBe(false);
      expect(readFileSync(join(mine, "src", "main.rs"), "utf8")).toBe(userMain);
      expect(readFileSync(join(mine, "proofs", "mine.txt"), "utf8")).toBe(userProof);
      expect(lstatSync(extraLink).isSymbolicLink()).toBe(true);
      expect(readFileSync(secretPath, "utf8")).toBe("do not touch\n");

      // 4. A modified stale file (src/laws.rt edited by user) stays and is named in output.
      expect(runCli(["--structural", "--kernel", kPath, "--laws", lPath, "--laws-module", "--allow-unproved-laws", "--crate-name", "t", "--out", mine]).exitCode).toBe(0);
      const editedLaws = readFileSync(join(mine, "src", "laws.rt"), "utf8") + "\n// user hand-written note\n";
      writeFileSync(join(mine, "src", "laws.rt"), editedLaws);
      const r3 = runCli(["--structural", "--kernel", kPath, "--crate-name", "t", "--out", mine]);
      expect(r3.exitCode, r3.stderr.toString()).toBe(0);
      expect(readFileSync(join(mine, "src", "laws.rt"), "utf8")).toBe(editedLaws);
      expect(r3.stdout.toString()).toContain("KEPT src/laws.rt");

      // 5. A modified target file (proofs/Lib.antt edited by user) refuses overwrite and leaves everything intact.
      const editedProof = readFileSync(join(mine, "proofs", "Lib.antt"), "utf8") + "\n-- user hand proof\n";
      writeFileSync(join(mine, "proofs", "Lib.antt"), editedProof);
      const r4 = runCli(["--structural", "--kernel", kPath, "--crate-name", "t2", "--out", mine]);
      expect(r4.exitCode).toBe(1);
      expect(r4.stderr.toString()).toContain("proofs/Lib.antt");
      expect(readFileSync(join(mine, "proofs", "Lib.antt"), "utf8")).toBe(editedProof);
      // BUILD.bazel must still be the old crate "t", not half-updated to "t2".
      expect(readFileSync(join(mine, "BUILD.bazel"), "utf8")).toContain('name = "t"');

      // 6. Symlink at target path or parent subdir is refused without touching target outside --out.
      const symOut = join(dir, "sym_out");
      mkdirSync(symOut, { recursive: true });
      linkFixture(secretPath, join(symOut, "src"), "dir");
      const rSymDir = runCli(["--structural", "--kernel", kPath, "--crate-name", "t", "--out", symOut]);
      expect(rSymDir.exitCode).toBe(1);
      expect(rSymDir.stderr.toString()).toContain("symlink");
      expect(rSymDir.stderr.toString()).toContain("through symlink at src.");
      expect(existsSync(join(outside, "kernel.rt"))).toBe(false);
      expect(readFileSync(secretPath, "utf8")).toBe("do not touch\n");

      // Symlink replacing a stale tracked file is never removed and outside target stays untouched.
      const symStale = join(dir, "sym_stale");
      expect(runCli(["--structural", "--kernel", kPath, "--laws", lPath, "--laws-module", "--allow-unproved-laws", "--crate-name", "t", "--out", symStale]).exitCode).toBe(0);
      rmSync(join(symStale, "src", "laws.rt"));
      linkFixture(secretPath, join(symStale, "src", "laws.rt"));
      const rSymStale = runCli(["--structural", "--kernel", kPath, "--crate-name", "t", "--out", symStale]);
      expect(rSymStale.exitCode, rSymStale.stderr.toString()).toBe(0);
      expect(lstatSync(join(symStale, "src", "laws.rt")).isSymbolicLink()).toBe(true);
      expect(readFileSync(secretPath, "utf8")).toBe("do not touch\n");
      expect(rSymStale.stdout.toString()).toContain("KEPT src/laws.rt");
      expect(rSymStale.stdout.toString()).toContain("symlink at src/laws.rt (not removed)");

      // 7. A 0.1.0 directory (manifest without generated_files) removes stale 0.1.0 src/laws.rt and keeps user files.
      const legacy = join(dir, "legacy010");
      expect(runCli(["--structural", "--kernel", kPath, "--laws", lPath, "--laws-module", "--allow-unproved-laws", "--crate-name", "t", "--out", legacy]).exitCode).toBe(0);
      const legacyManifest = JSON.parse(readFileSync(join(legacy, "bend2rattle.manifest.json"), "utf8")) as Record<string, unknown>;
      delete legacyManifest.generated_files;
      writeFileSync(join(legacy, "bend2rattle.manifest.json"), JSON.stringify(legacyManifest, null, 2) + "\n");
      writeFileSync(join(legacy, "src", "main.rs"), userMain);
      const rLegacy = runCli(["--structural", "--kernel", kPath, "--crate-name", "t", "--out", legacy]);
      expect(rLegacy.exitCode, rLegacy.stderr.toString()).toBe(0);
      expect(existsSync(join(legacy, "src", "laws.rt"))).toBe(false);
      expect(readFileSync(join(legacy, "src", "main.rs"), "utf8")).toBe(userMain);

      // 8. Mid-commit failure rolls back completely: old files restored, no half-written state or temp dirs left.
      const rbDir = join(dir, "rollback");
      expect(runCli(["--structural", "--kernel", kPath, "--laws", lPath, "--laws-module", "--allow-unproved-laws", "--crate-name", "old_c", "--out", rbDir]).exitCode).toBe(0);
      const oldBuild = readFileSync(join(rbDir, "BUILD.bazel"), "utf8");
      const oldKernel = readFileSync(join(rbDir, "src", "kernel.rt"), "utf8");
      const oldLaws = readFileSync(join(rbDir, "src", "laws.rt"), "utf8");
      const oldManifest = readFileSync(join(rbDir, "bend2rattle.manifest.json"), "utf8");
      const newFiles = [
        { relPath: "BUILD.bazel", content: oldBuild.replace("old_c", "new_c") },
        { relPath: "src/kernel.rt", content: oldKernel + "\n// v2\n" },
        { relPath: "src/extra_new.rt", content: "// brand new\n" },
        { relPath: "bend2rattle.manifest.json", content: oldManifest.replace("old_c", "new_c") },
      ];
      expect(() =>
        commitOutputFiles(rbDir, newFiles, [], {
          beforeSwap(rel) {
            if (rel === "src/extra_new.rt") throw new Error("simulated disk failure");
          },
        }),
      ).toThrow("simulated disk failure");
      expect(readFileSync(join(rbDir, "BUILD.bazel"), "utf8")).toBe(oldBuild);
      expect(readFileSync(join(rbDir, "src", "kernel.rt"), "utf8")).toBe(oldKernel);
      expect(readFileSync(join(rbDir, "src", "laws.rt"), "utf8")).toBe(oldLaws);
      expect(readFileSync(join(rbDir, "bend2rattle.manifest.json"), "utf8")).toBe(oldManifest);
      expect(existsSync(join(rbDir, "src", "extra_new.rt"))).toBe(false);
      expect(readdirSync(rbDir).filter((n) => n.startsWith(".bend2rattle-tmp-"))).toEqual([]);
    });
  }, 30_000);

  test("plainRust strips column-0 ghost blocks and multiline contract clauses", async () => {
    const sample = [
      "#![dialect(Rust)]",
      "ghost { use specs::*; };",
      "#[total]",
      "pub fn law_ok()",
      "    requires {",
      "        (x : ℕ) → x ≡ x",
      "    }",
      "    ensures nested {",
      "        { (x : ℕ) → x ≡ x }",
      "    }",
      "{",
      "    ghost {",
      "        let _ = 1;",
      "    };",
      "}",
      "",
    ].join("\n");
    const stripped = plainRust(sample);
    expect(stripped).not.toContain("ghost");
    expect(stripped).not.toContain("requires");
    expect(stripped).not.toContain("ensures");

    await withTempDir(async (dir) => {
      const rs = join(dir, "stripped.rs");
      const rlib = join(dir, "stripped.rlib");
      writeFileSync(rs, stripped);
      const built = Bun.spawnSync(["rustc", "--edition=2021", "--crate-type", "lib", rs, "-o", rlib], { stderr: "pipe" });
      expect(built.exitCode, built.stderr.toString()).toBe(0);
    });
  });
});
