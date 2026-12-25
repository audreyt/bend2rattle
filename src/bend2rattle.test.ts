import { describe, expect, test } from "bun:test";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { emitRattleCrate } from "./emit_rattle.ts";
import { Bend2RattleUnsupportedError, extractIrModule } from "./ir.ts";
import { loadVerifiedBendBundle } from "./loader.ts";
import { runBend2Rattle } from "./cli.ts";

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
    .finally(() => {
      rmSync(dir, { recursive: true, force: true });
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
});
