import { describe, expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { emitRattleCrate } from "./emit_rattle.ts";
import { extractIrModule } from "./ir.ts";
import { loadVerifiedBendBundle } from "./loader.ts";

const compilerLockPath = join(import.meta.dir, "../bend-compiler.lock.json");

async function translate(source: string, laws?: string, beside: Readonly<Record<string, string>> = {}, head = "import Base") {
  const dir = mkdtempSync(join(tmpdir(), "b2r-structural-"));
  try {
    const kernelPath = join(dir, "kernel.bend");
    const lawsPath = join(dir, "LAWS.bend");
    writeFileSync(kernelPath, `${head}\n\n${source}\n`);
    for (const [name, text] of Object.entries(beside)) writeFileSync(join(dir, name), text);
    if (laws) writeFileSync(lawsPath, `import Base\nimport ./kernel.bend as K\n\n${laws}\n`);
    const bundle = await loadVerifiedBendBundle({
      compilerLockPath, kernelPath, structural: true, ...(laws && { lawsPath, allowUnprovedLaws: true }),
    });
    const ir = extractIrModule(bundle, { structural: true });
    const { files, manifest } = emitRattleCrate(bundle, ir, { crateName: "tiny" });
    const content = (path: string) => files.find((f) => f.relPath === path)!.content;
    return { ir, manifest, content, kernel: content("src/kernel.rt"), specs: content("specs/Lib.antt"),
      module: () => emitRattleCrate(bundle, ir, { crateName: "tiny", lawsSource: laws }) };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

describe("structural mode", () => {
  test("makes one datatype and one function per choice of types", async () => {
    const { ir, kernel } = await translate(
      "def f(xs: List<Nat>) -> List<Nat>:\n  List.take(&1, Nat, xs, 2n)\n" +
      "def g(xs: List<Bool>) -> List<Bool>:\n  List.take(&1, Bool, xs, 2n)");
    expect(ir.adts.map((a) => a.shortName).sort()).toEqual(["ListBool", "ListNat"]);
    expect(ir.defs.map((d) => d.shortName).sort()).toEqual(["List.take.Bool", "List.take.Nat", "f", "g"]);
    expect(kernel).toContain("ConNat(u64, Box<ListNat>)");
  });

  test("translates an unused parametric function generically and leaves out an uncalled template", async () => {
    const same = "def same(-A: Type, x: A) -> A:\n  x";
    const twice = "def twice(~f: Nat -> Nat, x: Nat) -> Nat:\n  f(f(x))";
    const { ir } = await translate(`${same}\n${twice}\ndef probe(n: Nat) -> Nat:\n  n`);
    expect([ir.defs.map((d) => d.shortName).sort(), ir.uncalled]).toEqual([["probe", "same"], ["twice"]]);
    expect(ir.defByName.get("same")?.typeParams).toEqual(["A"]);
    await expect(translate(twice)).rejects.toThrow("nothing uses it at a type");
  });

  test("gives constructors the same names when laws are in a file of their own", async () => {
    const { ir } = await translate(
      "type Light is Data:\n  Red{}\n  Green{}\ndef next(l: Light) -> Light:\n  match l:\n    case Red{}:\n      Green{}\n    case Green{}:\n      Red{}",
      "law red_ends:\n  {K.next(K.Red{}) == K.Green{} : K.Light}");
    expect(ir.adtByName.get("Light")!.ctors.map((c) => c.shortName)).toEqual(["Red", "Green"]);
  });

  test("computes a shared argument once", async () => {
    const { kernel } = await translate(
      "def twice(-A: Data, +x: A, f: A -> A -> A) -> A:\n  f(x, x)\n" +
      "def slow(n: Nat) -> Nat:\n  Nat.add(n, 1n)\n" +
      "def probe(n: Nat) -> Nat:\n  twice(Nat, slow(n), a => b => Nat.add(a, b))");
    expect(kernel.slice(kernel.indexOf("pub fn probe")).split("slow(").length - 1).toBe(1);
  });

  test("records which parameter gets smaller", async () => {
    const { ir } = await translate("def probe(k: Nat, n: Nat) -> Nat:\n  match n:\n    case 0n:\n      k\n    case 1n+p:\n      1n+probe(k, p)");
    expect(ir.defByName.get("probe")).toMatchObject({ recursive: true, decreasing: 1 });
  });

  test("asks the caller for room before every addition", async () => {
    const { kernel } = await translate(
      "def next(n: Nat) -> Nat:\n  Nat.add(n, 1n)\n" +
      "def probe(n: Nat) -> Bool:\n  Nat.is_eq(next(n), 3n)\n" +
      "def same(n: Nat) -> Bool:\n  Nat.is_eq(n, 3n)");
    const required = [...kernel.matchAll(/pub fn (\w+).*\n +requires fits \{ specs\.(\w+)/g)].map((m) => [m[1], m[2]]);
    expect(required).toEqual([["next", "next_fits"], ["probe", "probe_fits"]]);
  });

  test("a closed recursive condition has an equation, not an evaluation", async () => {
    const { specs, kernel, content } = await translate(
      "def count(n: Nat) -> Nat:\n  match n:\n    case 0n: 0n\n    case 1n+p: 1n+count(p)\ndef probe() -> Nat:\n  count(512n)");
    expect(kernel).toContain("requires fits { specs.probe_fits");
    expect(specs).toContain("unfoldable pub count_fits");
    expect(specs).toContain("count_fits-step zero = refl");
    expect(specs).toMatch(/count_fits-step \(suc \w+\) = refl/);
    expect(content("proofs/Lib.antt")).toContain("specs.count_fits-step");
  });

  test("the proof of descent uses the child, not a let alias", async () => {
    const { specs } = await translate(
      "def probe(n: Nat) -> Nat:\n  match n:\n    case 0n: 0n\n    case 1n+p:\n      m = p\n      probe(m)");
    expect(specs).toMatch(/probe \(suc (\w+)\) = \(probe \(\1\)\)/);
  });

  test("gives numerals a type before eliminating or sharing them", async () => {
    const { specs, kernel } = await translate(
      "def pick(n: Nat) -> Nat -> Nat:\n  match n:\n    case 0n: x => x\n    case 1n+p: x => Nat.max(x, p)\n" +
      "def probe(x: Nat) -> Nat:\n  +n = {16777217n : Nat}\n  Nat.max(n, pick(1n)(Nat.max(x, n)))");
    expect(specs).toMatch(/let \w+ : \u2115 = 16777217 in/);
    expect(specs).toMatch(/let (\w+) : \u2115 = 1 in \(elim \1 /);
    expect(kernel).not.toContain(".clone()");
  });

  test("keeps the bits of an F32 literal, and Bend's answer for a number too large for a U32", async () => {
    const { ir, kernel } = await translate("def probe() -> F32:\n  1.5\ndef cut(x: F32) -> U32:\n  F32.to_u32(x)");
    expect(ir.defByName.get("probe")!.body).toEqual({ kind: "F32Lit", bits: 0x3fc00000 });
    expect(kernel).toMatch(/if x < .* \{ FloatCast::<u32>::cast\(x\) \} else \{ 0u32 \}/);
  });

  test("prints word cases at one depth and checks only the chosen sum", async () => {
    const { kernel, specs } = await translate(
      "def probe(x: U32, n: Nat) -> Nat:\n  match x:\n    case 1: 1n+n\n    case 2: 20n\n    case _: n");
    expect(kernel).toContain("    if x == 1 { n + 1u64 }\n    else if x == 2 { 20u64 }\n    else { n }");
    expect(kernel).not.toContain("u32_to_word");
    expect(specs).toContain("probe_fits x n = (cond (eqb x 1) ((ltb (((n) + (1))) (18446744073709551616)))\n  (true))");
  });

  test("keeps a word when the program uses its bit", async () => {
    const { kernel } = await translate("def probe(x: U32) -> Bool:\n  match x:\n    case U32{WCon{b, t}}: b");
    expect(kernel).toContain("u32_to_word(32u64, x)");
    expect(kernel).toContain("Word::WCon(");
  });

  test("a sparse Nat case returns the original number without rebuilding it", async () => {
    const { kernel } = await translate("def probe(n: Nat) -> Nat:\n  match n:\n    case 300n: 4097n\n    case k: k");
    expect(kernel).toContain("if n == 300 { 4097u64 }\n    else { n }");
    expect(kernel).not.toContain("requires fits");
  });

  test("one text definition serves a pattern and a result without shadowing names", async () => {
    const { kernel, specs } = await translate(
      'def lit_yes() -> String:\n  "no"\ndef probe(lit_yes_2: String) -> String:\n  match lit_yes_2:\n    case "yes": "yes"\n    case _: lit_yes()');
    expect(kernel.match(/^\/\/ "yes"$/gm)).toHaveLength(1);
    expect(kernel).toContain("fn lit_yes_3() -> Text");
    expect(kernel).toContain("if string_eq(lit_yes_2, lit_yes_3()) { lit_yes_3() }");
    expect(specs).toContain("pub lit_yes_3 : Text");
    expect(specs).toContain("(String_eq (lit_yes_2) (lit_yes_3)) (lit_yes_3)");
  });

  test("reads a long text once and bounds the depth of each definition", async () => {
    const { kernel } = await translate(`def probe() -> String:\n  "a\\n${"b".repeat(5998)}"`);
    const bodies = kernel.split("\n").filter((line) => line.startsWith("    Text::SCon"));
    const sizes = bodies.map((body) => body.split("Text::SCon").length - 1);
    expect(sizes.reduce((a, b) => a + b, 0)).toBe(6000);
    expect(Math.max(...sizes)).toBeLessThanOrEqual(24);
    expect(kernel).toContain('// "a\\n');
    expect(kernel).toContain("_part2()");
  });

  test("keeps the condition of a function apart from a function with that name", async () => {
    const { specs } = await translate(
      "def next(n: Nat) -> Nat:\n  Nat.add(n, 1n)\n" +
      "def next.fits(n: Nat) -> Bool:\n  Nat.is_eq(n, 3n)\n" +
      "def probe(n: Nat) -> Bool:\n  next.fits(next(n))");
    expect(specs).toContain("next_fits n = (eqb (n) (3))");
    expect(specs).toContain("probe n = (next_fits ((next (n))))");
    expect(specs).toContain("probe_fits n = (next_fits_here (n))");
  });

  test("uses one datatype for every length, and asks the caller for the right one", async () => {
    const { ir, kernel } = await translate("def probe(n: Nat, w: Word(n)) -> Word(n):\n  Word.inc(n, w)");
    expect(ir.adts.map((a) => [a.shortName, a.ctors.map((c) => c.shortName)])).toEqual([["Word", ["WNil", "WCon"]]]);
    expect(kernel).toContain("Word::WNil => unreachable!()");
    expect(kernel).toContain("requires fits { specs.probe_fits (n) (w) \u2261 true }");
  });

  test("drops an erased index from the signature", async () => {
    const { ir } = await translate("def probe(-n: Nat, w: Word(n), x: Nat) -> Nat:\n  x");
    expect(ir.defByName.get("probe")!.params.map((p) => p.type)).toEqual([{ kind: "Adt", name: "Word" }, { kind: "Nat" }]);
  });

  test("turns an IO program into steps that carry what they still need", async () => {
    const { ir, kernel } = await translate(
      "def probe(s: String, n: Nat) -> IO(Nat):\n  do IO<Nat>:\n    IO.print(s)\n    t : Nat <- IO.now()\n    IO.pure(Nat, Nat.max(t, n))");
    expect(ir.adtByName.get("StepNat")!.ctors.map((c) => c.fullName)).toEqual(["Emit", "Halt", "Exit", "IO.now", "IO.print"]);
    expect(ir.programs).toEqual([{ step: "StepNat", requests: [
      { ctor: "IONowNat", action: "IO.now", answer: { kind: "Nat" }, resume: "resume.AfterNatInNat" },
      { ctor: "IOPrintNat", action: "IO.print", answer: { kind: "Adt", name: "Unit" }, resume: "resume.AfterUnitInNat" },
    ] }]);
    expect(kernel).toContain("StepNat::IOPrintNat(s, AfterUnitInNat::AfterUnitInNat0(n))");
  });

  test("declares what a request needs before the program that makes it", async () => {
    const { ir } = await translate("def probe(s: String) -> IO(Unit):\n  IO.print(String.append(s, \"!\"))");
    expect(ir.defs.map((d) => d.shortName)).toEqual(["String.append", "probe", "resume.AfterUnitInUnit"]);
  });

  test("translates only what a program uses of another file", async () => {
    const { ir } = await translate("import ./more.bend as More\n\ndef probe(n: Nat) -> Nat:\n  More.f(n)", undefined, {
      "more.bend": "import Base\n\ndef f(n: Nat) -> Nat:\n  Nat.max(n, 2n)\ndef unused(-A: Data, x: A) -> A:\n  x\n",
    });
    expect(ir.defs.map((d) => [d.shortName, d.rustName])).toEqual([["more:f", "more_f"], ["probe", "probe"]]);
  });

  test("asks the host for an effect that is written in another language", async () => {
    const { ir } = await translate(
      "def Clock.after(ms: U32) -> IO(U32):\n  import \"./clock.c\"\n  import \"./clock.js\"\ndef probe(ms: U32) -> IO(U32):\n  Clock.after(ms)");
    expect(ir.programs).toEqual([{ step: "StepU32", requests: [
      { ctor: "ClockAfterU32", action: "Clock.after", answer: { kind: "U32" }, resume: "resume.AfterU32InU32" },
    ] }]);
  });

  test("asks the host to call a function from outside", async () => {
    const { ir } = await translate("def probe(f: Nat -> Nat, x: Nat) -> Nat:\n  Nat.max(f(x), 1n)");
    expect(ir.defByName.get("probe")!.returnType).toEqual({ kind: "Adt", name: "StepNat" });
    expect(ir.programs).toEqual([{ step: "StepNat", requests: [
      { ctor: "CallFnNatToNatNat", action: "FnNatToNat", answer: { kind: "Nat" }, resume: "resume.AfterNatInNat" },
    ] }]);
  });

  test("keeps just the captured value and applies a local function without a step", async () => {
    const { ir } = await translate(
      "type Wrap is Type:\n  Hold{f: Nat -> Nat}\ndef probe(x: Nat, y: Bool) -> Wrap:\n  Hold{Nat.add(x)}");
    expect(ir.adtByName.get("FnNatToNat")!.ctors.map((c) => c.fields.map((f) => f.name))).toEqual([["x"]]);
    expect(ir.defByName.get("apply.FnNatToNat")!.returnType).toEqual({ kind: "Nat" });
  });

  test("waits until application to ask for a captured callback", async () => {
    const { ir } = await translate(
      "type Wrap is Type:\n  Hold{f: Nat -> Nat}\ndef probe(f: Nat -> Nat) -> Wrap:\n  Hold{x => f(x)}");
    expect(ir.defByName.get("probe")!.returnType).toEqual({ kind: "Adt", name: "Wrap" });
    expect(ir.defByName.get("apply.FnNatToNat")).toMatchObject({ decreasing: 0, returnType: { kind: "Adt", name: "StepNat" } });
    expect(ir.programs?.flatMap((p) => p.requests.map((r) => r.action))).toEqual(["FnNatToNat"]);
  });

  test("refuses a recursive callback user with no descent", async () => {
    await expect(translate("@unsafe def probe(f: Nat -> Nat, x: Nat) -> Nat:\n  probe(f, x)"))
      .rejects.toThrow("no parameter or lexicographic order decreases");
  });

  test("keeps the source function and its namesake dispatcher apart", async () => {
    const { ir } = await translate(
      "type Wrap is Type:\n  Hold{f: Nat -> Nat}\ndef apply.FnNatToNat(x: Nat) -> Nat:\n  1n+x\n" +
      "def probe(b2r_arg0: Nat) -> Wrap:\n  Hold{x => apply.FnNatToNat(Nat.max(x, b2r_arg0))}");
    const apply = ir.adtByName.get("FnNatToNat")!.given!.apply!;
    expect(ir.defByName.get(apply)!.rustName).toBe("apply_fn_nat_to_nat_2");
    expect([...ir.defByName.get(apply)!.calls]).toEqual(["apply.FnNatToNat"]);
  });

  test("refuses a field that would need infinitely many closure layouts", async () => {
    await expect(translate(
      "type Cell<A: Type> is Type:\n  Cell{a: A}\ntype Chain<A: Type> is Type:\n  End{x: A}\n  More{t: Chain<Cell<A>>}\n" +
      "def probe(x: Chain<(Nat -> Nat)>) -> Nat:\n  0n")).rejects.toThrow("type argument A grows");
  });

  test("refuses a recursive call that doubles its type argument", async () => {
    await expect(translate(
      "type Dup<A: Data> is Data:\n  Dup{x: A, y: A}\n" +
      "def grow(-A: Data, n: Nat, +x: A) -> Nat:\n  match n:\n" +
      "    case 0n: 0n\n    case 1n+p: grow(Dup<A>, p, Dup{x, x})\n" +
      "def probe(n: Nat) -> Nat:\n  grow(U32, n, 0)")).rejects.toThrow("infinitely many specializations");
  });

  test("refuses a case for a NaN that the target does not have", async () => {
    const pattern = (bits: number) => `F32{${Array.from({ length: 32 }, (_, i) => (bits >>> i) & 1)
      .reduceRight((tail, b) => `WCon{${b ? "True" : "False"}{}, ${tail}}`, "WNil{}")}}`;
    const probe = (bits: number) => `def probe(x: F32) -> Nat:\n  match x:\n    case ${pattern(bits)}: 1n\n    case _: 0n`;
    await translate(probe(0x7fc00000));
    await expect(translate(probe(0x7fc00001))).rejects.toThrow("a case for the NaN 0x7fc00001");
  });

  test("goes back to the start for a last call and unwinds a stack for a pending sum", async () => {
    const loop = (last: string) => "def all(xs: List<String>) -> IO(Nat):\n  match xs:\n    case Nil{}:\n      IO.pure(Nat, 0n)\n    case x <> rest:\n" +
      `      do IO<Nat>:\n        IO.print(x)\n${last}\ndef probe(xs: List<String>) -> IO(Nat):\n  all(xs)`;
    const { ir } = await translate(loop("        all(rest)"));
    expect([...ir.defByName.get("resume.AfterUnitInNat")!.calls]).toEqual(["all"]);
    const { ir: count } = await translate(loop("        n : Nat <- all(rest)\n        IO.pure(Nat, 1n+n)"));
    expect(count.programs?.flatMap((p) => p.requests.map((r) => r.action))).toEqual(["IO.print"]);
    expect(count.defByName.get("resume.FramesNatInNat")).toMatchObject({ recursive: true, decreasing: 0 });
  });

  test("returns the answer to the host when a frame starts another descent", async () => {
    const { ir } = await translate(
      "type Tree is Data:\n  Tip{}\n  Node{l: Tree, r: Tree}\n" +
      "def probe(t: Tree) -> IO(Nat):\n  match t:\n    case Tip{}:\n      IO.pure(Nat, 1n)\n    case Node{l, r}:\n" +
      "      do IO<Nat>:\n        a : Nat <- probe(l)\n        b : Nat <- probe(r)\n        IO.pure(Nat, Nat.add(a, b))");
    expect(ir.programs).toEqual([{ step: "StepNat", requests: [
      { ctor: "ContinueNatInNat", action: "b2r.continue", answer: { kind: "Nat" }, resume: "resume.FramesNatInNat" },
    ] }]);
    expect(ir.recursiveGroups.filter((group) => group.length > 1)).toEqual([]);
  });

  test("keeps the definitions of a module without Base apart from Base's", async () => {
    const own = "type Nat is Data:\n  Zero{}\n  Succ{pred: Nat}\ndef Nat.add(a: Nat, b: Nat) -> Nat:\n  a\ndef probe(a: Nat, b: Nat) -> Nat:\n  Nat.add(a, b)";
    const { ir, specs } = await translate(own, undefined, {}, "");
    expect(ir.adts.map((a) => [a.shortName, a.ctors.map((c) => c.shortName)])).toEqual([["Nat", ["Zero", "Succ"]]]);
    expect(specs).toContain("Nat_add a b = a");
  });

  test("keeps a name that the target reserves out of the target", async () => {
    const { ir } = await translate("def probe(data: Nat, zero: Nat, unsafe: Nat) -> Nat:\n  zero");
    expect(ir.defByName.get("probe")!.params.map((p) => p.rustName)).toEqual(["b_data", "b_zero", "b_unsafe"]);
  });

  test("lets the function that takes the list apart stand for two that call each other", async () => {
    const { ir } = await translate(
      "@unsafe\ndef walk(xs: List<Nat>) -> Nat:\n  match xs:\n    case Nil{}:\n      0n\n    case x <> rest:\n      walk.at(x, rest)\n" +
      "@unsafe\ndef walk.at(x: Nat, rest: List<Nat>) -> Nat:\n  Nat.max(x, walk(rest))");
    expect(ir.defs.map((d) => [d.shortName, d.recursive, [...d.calls]])).toEqual([["walk", true, ["walk"]], ["walk.at", false, ["walk"]]]);
  });

  test("counts both nested calls when Ackermann decreases in argument order", async () => {
    const ackermann = "def probe(+m: Nat, n: Nat) -> Nat:\n  match m n:\n    case 0n n:\n      1n+n\n" +
      "    case 1n+p 0n:\n      probe(p, 1n)\n    case 1n+p 1n+q:\n      probe(p, probe(1n+p, q))";
    const { specs, content } = await translate(ackermann);
    expect(specs).toContain("probe (suc b2r_local0) (suc b2r_local1) = (probe (b2r_local0) ((probe ((suc b2r_local0)) (b2r_local1))))");
    const nested = specs.split("\n").find((line) => line.startsWith("probe-calls (suc b2r_local0) (suc"));
    expect(nested?.match(/probe-calls/g)).toHaveLength(3);
    expect(content("proofs/Invariants.antt")).toContain("kernel-probe-size m n = specs.probe-calls m n");
    expect(content("proofs/Lib.antt")).toContain("specs.probe-step, specs.probe_fits-step");
  });

  test("keeps one copy of what follows each of many checks", async () => {
    const { ir } = await translate("def note(b: Bool) -> IO(Unit):\n  Bool.pick(IO(Unit), b, IO.print(\"y\"), IO.print(\"n\"))\n" +
      `def probe(+b: Bool) -> IO(Unit):\n  do IO<Unit>:\n${"    u : Unit <- note(b)\n".repeat(20)}    IO.print("end")`);
    expect(ir.defs.filter((d) => d.shortName.startsWith("probe.then"))).toHaveLength(19);
  });

  test("copies only the handle when two uses share an array", async () => {
    const kept = "@unsafe\ndef probe(+a: Array<U32>) -> Array<U32> & Array<U32>:\n  (Array.set(U32, a, 0, 7), a)";
    const { kernel, specs } = await translate(kept);
    expect(kernel).toContain("pub fn probe(a: ArrayU32) -> PairArrayU32ArrayU32");
    expect(kernel).not.toContain("a.clone()");
    expect(specs).toContain("take_block_fits index NoCells = false");
  });

  test("refuses a self-call with no decrease, even with @unsafe", async () => {
    await expect(translate("@unsafe def probe(x: Nat) -> Nat:\n  probe(x)")).rejects.toThrow("no parameter or lexicographic order");
  });

  test("refuses a cycle that trades one argument for the other", async () => {
    const cycle = "@unsafe def probe(m: Nat, n: Nat) -> Nat:\n  match m n:\n    case 0n k:\n      k\n" +
      "    case 1n+p 0n:\n      probe(p, 1n)\n    case 1n+p 1n+q:\n      probe(2n+p, q)";
    await expect(translate(cycle)).rejects.toThrow("no parameter or lexicographic order");
  });

  test("invents no value of an empty type", async () => {
    const { ir, kernel } = await translate("def probe(m: Maybe<&2, Empty>) -> Nat:\n  match m:\n    case None{}:\n      7n\n    case Some{e}:\n      match e:");
    expect(ir.adtByName.get("Empty")!.empty).toBe(true);
    // Only the model, which contracts use, names the value that they give the type.
    expect(kernel.match(/EmptyNever/g)).toHaveLength(1);
    expect(kernel).toContain("ghost Empty = { λ never. specs.EmptyNever };");
    expect(kernel).toContain("=> match b2r_local0.never {},");
  });

  test("puts types that contain each other in one block, with boxes between them", async () => {
    const { ir, kernel } = await translate("type Rose is Data:\n  Rose{v: Nat, kids: List<&2, Rose>}\ndef probe(r: Rose) -> Nat:\n  match r:\n    case Rose{v, kids}:\n      v");
    expect([...ir.trees!.cycles.get("Rose")!].sort()).toEqual(["ListRose", "Rose"]);
    expect(kernel).toContain("    MkRose(u64, Box<ListRose>),");
    expect(kernel).toContain("    ConRose(Box<Rose>, Box<ListRose>),");
  });

  test("keeps calls in the shipped definitions separate from kernel calls", async () => {
    const { ir, kernel } = await translate("def F32.text.digits(n: Nat) -> Nat:\n  n\n" +
      "def probe(n: Nat) -> String:\n  F32.show(F32.from_nat(F32.text.digits(n)))");
    expect(ir.defByName.get("probe")!.calls.has("F32.text.digits")).toBe(true);
    expect(kernel).toContain("f32_text_digits(n)");
    expect(kernel).toContain("f32_text_digits_2(f32_text_mantissa(b)");
  });

  test("assigns target names in source order, not call order", async () => {
    const { manifest } = await translate("@unsafe\ndef Probe(n: Nat) -> Nat:\n  probe(n)\n@unsafe\ndef probe(n: Nat) -> Nat:\n  n");
    expect(manifest.runtime_defs.map((d) => [d.bend_name, d.rust_name, d.antt_name])).toEqual([
      ["probe", "probe_2", "probe"], ["Probe", "probe", "Probe"],
    ]);
  });

  test("states a law about specs/, where no call has a precondition", async () => {
    const { kernel } = await translate("def double(+n: Nat) -> Nat:\n  Nat.add(n, n)",
      "law twice:\n  for +n: Nat\n  {K.double(K.double(n)) == Nat.mul(4n, n) : Nat}");
    expect(kernel).toContain("pub fn law_twice()\n");
  });

  test("proves a law by cases on the argument that its functions take apart", async () => {
    const { content } = await translate(
      "def join(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:\n  match xs:\n    case Nil{}:\n      ys\n    case x <> rest:\n      x <> join(rest, ys)",
      "law nothing:\n  for +xs: List<&2, Nat>\n  {K.join(xs, Nil{}) == xs : List<&2, Nat>}\n\n" +
      "law back:\n  for +ys: List<&2, Nat>\n  for +xs: List<&2, Nat>\n  for same: {ys == Nil{} : List<&2, Nat>}\n  {K.join(xs, ys) == xs : List<&2, Nat>}");
    const proofs = content("proofs/Lib.antt");
    expect(proofs).toContain("law-nothing specs.NilNat = grind (default_tactic)\n");
    expect(proofs).toContain("law-nothing (specs.ConNat b2r_arg0 b2r_arg1) = grind (default_tactic, law-nothing b2r_arg1)\n");
    // The list that join takes apart comes first, and the law above can help.
    expect(proofs).toContain("law-back (specs.ConNat b2r_arg1 b2r_arg2) b2r_arg0 given = first_of (grind (default_tactic, law-back b2r_arg2), grind (default_tactic, law-back b2r_arg2, law-nothing))\n");
    expect(proofs).toContain("known = λ ys xs. law-back xs ys\n");
  });

  test("translates a function that only a law mentions", async () => {
    const { ir } = await translate("def two(n: Nat) -> List<&2, Nat>:\n  n <> n <> Nil{}".replace("(n", "(+n"),
      "law long:\n  for +n: Nat\n  {List.length(&2, Nat, K.two(n)) == 2n : Nat}");
    expect(ir.defs.map((d) => d.shortName)).toContain("List.length.Nat");
  });

  test("a law says what its conditions stand for", async () => {
    const many = (x: string, open = "(", name = "twice") => `${name}${open}`.repeat(7) + name + (open === "(" ? `(${x})` : ` ${x}`) + ")".repeat(7);
    const { ir, module } = await translate(
      "def next(n: Nat) -> Nat:\n  1n+n",
      "# Not a law.\ndef twice(n: Nat) -> Nat:\n  K.next(K.next(n))\n\ndef unused(n: Nat) -> Nat:\n  n\n\n" +
      "def Small(n: Nat) -> Type:\n  {Nat.is_lt(n, 10n) == True{} : Bool}\n\n" +
      "type Digit is Data:\n  Digit{value: Nat, -small: Small(value)}\n\n" +
      "def get(digit: Digit) -> Nat:\n  match digit:\n    case Digit{value, small}:\n      value\n\n" +
      "law named:\n  for n: Nat\n  for m: Nat\n  for small: Small(n) & Small(m)\n  Small(twice(n))\n\n" +
      "law apart:\n  for n: Nat\n  for other: {n != 0n : Nat} | {n == 1n : Nat}\n  {K.next(n) != n : Nat}\n\n" +
      "law inside:\n  for digit: Digit\n  {get(digit) == 3n : Nat}\n\n" +
      "law where_small:\n  for n: Nat where Small(n)\n  for m: Nat\n  {K.next(m) == m : Nat}\n\n" +
      "law pairs:\n  for p: &x: Nat -> &y: Nat -> {Nat.is_lt(x, y) == True{} : Bool}\n  {K.next(1n) == 2n : Nat}\n\n" +
      `law long:\n  for n: Nat\n  for m: Nat\n  for same: {${many("n")} == ${many("m")} : Nat}\n  {n == m : Nat}`);
    expect(ir.defs.map((d) => d.shortName)).toEqual(["next", "twice", "get"]);
    const laws = module().files.find((f) => f.relPath === "src/laws.rt")!.content;
    expect(laws).not.toContain("Not a law");
    for (const [name, ...lines] of [
      ["named", "(n m : ℕ) →", "ltb n 10 ≡ true →", "ltb m 10 ≡ true →", "ltb (twice n) 10 ≡ true"],
      ["apart", "(n : ℕ) →", "n ≢ 0 ⊎ n ≡ 1 →", "next n ≢ n"],
      ["inside", "(digit_value : ℕ) →", "ltb digit_value 10 ≡ true →", "get (MkDigit digit_value) ≡ 3"],
      ["where_small", "(n m : ℕ) →", "ltb n 10 ≡ true →", "next m ≡ m"],
      ["pairs", "(p p_2 : ℕ) →", "ltb p p_2 ≡ true →", "next 1 ≡ 2"],
      ["long", "(n m : ℕ) →", many("n", " ("), `≡ ${many("m", " (")} →`, "n ≡ m"],
    ]) expect(laws).toContain(`pub fn ${name}()\n    ensures {\n${lines.map((line) => `        ${line}\n`).join("")}    }`);
  });

  test("refuses a law that it cannot state", async () => {
    const law = (text: string) => translate("def next(n: Nat) -> Nat:\n  1n+n", text);
    await expect(law(
      "@unsafe def bad(n: Nat) -> Type:\n  match n:\n    case 0n: {0n == 0n : Nat}\n    case 1n+p: bad(1n+p)\n" +
      "law rec:\n  for n: Nat\n  for h: bad(n)\n  {n == n : Nat}",
    )).rejects.toThrow("condition h");
    await expect(law("law any:\n  for f: Nat -> Nat\n  for n: Nat\n  {f(n) == f(n) : Nat}")).rejects.toThrow("every value of");
  });

  test("refuses a law that would say less than in Bend, unless Bend has proved it", async () => {
    const law = (text: string, proof = "") => translate(`type Box is Data:
  Box{n: Nat, -secret: Bool}

type Point is Data:
  Point{x: F32}

def get(b: Box) -> Nat:
  match b:
    case Box{n, secret}:
      n

def turn(p: Point) -> Point:
  p

def apply(f: Nat -> Nat, n: Nat) -> Nat:
  f(n)

def use(n: Nat) -> Nat:
  apply(x => x, n)`, `law less:\n${text}\n${proof}`);
    await expect(law("  for f: Nat -> Nat\n  {K.apply(f, 0n) == 0n : Nat}")).rejects.toThrow("every value of");
    await expect(law("  for a: K.Box\n  for b: K.Box\n  for h: {K.get(a) == K.get(b) : Nat}\n  {a == b : K.Box}")).rejects.toThrow("the erased field secret");
    const point = "  for p: K.Point\n  {K.turn(p) == p : K.Point}";
    await expect(law(point)).rejects.toThrow("every NaN");
    await expect(law(point, "@unsafe def less(p):\n  less(p)")).rejects.toThrow("every NaN");
    expect((await law(point, "def less(p):\n  {==}")).manifest.laws).toHaveLength(1);
  });

  test("refuses a law that widens an indexed family, dependent type, or Ford-constrained binder", async () => {
    await expect(translate(
      "def add0(w: Word(8n)) -> Word(8n):\n  Word.add(8n, w, Word.zero(8n))",
      "law w8:\n  for w: Word(8n)\n  {K.add0(w) == w : Word(8n)}",
    )).rejects.toThrow("the indexed family Word");
    await expect(translate(
      "type Ty is Data:\n  TN{}\n  TB{}\ntype Expr<-t: Ty> is Data:\n  Num{n: Nat, eq: {TN{} == t : Ty}}\n  Bit{b: Bool, eq: {TB{} == t : Ty}}\ndef id(-t: Ty, e: Expr<t>) -> Expr<t>:\n  e",
      "law typed:\n  for -t: K.Ty\n  for e: K.Expr<t>\n  {K.id(t, e) == e : K.Expr<t>}",
    )).rejects.toThrow("the erased constraint on");
    await expect(translate(
      "def Ok(b: Bool) -> Type:\n  match b:\n    case True{}:\n      Unit\n    case False{}:\n      Empty\ndef keep(b: Bool) -> Bool:\n  b",
      "law dep:\n  for b: Bool\n  for m: K.Ok(b)\n  {K.keep(b) == True{} : Bool}",
    )).rejects.toThrow("the dependent type Ok");
  });

  test("a reusable binder still needs an index check for every dependent field", async () => {
    await expect(translate(
      `def Payload(b: Bool) -> Data:
  match b:
    case True{}: Nat
    case False{}: Bool
type Request is Data:
  Req{bits: Word(3n), code: U32, b: Bool, value: Payload(b)}
def keep(r: Request) -> Request: r`,
      "law keep_request:\n  for +r: K.Request\n  {K.keep(r) == r : K.Request}",
    )).rejects.toThrow("the dependent type Payload");
  });

  test("extracts inline propositional laws only when inlineLaws is requested, skipping unsupported ones", async () => {
    const dir = mkdtempSync(join(tmpdir(), "b2r-inline-laws-"));
    try {
      const kernelPath = join(dir, "kernel.bend");
      writeFileSync(
        kernelPath,
        "import Base\n\n" +
        "def inc(n: Nat) -> Nat:\n  Nat.add(1n, n)\n\n" +
        "law inc_zero:\n  {inc(0n) == 1n : Nat}\n\n" +
        "def inc_zero():\n  {==}\n\n" +
        "def keep8(w: Word(8n)) -> Word(8n):\n  w\n\n" +
        "law w8:\n  for w: Word(8n)\n  {keep8(w) == w : Word(8n)}\n\n" +
        "def w8(w):\n  {==}\n",
      );
      const bundle = await loadVerifiedBendBundle({ compilerLockPath, kernelPath, structural: true });
      const plain = extractIrModule(bundle, { structural: true });
      expect(plain.laws).toHaveLength(0);
      const withInline = extractIrModule(bundle, { structural: true, inlineLaws: true });
      expect(withInline.laws.map((l) => l.shortName)).toEqual(["inc_zero"]);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  test("names laws consistently in contracts, modules and proofs", async () => {
    const { manifest, module } = await translate("def id(n: Nat) -> Nat:\n  n",
      "law a.b:\n  for n: Nat\n  {K.id(n) == n : Nat}\n" +
      "law a_b:\n  for n: Nat\n  {K.id(n) == n : Nat}\n");
    expect(manifest.laws.map((l) => [l.name, l.clause_name])).toEqual([["a.b", "a_b"], ["a_b", "a_b_2"]]);
    const separate = module();
    expect(separate.manifest.laws.map((l) => l.rattle_fn)).toEqual(["laws::a_b", "laws::a_b_2"]);
    expect(separate.files.find((f) => f.relPath === "proofs/Lib.antt")!.content).toContain("needs.laws-a_b_2-returns-goal");
  });

  test("holds a value whose type depends on another in a type with every choice", async () => {
    const types = "def T(b: Bool) -> Data:\n  match b:\n    case True{}:\n      Nat\n    case False{}:\n      Bool\n";
    const { ir } = await translate(`${types}def probe(b: Bool) -> T(b):\n  match b:\n    case True{}:\n      1n\n    case False{}:\n      False{}`);
    expect(ir.adtByName.get("T")!.ctors.map((c) => [c.shortName, c.fields[0]!.type.kind])).toEqual([["TNat", "Nat"], ["TBool", "Bool"]]);
    const lists = types.replace("      Nat", "      List<&2, Nat>").replace("      Bool\n", "      List<&2, Bool>\n");
    const { specs } = await translate(`${lists}def probe(b: Bool) -> T(b):\n  match b:\n    case True{}:\n      []\n    case False{}:\n      []`);
    expect(specs).toContain("true \u21a6 (TListNat (NilNat)) | false \u21a6 (TListBool (NilBool))");
  });

  test("expands a named arrow without capturing the preceding argument", async () => {
    const { specs } = await translate("def Fn() -> Type:\n  Nat -> Nat\ndef probe(k: Nat) -> Fn():\n  x => Nat.sub(k, x)");
    expect(specs).toContain("probe k arg1 = ((k) - (arg1))");
  });

  test("returns a named callback from the host without calling it", async () => {
    const { specs } = await translate("def Fn() -> Type:\n  Nat -> Nat\ndef probe(f: Fn(), g: Fn(), b: Bool) -> Fn():\n  Bool.pick(Fn(), b, f, g)");
    expect(specs).toContain("probe f g b = (cond (b) (f) (g))");
  });

  test("counts only free variables in an erased function type", async () => {
    const call = (rhs: string) => "def keep(-A: Type, x: Nat) -> Nat:\n  x\ndef probe(+m: Nat) -> Nat:\n" +
      `  keep(@n:Nat -> {n == ${rhs} : Nat}, m)`;
    const { specs } = await translate(call("n"));
    expect(specs).toContain("probe m = (keep_Fn0 (m))");
    // This one has no name of its own, so the call is expanded.
    expect((await translate(call("m"))).specs).toContain("probe m = m");
  });

  test("keeps the result type of an empty match in an expanded let", async () => {
    const { specs } = await translate(
      "def absurd(f: Bool -> Bool, x: Empty) -> Bool:\n  match x:\n" +
      "def probe(x: Empty) -> Nat:\n  y = absurd(b => b, x)\n  Bool.pick(Nat, y, 1n, 2n)");
    expect(specs).toMatch(/let \w+ : Bool = \(elim .*EmptyNever \u21a6 false/);
  });

  test("keeps host handles and the actual values packed by the kernel apart", async () => {
    const { ir, specs } = await translate(
      "type Pack is Type:\n  Pack{-A: Type, x: A}\ndef probe(b: Bool, n: Nat) -> Pack:\n" +
      "  match b:\n    case True{}:\n      Pack{Nat, n}\n    case False{}:\n      Pack{Bool, True{}}");
    expect(ir.adtByName.get("Hidden")?.ctors.map((c) => c.shortName)).toEqual(["HiddenHandle", "HiddenNat", "HiddenBool"]);
    expect(specs).toContain("true \u21a6 (MkPack ((HiddenNat (n)))) | false \u21a6 (MkPack ((HiddenBool (true))))");
  });

  test("does not change the interface of a callback when hiding its argument type", async () => {
    await expect(translate("type Pack is Type:\n  Pack{-A: Type, f: A -> A}\ndef probe(f: Nat -> Nat) -> Pack:\n  Pack{Nat, f}"))
      .rejects.toThrow("cannot change its interface from FnNatToNat to FnHiddenToHidden");
  });

  test("reads branch types in the book that owns the constructors", async () => {
    const { specs } = await translate(
      "type Bit is Data:\n  On{}\n  Off{}\ntype Nat is Data:\n  Zero{}\ntype Bag<-A: Data> is Data:\n  Nil{}\n" +
      "def Pick(b: Bit) -> Data:\n  match b:\n    case On{}: Bag<Nat>\n    case Off{}: Bag<Bit>\n" +
      "def probe(b: Bit) -> Pick(b):\n  match b:\n    case On{}: Nil{}\n    case Off{}: Nil{}", undefined, {}, "");
    expect(specs).toContain("On \u21a6 (PickBagNat (NilNat)) | Off \u21a6 (PickBagBit (NilBit))");
  });

  test("uses an equality that identifies a hidden field type", async () => {
    const { ir } = await translate(
      "type Seal is Data:\n  Seal{-A: Data, x: A, e: {A == Nat : Type}}\n" +
      "def probe(s: Seal) -> Nat:\n  match s:\n    case Seal{A, x, e}:\n      %e : _\n      x");
    expect(ir.adtByName.get("Seal")?.ctors[0]?.fields.map((f) => f.type)).toEqual([{ kind: "Nat" }]);
  });

  test("requires a false precondition for a refutation, not a value of Empty", async () => {
    const { kernel, specs } = await translate(
      "def T(b: Bool) -> Type:\n  match b:\n    case True{}: Unit\n    case False{}: Empty\n" +
      "def clash(e: {True{} == False{} : Bool}) -> Empty:\n  %e : T(_)\n  Unit{}");
    expect(specs).toContain("clash_fits = false");
    expect(kernel).toContain("requires fits { specs.clash_fits \u2261 true }");
    expect(kernel).toContain("unreachable!()");
  });

  test("gives a foreign effect a kernel function that the host can apply", async () => {
    const { kernel } = await translate(
      "def ask(f: Nat -> Nat) -> IO(Nat):\n  import \"./ask.js\"\ndef step(n: Nat) -> Nat:\n  1n+n\n" +
      "def probe() -> IO(Nat):\n  ask(step)");
    expect(kernel).toContain("StepNat::AskNat(FnNatToNat::FnNatToNat1, ");
    expect(kernel).toContain("FnNatToNat::FnNatToNat1 => step(b2r_arg0)");
  });

  test("threads shared-array cells only into the taken branch of a literal match", async () => {
    const { kernel, specs } = await translate(
      "def update(a: Array<U32>, x: U32) -> Array<U32>:\n" +
      "  match x:\n    case 0: Array.set(U32, a, 0, 111)\n    case 1: Array.set(U32, a, 0, 222)\n    case _: a\n" +
      "def snd_u32(p: Array<U32> & U32) -> U32:\n  (_, v) = p\n  v\n" +
      "def run_fork(p: Array<U32> & Array<U32>, x: U32) -> U32:\n  (a1, a2) = p\n" +
      "  snd_u32(Array.get(U32, Array.join(U32, update(a1, x), a2), 0))\n" +
      "def probe(a: Array<U32>, x: U32) -> U32:\n  run_fork(Array.fork(U32, a), x)");
    const fnStart = kernel.indexOf("pub fn update_with_cells");
    const fnBody = kernel.slice(fnStart, kernel.indexOf("\n}\n", fnStart));
    expect(fnBody).toMatch(/if x == 0 \{\s*array_set_u32_with_cells\(a, 0u32, 111u32, cells\)/);
    expect(fnBody).toMatch(/else if x == 1 \{\s*array_set_u32_with_cells\(a, 0u32, 222u32, cells\)/);
    expect(fnBody).toMatch(/else \{\s*WithNat \{ value: a, cells: cells \}/);
    const specLine = specs.slice(specs.indexOf("update_with_cells a x cells ="), specs.indexOf("\n\n", specs.indexOf("update_with_cells a x cells =")));
    expect(specLine).toContain("(cond (eqb x 0) ((Array_set_U32_with_cells (a) (0) (111) (cells)))");
    expect(specLine).toContain("(cond (eqb x 1) ((Array_set_U32_with_cells (a) (0) (222) (cells)))");
  });

  test("binds zero-argument array producers and curried array arguments once", async () => {
    const { kernel } = await translate(
      "def fresh() -> Array<U32>:\n  Array.new(U32, 1n, 0)\n" +
      "def snd_u32(p: Array<U32> & U32, v: U32) -> U32:\n  (_, _) = p\n  v\n" +
      "def after_get(a1: Array<U32>, p: Array<U32> & U32) -> U32:\n  (a2, v) = p\n  snd_u32(Array.get(U32, Array.join(U32, a1, a2), 0), v)\n" +
      "def use_pair(p: Array<U32> & Array<U32>) -> U32:\n  (a1, a2) = p\n  after_get(Array.set(U32, a1, 0, 42), Array.get(U32, a2, 0))\n" +
      "@unsafe\ndef probe() -> U32:\n  +a = fresh()\n  use_pair((a, a))\n" +
      "@unsafe\ndef probe_leaf() -> U32:\n  +a = {ALeaf{0} : Array<U32>}\n  use_pair((a, a))\n" +
      "@unsafe\ndef mk_user() -> Array<U32> -> U32:\n  +a => use_pair((a, a))\n" +
      "@unsafe\ndef probe_curried() -> U32:\n  mk_user()(Array.new(U32, 1n, 0))");
    const bodyOf = (fn: string) => {
      const start = kernel.indexOf(`pub fn ${fn}`);
      return kernel.slice(start, kernel.indexOf("\n}\n", start));
    };
    expect(bodyOf("probe_with_cells").match(/fresh_with_cells\(/g)?.length).toBe(1);
    expect(bodyOf("probe_leaf_with_cells").match(/allocate\(/g)?.length).toBe(1);
    expect(bodyOf("probe_curried_with_cells").match(/array_new_u32_with_cells\(/g)?.length).toBe(1);
  });


  test("keeps public start and apply dispatchers alongside shared arrays", async () => {
    const ioCase = await translate(
      "def fork_fn(a: Array<U32>) -> Array<U32> & Array<U32>:\n  Array.fork(U32, a)\n" +
      "def spawn_fn(+s: String) -> IO(Nat):\n  do IO<Nat>:\n    IO.spawn(Nat, IO.pure(Nat, String.length(s)))\n    IO.pure(Nat, 1n)");
    const start = ioCase.ir.adtByName.get("IONat")!.given!.start!;
    expect(ioCase.ir.defByName.has(start)).toBe(true);
    expect(ioCase.kernel).toContain("pub fn start_ionat(");

    const applyCase = await translate(
      "def fork_fn(a: Array<U32>) -> Array<U32> & Array<U32>:\n  Array.fork(U32, a)\n" +
      "def mk(k: U32) -> Maybe<&1, Array<U32> -> Array<U32>>:\n  Some{a => Array.set(U32, a, 0, k)}\n" +
      "def call_it(f: Array<U32> -> Array<U32>, a: Array<U32>) -> Array<U32>:\n  f(a)");
    const apply = applyCase.ir.adtByName.get("FnArrayU32ToArrayU32")!.given!.apply!;
    expect(applyCase.ir.defByName.has(apply)).toBe(true);
    expect(applyCase.kernel).toContain("pub fn apply_fn_array_u32_to_array_u32(");
  });

  test("strips the internal runtime suffix from specialized helpers in the manifest", async () => {
    const { manifest } = await translate(
      "type MTree is Data:\n  MTNode{val: U32, kids: MForest}\n" +
      "type MForest is Data:\n  MFNil{}\n  MFCon{head: MTree, tail: MForest}\n" +
      "@unsafe\ndef mtree(t: MTree, +acc: U32) -> U32:\n  match t:\n    case MTNode{+v, ks}:\n      mfor(ks, U32.max(v, acc))\n" +
      "@unsafe\ndef mfor(f: MForest, +acc: U32) -> U32:\n  match f:\n    case MFNil{}: acc\n    case MFCon{h, ts}:\n      +a1 = mtree(h, acc)\n      mfor(ts, a1)");
    expect(manifest.runtime_defs.some((d) => d.bend_name.includes(" runtime"))).toBe(false);
  });

  test("explains why an @unsafe non-terminating function is refused and what to do", async () => {
    await expect(translate("@unsafe def loop(x: Nat) -> Nat:\n  loop(x)"))
      .rejects.toThrow("marked @unsafe in Bend");
    await expect(translate("@unsafe def boom() -> Empty:\n  boom()"))
      .rejects.toThrow("marked @unsafe in Bend");
  });

  test("splits a constructor-wrapped recursive call into mutual structural recursion", async () => {
    const { ir, specs, content } = await translate(
      "type Val is Data:\n  Num{n: Nat}\n  Arr{xs: List<&2, Val>}\n" +
      "def sum(v: Val, acc: Nat) -> Nat:\n  match v:\n    case Num{n}:\n      Nat.add(n, acc)\n" +
      "    case Arr{Nil{}}:\n      acc\n" +
      "    case Arr{Con{h, t}}:\n      sum(Arr{t}, sum(h, acc))");
    expect(ir.recursiveGroups.some((g) => g.length > 1)).toBe(true);
    expect(specs).toContain("mutual\n  pub sum_case_Arr");
    expect(content("proofs/Invariants.antt")).toContain("specs.b2r_size_Val");
    expect(content("proofs/Invariants.antt")).toContain("specs.b2r_size_ListVal");
  });

  test("skips a helper returning a conjunction of proofs", async () => {
    const { ir } = await translate(
      "def BD(b: Bool, A: Type, B: Type) -> Type:\n  match b:\n    case True{}: A\n    case False{}: B\n" +
      "def both(p: Bool, q: Bool, e: {True{} == Bool.and(p, q) : Bool}) -> {True{} == p : Bool} & {True{} == q : Bool}:\n" +
      "  match p:\n    case True{}: ({==}, e)\n    case False{}: %e : BD(_, Unit, {True{} == False{} : Bool} & {True{} == q : Bool}); Unit{}\n" +
      "def probe(p: Bool, q: Bool) -> Bool:\n  Bool.and(p, q)");
    expect(ir.defs.map((d) => d.shortName)).toEqual(["probe"]);
  });

  test("does not re-open an already-opened library call inside U32 or a closure", async () => {
    const helper = "import Base\ntype Box<-n: Nat> is Data:\n  Box{x: Nat}\n" +
      "def get(-n: Nat, b: Box<n>) -> Nat:\n  match b:\n    case Box{x}: x\n" +
      "def bits(-n: Nat, w: Word(n)) -> Word(n):\n  w\n" +
      "def apply(f: Box<1n> -> Nat, b: Box<1n>) -> Nat:\n  f(b)\n";
    const { ir } = await translate(
      "import ./helper.bend as H\n" +
      "def from_bits(w: Word(32n)) -> U32:\n  U32{H.bits(32n, w)}\n" +
      "def via_closure(b: H.Box<1n>, pick: Bool) -> Nat:\n" +
      "  f = Bool.pick(H.Box<1n> -> Nat, pick, x => H.get(1n, x), x => Nat.add(H.get(1n, x), 1n))\n" +
      "  H.apply(f, b)",
      undefined, { "helper.bend": helper });
    expect(ir.defs.map((d) => d.shortName)).toContain("from_bits");
    expect(ir.defs.map((d) => d.shortName)).toContain("via_closure");
  });

  test("converts same-ADT containers whose elements enter or leave a dependent union", async () => {
    const { ir, specs } = await translate(
      "type S is Data:\n  SNat{}\n  SOpt{s: S}\n" +
      "def M(s: S) -> Data:\n  match s:\n    case SNat{}: Nat\n    case SOpt{i}: Maybe<&2, M(i)>\n" +
      "def id_m(-A: Data, x: A) -> A:\n  x\n" +
      "def read(s: S) -> Maybe<&2, M(s)>:\n  match s:\n    case SNat{}: Some{1n}\n    case SOpt{i}: id_m(Maybe<&2, Maybe<&2, M(i)>>, Some{read(i)})");
    expect(ir.defs.map((d) => d.shortName)).toContain("read");
    expect(specs).toContain("pub read");
  });

  test("splits lexicographic constructor-wrapped recursion into mutual workers", async () => {
    const { ir, kernel, specs, content } = await translate(
      "type S is Data:\n  SNat{}\n  SWrap{s: S}\n  SList{e: S}\n" +
      "def M(s: S) -> Data:\n  match s:\n    case SNat{}: Nat\n    case SWrap{i}: M(i)\n    case SList{e}: List<&2, M(e)>\n" +
      "def enc(s: S, x: M(s)) -> Nat:\n  match s x:\n    case SNat{} n: n\n" +
      "    case SWrap{i} v: enc(i, v)\n" +
      "    case SList{e} Nil{}: 0n\n" +
      "    case SList{+e} Con{h, t}: Nat.add(enc(e, h), enc(SList{e}, t))");
    expect(ir.recursiveGroups.some((g) => g.length > 1)).toBe(true);
    expect(specs).toContain("enc-calls");
    expect(kernel).toContain("#[derive(Drop)]\n#[total]\npub enum S {");
    expect(kernel).toContain("impl Clone for S {\n    ghost { from Rattle.core.specs.Traits.Clone use always };\n    ghost is_clone = { λ it clone. clone ≡ it };\n    ghost exact = { always };");
    expect(kernel).toContain("S::SWrap(x0) => S::SWrap(Box::new(S::clone(x0))),");
    expect(kernel).toContain("S::SList(x0) => S::SList(Box::new(S::clone(x0))),");
    const inv = content("proofs/Invariants.antt");
    expect(inv).toContain("specs.enc-calls");
    expect(inv).toContain("kernel-impl-Clone-for-S-clone-size self = specs.b2r_size_S self.now");
    expect(inv).not.toContain("kernel-S-impl-Clone-clone-size");
  });

  test("emits exact Clone evidence and matching invariants for cloned lexicographic and non-recursive owned ADTs", async () => {
    // 1. Direct lexicographic recursion cloning a recursive enum (no constructor wrapping).
    const directLex = await translate(
      "type Tag is Data:\n  BaseTag{}\n  WrapTag{t: Tag}\n" +
      "def walk(+t: Tag, n: Nat) -> Nat:\n  match t n:\n    case BaseTag{} k: k\n" +
      "    case WrapTag{i} 0n: walk(i, 1n)\n" +
      "    case WrapTag{i} 1n+p: Nat.add(walk(i, 0n), walk(WrapTag{i}, p))");
    expect(directLex.kernel).toContain("#[derive(Drop)]\n#[total]\npub enum Tag {");
    expect(directLex.kernel).toContain("impl Clone for Tag {");
    expect(directLex.content("proofs/Invariants.antt")).toContain("kernel-impl-Clone-for-Tag-clone-size");
    expect(directLex.content("proofs/Invariants.antt")).not.toContain("kernel-Tag-impl-Clone-clone-size");

    // 2. Cloned non-recursive owned enum (local binding, not just parameter) + transitive owned field.
    const nonRecEnum = await translate(
      "type Holder is Data:\n  NoItems{}\n  HasItems{items: List<&2, Nat>}\n" +
      "def count(h: Holder) -> Nat:\n  match h:\n    case NoItems{}: 0n\n    case HasItems{xs}: List.length(&2, Nat, xs)\n" +
      "def probe(xs: List<&2, Nat>) -> Nat:\n  +h = {HasItems{xs} : Holder}\n  Nat.add(count(h), count(h))");
    expect(nonRecEnum.kernel).toContain("#[derive(Drop)]\npub enum Holder {");
    expect(nonRecEnum.kernel).toContain("impl Clone for Holder {");
    expect(nonRecEnum.kernel).toContain("impl Clone for ListNat {");
    expect(nonRecEnum.content("proofs/Invariants.antt")).toContain("kernel-impl-Clone-for-ListNat-clone-size");
    expect(nonRecEnum.content("proofs/Invariants.antt")).not.toContain("kernel-ListNat-impl-Clone-clone-size");

    // 3. Parametric generic ADT keeps derived Clone rather than claiming exact equality over arbitrary A: Clone.
    const generic = await translate(
      "type Boxed<-A: Data> is Data:\n  Boxed{val: A}\n" +
      "def dup(-A: Data, +b: Boxed<A>) -> Boxed<A> & Boxed<A>:\n  (b, b)");
    expect(generic.kernel).toContain("#[derive(Clone, Drop)]\npub struct Boxed<A> {");
    expect(generic.kernel).not.toContain("impl<A: Clone> Clone for Boxed<A>");
  });

  test("drops unused dispatcher aliases when building a nested closure", async () => {
    const { ir } = await translate(
      "def loop(n: Nat, r: Array<U32> & U32, k: Array<U32> -> U32 -> Array<U32> & U32) -> Array<U32> & U32:\n" +
      "  match n:\n    case 0n: (a, v) = r; k(a, v)\n    case 1n+p: loop(p, r, k)\n" +
      "def step(+n: Nat, a: Array<U32>, +i: U32) -> Array<U32> & U32:\n" +
      "  match n:\n    case 0n: (a, i)\n    case 1n+p:\n" +
      "      loop(p, Array.get(U32, a, i), b => +x =>\n" +
      "        loop(p, Array.get(U32, b, x), c => y => step(p, c, (x + y : U32))))");
    expect(ir.shared).toBeUndefined();
    expect(ir.defs.map((d) => d.shortName)).toContain("step");
  });

  test("joins branches before a recursive IO call without exponential expansion", async () => {
    const check = "def check(b: Bool) -> IO(Bool):\n  match b:\n    case True{}: IO.pure(Bool, True{})\n    case False{}: do IO<Bool>: IO.print(\"x\"); IO.pure(Bool, False{})\n";
    const steps = Array.from({ length: 14 }, () => "        _ : Bool <- check(b)").join("\n");
    const { ir } = await translate(
      `${check}def walk(n: Nat, +b: Bool) -> IO(Nat):\n  match n:\n    case 0n: IO.pure(Nat, 0n)\n    case 1n+p:\n      do IO<Nat>:\n${steps}\n        walk(p, b)`);
    expect(ir.defs.map((d) => d.shortName)).toContain("walk");
  });

  test("substitutes local let bindings in law statements", async () => {
    const { ir, specs, module } = await translate(
      "def bump(n: Nat) -> Nat:\n  1n+n",
      "law bump_let:\n  for +n: Nat\n  m = K.bump(n)\n  {K.bump(m) == 2n+n : Nat}");
    expect(ir.laws).toHaveLength(1);
    expect(module().files.find((f) => f.relPath === "src/laws.rt")?.content).toContain("bump (bump n)");
    expect(specs).toContain("pub bump");
  });

  test("states conjunction and existential laws in Rattle and AnTT", async () => {
    const { ir, module } = await translate(
      "def next(n: Nat) -> Nat:\n  1n+n",
      "law both:\n  for +n: Nat\n  {n == n : Nat} & {K.next(n) == 1n+n : Nat}\n" +
      "law some:\n  for +n: Nat\n  exs m: Nat\n  {K.next(n) == m : Nat} & {m == 1n+n : Nat}");
    expect(ir.laws).toHaveLength(2);
    const laws = module().files.find((f) => f.relPath === "src/laws.rt")!.content;
    expect(laws).toContain("n ≡ n × next n ≡ (n + 1)");
    expect(laws).toContain("(m : ℕ) × (next n ≡ m × m ≡ (n + 1))");
  });

  test("states quantified hypotheses and negated propositions in laws", async () => {
    const { ir, module } = await translate(
      "def next(n: Nat) -> Nat:\n  1n+n",
      "law qhyp:\n  for +n: Nat\n  for h: @m: Nat -> {Nat.add(m, n) == m : Nat}\n  {n == 0n : Nat}\n" +
      "law neg:\n  for +n: Nat\n  for h: ({n == 0n : Nat} -> Empty) -> Empty\n  {n == 0n : Nat}");
    expect(ir.laws).toHaveLength(2);
    const laws = module().files.find((f) => f.relPath === "src/laws.rt")!.content;
    expect(laws).toContain("((m : ℕ) → (m + n) ≡ m) →");
    expect(laws).toContain("(n ≢ 0 → ⊥) →");
  });

  test("translates parametric generic ADTs, functions, and universally quantified type laws", async () => {
    const { ir, specs, module } = await translate(
      "type Boxed<a, -A: Kind(a)> is Kind(a):\n  Boxed{items: List<a, A>}\n" +
      "def empty(a, -A: Kind(a)) -> Boxed<a, A>:\n  Boxed{Nil{}}\n" +
      "def push(a, -A: Kind(a), b: Boxed<a, A>, x: A) -> Boxed<a, A>:\n  match b:\n    case Boxed{xs}: Boxed{x <> xs}\n" +
      "def to_list(a, -A: Kind(a), b: Boxed<a, A>) -> List<a, A>:\n  match b:\n    case Boxed{xs}: List.append(a, A, xs, Nil{})",
      "law push_empty:\n  for -a: Quant\n  for -A: Kind(a)\n  for x: A\n  {K.to_list(a, A, K.push(a, A, K.empty(a, A), x)) == x <> Nil{} : List<a, A>}");
    expect(ir.adts.some((a) => a.shortName === "Boxed" && a.typeParams?.length === 1)).toBe(true);
    expect(ir.defs.some((d) => d.shortName === "push" && d.typeParams?.length === 1)).toBe(true);
    expect(ir.laws).toHaveLength(1);
    expect(ir.laws[0]!.typeParams).toEqual(["A"]);
    expect(specs).toContain("pub data Boxed (A : Type 0) : Type 0 where");
    expect(specs).toContain("push : (A : Type 0) →");
    const files = module().files;
    expect(files.find((f) => f.relPath === "src/laws.rt")!.content).toContain("(A : Type 0) →");
    expect(files.find((f) => f.relPath === "src/kernel.rt")!.content).toContain("pub struct Boxed<A>");
  });

  test("translates recursive Type-level predicates used in laws into AnTT specs", async () => {
    const { ir, specs, module } = await translate(
      "def sum(xs: List<&2, Nat>) -> Nat:\n  match xs:\n    case Nil{}: 0n\n    case Con{h, t}: Nat.add(h, sum(t))\n" +
      "def all_zero(xs: List<&2, Nat>) -> Type:\n  match xs:\n    case Nil{}: Unit\n    case Con{h, t}: {h == 0n : Nat} & all_zero(t)",
      "law sum_zero:\n  for xs: List<&2, Nat>\n  for ok: K.all_zero(xs)\n  {K.sum(xs) == 0n : Nat}\n" +
      "law nil_zero:\n  K.all_zero(Nil{})");
    expect(ir.predicates?.map((p) => p.shortName)).toContain("all_zero");
    expect(ir.laws).toHaveLength(2);
    expect(specs).toContain("unfoldable pub all_zero : ListNat → Type 0");
    expect(specs).toContain("Unit");
    const laws = module().files.find((f) => f.relPath === "src/laws.rt")!.content;
    expect(laws).toContain("all_zero xs →");
    expect(laws).toContain("all_zero NilNat");
  });

  test("gives actionable refusal messages for uncalled templates and unsupported higher-order or IO shapes", async () => {
    await expect(translate("def twice(~f: Nat -> Nat, x: Nat) -> Nat:\n  f(f(x))"))
      .rejects.toThrow("add a concrete wrapper calling it (for example twice(");
    await expect(translate("@unsafe def boom() -> Empty:\n  boom()"))
      .rejects.toThrow("add a decreasing parameter");
    await expect(translate(
      "def id_io(x: Nat) -> IO(Nat):\n  IO.pure(Nat, x)",
      "law io_eq:\n  for f: Nat -> IO(Nat)\n  for x: Nat\n  {f(x) == f(x) : IO(Nat)}\ndef io_eq(f, x):\n  {==}",
    )).rejects.toThrow("state the law on pure values");
    await expect(translate(
      "def use_fn(x: Nat) -> Nat:\n  x",
      "law ho:\n  for f: Nat -> Nat\n  {f(0n) == f(0n) : Nat}\ndef ho(f):\n  {==}",
    )).rejects.toThrow("instantiate the law at concrete functions");
  });

  test("does not eagerly open uncalled @unsafe or proof-taking generic helpers", async () => {
    const { ir } = await translate(
      "def from_empty(-A: Type, e: Empty) -> A:\n  Empty.absurd(A, e)\n" +
      "@unsafe\ndef join_arr(-A: Type, a: Array<A>, b: Array<A>) -> Array<A>:\n  Array.join(A, a, b)\n" +
      "def keep(n: Nat) -> Nat:\n  1n+n");
    expect(ir.defs.map((d) => d.shortName)).toEqual(["keep"]);
    expect(ir.uncalled).toEqual(["from_empty", "join_arr"]);
  });

  test("does not inline an already-opened recursive closure helper inside a closure body", async () => {
    const { ir } = await translate(
      "@unsafe def loop(n: Nat, f: Nat -> Nat) -> Nat:\n" +
      "  match n:\n    case 0n:\n      f(0n)\n    case 1n+p:\n      loop(p, x => loop(x, f))\n" +
      "def probe(n: Nat) -> Nat:\n  loop(n, x => x)");
    expect(ir.defs.map((d) => d.shortName).sort()).toEqual([
      "apply.FnNatToNat", "loop", "probe", "resume.AfterFnNatToNatInNat",
    ]);
  });

  test("keeps a proposition-returning helper callable when a runtime definition calls it", async () => {
    const { ir } = await translate(
      "def decide(n: Nat) -> Or(Unit, {n == 0n : Nat}):\n" +
      "  match n:\n    case 0n:\n      Inr{{==}}\n    case 1n+p:\n      Inl{Unit{}}\n" +
      "def pick(-n: Nat, r: Or(Unit, {n == 0n : Nat})) -> Nat:\n" +
      "  match r:\n    case Inl{_}: 1n\n    case Inr{_}: 0n\n" +
      "def probe(+n: Nat) -> Nat:\n" +
      "  pick(n, decide(n))");
    expect(ir.defs.map((d) => d.shortName).sort()).toEqual(["decide", "pick", "probe"]);
  });

  test("does not eagerly open uncalled generic helpers that match a local empty type or return a closure pair", async () => {
    const { ir } = await translate(
      "type Void is Data:\n" +
      "def absurd(-A: Type, +e: Void) -> A:\n  match e:\n" +
      "def mk_pair(-A: Type) -> Unit & (A -> A):\n  (Unit{}, x => x)\n" +
      "def swap(-A: Type, -B: Type, p: A & B) -> B & A:\n  (a, b) = p\n  (b, a)\n" +
      "def keep(n: Nat) -> Nat:\n  1n+n");
    expect(ir.defs.map((d) => d.shortName).sort()).toEqual(["keep", "swap"]);
    expect(ir.uncalled).toEqual(["absurd", "mk_pair"]);
  });

  test("inherits taken names without copying when specializing many generic calls", async () => {
    const defs = Array.from({ length: 300 }, (_, i) => `def f${i}(n: Nat) -> Nat:\n  id(Nat, n)`).join("\n");
    let largeCopies = 0;
    const orig = Set.prototype[Symbol.iterator];
    Set.prototype[Symbol.iterator] = function () {
      if (this.size >= 300) largeCopies++;
      return orig.call(this);
    };
    try {
      const { ir } = await translate(`def id(-A: Data, x: A) -> A:\n  x\n${defs}`);
      expect(ir.defs.length).toBe(301);
    } finally {
      Set.prototype[Symbol.iterator] = orig;
    }
    expect(largeCopies).toBeLessThan(20);
  });

  test("inlines non-recursive callback helpers inside polymorphic definitions even in closure mode", async () => {
    const { ir } = await translate(
      // Forces module-wide closures = true.
      "@unsafe def loop(n: Nat, k: Nat -> Nat) -> Nat:\n" +
      "  match n:\n    case 0n: k(0n)\n    case 1n+p: loop(p, x => k(1n+x))\n" +
      "def run(n: Nat) -> Nat:\n  loop(n, x => x)\n" +
      // Generic callback helper called from a polymorphic function.
      "def step_list(-A: Data, b: Bool, x: A, rest: Unit -> List<&2, A>) -> List<&2, A>:\n" +
      "  match b:\n    case True{}: [x]\n    case False{}: x <> rest(Unit{})\n" +
      "def copy(-A: Data, xs: List<&2, A>) -> List<&2, A>:\n" +
      "  match xs:\n    case Nil{}: []\n    case h <> t: step_list(A, False{}, h, u => copy(A, t))\n" +
      // Monomorphic callback helper called from a polymorphic function capturing generic `t`.
      "def step_nat(b: Bool, n: Nat, rest: Nat -> Nat) -> Nat:\n" +
      "  match b:\n    case True{}: n\n    case False{}: rest(1n+n)\n" +
      "def count(-A: Data, xs: List<&2, A>, n: Nat) -> Nat:\n" +
      "  match xs:\n    case Nil{}: n\n    case h <> t: step_nat(False{}, n, m => count(A, t, m))");
    const names = ir.defs.map((d) => d.shortName);
    expect(names).toContain("copy");
    expect(names).toContain("count");
    expect(names).not.toContain("step_list");
    expect(ir.defByName.get("copy")!.calls.has("step_list")).toBe(false);
    expect(ir.defByName.get("count")!.calls.has("step_nat")).toBe(false);
  });

  test("allocates law patterns even when constructors cover every default prefix", async () => {
    const { content } = await translate(
      "type Prefix is Data:\n  B2rArg{}\n  B2rPat{}\n  B2rLoc{}\n  B2rVal{}\n  B2rX{}\n" +
      "def keep(p: Prefix) -> Prefix:\n  p\n",
      "law preserves:\n  for p: K.Prefix\n  {K.keep(p) == p : K.Prefix}\n",
    );
    const eq = content("proofs/Lib.antt").split("\n").find((l) => l.startsWith("law-preserves ") && l.includes(" = "));
    expect(eq).toMatch(/^law-preserves b2r_[a-z0-9_]+ = grind \(default_tactic\)$/);
    expect(eq).not.toContain(" b2r_arg0 ");
  });

  test("uses safe fresh positional pattern binders on law equations without altering statements", async () => {
    const { content } = await translate(
      "type Approval is Data:\n  Pending{}\n  Approved{}\n" +
      "type Hostile is Data:\n  B2rArg0{}\n  Other{}\n" +
      "def stay(a: Approval, h: Hostile) -> Bool:\n  True{}\n",
      "law wait_like:\n  for approval: K.Approval\n  for hostile: K.Hostile\n  {K.stay(approval, hostile) == True{} : Bool}\n",
    );
    const proofs = content("proofs/Lib.antt");
    // Type signature preserves the source binder names and statement.
    expect(proofs).toContain(
      "law-wait_like : (approval : specs.Approval) → (hostile : specs.Hostile) → ((specs.stay (approval) (hostile)) ≡ true)\n",
    );
    // Equation LHS avoids both `approval` (near `Approved`) and `b2r_arg0` (near `B2rArg0`).
    const eqLine = proofs.split("\n").find((l) => l.startsWith("law-wait_like ") && l.includes(" = "));
    expect(eqLine).toBeDefined();
    expect(eqLine).not.toContain("approval");
    expect(eqLine).not.toContain("hostile");
    expect(eqLine).not.toContain("b2r_arg0");
    expect(eqLine).toMatch(/^law-wait_like b2r_[a-z0-9_]+ b2r_[a-z0-9_]+ = grind \(default_tactic\)$/);
  });
});
