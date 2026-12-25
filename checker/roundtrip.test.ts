import { expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { expr, parseExpr } from "./antt.ts";
import { compiler, Source } from "./book.ts";
import { roundtrip } from "./roundtrip.ts";

// Handwritten inputs keep the oracle independent of the forward translator.
const engine = await compiler();
const source = `import Base

def pick(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}: n
    case False{}: 0n
`;
const spec = `unfoldable pub pick : Bool → ℕ → ℕ
pick true n = n
pick false n = 0`;
const contract = `#[total]
pub fn pick(b: bool, n: u64) -> u64
    ensures def_eq { result ≡ specs.pick (b) (n) }
{
    if b { n } else { 0 }
}
`;
const row = (name: string) => ({ bend_name: name, antt_name: name, rust_name: name });
const link = row("pick");
const signature = (name: string, params: readonly (readonly [string, string])[], ret: string) => `#[total]
pub fn ${name}(${params.map(([x, t]) => `${x}: ${t}`).join(", ")}) -> ${ret}
    ensures def_eq { result ≡ specs.${name}${params.map(([x]) => ` (${x})`).join("")} }
{ todo!() }
`;

async function check(equations: string, kernel = source, rt = contract, links = [link], lawsSource?: string, statements: Record<string, string> = {}) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-rt-test-"));
  try {
    const path = join(dir, "input.bend");
    writeFileSync(path, kernel);
    for (const sub of ["src", "specs"]) mkdirSync(join(dir, sub));
    writeFileSync(join(dir, "src/kernel.rt"), rt);
    writeFileSync(join(dir, "specs/Lib.antt"), equations);
    writeFileSync(join(dir, "src/lib.rt"), "pub mod kernel;\npub mod laws;\n");
    writeFileSync(join(dir, "BUILD.bazel"), 'rattle_library(\n    name = "x",\n)\n');
    writeFileSync(join(dir, "src/laws.rt"), Object.entries(statements).map(([name, text]) => `#[total]\npub fn ${name}()\n    ensures {\n        ${text}\n    }\n{}\n`).join("\n"));
    const laws = Object.keys(statements).map((name) => ({ name, placement: "laws_module", rattle_fn: `laws::${name}` }));
    writeFileSync(join(dir, "bend2rattle.manifest.json"), JSON.stringify({ crate_name: "x", runtime_defs: links, laws }));
    const lawsPath = lawsSource && join(dir, "LAWS.bend");
    if (lawsPath) writeFileSync(lawsPath, lawsSource);
    const report = await roundtrip(engine, path, dir, { laws: lawsPath });
    const lawsCorePath = join(dir, "roundtrip/LawsCore.bend");
    const lawsCore = (() => { try { return readFileSync(lawsCorePath, "utf8"); } catch { return ""; } })();
    return { report, back: readFileSync(join(dir, "roundtrip/Back.bend"), "utf8"), lawsCore };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("checks both branches across line breaks", async () => {
  const { report, back } = await check(spec.replace("= n", "=\n  n"));
  expect(report).toEqual({ functions: 1, equations: 2, confirmed: 2, checkedBy: { pick: "reader" }, unread: [], outside: [] });
  expect(back).toContain("K.pick(False{}, n) == 0n");
});

test("reads the spec, not a copy of the source body", async () => {
  const { report } = await check(spec.replace("= 0", "= 9"));
  expect(report.confirmed).toBe(1);
  expect(report.unread[0]?.reason).toContain("Bend rejected back_pick_2");
});

for (const [problem, cases] of [
  ["missing case", spec.split("pick false")[0]],
  ["overlapping", `${spec}\npick false n = 0`],
] as const) {
  test(`rejects ${problem} even if the other equations hold`, async () => {
    const { report } = await check(cases ?? "");
    expect(report.unread[0]?.reason).toContain(problem);
  });
}

test("notices a definition omitted from both target and manifest", async () => {
  const { report } = await check(spec, source + "\ndef forgotten() -> Nat:\n  8n\n");
  expect(report.unread.map((p) => p.name)).toEqual(["K.forgotten"]);
  // Even if a function that is there mentions it.
  const mentioned = source.replace("True{}: n", "True{}:\n      asked = ask()\n      n").replace("def pick", "def ask() -> IO(Nat):\n  IO.pure(Nat, 8n)\n\ndef pick");
  expect((await check(spec, mentioned)).report.unread.map((p) => p.name)).toEqual(["K.ask"]);
});

test("checks the actual argument order in the contract", async () => {
  const { report } = await check(spec, source, contract.replace("(b) (n)", "(n) (b)"));
  expect(report.unread[0]?.reason).toContain("wrong contract arguments");
});

test("a definition cannot use a name of its caller", async () => {
  const { report } = await check(`abbrev pub lit_n : ℕ\nlit_n = n\n${spec.replace("true n = n", "true n = lit_n")}`);
  expect(report.unread[0]?.reason).toContain("unbound name n");
  const both = await check(`abbrev pub n : ℕ\nn = 0\n${spec}`);
  expect(both.report.unread[0]?.reason).toContain("n has two meanings");
});

test("a division needs its zero case", async () => {
  const { report } = await check("unfoldable pub pick : ℕ → ℕ → ℕ\npick b n = b / n",
    "import Base\n\ndef pick(b: Nat, n: Nat) -> Nat:\n  Nat.div(b, n)\n", contract.replace("bool", "u64"));
  expect(report.unread[0]?.reason).toContain("unsupported / at Nat");
});

test("an impossible case does not hide the one beside it", async () => {
  const kernel = `import Base

def keep(w: Word(2n), b: Bool) -> Word(2n):
  match b:
    case True{}: w
    case False{}: w

def low(w: Word(2n)) -> Bool:
  match w:
    case WCon{b, r}: b

def pick(b: Bool, w: Word(2n), n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p: low(keep(w, b))
`;
  const equations = (answer: string) => `pub data Word : Type 0 where
  WNil : Word
  WCon : Bool → Word → Word
abbrev pub keep : Word → Bool → Word
keep w true = w
keep w false = w
abbrev pub low : Word → Bool
low w = (elim w [ WNil ↦ false | WCon b r ↦ b ])
abbrev pub pick : Bool → Word → ℕ → Bool
pick b w zero = true
pick b w (suc p) = (elim (keep w b) [ WNil ↦ false | WCon c r ↦ ${answer} ])`;
  const wordRt = `pub enum Word { WNil, WCon(bool, Box<Word>) }
impl Model for Word { ghost Value = { specs.Word }; ghost WNil = { specs.WNil }; ghost WCon = { λ b r. specs.WCon b r }; }
`;
  const sigs: [string, [string, string][], string][] = [
    ["keep", [["w", "Word"], ["b", "bool"]], "Word"],
    ["low", [["w", "Word"]], "bool"],
    ["pick", [["b", "bool"], ["w", "Word"], ["n", "u64"]], "bool"],
  ];
  const rt = wordRt + sigs.map(([name, xs, ret]) => signature(name, xs, ret)).join("\n");
  const rows = sigs.map(([name]) => row(name));
  expect((await check(equations("c"), kernel, rt, rows)).report.unread).toEqual([]);
  expect((await check(equations("true"), kernel, rt, rows)).report.unread.map((p) => p.name)).toEqual(["back_pick_2"]);
});

test("a function of LAWS.bend has to say the same too", async () => {
  const laws = "import Base\nimport ./input.bend as K\n\ndef none(b: Bool) -> Nat:\n  K.pick(b, 0n)\n\nlaw open:\n  for b: Bool\n  {none(b) == 0n : Nat}\n";
  const rt = `${contract}\n${signature("none", [["b", "bool"]], "u64")}`;
  const read = (answer: number) => check(`${spec}\nabbrev pub none : Bool → ℕ\nnone b = pick b ${answer}`, source, rt, [link, row("none")], laws, { open: "(b : Bool) → specs.none b ≡ 0" });
  const { report, back } = await read(0);
  expect(report).toEqual({ functions: 2, equations: 3, confirmed: 3, laws: 1, checkedBy: { pick: "reader", none: "reader" }, lawsCheckedBy: { open: "core" }, unread: [], outside: [] });
  expect(back).toContain("{L.none(b) == K.pick(b, 0n) : Nat}");
  expect((await read(1)).report.unread.map((p) => p.name)).toEqual(["back_none_1"]);
});

const lawsFile = `import Base
import ./input.bend as K

def Small(n: Nat) -> Type:
  {Nat.is_lt(n, 10n) == True{} : Bool}

type Digit is Data:
  Digit{value: Nat, -small: Small(value)}

law named:
  for b: Bool
  for n: Nat
  for small: Small(n) & {n != 3n : Nat}
  {K.pick(b, n) == K.pick(True{}, n) : Nat}

law inside:
  for digit: Digit
  {digit == digit : Digit}

law computed:
  {K.pick(False{}, 3n) == 0n : Nat}
`;
const readLaws = (statements: Record<string, string>) =>
  check(`pub data Digit : Type 0 where\n  MkDigit : ℕ → Digit\n${spec}`, source, contract, [link], lawsFile, statements);
const named = "(b : Bool) → (n : ℕ) → ltb n 10 ≡ true → n ≢ 3 → specs.pick b n ≡ specs.pick true n";
const inside = "(v : ℕ) → ltb v 10 ≡ true → specs.MkDigit v ≡ specs.MkDigit v";
const computed = "specs.pick false 3 ≡ 0";

test("a law and its translation follow from each other", async () => {
  const { report, back, lawsCore } = await readLaws({ named, inside, computed });
  expect(report.unread).toEqual([]);
  expect(report.laws).toBe(3);
  expect(report.lawsCheckedBy).toEqual({ named: "core", computed: "core", inside: "reader" });
  // The pair of LAWS.bend in the one-tree core, and the fallback proof record.
  expect(lawsCore).toContain("Tuple{v2_a, v2_b}");
  expect(back).toContain("given(L.Digit{v, digit_small})");
});

test("notices any difference between a law and its translation", async () => {
  for (const [law, from, to] of [
    ["named", " → n ≢ 3", ""],
    ["named", "n ≢ 3 →", "n ≢ 3 → b ≡ true →"],
    ["named", "ltb n 10", "ltb n 11"],
    ["named", "ltb n", "leb n"],
    ["named", "n ≢ 3", "n ≡ 3"],
    ["named", "true → n ≢ 3", "true ⊎ n ≢ 3"],
    ["named", "≡ specs.pick true n", "≡ specs.pick false n"],
    ["named", "(b : Bool)", "(b : ℕ)"],
    ["named", "(b : Bool) →", "(b : Bool) → (c : Bool) →"],
    ["inside", " → ltb v 10 ≡ true", ""],
    // These are true too. Bend only has to compute them.
    ["computed", "false 3", "false 4"],
    ["computed", "specs.pick false 3", "0"],
  ] as const) {
    const right = { named, inside, computed };
    const wrong = right[law].replace(from, to);
    expect(wrong).not.toBe(right[law]);
    const { report } = await readLaws({ ...right, [law]: wrong });
    expect(report.unread.map((p) => p.name)).toEqual([`law ${law}`]);
    expect(report.laws).toBe(2);
  }
});

test("no law can be left out, or be about something else", async () => {
  expect((await readLaws({ named, computed })).report.unread.map((p) => p.name)).toEqual(["law inside"]);
  expect((await readLaws({ named, inside, computed, more: "true ≡ true" })).report.unread.map((p) => p.name)).toEqual(["law more"]);
  // Without `specs.` or an import, this could be a pick from elsewhere.
  expect((await readLaws({ named: named.replace("specs.", ""), inside, computed })).report.unread[0]!.reason).toContain("pick is not imported");
});

test("says so if a value is too large for Bend, in one law and in the whole file", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-rt-test-"));
  try {
    const kernel = join(dir, "input.bend"), back = join(dir, "Back.bend");
    writeFileSync(kernel, source);
    const read = new Source(engine, kernel);
    await read.load(back);
    const law = `law deep:
  for n: Nat
  {Nat.add(1000000n, n) == Nat.add(500000n, Nat.add(500000n, n)) : Nat}
def deep(n):
  {==}
`;
    writeFileSync(back, [...read.imports, "", law].join("\n"));
    expect(() => read.tryLaw(law)).toThrow("too large for Bend");
    await expect(read.checkFile(back)).rejects.toThrow("too large for Bend");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

// The translator writes none of these, and the reader could take each for the right spec.
const limited = (guard: string) => `${spec}\nabbrev pub pick_fits : Bool → ℕ → Bool\npick_fits b n = ${guard}`;
const requires = (guard: string) => contract.replace("ensures", `requires fits { ${guard} ≡ true }\n    ensures`);
for (const [what, reason, equations, rt] of [
  ["an import under another name", 'cannot read "from Prim', `from Prim.Native.Nat use ◌*◌ as ◌+◌\n${spec}`],
  ["a definition that is not public", 'cannot read "abbrev min', `abbrev min : ℕ → ℕ → ℕ\nmin a b = a\n${spec}`],
  ["a new meaning for an import", "duplicate declaration min", `abbrev pub min : ℕ → ℕ → ℕ\nmin a b = a\n${spec}`],
  ["a comment", "a comment or a brace", spec.replace("= n", "= {- 0 -} n")],
  ["an operator inside a name", "expected a name", spec.replace("= n", "= n+0")],
  ["a let that takes what follows", "a let without parentheses", spec.replace("= n", "= (2 * let x = n in x + 1)")],
  ["a second meaning for a name", "n has two meanings", spec.replace("= n", "= (let x = n in (let n = 1 in x))")],
  ["a contract in a block comment", "a block comment", spec, `/* ${contract} */`],
  ["a function that may not end", "cannot read", spec, contract.replace("#[total]\n", "")],
  ["a condition that never holds", "cannot read the contract", spec, requires("false")],
  ["a guard that never holds", "rules out a case that can happen", limited("false"), requires("specs.pick_fits (b) (n)")],
  ["a guard with a smaller limit", "asks for more than the function needs", limited("ltb n 10"), requires("specs.pick_fits (b) (n)")],
] as const) {
  test(`refuses ${what}`, async () => {
    const { report } = await check(equations, source, rt ?? contract);
    expect(report.unread[0]?.reason).toContain(reason);
  });
}

test("a guard can rule out an input that no value has", async () => {
  const kernel = `import Base

def pick(e: Empty, b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: Empty.absurd(Nat, e)
`;
  const equations = `pub data Empty : Type 0 where
  EmptyNever : Empty
unfoldable pub pick : Empty → Bool → ℕ
pick e b = (elim b [ true ↦ 1 | false ↦ 0 ])
abbrev pub pick_fits : Empty → Bool → Bool
pick_fits e b = (elim b [ true ↦ true | false ↦ false ])`;
  const emptyRt = `pub struct Empty { pub never: Infallible }
impl Model for Empty { ghost Value = { specs.Empty }; ghost Empty = { λ never. specs.EmptyNever }; }
`;
  const rt = emptyRt + signature("pick", [["e", "Empty"], ["b", "bool"]], "u64").replace("ensures", "requires fits { specs.pick_fits (e) (b) ≡ true }\n    ensures");
  expect((await check(equations, kernel, rt)).report).toMatchObject({ confirmed: 2, unread: [] });
});

test("a function of the kernel cannot be a guard", async () => {
  const kernel = `${source}\ndef pick_fits(b: Bool, n: Nat) -> Bool:\n  False{}\n`;
  const rt = `${requires("specs.pick_fits (b) (n)")}\n${signature("pick_fits", [["b", "bool"], ["n", "u64"]], "bool")}`;
  const { report } = await check(limited("false"), kernel, rt, [link, row("pick_fits")]);
  expect(report.unread).toEqual([{ name: "pick_fits", reason: "it is a function, and no guard" }]);
});

test("says so if Rattle's law is about less than the one in LAWS.bend", async () => {
  const kernel = `import Base

type Box is Data:
  Box{n: Nat, -secret: Bool}

def get(b: Box) -> Nat:
  match b:
    case Box{n, secret}: n
`;
  const laws = "import Base\nimport ./input.bend as K\n\nlaw same:\n  for a: K.Box\n  for b: K.Box\n  for h: {K.get(a) == K.get(b) : Nat}\n  {a == b : K.Box}\n";
  const boxRt = `pub struct Box { pub n: u64 }
impl Model for Box { ghost Value = { specs.Box }; ghost Box = { λ n. specs.MkBox n }; }
`;
  const { report } = await check("pub data Box : Type 0 where\n  MkBox : ℕ → Box\nunfoldable pub get : Box → ℕ\nget (MkBox n) = n", kernel, boxRt + signature("get", [["b", "Box"]], "u64"), [row("get")],
    laws, { same: "(a b : specs.Box) → specs.get a ≡ specs.get b → a ≡ b" });
  expect(report).toMatchObject({ confirmed: 1, laws: 0, unread: [], outside: [{ name: "law same", reason: "Rattle does not have secret, which is a part of K.Box" }] });
});

test("operators group as in AnTT", () => {
  for (const [text, grouped] of [["8 - 4 - 2", "(8 - 4) - 2"], ["2 ^ 3 ^ n", "2 ^ (3 ^ n)"], ["a + b * c", "a + (b * c)"], ["a % b * c", "(a % b) * c"]] as const) {
    expect(parseExpr(text)).toEqual(parseExpr(grouped));
  }
});

test("a typed let keeps the condition and both arms", () => {
  expect(parseExpr("let n : ℕ = x + 1 in cond (eqb n 2) n 0")).toEqual(
    expr("let", expr("n"), expr("+", expr("x"), expr("1")),
      expr("cond", expr("eqb", expr("n"), expr("2")), expr("n"), expr("0"))));
  expect(() => parseExpr("(elim x [ true ↦ 1 ]) )")).toThrow();
});

test("the manifest cannot hide or redirect a contract", async () => {
  for (const hints of [[], [{ ...link, bend_name: "other" }]]) {
    const r = (await check(spec, source, contract, hints)).report;
    expect(r.confirmed).toBe(0);
    expect(r.unread.length).not.toBe(0);
  }
});

test("reports outside when F32 bits cross to/from Word, while keeping pure F32 re-wraps", async () => {
  const { emitRattleCrate } = await import("../src/emit_rattle.ts");
  const { extractIrModule } = await import("../src/ir.ts");
  const { loadVerifiedBendBundle } = await import("../src/loader.ts");
  const lock = join(import.meta.dir, "..", "bend-compiler.lock.json");

  const runEndToEnd = async (kernelText: string, lawsText?: string) => {
    const dir = mkdtempSync(join(tmpdir(), "b2r-nan-01-"));
    try {
      const kernelPath = join(dir, "kernel.bend");
      writeFileSync(kernelPath, kernelText);
      const lawsPath = lawsText ? join(dir, "LAWS.bend") : undefined;
      if (lawsPath && lawsText) writeFileSync(lawsPath, lawsText);
      const bundle = await loadVerifiedBendBundle({
        compilerLockPath: lock,
        kernelPath,
        lawsPath,
        allowUnprovedLaws: Boolean(lawsPath),
        structural: true,
      });
      const ir = extractIrModule(bundle, { structural: true });
      const out = join(dir, "crate");
      const emitted = emitRattleCrate(bundle, ir, { crateName: "nan_test", lawsSource: lawsText });
      for (const f of emitted.files) {
        const target = join(out, f.relPath);
        mkdirSync(join(target, ".."), { recursive: true });
        writeFileSync(target, f.content);
      }
      return await roundtrip(engine, kernelPath, out, { laws: lawsPath, proved: false });
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  };

  // Finding 01: of_bits + to_bits + false law over Bool.
  const f01 = await runEndToEnd(
    `import Base

def of_bits(x: U32) -> F32:
  match x:
    case U32{w}:
      F32{w}

def to_bits(f: F32) -> U32:
  match f:
    case F32{w}:
      U32{w}

def is_wrong() -> Bool:
  U32.is_eq(to_bits(of_bits(2143289345)), 2143289344)
`,
    `import Base
import ./kernel.bend as K

law false_in_bend_true_in_rattle:
  {K.is_wrong() == True{} : Bool}
`,
  );
  expect(f01.unread).toEqual([]);
  expect(f01.laws).toBe(0);
  expect(f01.outside.map((p) => p.name)).toContain("back_of_bits_1");
  expect(f01.outside.map((p) => p.name)).toContain("back_to_bits_1");
  expect(f01.outside.map((p) => p.name)).toContain("law false_in_bend_true_in_rattle");

  // Relative: unpacking F32 bits directly to inspect a bit, or packing U32 bits into F32 alone.
  const onlyOf = await runEndToEnd("import Base\n\ndef of_bits(x: U32) -> F32:\n  match x:\n    case U32{w}:\n      F32{w}\n");
  expect(onlyOf.unread).toEqual([]);
  expect(onlyOf.outside.map((p) => p.name)).toContain("back_of_bits_1");

  const bitMatch = await runEndToEnd("import Base\n\ndef low_bit(f: F32) -> Bool:\n  match f:\n    case F32{WCon{b, _}}:\n      b\n");
  expect(bitMatch.unread).toEqual([]);
  expect(bitMatch.outside.length).toBeGreaterThan(0);

  // Positive control: pure F32 re-wraps (Base's F32.min / F32.square / F32.round) never look at NaN bits.
  const pure = await runEndToEnd("import Base\n\ndef keep(a: F32, b: F32) -> F32:\n  F32.round(F32.min(F32.square(a), b))\n");
  expect(pure.unread).toEqual([]);
  expect(pure.outside).toEqual([]);
  expect(pure.confirmed).toBe(pure.equations);
  expect(pure.confirmed).toBeGreaterThan(0);
}, 60_000);

test("rejects narrowed or mismatched Rust parameter, return, and ADT field types", async () => {
  const { emitRattleCrate } = await import("../src/emit_rattle.ts");
  const { extractIrModule } = await import("../src/ir.ts");
  const { loadVerifiedBendBundle } = await import("../src/loader.ts");
  const lock = join(import.meta.dir, "..", "bend-compiler.lock.json");

  const withEmitted = async (kernelText: string, mutateRt: (rt: string) => string) => {
    const dir = mkdtempSync(join(tmpdir(), "b2r-rust-ty-09-"));
    try {
      const kernelPath = join(dir, "kernel.bend");
      writeFileSync(kernelPath, kernelText);
      const bundle = await loadVerifiedBendBundle({ compilerLockPath: lock, kernelPath, structural: true });
      const ir = extractIrModule(bundle, { structural: true });
      const out = join(dir, "crate");
      const emitted = emitRattleCrate(bundle, ir, { crateName: "rust_ty" });
      for (const f of emitted.files) {
        const target = join(out, f.relPath);
        mkdirSync(join(target, ".."), { recursive: true });
        writeFileSync(target, f.relPath === "src/kernel.rt" ? mutateRt(f.content) : f.content);
      }
      return await roundtrip(engine, kernelPath, out);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  };

  // Finding 09: narrowing U32 params to u8 in src/kernel.rt must fail.
  const narrowedU8 = await withEmitted(
    "import Base\n\ndef add(a: U32, b: U32) -> U32:\n  U32.add(a, b)\n",
    () => `#[total]\npub fn add(a: u8, b: u8) -> u32\n    ensures def_eq { result ≡ specs.add (a) (b) }\n{\n    (a as u32) + (b as u32)\n}\n`,
  );
  expect(narrowedU8.unread.length).toBeGreaterThan(0);

  // Relative: narrowing Nat (u64) param to u32, or widening U32 (u32) to u64.
  const narrowedU32 = await withEmitted(
    "import Base\n\ndef inc(n: Nat) -> Nat:\n  1n+n\n",
    (rt) => rt.replace("pub fn inc(n: u64) -> u64", "pub fn inc(n: u32) -> u64"),
  );
  expect(narrowedU32.unread.length).toBeGreaterThan(0);

  const widenedU64 = await withEmitted(
    "import Base\n\ndef same(x: U32) -> U32:\n  x\n",
    (rt) => rt.replace("pub fn same(x: u32) -> u32", "pub fn same(x: u64) -> u32"),
  );
  expect(widenedU64.unread.length).toBeGreaterThan(0);

  // Relative: narrowed struct field (u8 / u32 instead of u64 for Nat) or enum field (u8 instead of u32 for U32).
  const badStructField = await withEmitted(
    "import Base\n\ntype Box is Data:\n  Box{n: Nat}\n\ndef get(b: Box) -> Nat:\n  match b:\n    case Box{n}: n\n",
    (rt) => rt.replace("pub n: u64,", "pub n: u32,"),
  );
  expect(badStructField.unread.length).toBeGreaterThan(0);

  const badEnumField = await withEmitted(
    "import Base\n\ntype Item is Data:\n  One{x: U32}\n  Empty{}\n\ndef read(i: Item) -> U32:\n  match i:\n    case One{x}: x\n    case Empty{}: 0\n",
    (rt) => rt.replace("One(u32),", "One(u8),"),
  );
  expect(badEnumField.unread.length).toBeGreaterThan(0);
}, 60_000);

test("reads back renamed types, constructors, and type-returning functions across pairs, lists, generics, IO, and laws", async () => {
  const { emitRattleCrate } = await import("../src/emit_rattle.ts");
  const { extractIrModule } = await import("../src/ir.ts");
  const { loadVerifiedBendBundle } = await import("../src/loader.ts");
  const lock = join(import.meta.dir, "..", "bend-compiler.lock.json");

  const checkProgram = async (kernelText: string, lawsText?: string) => {
    const dir = mkdtempSync(join(tmpdir(), "b2r-renamed-"));
    try {
      const kernelPath = join(dir, "kernel.bend");
      writeFileSync(kernelPath, kernelText);
      const lawsPath = lawsText ? join(dir, "LAWS.bend") : undefined;
      if (lawsPath && lawsText) writeFileSync(lawsPath, lawsText);
      const bundle = await loadVerifiedBendBundle({
        compilerLockPath: lock,
        kernelPath,
        ...(lawsPath ? { lawsPath, allowUnprovedLaws: true } : {}),
        structural: true,
      });
      const ir = extractIrModule(bundle, { structural: true });
      const out = join(dir, "crate");
      const emitted = emitRattleCrate(bundle, ir, {
        crateName: "renamed_test",
        ...(lawsText ? { lawsSource: lawsText, lawsModule: true } : {}),
      });
      for (const f of emitted.files) {
        const target = join(out, f.relPath);
        mkdirSync(join(target, ".."), { recursive: true });
        writeFileSync(target, f.content);
      }
      return await roundtrip(engine, kernelPath, out, lawsPath ? { laws: lawsPath } : undefined);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  };

  // 1. Type-returning functions Vec, Option, Box, usize (vec_safe_lookup shape).
  const vecSafe = await checkProgram(`import Base

type N is Data:
  Z{}
  S{p: N}

def LT(n: N, i: N) -> Type:
  match n:
    case Z{}: Empty
    case S{p}:
      match i:
        case Z{}: Unit
        case S{j}: LT(p, j)

def Vec(n: N) -> Type:
  match n:
    case Z{}: Unit
    case S{p}: (Nat & Vec(p))

def Option(n: N) -> Type:
  match n:
    case Z{}: Unit
    case S{p}: (Nat & Option(p))

def Box(n: N) -> Type:
  match n:
    case Z{}: Unit
    case S{p}: (Nat & Box(p))

def usize(n: N) -> Type:
  match n:
    case Z{}: Unit
    case S{p}: (Nat & usize(p))

def vget(n: N, xs: Vec(n), i: N, e: LT(n, i)) -> Nat:
  match n:
    case Z{}:
      match e:
    case S{p}:
      (h, t) = xs
      match i:
        case Z{}: h
        case S{j}: vget(p, t, j, e)

def ohead(n: N, xs: Option(S{n})) -> Nat:
  (h, _) = xs
  h

def bhead(n: N, xs: Box(S{n})) -> Nat:
  (h, _) = xs
  h

def uhead(n: N, xs: usize(S{n})) -> Nat:
  (h, _) = xs
  h

def main() -> Nat:
  Nat.add(vget(S{S{Z{}}}, (10n, (20n, Unit{})), S{Z{}}, Unit{}),
    Nat.add(ohead(Z{}, (1n, Unit{})), Nat.add(bhead(Z{}, (2n, Unit{})), uhead(Z{}, (3n, Unit{})))))
`);
  expect(vecSafe.unread).toEqual([]);
  expect(vecSafe.outside).toEqual([]);
  expect(vecSafe.confirmed).toBe(vecSafe.equations);

  // 2a. Generic specializations on renamed types (Vec, Option, Vec & Option, List<Vec>) in core.
  const genericRenamed = await checkProgram(`import Base

type Vec is Data:
  Vec{x: Nat}

type Option is Data:
  OptNone{}
  OptSome{x: Nat}

def id(A: Type, x: A) -> A:
  x

def unvec(v: Vec) -> Nat:
  match v:
    case Vec{x}: x

def unopt(o: Option) -> Nat:
  match o:
    case OptNone{}: 0n
    case OptSome{x}: x

def unpair(p: Vec & Option) -> Nat:
  (Vec{c}, _) = p
  c

def unlist(xs: List<Vec>) -> Nat:
  match xs:
    case []: 0n
    case Vec{d} <> _: d

def use_all(v: Vec, o: Option, xs: List<Vec>, p: Vec & Option) -> Nat:
  a = unvec(id(Vec, v))
  b1 = unopt(id(Option, o))
  c = unpair(id(Vec & Option, p))
  d = unlist(id(List<&1, Vec>, xs))
  Nat.add(Nat.add(a, b1), Nat.add(c, d))
`);
  expect(genericRenamed.unread).toEqual([]);
  expect(genericRenamed.outside).toEqual([]);
  expect(genericRenamed.confirmed).toBe(genericRenamed.equations);
  expect(Object.values(genericRenamed.checkedBy ?? {})).toEqual(Array(genericRenamed.functions).fill("core"));

  // 2b. Parameterized renamed ADTs (Box<Vec>) + dependent Bool->Type family (Bag) + Flat + u32 in core.
  const nestedRenamed = await checkProgram(`import Base

type Vec is Data:
  Vec{x: Nat}

type Box<A: Data> is Data:
  Box{val: A}

type Option is Data:
  OptNone{}
  OptSome{x: Nat}

type Flat is Data:
  Flat{x: Nat}

type u32 is Data:
  U32Val{x: Nat}

def Bag(b: Bool) -> Type:
  match b:
    case True{}: Nat & Vec
    case False{}: List<&1, Option>

def use_bag(b: Bool, x: Bag(b)) -> Nat:
  match b:
    case True{}:
      (n, v) = x
      match v:
        case Vec{m}: Nat.add(n, m)
    case False{}:
      match x:
        case []: 0n
        case OptNone{} <> _: 1n
        case OptSome{n} <> _: n

def use_all(o: Option, v: Vec, b: Box<Vec>, f: Flat, u: u32) -> Nat:
  match o:
    case OptNone{}:
      Vec{a} = v
      Box{Vec{c}} = b
      Flat{e} = f
      U32Val{g} = u
      Nat.add(Nat.add(a, c), Nat.add(e, g))
    case OptSome{k}:
      Vec{a} = v
      Box{Vec{c}} = b
      Flat{e} = f
      U32Val{g} = u
      Nat.add(k, Nat.add(c, e))

def main() -> Nat:
  Nat.add(use_bag(True{}, (1n, Vec{2n})), use_all(OptSome{4n}, Vec{3n}, Box{Vec{5n}}, Flat{8n}, U32Val{9n}))
`);
  expect(nestedRenamed.unread).toEqual([]);
  expect(nestedRenamed.outside).toEqual([]);
  expect(nestedRenamed.confirmed).toBe(nestedRenamed.equations);
  expect(Object.values(nestedRenamed.checkedBy ?? {})).toEqual(Array(nestedRenamed.functions).fill("core"));

  // 3. Renamed constructor collision + laws mentioning renamed types (both in core).
  const ctorCollisionAndLaws = await checkProgram(
    `import Base

type Vec is Data:
  MkVec{x: Nat}
  Vec{y: Nat}

type Option is Data:
  OptNone{}
  OptSome{x: Nat}

def f(v: Vec) -> Nat:
  match v:
    case MkVec{x}: x
    case Vec{y}: Nat.add(y, 1n)

def unopt(o: Option) -> Nat:
  match o:
    case OptNone{}: 0n
    case OptSome{x}: x
`,
    `import Base
import ./kernel.bend as K

law vec_mk:
  for x: Nat
  {K.f(K.MkVec{x}) == x : Nat}

law vec_c:
  for x: Nat
  {K.f(K.Vec{x}) == Nat.add(x, 1n) : Nat}

law opt_some:
  for x: Nat
  {K.unopt(K.OptSome{x}) == x : Nat}
`,
  );
  expect(ctorCollisionAndLaws.unread).toEqual([]);
  expect(ctorCollisionAndLaws.outside).toEqual([]);
  expect(ctorCollisionAndLaws.laws).toBe(3);
  expect(Object.values(ctorCollisionAndLaws.checkedBy ?? {})).toEqual(["core", "core"]);
  expect(Object.values(ctorCollisionAndLaws.lawsCheckedBy ?? {})).toEqual(["core", "core", "core"]);

  // 4. IO.spawn with a renamed type (Vec -> Vec2) passes in core.
  const ioVec = await checkProgram(`import Base

type Vec is Data:
  Vec{x: Nat}

def make_vec() -> IO(Vec):
  IO.pure(Vec, Vec{42n})

def spawn_vec() -> IO(Unit):
  do IO<Unit>:
    IO.spawn(Vec, make_vec())
    IO.print("done")
`);
  expect(ioVec.unread).toEqual([]);
  expect(ioVec.outside).toEqual([]);
  expect(Object.values(ioVec.checkedBy ?? {})).toEqual(["core", "core"]);

  // 5. Standalone (no Base) String, List, Option{None, Some}, Result{Ok, Err}.
  const noBase = await checkProgram(`type N is Data:
  Z{}
  S{p: N}

type String is Data:
  MkS{x: N}

type List is Data:
  NilL{}
  ConL{x: N}

type Option is Data:
  None{}
  Some{x: N}

type Result is Data:
  Ok{x: N}
  Err{y: N}

def f(s: String, l: List, o: Option, r: Result) -> N:
  match s:
    case MkS{a}:
      match l:
        case NilL{}:
          match o:
            case None{}:
              match r:
                case Ok{x}: x
                case Err{y}: y
            case Some{z}: z
        case ConL{b}: b
`);
  expect(noBase.unread).toEqual([]);
  expect(noBase.outside).toEqual([]);
  expect(noBase.confirmed).toBe(noBase.equations);
}, 120_000);

test("refuses a manifest whose adts name the wrong Bend type or constructor", async () => {
  const { emitRattleCrate } = await import("../src/emit_rattle.ts");
  const { extractIrModule } = await import("../src/ir.ts");
  const { loadVerifiedBendBundle } = await import("../src/loader.ts");
  const lock = join(import.meta.dir, "..", "bend-compiler.lock.json");

  const withCrate = async (kernelText: string, fn: (dir: string, kernelPath: string, out: string, honestManifest: string) => Promise<void>) => {
    const dir = mkdtempSync(join(tmpdir(), "b2r-manifest-forge-"));
    try {
      const kernelPath = join(dir, "kernel.bend");
      writeFileSync(kernelPath, kernelText);
      const bundle = await loadVerifiedBendBundle({ compilerLockPath: lock, kernelPath, structural: true });
      const ir = extractIrModule(bundle, { structural: true });
      const out = join(dir, "crate");
      const emitted = emitRattleCrate(bundle, ir, { crateName: "mforge" });
      for (const f of emitted.files) {
        const target = join(out, f.relPath);
        mkdirSync(join(target, ".."), { recursive: true });
        writeFileSync(target, f.content);
      }
      const honestManifest = readFileSync(join(out, "bend2rattle.manifest.json"), "utf8");
      // Always verify the unchanged crate passes first before asserting any refusal.
      const honest = await roundtrip(engine, kernelPath, out);
      expect(honest.unread).toEqual([]);
      expect(honest.confirmed).toBe(honest.equations);
      await fn(dir, kernelPath, out, honestManifest);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  };

  await withCrate(`import Base

type Vec is Data:
  MkVec{x: Nat}
  Vec{y: Nat}

type VecA is Data:
  VecA{x: Nat}

def f(a: VecA, v: Vec) -> Nat:
  match a:
    case VecA{n}:
      match v:
        case MkVec{x}: Nat.add(n, x)
        case Vec{y}: Nat.add(n, y)
`, async (_dir, kernelPath, out, honestManifest) => {
    const mPath = join(out, "bend2rattle.manifest.json");
    const checkMut = async (mutate: (m: any) => void, expectedReason: string) => {
      const parsed = JSON.parse(honestManifest);
      mutate(parsed);
      writeFileSync(mPath, JSON.stringify(parsed, null, 2));
      const res = await roundtrip(engine, kernelPath, out);
      expect(res.unread.length).toBeGreaterThan(0);
      expect(res.unread.map((p) => p.reason).join("\n")).toContain(expectedReason);
      writeFileSync(mPath, honestManifest);
    };

    // 1. Unknown Bend type in bend_name.
    await checkMut((m) => { m.adts.find((a: any) => a.name === "Vec2").bend_name = "VecBogus"; }, "manifest names unknown Bend type VecBogus for Vec2");
    // 2. Wrong real Bend type whose name does not match target name.
    await checkMut((m) => { m.adts.find((a: any) => a.name === "Vec2").bend_name = "VecA"; }, "manifest bend_name VecA does not match Vec2");
    // 3. Wrong real Bend type whose name shares prefix (VecA claiming to be Vec).
    await checkMut((m) => { m.adts.find((a: any) => a.name === "VecA").bend_name = "Vec"; }, "manifest names Vec for VecA, not K.VecA");
    // 4. Swapped bend_constructors (wrong constructor order for Vec2).
    await checkMut((m) => { m.adts.find((a: any) => a.name === "Vec2").bend_constructors = ["Vec", "MkVec"]; }, "manifest names wrong constructor Vec for MkVec in K.Vec");
    // 5. Bogus ADT in manifest.adts not present in specs/Lib.antt.
    await checkMut((m) => { m.adts.push({ name: "Ghost", kind: "enum", constructors: ["Ghost"] }); }, "manifest ADT Ghost is not in specs");
    // 6. Mismatched bend_constructors length vs constructors.
    await checkMut((m) => { m.adts.find((a: any) => a.name === "Vec2").constructors = ["MkVec"]; }, "invalid bend_constructors for Vec2");
    // 7. Mismatched constructors in manifest.adts vs specs/Lib.antt.
    await checkMut((m) => {
      const v = m.adts.find((a: any) => a.name === "Vec2");
      v.constructors = ["MkVec"];
      delete v.bend_constructors;
    }, "manifest constructors for Vec2 do not match specs");
  });
}, 120_000);
