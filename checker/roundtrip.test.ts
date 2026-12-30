// not Bend: b2r's TypeScript roundtrip harness mutates emitted files.
import { expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { expr, parseExpr, parseSpecs } from "./antt.ts";
import { compiler, Source } from "./book.ts";
import { Catalog } from "./catalog.ts";
import { reduce, select } from "./clauses.ts";
import { links } from "./contracts.ts";
import { Reader } from "./reader.ts";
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
const signature = (name: string, params: readonly (readonly [string, string])[], ret: string, types: readonly string[] = []) => `#[total]
pub fn ${name.toLowerCase()}${types.length ? `<${types.join(", ")}>` : ""}(${params.map(([x, t]) => `${x}: ${t}`).join(", ")}) -> ${ret}
    ensures def_eq { result ≡ specs.${name}${types.map((t) => ` ${t}::Value`).join("")}${params.map(([x]) => ` (${x})`).join("")} }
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

// Each mutation loads and verifies a fresh crate. Keep a separate deadline
// and diagnostic for each one, even when an earlier mutation fails.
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
  test(`notices any difference between a law and its translation: ${law}, ${from} → ${to}`, async () => {
    const right = { named, inside, computed };
    const wrong = right[law].replace(from, to);
    expect(wrong).not.toBe(right[law]);
    const { report } = await readLaws({ ...right, [law]: wrong });
    expect(report.unread.map((p) => p.name)).toEqual([`law ${law}`]);
    expect(report.laws).toBe(2);
  });
}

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

async function checkProgram(kernelText: string, lawsText?: string) {
  const { emitRattleCrate } = await import("../src/emit_rattle.ts");
  const { extractIrModule } = await import("../src/ir.ts");
  const { loadVerifiedBendBundle } = await import("../src/loader.ts");
  const lock = join(import.meta.dir, "..", "bend-compiler.lock.json");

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
}

test("reads back a worker that unpacks a type index and its dependent payload", async () => {
  const result = await checkProgram(`import Base
type S is Data:
  SNat{}
  SWrap{s: S}
  SList{e: S}
def M(s: S) -> Data:
  match s:
    case SNat{}: Nat
    case SWrap{i}: M(i)
    case SList{e}: List<&2, M(e)>
def enc(s: S, x: M(s)) -> Nat:
  match s x:
    case SNat{} n: n
    case SWrap{i} v: enc(i, v)
    case SList{e} Nil{}: 0n
    case SList{+e} Con{h, t}: Nat.add(enc(e, h), enc(SList{e}, t))
`);
  expect(result).toMatchObject({ functions: 2, equations: 5, confirmed: 5, unread: [], outside: [] });
});

test("reads back renamed types, constructors, and type-returning functions across pairs, lists, generics, IO, and laws", async () => {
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

  // The list model uses A even when the caller instantiates Wrapper at B.
  const renamedParam = await checkProgram(`import Base
type Wrapper<-A: Data> is Data:
  Wrap{xs: List<&2, A>}
def take(-B: Data, w: Wrapper<B>) -> List<&2, B>:
  match w:
    case Wrap{xs}: xs
`);
  expect(renamedParam).toMatchObject({ functions: 1, equations: 1, confirmed: 1, unread: [], outside: [] });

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

test("a literal named lit_fits is not mistaken for a guard", async () => {
  const kernel = `import Base\ndef tag() -> String:\n  "_fits"\n`;
  const eqs = `pub data Text : Type 0 where\n  SNil : Text\n  SCon : ℕ → Text → Text\nunfoldable pub lit_fits : Text\nlit_fits = (SCon 95 (SCon 102 (SCon 105 (SCon 116 (SCon 115 SNil)))))\nunfoldable pub tag : Text\ntag = lit_fits`;
  const rt = `pub enum Text { SNil, SCon(u32, Box<Text>) }
impl Model for Text { ghost Value = { specs.Text }; ghost SNil = { specs.SNil }; ghost SCon = { λ c r. specs.SCon c r }; }
` + signature("tag", [], "Text");
  const { report } = await check(eqs, kernel, rt, [row("tag")]);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.confirmed).toBe(1);
});

test("a guard declared before its function still has to justify its bound", async () => {
  const equations = `abbrev pub pick_fits : Bool → ℕ → Bool\npick_fits b n = ltb n 10\n${spec}`;
  const { report } = await check(equations, source, requires("specs.pick_fits (b) (n)"));
  expect(report.unread).toEqual([{ name: "pick_fits", reason: "it asks for more than the function needs: ltb" }]);
});

test("stops and reports plainly when checking exceeds the memory limit", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-rt-mem-"));
  try {
    const kernel = join(dir, "input.bend");
    writeFileSync(kernel, `import Base

def spin(+n: Nat, +x: U32) -> U32:
  match n:
    case 0n: x
    case 1n+p: U32.add(spin(p, x), spin(p, U32.inc(x)))

def main() -> U32:
  spin(24n, 1)
`);
    for (const sub of ["src", "specs"]) mkdirSync(join(dir, sub));
    writeFileSync(join(dir, "src/lib.rt"), "pub mod kernel;\n");
    writeFileSync(join(dir, "BUILD.bazel"), 'rattle_library(\n    name = "x",\n)\n');
    writeFileSync(join(dir, "src/kernel.rt"), `${signature("spin", [["n", "u64"], ["x", "u32"]], "u32")}\n${signature("main", [], "u32")}`);
    writeFileSync(join(dir, "specs/Lib.antt"), [
      "unfoldable pub spin : ℕ → ℕ → ℕ",
      "spin zero x = x",
      "spin (suc p) x = (((spin (p) (x)) + (spin (p) ((((x) + (1)) % 4294967296)))) % 4294967296)",
      "unfoldable pub main : ℕ",
      "main = (spin (24) (1))",
    ].join("\n") + "\n");
    writeFileSync(join(dir, "bend2rattle.manifest.json"), JSON.stringify({
      crate_name: "x",
      runtime_defs: [row("spin"), row("main")],
      laws: [],
    }));
    const proc = Bun.spawn(
      [process.execPath, join(import.meta.dir, "roundtrip.ts"), "--kernel", kernel, "--out", dir, "--memory-limit", "256"],
      { stdout: "pipe", stderr: "pipe", timeout: 15_000 },
    );
    const [stdout, stderr, code] = await Promise.all([
      new Response(proc.stdout).text(),
      new Response(proc.stderr).text(),
      proc.exited,
    ]);
    expect(code).toBe(1);
    expect(stderr).toMatch(/^UNREAD crate: memory limit exceeded \(.*256 MB during main\)/m);
    expect(stdout).toContain("ROUNDTRIP functions=0 equations=0 confirmed=0 outside=0 unread=1");
    expect(readFileSync(join(dir, "roundtrip/Back.bend"), "utf8")).toContain("memory limit exceeded");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 20_000);

const REPO = resolve(import.meta.dir, "..");
async function translateCrate(kernelSrc: string, extra?: Record<string, string>, lawsSrc?: string) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-rt-tr-"));
  const kernel = join(dir, "input.bend");
  const crate = join(dir, "crate");
  mkdirSync(crate);
  writeFileSync(kernel, kernelSrc);
  for (const [name, content] of Object.entries(extra ?? {})) writeFileSync(join(dir, name), content);
  const laws = join(dir, "LAWS.bend");
  if (lawsSrc) writeFileSync(laws, lawsSrc);
  const proc = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock",
    join(REPO, "bend-compiler.lock.json"), "--crate-name", "tr", "--kernel", kernel, "--out", crate,
    ...(lawsSrc ? ["--laws", laws, "--laws-module", "--allow-unproved-laws"] : [])],
    { cwd: REPO, stderr: "pipe", stdout: "pipe", timeout: 15_000 });
  if (proc.exitCode !== 0) {
    rmSync(dir, { recursive: true, force: true });
    throw new Error(proc.stderr.toString());
  }
  return { dir, kernel, crate, laws, cleanup: () => rmSync(dir, { recursive: true, force: true }) };
}

test("a dependent union inside a container keeps the recursive payload across specialization", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

type S is Data:
  SNat{}
  SOpt{s: S}
def M(s: S) -> Data:
  match s:
    case SNat{}: Nat
    case SOpt{i}: Maybe<&2, M(i)>
def id_m(-A: Data, x: A) -> A:
  x
def probe(s: S) -> Maybe<&2, M(s)>:
  match s:
    case SNat{}: Some{1n}
    case SOpt{i}: id_m(Maybe<&2, Maybe<&2, M(i)>>, Some{probe(i)})
`);
  try {
    const run = () => roundtrip(engine, kernel, crate);
    const honest = await run();
    expect(honest).toMatchObject({ functions: 2, equations: 3, confirmed: 3, unread: [], outside: [] });
    // The helper must return its input for every A. The caller must preserve
    // Some{probe(i)} for every i, not just return an inhabitant of Maybe.
    const path = join(crate, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    const lost = original.replace(/\(probe \(\w+\)\)/, "NoneM");
    expect(lost).not.toBe(original);
    writeFileSync(path, lost);
    const badCall = await run();
    expect(badCall.unread.find((p) => p.name === "back_probe_2")?.reason).toMatch(/Bend rejected.*observed\s*:\s*Some\{None\{\}\}/s);

    const constant = original.replace(/^(id_m_MaybeMaybeM\s+\w+\s*=\s*)\w+$/m, "$1NoneMaybeM");
    expect(constant).not.toBe(original);
    writeFileSync(path, constant);
    expect((await run()).unread.map((p) => p.name)).toContain("back_id_m_MaybeMaybeM_1");
  } finally {
    cleanup();
  }
});

for (const by of ["core", "reader"] as const) test(`${by} reads the ordered recursive product, not just its final sum`, async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def Packed() -> Type:
  @-R: Type -> (Nat -> Nat -> R) -> R
def build(n: Nat) -> Packed():
  match n:
    case 0n: R => use => use(1n, 2n)
    case 1n+p:
      build(p)(Packed(), x => y => R => use => use(y, 1n+x))
def probe(n: Nat) -> Nat:
  build(n)(Nat, Nat.add)
`);
  try {
    const path = join(crate, "specs/Lib.antt");
    const emitted = readFileSync(path, "utf8");
    // Exercise the original reader separately on import-free equations.
    // The core must check the entire, unchanged file including the imports.
    const original = by === "core" ? emitted : emitted.replace(/^from .+\n/gm, "");
    if (by === "reader") writeFileSync(path, original);
    const run = () => roundtrip(engine, kernel, crate);
    const honest = await run();
    expect(honest.unread).toEqual([]);
    expect(honest).toMatchObject({ outside: [], checkedBy: { probe: by }, equations: 3, confirmed: 3 });
    expect(honest.expanded).toContainEqual({ name: "K.build", reason: "uses covered by K.probe" });
    if (by === "core") {
      expect(honest.fallback).toBeUndefined();
      // Keep the induction and spec intact but restart the table call at zero.
      // The outer consumer must use the product at its actual argument.
      const back = readFileSync(join(crate, "roundtrip/Back.bend"), "utf8");
      const stale = back.replace(/^def f_build_product\([^\n]*(?:\n +[^\n]*)+/m,
        call => call.replace("back_probe_1_run(a0)", "back_probe_1_run(0n)"));
      expect(stale).not.toBe(back);
      const replay = join(crate, "roundtrip/StaleProduct.bend");
      writeFileSync(replay, stale);
      await expect(new Source(engine, kernel).checkFile(replay)).rejects.toThrow(/Location: mean_probe\b/);
    }

    // pack(product(n)) == build(n) for all n. Swapping the seed preserves
    // the sum at *every* n, but breaks this law already at zero.
    for (const [changed, law] of [
      [original.replace("TupleNatNat (1) (2)", "TupleNatNat (2) (1)"), "back_probe_1_product"],
      // Swap the actual output fields, not their binder names. At n=2
      // this gives (3,2) instead of (2,3), still with the same sum.
      [original.replace(/^(build_product \(suc .+?↦ \(TupleNatNat )(\(\w+\)) (\(\(\(\w+\) \+ \(1\)\)\))/m, "$1$3 $2"), "back_probe_1_product"],
      // Rebind the ordered fields: (x, y) -> (x, 1+y) also preserves the sum.
      [original.replace(/^(build_product \(suc .+? \[ TupleNatNat )(\w+) (\w+) ↦/m, "$1$3 $2 ↦"), "back_probe_1_product"],
      [original.replace(/^(build_product \(suc .+? \+ )\(1\)/m, "$1(2)"), "back_probe_1_product"],
      [original.replace(/^(probe .+?↦ .+? \+ )\(\w+\)/m, "$1(0)"), "back_probe_1"],
    ] as const) {
      expect(changed).not.toBe(original);
      writeFileSync(path, changed);
      const bad = await run();
      expect(bad.confirmed).toBe(0);
      const failure = by === "core" ? "core" : "back_probe_1";
      expect(bad.unread.map((p) => p.name)).toEqual(expect.arrayContaining([failure, "K.build", "build_product"]));
      expect(bad.unread.find((p) => p.name === failure)?.reason).toMatch(new RegExp(`Location: ${law}\\b`));
    }

    // A product-shaped result alone cannot justify an induction on p.
    const restart = original.replace(/^(build_product \(suc \w+\) = .*?build_product )\(\w+\)/m, "$1(0)");
    expect(restart).not.toBe(original);
    writeFileSync(path, restart);
    const wrongEdge = await run();
    expect(wrongEdge.confirmed).toBe(0);
    expect(wrongEdge.unread).toContainEqual({ name: "build_product", reason: "unread auxiliary definition" });
  } finally {
    cleanup();
  }
}, 30_000);

const appLoopProbe = `import Base

def probe(fuel: Nat, w: Window, s: U32) -> IO(Unit):
  App.loop(~U32, ~App{+s => (s, Pix{s}), _ => s => IO.pure(Maybe<U32>, Some{s})}, fuel, w, s)
`;

test("App.loop reads back the always-Some tick and rejects exiting after Window.close", async () => {
  const { kernel, crate, cleanup } = await translateCrate(appLoopProbe);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.checkedBy).toMatchObject({ probe: "reader", App_loop_0: "reader" });
    expect([honest.functions, honest.equations, honest.confirmed]).toEqual([6, 10, 10]);

    const path = join(crate, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    for (const [wrong, law] of [
      // Zero fuel returns the close reply. A frame carries its state into the next turn.
      [original.replace(/(AfterUnitInUnit\d+\s+↦\s+)\(EmitUnit \(b2r_answer\)\)/, "$1(ExitUnit (1))"), "back_App_loop_0_1"],
      [original.replace(/SomeU32 \(\w+\)/, "SomeU32 (0)"), "back_App_loop_0_2"],
    ] as const) {
      expect(wrong, law).not.toBe(original);
      writeFileSync(path, wrong);
      const bad = await roundtrip(engine, kernel, crate);
      expect(bad.unread.find(p => p.name === law)?.reason).toMatch(new RegExp(`^Bend rejected ${law}(:|_reply)`));
    }
  } finally {
    cleanup();
  }
}, 30_000);

test("Window.close shares only the terminal return, preserving the window and a captured second close", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`${appLoopProbe}
def choose(order: Cmp, first: Window, second: Window) -> IO(Unit):
  match order:
    case LT{}: Window.close(first)
    case EQ{}:
      do IO<Unit>:
        Window.close(first)
        Window.close(second)
    case GT{}: Window.close(second)
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest).toMatchObject({ unread: [], outside: [], equations: 13, confirmed: 13, checkedBy: { choose: "reader" } });
    const path = join(crate, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    for (const [wrong, law] of [
      [original.replace("WindowCloseUnit (first)", "WindowCloseUnit (second)"), "back_choose_1"],
      [original.replace(/(AfterUnitInUnit\d+ \w+ ↦ )\(WindowCloseUnit \(\w+\) \(AfterUnitInUnit\d+\)\)/, "$1(EmitUnit (b2r_answer))"), "back_choose_2"],
    ] as const) {
      expect(wrong, law).not.toBe(original);
      writeFileSync(path, wrong);
      const bad = await roundtrip(engine, kernel, crate);
      expect(bad.unread.find(p => p.name === law)?.reason).toMatch(new RegExp(`^Bend rejected ${law}(:|_reply)`));
    }
  } finally {
    cleanup();
  }
}, 30_000);

test("reads escaped constructors in laws and rejects a different constructor with the same payload", async () => {
  const { kernel, laws, crate, cleanup } = await translateCrate(`import Base
type Packet is Data:
  Copy{bit: Bool}
  Send{bit: Bool}
def bit(p: Packet) -> Bool:
  match p:
    case Copy{x}: x
    case Send{x}: False{}
`, undefined, `import Base
import ./input.bend as Original

law copy_bit:
  for x: Bool
  {Original.bit(Original.Copy{x}) == x : Bool}
`);
  try {
    const run = () => roundtrip(engine, kernel, crate, { laws });
    const honest = await run();
    expect(honest.unread).toEqual([]);
    expect(honest).toMatchObject({ equations: 2, confirmed: 2, outside: [], lawsCheckedBy: { copy_bit: "core" } });

    const path = join(crate, "src/laws.rt");
    const original = readFileSync(path, "utf8");
    const forged = original.replace("(MkCopy x)", "(specs.MkSend x)");
    expect(forged).not.toBe(original);
    writeFileSync(path, forged);
    const bad = await run();
    expect(bad.laws).toBe(0);
    expect(bad.unread.find((p) => p.name === "law copy_bit")?.reason).toMatch(/expected.*K\.Copy\{.*observed.*K\.Send\{/s);
  } finally {
    cleanup();
  }
});

test("checks the full dotted constructor name even when both tags end in Hit", async () => {
  const source = readFileSync(join(REPO, "examples/dotted-constructors/kernel.bend"), "utf8");
  const { kernel, crate, cleanup } = await translateCrate(source);
  try {
    const run = () => roundtrip(engine, kernel, crate);
    expect(await run()).toMatchObject({ equations: 4, confirmed: 4, unread: [], outside: [] });

    const path = join(crate, "bend2rattle.manifest.json");
    const original = readFileSync(path, "utf8");
    for (const [first, second] of [["Cache.Hit", "Http.Hit"], ["Hit", "Hit"]] as const) {
      const forged = original.replace(/"bend_constructors":\s*\[\s*"Http\.Hit",\s*"Cache\.Hit"\s*\]/,
        `"bend_constructors": ["${first}", "${second}"]`);
      expect(forged).not.toBe(original);
      writeFileSync(path, forged);
      expect((await run()).unread.map((p) => p.reason).join("\n")).toContain(`manifest names wrong constructor ${first} for Hit`);
    }
  } finally {
    cleanup();
  }
});

test("keeps Copy distinct from a real MkCopy and rejects swapped source names", async () => {
  const { kernel, laws, crate, cleanup } = await translateCrate(`import Base
type Packet is Data:
  Copy{bit: Bool}
  MkCopy{bit: Bool}
def bit(p: Packet) -> Bool:
  match p:
    case Copy{x}: x
    case MkCopy{x}: False{}
`, undefined, `import Base
import ./input.bend as K

law copy_bit:
  for x: Bool
  {K.bit(K.Copy{x}) == x : Bool}

law other_bit:
  for x: Bool
  {K.bit(K.MkCopy{x}) == False{} : Bool}
`);
  try {
    const run = () => roundtrip(engine, kernel, crate, { laws });
    const honest = await run();
    expect(honest).toMatchObject({ confirmed: 2, unread: [], outside: [], lawsCheckedBy: { copy_bit: "core", other_bit: "core" } });

    const path = join(crate, "bend2rattle.manifest.json");
    const original = readFileSync(path, "utf8");
    const forged = original.replace(/"bend_constructors":\s*\[\s*"Copy",\s*"MkCopy"\s*\]/, '"bend_constructors": ["MkCopy", "Copy"]');
    expect(forged).not.toBe(original);
    writeFileSync(path, forged);
    expect((await run()).unread.map((p) => p.reason).join("\n")).toContain("manifest names wrong constructor MkCopy");
  } finally {
    cleanup();
  }
});

test("a String law in the core and a U32 law in the reader must each cover the maximum", async () => {
  // A bare U32 identity now has a word-mode core proof. Keep exercising the
  // independent reader too: a Nat binder makes this a mixed-domain law.
  const { kernel, laws, crate, cleanup } = await translateCrate(`import Base
def keep(s: String) -> String: s
def identity(n: U32) -> U32: n
`, undefined, `import Base
import ./input.bend as K

law text:
  for +s: String
  {K.keep(s) == s : String}

law number:
  for +n: U32
  for +m: Nat
  {K.identity(n) == n : U32}
`);
  try {
    const run = () => roundtrip(engine, kernel, crate, { laws });
    const honest = await run();
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.lawsCheckedBy).toEqual({ text: "core", number: "reader" });
    expect(readFileSync(join(crate, "roundtrip/Back.bend"), "utf8")).toContain("LL.lim_u32_le_max(n)");
    const specPath = join(crate, "specs/Lib.antt");
    const original = readFileSync(specPath, "utf8");
    const shorter = original.replace(/^b2r_in_Text .+?4294967295/m, (s) => s.replace("4294967295", "4294967294"));
    expect(shorter).not.toBe(original);
    writeFileSync(specPath, shorter);
    const badText = await run();
    expect(badText.lawsCheckedBy).toEqual({ number: "reader" });
    expect(badText.unread).toContainEqual({
      name: "law b2r_in_Text",
      reason: expect.stringContaining("Location: dom_lim_b2r_in_Text"),
    });

    writeFileSync(specPath, original);
    const path = join(crate, "src/laws.rt");
    const rt = readFileSync(path, "utf8");
    expect(rt).toContain("leb n 4294967295 ≡ true");
    writeFileSync(path, rt.replace("leb n 4294967295", "leb n 4294967294"));
    const badNumber = await run();
    expect(badNumber.lawsCheckedBy).toEqual({ text: "core" });
    expect(badNumber.unread.find((p) => p.name === "law number")?.reason).toContain("law_number_1");
  } finally {
    cleanup();
  }
}, 20_000);

test("splits a free-variable elim after an IO reply such as IO.try / IO.pass", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def tmp(salt: U32) -> String:
  "/tmp/b2r_" ++ U32.show(salt)

def write_go(w: File & Result<&1, &1, U32 & String, Unit>) -> IO(Unit):
  (f, r) = w
  do IO<Unit>:
    u : Unit <- IO.pass(Unit, r)
    File.close(f)

def read_go(m: File & Result<&1, &1, U32 & String, String>) -> IO(U32):
  (f, r) = m
  do IO<U32>:
    data : String <- IO.pass(String, r)
    IO.print(data)
    File.close(f)
    return 0

def main() -> IO(U32):
  do IO<U32>:
    +salt : U32 <- IO.try(U32, IO.random_u32())
    f : File <- IO.try(File, File.open(tmp(salt), "w"))
    w : File & Result<&1, &1, U32 & String, Unit> <- File.write(f, "hi")
    x : Unit <- write_go(w)
    g : File <- IO.try(File, File.open(tmp(salt), "r"))
    m : File & Result<&1, &1, U32 & String, String> <- File.read(g, 8)
    done : U32 <- read_go(m)
    y : Unit <- IO.print(tmp(salt))
    return done
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("HaltU32");
    writeFileSync(specPath, orig.replace("HaltU32", "ExitU32"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("reads String literals containing surrogate or above-Unicode code points", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def txt() -> String:
  SCon{Chr{55296}, SCon{Chr{1114112}, SNil{}}}

def main() -> IO(Unit):
  IO.print(txt())
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("55296");
    writeFileSync(specPath, orig.replace("55296", "55297"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("normalizes type aliases before reading primitive numerals and operations", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def alias(T: Data) -> Data:
  T

def pick_u32() -> alias(U32):
  42

def main() -> alias(U32):
  U32.add(pick_u32(), 1)
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("42");
    writeFileSync(specPath, orig.replace("42", "43"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("reads U32.from_nat of Nat subtraction ((a - b) % 4294967296)", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def sub_to_u32(n: Nat, m: Nat) -> U32:
  U32.from_nat(Nat.sub(n, m))

def main() -> IO(Unit):
  IO.print(U32.show(sub_to_u32(9n, 4n)))
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("(n) - (m)");
    writeFileSync(specPath, orig.replace("(n) - (m)", "(m) - (n)"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("prefers U32 over Nat when comparing large 32-bit numerals", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def cmp_big() -> List<Cmp>:
  [U32.cmp(2147483648, 2147483647), U32.cmp(2147483647, 2147483648), U32.cmp(4294967295, 4294967295)]

def eq_big() -> List<Bool>:
  [U32.is_eq(2147483648, 2147483647), U32.is_lt(2147483647, 2147483648)]
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("2147483647");
    writeFileSync(specPath, orig.replaceAll("2147483647", "2147483648"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 10_000);

test("splits long IO chains past 48 continuation steps and expansion fuel", async () => {
  const steps = Array.from({ length: 26 }, (_, i) => `    x${i} : U32 <- IO.try(U32, IO.random_u32())`).join("\n");
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def main() -> IO(Unit):
  do IO<Unit>:
${steps}
    IO.print(U32.show(x25))
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("HaltUnit");
    writeFileSync(specPath, orig.replace("HaltUnit", "ExitUnit"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("reads Continue steps whose continuation state is an After datatype", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def compose(-A: Type, -B: Type, -C: Type, f: A -> B, g: B -> C) -> A -> C:
  x => g(f(x))

def chain(+n: Nat) -> U32 -> U32:
  match n:
    case 0n:
      x => x
    case 1n+p:
      k = U32.add(1, U32.from_nat(p))
      compose(U32, U32, U32, x => U32.add(x, k), chain(p))

def main() -> U32:
  (chain(3n))(10)
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("10");
    writeFileSync(specPath, orig.replace("(10)", "(11)"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("proves CPS apply.*.into.* closure cases against apply.* and refuses mutations in them", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

type Tag is Data:
  Num{}
  Fun{}

def Pick(t: Tag) -> Type:
  match t:
    case Num{}: U32
    case Fun{}: U32 -> U32

type Chain<-t: Tag> is Type:
  End{}
  Link{value: Pick(t), next: Chain<Fun{}>}

def use(c: Chain<Num{}>) -> U32:
  match c:
    case End{}: 0
    case Link{x, next}:
      match next:
        case End{}: x
        case Link{f, rest}: f(x)

def make() -> Chain<Num{}>:
  Link{41, Link{x => U32.add(x, 1), End{}}}

def main() -> IO(Unit):
  IO.print(U32.show(use!(make())))
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    const badLine = orig.replace(
      /(apply_FnU32ToU32_into_Unit[^\n]*FnU32ToU321[^\n]*)\(1\)/,
      "$1(2)",
    );
    expect(badLine).not.toBe(orig);
    writeFileSync(specPath, badLine);
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("alpha-renames shadowed binders (x^N) when splitting IO continuations", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def job(ms: U32, v: U32) -> IO(U32):
  do IO<U32>:
    u : Unit <- IO.sleep(ms)
    return v

def main() -> IO(U32):
  do IO<U32>:
    a : Chan(U32) <- IO.fork(U32, job(5, 1))
    b : Chan(U32) <- IO.fork(U32, job(1, 2))
    c : Chan(U32) <- IO.fork(U32, job(9, 3))
    x : U32 <- IO.join(U32, a)
    y : U32 <- IO.join(U32, b)
    z : U32 <- IO.join(U32, c)
    u : Unit <- IO.print(U32.show(U32.add(x, U32.add(y, z))))
    return 0
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("(9)");
    writeFileSync(specPath, orig.replace("(9)", "(8)"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

const storedChecks = `import Base

type Rule is Type:
  Rule{f: Nat -> Bool}
def note(b: Bool, n: Nat) -> IO(Nat):
  match b:
    case True{}:
      do IO<Nat>:
        IO.print("yes")
        IO.pure(Nat, 1n+n)
    case False{}:
      IO.pure(Nat, n)
def pick(b: Bool, +k: Nat) -> Rule:
  match b:
    case True{}:
      Rule{x => Nat.is_lt(x, k)}
    case False{}:
      Rule{x => Nat.is_eq(x, k)}
def use(r: Rule, n: Nat) -> Bool:
  match r:
    case Rule{f}:
      f(n)
def probe(+b: Bool, +n: Nat, +k: Nat) -> IO(Nat):
  do IO<Nat>:
    +a : Nat <- note(use(pick(b, k), n), n)
    +c : Nat <- note(use(pick(b, a), k), a)
    d : Nat <- note(use(pick(Bool.not(b), c), a), c)
    IO.pure(Nat, d)
`;

test("a stored function between checks uses the updated capture and the last selector", async () => {
  const { kernel, crate, cleanup } = await translateCrate(storedChecks);
  try {
    // Law: for every reply to the first print the next predicate captures
    // Succ(n), not n. Its two outcomes must both continue with pick(!b, c).
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest).toMatchObject({ unread: [], outside: [], checkedBy: { probe: "reader" } });
    expect(honest.confirmed).toBe(honest.equations);
    const back = readFileSync(join(crate, "roundtrip/Back.bend"), "utf8");
    expect(back).toMatch(/law back_probe_1_case0_reply:\n(?:  for .+\n)*  for \w+: Unit\n  \{.* == K\.note\(K\.use\(K\.pick\(b, \(1n\+n\)\), k\)/);

    // Reuse b in the last pick. At (True, 0, 1) this loses the second
    // print and returns 1 instead of 2. Leave the first two checks intact.
    const path = join(crate, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    const stale = original.replace(/\(not \((\w+)\)\)/g, "$1");
    // Only change the print-free arm of the second check in these two
    // mutants. Both terminate instead of consulting the final predicate.
    const noPrint = /(\| false ↦ )\(note \(\(k_use [^\n]*?\)(?= \]\))/;
    for (const [changed, reason] of [
      [stale, /Bend rejected back_probe_1/],
      [original.replace(noPrint, "$1(HaltNat (1) (lit_yes))"), /Bend rejected back_probe_1_case0_reply_case1:.*observed : Halt/s],
      [original.replace(noPrint, "$1(ExitNat (1))"), /Bend rejected back_probe_1_case0_reply_case1:.*observed : Exit/s],
      // At (False, 0, 0), comparing k with itself instead of a changes
      // the second guard from false to true and the result from 1 to 3.
      [original.replace(/pick \(b\) \(b2r_local\d+\)/, "pick (b) (k)"), /Bend rejected back_probe_1_case0_reply:.*expected : K\.note.*observed :/s],
    ] as const) {
      expect(changed).not.toBe(original);
      writeFileSync(path, changed);
      const bad = await roundtrip(engine, kernel, crate);
      expect(bad.unread).toContainEqual({ name: "back_probe_1", reason: expect.stringMatching(reason) });
      expect(bad.outside).toEqual([]);
      expect(bad.checkedBy?.probe).toBeUndefined();
    }
  } finally {
    cleanup();
  }
}, 30_000);

test("stored checks reach every resume guard and reject exclusion of a live reply", async () => {
  const { kernel, crate, cleanup } = await translateCrate(storedChecks);
  try {
    const book = new Source(engine, kernel);
    await book.load(join(crate, "Witness.bend"));
    const path = join(crate, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    const rows = links(readFileSync(join(crate, "bend2rattle.manifest.json"), "utf8"), readFileSync(join(crate, "src/kernel.rt"), "utf8"));
    const specs = parseSpecs(original, new Set(rows.rows.map((r) => r.antt_name)));
    const catalog = new Catalog(book, specs, rows);
    const guard = specs.guards.get("resume_AfterUnitInNat_fits");
    const resume = specs.defs.get("resume_AfterUnitInNat");
    if (!guard || !resume) throw new TypeError("missing resume or guard");
    const prove = (claim: string) => expect(book.tryLaw(`law reach:\n  {${claim}}\ndef reach():\n  {==}\n`)).toBeUndefined();
    // A split proof checks even the impossible true/true prefix. Instead,
    // start at probe, prove each selected test and follow only that arm.
    for (const [b, n, k, checks, trace] of [
      ["True", 0, 1, ["True", "False", "True"], 'IO.print("yes")(Nat, u => IO.print("yes")(Nat, v => Emit{2n}))'],
      ["True", 2, 1, ["False", "True", "False"], 'IO.print("yes")(Nat, u => Emit{3n})'],
      ["True", 0, 0, ["False", "False", "True"], 'IO.print("yes")(Nat, u => Emit{1n})'],
      ["False", 0, 0, ["True", "False", "False"], 'IO.print("yes")(Nat, u => Emit{1n})'],
      ["False", 0, 1, ["False", "False", "False"], "Emit{0n}"],
    ] as const) {
      prove(`K.probe(${b}{}, ${n}n, ${k}n)(Nat, v => Emit{v}) == ${trace} : IO.OP<Nat>`);
      let call = parseExpr(`probe ${b.toLowerCase()} ${n} ${k}`);
      for (const [i, want] of checks.entries()) {
        const def = specs.defs.get(call.head);
        if (!def) throw new TypeError(`missing ${call.head}`);
        const match = select(catalog, def, call.args);
        const [test, ...arms] = match.args;
        if (match.head !== "elim" || !test) throw new TypeError(`expected test in ${def.name}`);
        const reader = new Reader(catalog, 0);
        prove(`${reader.read(test, "Bool", new Map())} == ${want}{} : Bool`);
        call = reduce(catalog, expr("elim", expr(want.toLowerCase()), ...arms));
        if (want === "False") continue;
        const state = call.args[1];
        if (call.head !== "IOPrintNat" || !state) throw new TypeError(`expected print in ${def.name}`);
        expect(state.head).toBe(`AfterUnitInNat${2 - i}`);
        const args = [state, expr("MkUnit")];
        const bound = select(catalog, guard, args);
        const [sum, limit] = bound.args;
        if (bound.head !== "ltb" || !sum || !limit) throw new TypeError(`missing bound for ${state.head}`);
        expect(limit).toEqual(expr("18446744073709551616"));
        // The selected guard's left operand is small enough for Bend's
        // unary Nat. Do not turn the 2^64 literal into a unary numeral.
        prove(`Nat.is_lt(${reader.read(sum, "Nat", new Map())}, 4n) == True{} : Bool`);
        expect(BigInt(limit.head)).toBeGreaterThan(4n);
        call = select(catalog, resume, args);
      }
      expect(call.head).toBe("EmitNat");
    }
    const excluded = original.replace(/(AfterUnitInNat2 b n k ↦ )\(ltb [^|\]]+\)/, "$1false");
    expect(excluded).not.toBe(original);
    writeFileSync(path, excluded);
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread).toEqual([{ name: guard.name, reason: "it rules out a case that can happen" }]);
    expect(bad.outside).toEqual([]);
  } finally {
    cleanup();
  }
}, 30_000);

test("reduces a closed-scrutinee elim before splitting an IO continuation", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def same(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case x <> xt y <> yt: Bool.and(U32.is_eq(x, y), same(xt, yt))
    case _ _: False{}

def check(name: String, ok: Bool) -> IO(Unit):
  match ok:
    case True{}: IO.print(name)
    case False{}: IO.die(Unit, 1, "FAIL " ++ name)

def main() -> IO(Unit):
  do IO<Unit>:
    u : Unit <- check("equal", same([1, 2, 3], [1, 2, 3]))
    +salt : U32 <- IO.try(U32, IO.random_u32())
    IO.print(U32.show(salt))
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("ConU32 (3)");
    writeFileSync(specPath, orig.replace("ConU32 (3)", "ConU32 (4)"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

for (const by of ["core", "reader"] as const) test(`${by}: stored IO forwards the original request and runs the caller's frame after its reply`, async () => {
  // For every s, probe(s)(Unit, Emit) = print(s, _ => print("done", Emit)).
  const { kernel, crate, cleanup } = await translateCrate(`import Base

type Wrap is Type:
  Hold{x: IO(Unit)}
def make(s: String) -> Wrap:
  Hold{IO.print(s)}
def run(w: Wrap) -> IO(Unit):
  match w:
    case Hold{x}:
      do IO<Unit>:
        x
        IO.print("done")
def probe(s: String) -> IO(Unit):
  run(make(s))
`);
  try {
    const path = join(crate, "specs/Lib.antt");
    const emitted = readFileSync(path, "utf8");
    // Exercise the equation reader without imports, and the unmodified
    // crate with every continuation proof in the core.
    const spec = by === "core" ? emitted : emitted.replace(/^from .+\n/gm, "");
    if (by === "reader") {
      expect(spec).not.toBe(emitted);
      writeFileSync(path, spec);
    }
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBe(honest.equations);
    expect(honest.checkedBy).toEqual({ make: by, probe: by });
    expect(honest.expanded?.map((p) => p.name)).toContain("K.run");

    for (const [changed, reason] of [
      [spec.replace("SCon (100)", "SCon (101)"), /^Bend rejected back_probe_1_reply:/], // "done" -> "eone"
      [spec.replace(/IOPrintUnit \(\w+\) \(\(AfterUnitInUnit/, "IOPrintUnit (SNil) ((AfterUnitInUnit"),
        /^changed request IOPrintUnit in bind_UnitInUnit/],
      // Drop the caller stack on a forwarded Continue, even though this print never takes that arm.
      [spec.replace(/bind_UnitInUnit \(\((resume_FramesUnitInUnit \(\w+\) \(\w+\))\)\) \(\w+\)/, "$1"),
        /^changed forwarding in bind_UnitInUnit: resume for ContinueUnitInUnit/],
    ] as const) {
      expect(changed).not.toBe(spec);
      writeFileSync(path, changed);
      const bad = await roundtrip(engine, kernel, crate);
      const blame = by === "core" ? "probe" : "back_probe_1";
      expect(bad.unread.find(p => p.name === blame)?.reason).toMatch(reason);
      expect(bad.unread.map((p) => p.name)).toContain("K.run");
      expect(bad.checkedBy?.probe).toBeUndefined();
      if (by === "core") expect(bad.confirmed).toBe(0);
    }
  } finally {
    cleanup();
  }
}, 30_000);

for (const by of ["core", "reader"] as const) test(`${by}: reads a stored IO changing result and refuses a changed frame or forwarded reply`, async () => {
  // For all s,n the caller must print s, then for every clock reply t emit t < n.
  const { kernel, crate, cleanup } = await translateCrate(`import Base

type Job is Type:
  Run{task: IO(Nat)}
def make(s: String) -> Job:
  Run{do IO<Nat>:
    IO.print(s)
    IO.now()}
def check(job: Job, n: Nat) -> IO(Bool):
  match job:
    case Run{task}:
      do IO<Bool>:
        t : Nat <- task
        return Nat.is_lt(t, n)
def probe(s: String, n: Nat) -> IO(Bool):
  check(make(s), n)
`);
  try {
    const path = join(crate, "specs/Lib.antt");
    const emitted = readFileSync(path, "utf8");
    // Keep the equation reader's own proof and all three negative cases
    // reachable after the unmodified crate starts passing the core check.
    const original = by === "core" ? emitted : emitted.replace(/^from .+\n/gm, "");
    if (by === "reader") {
      expect(original).not.toBe(emitted);
      writeFileSync(path, original);
    }
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.equations).toBe(2);
    expect(honest.confirmed).toBe(honest.equations);
    expect(honest.checkedBy).toEqual({ make: by, probe: by });
    expect(honest.expanded).toContainEqual({ name: "K.check", reason: "uses covered by K.probe" });
    if (by === "reader") {
      const back = readFileSync(join(crate, "roundtrip/Back.bend"), "utf8");
      expect(back).toMatch(/law back_probe_1:[\s\S]*== IO\.print\(s\)[^\n]*IO\.now\(\)[^\n]*Nat\.is_lt\(/);
    }

    for (const mutated of [
      original.replace(/\bltb \(/, "leb ("), // t = n
      original.replace(/(resume_AfterNatInNat \(\w+\) )\(\w+\)/, "$1(0)"), // t = n = 1
      original.replace(/\bExitBool \(\w+\)/, "ExitBool (0)"), // even an unexercised exit must keep its code
    ]) {
      expect(mutated).not.toBe(original);
      writeFileSync(path, mutated);
      const bad = await roundtrip(engine, kernel, crate);
      const blame = by === "core" ? "probe" : "back_probe_1";
      expect(bad.unread.map(p => p.name)).toContain(blame);
      if (by === "core") expect(bad.confirmed).toBe(0);
      expect(bad.checkedBy?.probe).toBeUndefined();
      expect(bad.expanded ?? []).not.toContainEqual({ name: "K.check", reason: "uses covered by K.probe" });
    }
  } finally {
    cleanup();
  }
}, 30_000);

test("splits IO.spawn actions and continuations (IO.within) and refuses mutations inside spawned code", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def show(r: Maybe<&1, String>) -> IO(Unit):
  match r:
    case Some{s}: IO.print("got: " ++ s)
    case None{}: IO.print("timed out")

def main() -> IO(Unit):
  do IO<Unit>:
    r : Maybe<&1, String> <- IO.within(String, 10, do IO<String>:
      u : Unit <- IO.sleep(150)
      v : Unit <- IO.print("late")
      return "late")
    show(r)
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    // Mutate inside the spawned deadline action (10ms -> 11ms, and Wait NoneText -> SomeText).
    for (const [from, to] of [
      [/ChanTryrecvUnitUnit \(([^)]+)\) \(10\)/, "ChanTryrecvUnitUnit ($1) (11)"],
      [/ChanSendMaybeTextUnit \(([^)]+)\) \(NoneText\)/, "ChanSendMaybeTextUnit ($1) ((SomeText (lit_late)))"],
    ] as const) {
      const mutated = orig.replace(from, to);
      expect(mutated).not.toBe(orig);
      writeFileSync(specPath, mutated);
      const bad = await roundtrip(engine, kernel, crate);
      expect(bad.unread.length).toBeGreaterThan(0);
    }
  } finally {
    cleanup();
  }
}, 30_000);

test("recovers erased call arguments, erased closure parameters, and hidden constructor fields", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

type Box is Data:
  MkBox{-tag: Nat, val: U32}

type AnyBox is Type:
  MkAny{-A: Type, v: A, tag: Nat}

def pick(-x: Nat, y: Nat) -> Nat:
  y

def apply(f: @-x: Nat -> @y: Nat -> Nat) -> Nat:
  f(3n, 4n)

def tree(+d: Nat, +i: U32, -z: Nat) -> U32:
  match d:
    case 0n: i
    case 1n+q: U32.add(tree(q, i, z), tree(q, U32.inc(i), z))

def mk(-A: Type, x: A) -> AnyBox:
  MkAny{A, x, 7n}

def peek(b: AnyBox) -> Nat:
  match b:
    case MkAny{A, v, tag}: tag

def box_open(b: Box) -> U32:
  match b:
    case MkBox{t, v}: v

def main() -> U32:
  U32.add(U32.add(tree(2n, 1, 0n), box_open(MkBox{5n, 42})), U32.from_nat(Nat.add(apply(x => y => pick(x, y)), peek(mk(Nat, 3n)))))
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("42");
    writeFileSync(specPath, orig.replace("(42)", "(43)"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("proves wrapped U32 tables, finite F32 pattern tables, and canonical non-finite F32 literals", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def catch_u32(n: U32) -> U32:
  match n:
    case 0: 10
    case 1: 11
    case U32{WCon{b, r}}: 12
    case _: 13

def match_f32(x: F32) -> U32:
  match x:
    case 1.5: 1
    case y: 0

def pos_inf() -> F32:
  F32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def main() -> U32:
  U32.add(catch_u32(1), U32.add(match_f32(1.5), match_f32(pos_inf())))
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("1069547520");
    writeFileSync(specPath, orig.replace("1069547520", "1069547521"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("recovers % rewrite transports across types and match arms while checking payloads from AnTT", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

law Vec:
  for n: Nat
  Type

def Vec(n):
  match n:
    case 0n: Unit
    case 1n+p: Nat & Vec(p)

law add_zero:
  for n: Nat
  {n == Nat.add(n, 0n) : Nat}

def add_zero(n):
  match n:
    case 0n: {==}
    case 1n+p:
      %add_zero(p) : {1n+p == 1n+_ : Nat}
      {==}

def fire(e: {0 == 0 : U32}) -> U32:
  %e : U32; 9

def vpad(n: Nat, v: Vec(n)) -> Vec(Nat.add(n, 0n)):
  %add_zero(n) : Vec(_)
  v

def main() -> U32:
  fire({==})
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("fire = 9");
    writeFileSync(specPath, orig.replace("fire = 9", "fire = 10"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("reads IO actions parameterized by EqProof types such as Chan({0 == 0 : U32})", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def send_proof(+d: Chan({0 == 0 : U32})) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, {0 == 0 : U32}, Unit> <- Chan.send({0 == 0 : U32}, d, {==})
    IO.pure(Unit, Unit{})

def main() -> IO(Unit):
  do IO<Unit>:
    +d : Chan({0 == 0 : U32}) <- Chan.new({0 == 0 : U32}, 1)
    u : Unit <- send_proof(d)
    p : Maybe<&1, {0 == 0 : U32}> <- Chan.recv({0 == 0 : U32}, d)
    v : Unit <- Chan.close({0 == 0 : U32}, d)
    IO.print("ok")
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("ChanNewEqProofUnit (1)");
    writeFileSync(specPath, orig.replace("ChanNewEqProofUnit (1)", "ChanNewEqProofUnit (2)"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("infers scrutinee datatype from byName when not in top-level signatures", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def main() -> U32:
  a = {(\\{LT: 10; EQ: 20; GT: 30}) : (Cmp) -> (U32)}(U32.cmp(1, 2))
  {(x => -e = {1n : Nat}; x) : (U32) -> (U32)}(a)
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("LT ↦ 10");
    writeFileSync(specPath, orig.replace("LT ↦ 10", "LT ↦ 11"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("splits F32 word-pattern eliminations via unpack 32 (bits x)", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def drop(-n: Nat, w: Word(n)) -> U32:
  match w:
    case rest:
      42

def take(x: F32) -> U32:
  match x:
    case F32{WCon{head, tail}}:
      drop!(31n, tail)

def main() -> U32:
  take(3.5)
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("k_drop w = 42");
    writeFileSync(specPath, orig.replace("k_drop w = 42", "k_drop w = 43"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("reads Step values whose normalized type is an unfolded IO(A) alias", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def Program(-A: Type) -> Type:
  IO(A)

def Entry() -> Type:
  Program(Unit)

def main() -> Entry:
  do IO<Unit>:
    u : Unit <- IO.print("alias")
    IO.print("runs")
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("IOPrintUnit (lit_alias)");
    writeFileSync(specPath, orig.replace("IOPrintUnit (lit_alias)", "IOPrintUnit (lit_runs)"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("checks a recursive family over types in core and rejects an off-by-one empty list", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def count(-F: Data -> Data, xs: List<&2, F(Nat)>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case x <> rest:
      1n+count(F, rest)
def probe(xs: List<&2, Maybe<&2, Nat>>) -> Nat:
  count(A => Maybe<&2, A>, xs)
`);
  try {
    // For M = A => Maybe<&2, A>, check count(M, []) = 0,
    // count(M, x <> rest) = 1 + count(M, rest), and probe(xs) = count(M, xs).
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest).toMatchObject({ functions: 2, equations: 3, confirmed: 3, outside: [] });
    expect(honest.checkedBy).toEqual({ count_MaybeParam0: "core", probe: "core" });

    const path = join(crate, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    const forged = original.replace("count_MaybeParam0 NilMaybeNat = 0", "count_MaybeParam0 NilMaybeNat = 1");
    expect(forged).not.toBe(original);
    writeFileSync(path, forged);
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.map((p) => p.reason).join("\n")).toContain("Bend rejected back_count_MaybeParam0_1");
  } finally {
    cleanup();
  }
}, 30_000);

test("inlines specialized generated helpers including Nat-pattern recursion", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def K(A: Nat) -> Type:
  Nat

def go(n: Nat, f: Nat -> Type) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      go(p, K)

def main() -> Nat:
  go(3n, K)
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("go_Nat zero = 0");
    writeFileSync(specPath, orig.replace("go_Nat zero = 0", "go_Nat zero = 1"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("alpha-renames shadowed pattern binders inside nested elim expressions", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def step(events: List<Event>, n: U32) -> Maybe<U32>:
  match events:
    case Nil{}:
      Some{n}
    case e <> rest:
      match e:
        case Close{}:
          None{}
        case _:
          step(rest, U32.inc(n))

def tick(events: List<Event>, n: U32) -> IO(Maybe<U32>):
  do IO<Maybe<U32>>:
    u : Unit <- IO.print("t")
    IO.pure(Maybe<U32>, step(events, n))

def view(n: U32) -> U32 & Image:
  +m = n
  (m, Pix{m})

def show(m: Maybe<U32>) -> IO(Unit):
  match m:
    case None{}:
      IO.print("q")
    case Some{n}:
      IO.print(U32.show(n))

def main() -> IO(Unit):
  do IO<Unit>:
    a : Maybe<U32> <- App.play(~U32, ~App{view, tick}, [[Key{97, True{}}], [Key{98, True{}}]], 0)
    u : Unit <- show(a)
    b : Maybe<U32> <- App.play(~U32, ~App{view, tick}, [[Key{97, True{}}], [Close{}]], 5)
    show(b)
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("+ 1) % 4294967296");
    writeFileSync(specPath, orig.replace("+ 1) % 4294967296", "+ 2) % 4294967296"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("recovers mixed comparison directions beyond five choices and rejects a changed threshold", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base
def window(+n: Nat) -> Bool:
  Bool.and(Nat.is_le(1n, n), Bool.and(Nat.is_le(2n, n),
  Bool.and(Nat.is_le(3n, n), Bool.and(Nat.is_le(4n, n),
  Bool.and(Nat.is_lt(n, 10n), Bool.and(Nat.is_le(5n, n),
  Bool.and(Nat.is_le(6n, n), Nat.is_le(7n, n))))))))
`);
  try {
    const { checkEffectsCore } = await import("./core/effects_core.ts");
    const effects = await checkEffectsCore(engine, kernel, crate);
    expect(effects.errors).toEqual([]);
    expect(effects.checked).toContain("window");
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);
    const path = join(crate, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    const bad = spec.replace("(leb (7) (n))", "(leb (8) (n))");
    expect(bad).not.toBe(spec);
    writeFileSync(path, bad);
    expect((await checkEffectsCore(engine, kernel, crate)).errors.length).toBeGreaterThan(0);
    expect((await roundtrip(engine, kernel, crate)).unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
});

test("prefers is_gt/is_ge on attempt 0 when comparing a literal against a non-literal", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def check(+a: U32, +b: U32, +c: U32, +x: F32, +y: F32, +z: F32) -> Bool:
  Bool.and(U32.is_lt(a, 10),
  Bool.and(U32.is_lt(b, 20),
  Bool.and(U32.is_lt(c, 30),
  Bool.and(U32.is_gt(a, 1),
  Bool.and(F32.is_gt(x, 0.0),
  Bool.and(F32.is_gt(y, 0.0),
  Bool.and(F32.is_lt(z, 1.0), F32.is_gt(z, 0.001))))))))
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("(ltb (1) (a))");
    writeFileSync(specPath, orig.replace("(ltb (1) (a))", "(ltb (2) (a))"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("infers U32 through guarded division and reads U32.to_nat shift counts", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def shift_and_div(+b: U32, +cols: U32) -> U32:
  +left = Bool.pick(U32, U32.is_lt(b, 224), 1, Bool.pick(U32, U32.is_lt(b, 240), 2, 3))
  +row = (b / cols : U32)
  Bool.pick(U32, (row > 0 : U32), U32.shrn(63, U32.to_nat(left)), left)
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("(63) / 2 ^");
    writeFileSync(specPath, orig.replace("(63) / 2 ^", "(62) / 2 ^"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("reads live proof arguments passed as EqProof (Shown) to foreign IO effects", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

law keep:
  for e: {0 == 0 : U32}
  IO(U32)

def keep(e):
  import "./keep.js"

def main() -> IO(U32):
  do IO<U32>:
    a : U32 <- keep({==})
    u : Unit <- IO.print(U32.show(a))
    return 0
`, { "keep.js": "export default () => 7;\n" });
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("EmitU32 (0)");
    writeFileSync(specPath, orig.replace("EmitU32 (0)", "EmitU32 (1)"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("proves U32 literal tables inside IO reply continuations", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def ping(x: U32) -> IO(U32):
  import "./ping.js"

def done(code: U32) -> IO(Unit):
  match code:
    case 0:
      do IO<Unit>:
        IO.print("zero")
        IO.exit(7)
    case _:
      IO.print("code: " ++ U32.show(code))

def main() -> IO(Unit):
  do IO<Unit>:
    c : U32 <- ping(1)
    done(c)
    a : U32 <- ping(2)
    IO.print("next: " ++ U32.show(a))
`, { "ping.js": "export default () => 1;\n" });
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("ExitUnit (7)");
    writeFileSync(specPath, orig.replace("ExitUnit (7)", "ExitUnit (8)"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("splits IO continuations after a recursive IO helper called on a concrete Nat", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def sent(r: Result<&1, &1, U32, Unit>) -> IO(Unit):
  match r:
    case Done{u}:
      IO.pure(Unit, Unit{})
    case Fail{v}:
      IO.die(Unit, 1, "send failed")

def put(n: Nat, +c: Chan(U32), +next: U32) -> IO(Unit):
  match n:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+p:
      do IO<Unit>:
        r : Result<&1, &1, U32, Unit> <- Chan.send(U32, c, next)
        u : Unit <- sent(r)
        put(p, c, U32.inc(next))

def full(r: Poll<&1, &1, Result<&1, &1, U32, Unit>, U32>) -> IO(Unit):
  match r:
    case Wait{v}:
      IO.print(U32.show(v))
    case Ready{r}:
      IO.die(Unit, 1, "full")

def main() -> IO(Unit):
  do IO<Unit>:
    +c : Chan(U32) <- Chan.new(U32, 4)
    a : Unit <- put(3n, c, 0)
    r : Poll<&1, &1, Result<&1, &1, U32, Unit>, U32> <- Chan.try_send(U32, c, 99, 0)
    u : Unit <- full(r)
    b : Unit <- Chan.close(U32, c)
    IO.print("done")
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("put_into_Unit (3)");
    writeFileSync(specPath, orig.replace("put_into_Unit (3)", "put_into_Unit (2)"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("reduces constant cond (eqb n m) before splitting free-variable elims in IO continuations", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def wrote(r: Result<&1, &1, U32, Unit>) -> IO(Unit):
  match r:
    case Done{u}:
      IO.pure(Unit, Unit{})
    case Fail{n}:
      IO.die(Unit, n, "unexpected fail")

def check_code(ok: Bool, n: U32) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("matched")
    case False{}:
      IO.die(Unit, n, "wrong code")

def bad_write(r: Result<&1, &1, U32, Unit>, k: U32) -> IO(Unit):
  match r:
    case Done{u}:
      IO.die(Unit, 1, "expected fail")
    case Fail{+n}:
      check_code(U32.is_eq(n, k), n)

def outcome(r: Result<&1, &1, U32, Unit>, want: U32) -> IO(Unit):
  match want:
    case 0: wrote(r)
    case k: bad_write(r, k)

def trial(c: Chan(U32), +want: U32) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32, Unit> <- Chan.send(U32, c, want)
    outcome(r, want)

def main() -> IO(Unit):
  do IO<Unit>:
    +c : Chan(U32) <- Chan.new(U32, 2)
    u : Unit <- trial(c, 0)
    v : Unit <- trial(c, 5)
    Chan.close(U32, c)
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("ChanSendU32Unit (b2r_answer) (0)");
    writeFileSync(specPath, orig.replace("ChanSendU32Unit (b2r_answer) (0)", "ChanSendU32Unit (b2r_answer) (1)"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);

    // An occurrence outside the constant branch must still be accounted
    // for, even when substitution would erase the extra binding.
    const extra = orig.replace("main = (ChanNewU32Unit (2) (AfterChanU32InUnit0))",
      "main = (let extra = AfterUnitInUnit1 in (ChanNewU32Unit (2) (AfterChanU32InUnit0)))");
    expect(extra).not.toBe(orig);
    writeFileSync(specPath, extra);
    expect((await roundtrip(engine, kernel, crate)).unread).toContainEqual({
      name: "resume_AfterUnitInUnit", reason: "unread case AfterUnitInUnit1",
    });
  } finally {
    cleanup();
  }
}, 30_000);

test("projects both tagged fields at an erased index and still checks the reachable guard", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def Pick(b: Bool) -> Data:
  match b:
    case False{}: Bool
    case True{}: Nat
def dup(-b: Bool, +x: Pick(b)) -> Pick(b) & Pick(b):
  (x, x)
def total(p: Nat & Nat) -> Nat:
  (a, b) = p
  Nat.add(a, b)
def probe(n: Nat) -> Nat:
  total(dup(True{}, n))
`);
  try {
    // back_probe_1: for n: Nat, {K.probe(n) == K.total(Tuple{n, n}) : Nat}.
    const read = () => roundtrip(engine, kernel, crate);
    const honest = await read();
    expect(honest).toMatchObject({ functions: 3, equations: 3, confirmed: 3, unread: [], outside: [] });
    expect(honest.checkedBy?.probe).toBe("reader");

    const path = join(crate, "specs/Lib.antt");
    const original = readFileSync(path, "utf8");
    // Use the impossible arm's zero instead of the second Nat payload.
    const lost = original.replace(/^(probe \w+ = .*PickNat (\w+) ↦ )\2\b/m, "$1(0)");
    expect(lost).not.toBe(original);
    writeFileSync(path, lost);
    expect((await read()).unread.find((p) => p.name === "back_probe_1")?.reason).toContain("Bend rejected");

    const excluded = original.replace(/^(probe_fits \w+ = .*PickNat \w+ ↦ )true\b/m, "$1false");
    expect(excluded).not.toBe(original);
    writeFileSync(path, excluded);
    const failed = await read();
    expect(failed.confirmed).toBe(0);
    expect(failed.unread).toEqual([
      { name: "effects-core", reason: expect.stringMatching(/Location: pair_guard_probe\b/) },
      { name: "probe_fits", reason: expect.stringContaining("rules out a case that can happen") },
    ]);

    // Exercise the same exclusion on the equation-reader path too.
    const plain = original.replace(/^from .+\n/gm, "");
    expect(plain).not.toBe(original);
    writeFileSync(path, plain);
    expect(await read()).toMatchObject({ equations: 3, confirmed: 3, unread: [], outside: [],
      checkedBy: { dup: "reader", total_2: "reader", probe: "reader" } });
    const readerExcluded = excluded.replace(/^from .+\n/gm, "");
    expect(readerExcluded).not.toBe(plain);
    writeFileSync(path, readerExcluded);
    expect((await read()).unread).toEqual([
      { name: "probe_fits", reason: expect.stringContaining("rules out a case that can happen") },
    ]);
  } finally {
    cleanup();
  }
}, 30_000);

test("checks around a stored program preserve both thresholds and the caller's frame across a print", async () => {
  // The back_probe law compares the entire IO.OP, not just the final Nat.
  // The input n and the reply x must still be distinct after the call.
  const { kernel, crate, cleanup } = await translateCrate(`import Base

type Hook is Type:
  Hook{f: Nat -> IO(Nat)}
def note(b: Bool) -> IO(Unit):
  match b:
    case True{}:
      IO.print("yes")
    case False{}:
      IO.pure(Unit, Unit{})
def run(h: Hook, +n: Nat) -> IO(Nat):
  match h:
    case Hook{f}:
      do IO<Nat>:
        u : Unit <- note(Nat.is_lt(n, 3n))
        u : Unit <- note(Nat.is_lt(n, 1n))
        +x : Nat <- f(n)
        u : Unit <- note(Nat.is_lt(x, 2n))
        u : Unit <- note(Nat.is_lt(n, 2n))
        IO.pure(Nat, x)
def make(b: Bool, +k: Nat) -> Hook:
  match b:
    case True{}:
      Hook{x => IO.pure(Nat, Nat.add(x, k))}
    case False{}:
      Hook{x => IO.bind(Unit, Nat, IO.print("hook"), u => IO.pure(Nat, k))}
def probe(b: Bool, +n: Nat, k: Nat) -> IO(Nat):
  run(make(b, k), n)
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBe(honest.equations);
    expect(honest.checkedBy?.probe).toBeDefined();
    expect(honest.expanded?.find((p) => p.name === "K.run")?.reason).toContain("K.probe");

    const path = join(crate, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    const mutants = [
      { bad: spec.replace(/(ltb\s+\(\w+\)\s+)\(3\)/, "$1(4)") },
      { bad: spec.replace(/(ltb\s+\(\w+\)\s+)\(2\)/, "$1(1)") },
      // Resume the inner print but forget the caller's two remaining checks.
      {
        bad: spec.replace(/\(bind_NatInNat\s+\((\(resume_AfterUnitInNat\s+\(\w+\)\s+\(\w+\)\))\)\s+\(\w+\)\)/, "$1"),
        reason: "changed forwarding in bind_NatInNat",
      },
    ];
    for (const { bad, reason } of mutants) {
      expect(bad).not.toBe(spec);
      writeFileSync(path, bad);
      const failure = (await roundtrip(engine, kernel, crate)).unread.find((p) => p.name.startsWith("back_probe_"));
      expect(failure).toBeDefined();
      if (reason) expect(failure?.reason).toContain(reason);
    }
  } finally {
    cleanup();
  }
}, 30_000);

test("infers erased call arguments from equality-proof constraints and dependent argument types", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

type Owner is Type:
  Owner{n: Nat}

type Box<-original: Owner> is Type:
  Box{owner: Owner, -same: {owner == original : Owner}}

def pick(-original: Owner, owner: Owner, -same: {owner == original : Owner}, flag: Bool) -> Box<original>:
  match flag:
    case False{}:
      Box{owner, same}
    case True{}:
      Box{owner, same}

def num(-original: Owner, box: Box<original>) -> Nat:
  match box:
    case Box{owner, same}:
      match owner:
        case Owner{n}:
          n

def main() -> Nat:
  Nat.add(num(Owner{1n}, pick(Owner{1n}, Owner{1n}, {==}, True{})),
  Nat.add(num(Owner{2n}, pick(Owner{2n}, Owner{2n}, {==}, False{})),
  Nat.add(num(Owner{3n}, pick(Owner{3n}, Owner{3n}, {==}, True{})),
  Nat.add(num(Owner{4n}, pick(Owner{4n}, Owner{4n}, {==}, False{})),
    num(Owner{5n}, pick(Owner{5n}, Owner{5n}, {==}, True{}))))))
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("MkOwner (5)");
    writeFileSync(specPath, orig.replace("MkOwner (5)", "MkOwner (6)"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("the reader refuses a zero test on the dividend in all three guarded division models", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def quotient(a: U32, b: U32) -> U32:
  U32.div(a, b)

def remainder(a: U32, b: U32) -> U32:
  U32.mod(a, b)

def both(a: Nat, b: Nat) -> Nat & Nat:
  Nat.divmod(a, b)

def main() -> IO(Unit):
  IO.print(U32.show(quotient(9, 3)))
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    const models = { quotient: "U32.div", remainder: "U32.mod", both: "Nat.divmod" };
    for (const name of Object.keys(models)) expect(honest.checkedBy?.[name]).toBe("reader");
    const path = join(crate, "specs/Lib.antt");
    const text = readFileSync(path, "utf8");
    writeFileSync(path, text.replace(/^(quotient|remainder|both) a b = .+$/gm, (line) => line.replace("eqb (b)", "eqb (a)")));
    const bad = await roundtrip(engine, kernel, crate);
    for (const [name, op] of Object.entries(models)) {
      expect(bad.unread).toContainEqual({ name: `back_${name}_1`, reason: expect.stringContaining(`expected : ${op}(`) });
    }
  } finally {
    cleanup();
  }
});

test("preserves guarded U32.mod by a constant divisor at top level", async () => {
  const { kernel, crate, cleanup } = await translateCrate(`import Base

def rem(a: U32, b: U32) -> U32:
  U32.mod(U32.add(a, b), 65521)

def main() -> IO(Unit):
  IO.print(U32.show(rem(10, 20)))
`);
  try {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBeGreaterThan(0);

    const specPath = join(crate, "specs/Lib.antt");
    const orig = readFileSync(specPath, "utf8");
    expect(orig).toContain("65521");
    writeFileSync(specPath, orig.replaceAll("65521", "65522"));
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.unread.length).toBeGreaterThan(0);
  } finally {
    cleanup();
  }
}, 30_000);

test("checks both branches of a nested callback with a repeated erased index", async () => {
  const kernel = `import Base
type Item<-n: Nat> is Data:
  Item{x: Nat}
def get(-n: Nat, b: Item<n>) -> Nat:
  match b:
    case Item{x}: x
def pick(b: Item<1n>, flag: Bool) -> Nat:
  f = Bool.pick(Item<1n> -> Nat, flag, y => get(1n, y), y => Nat.add(get(1n, y), 1n))
  Nat.add(f(b), 2n)
`;
  const rt = `pub struct Item { pub x: u64 }
impl Model for Item { ghost Value = { specs.Item }; ghost Item = { λ x. specs.MkItem x }; }
${signature("get", [["b", "Item"]], "u64")}
${signature("pick", [["b", "Item"], ["flag", "bool"]], "u64")}`;
  const read = (delta: number) => check(`pub data Item : Type 0 where
  MkItem : ℕ → Item
unfoldable pub get : Item → ℕ
get (MkItem x) = x
unfoldable pub pick : Item → Bool → ℕ
pick b flag = ((elim flag [ true ↦ (get b) | false ↦ ((get b) + ${delta}) ]) + 2)`, kernel, rt, [row("get"), link]);
  expect((await read(1)).report).toMatchObject({ equations: 3, confirmed: 3, unread: [], outside: [] });
  expect((await read(2)).report.unread[0]?.reason).toContain("Bend rejected back_pick_2");
});

test("a bounded existential goes to the reader without displacing a core law", async () => {
  const laws = `import Base
import ./input.bend as Original

law first:
  for +n: Nat
  {Original.pick(True{}, n) == n : Nat}

law maximum:
  exs m: U32
  {m == 4294967295 : U32}
`;
  const read = (cap: string) => check(spec, source, contract, [link], laws, {
    first: "(n : ℕ) → specs.pick true n ≡ n",
    maximum: `(m : ℕ) × (leb m ${cap} ≡ true × m ≡ 4294967295)`,
  });
  const honest = await read("4294967295");
  expect(honest.report).toMatchObject({
    laws: 2, lawsCheckedBy: { first: "core", maximum: "reader" }, unread: [], outside: [],
  });
  const forged = await read("4294967296");
  expect(forged.report.lawsCheckedBy).toEqual({ first: "core" });
  expect(forged.report.unread).toEqual([{ name: "law maximum", reason: "wrong or missing U32 domain for law.m" }]);
});

test("checks both parts of an existential law and refuses a changed witness equation", async () => {
  const laws = `import Base
import ./input.bend as K

law some:
  for +n: Nat
  exs m: Nat
  {K.pick(True{}, n) == m : Nat} & {m == n : Nat}
`;
  const read = (rhs: string) => check(spec, source, contract, [link], laws, {
    some: `(n : ℕ) → (m : ℕ) × (specs.pick true n ≡ m × m ≡ ${rhs})`,
  });
  expect((await read("n")).report).toMatchObject({ confirmed: 2, laws: 1, lawsCheckedBy: { some: "reader" }, unread: [], outside: [] });
  const { report } = await read("0");
  expect(report.laws).toBe(0);
  expect(report.unread[0]).toMatchObject({ name: "law some", reason: expect.stringContaining("Rattle has") });
});

test("confirms polymorphic ADTs, functions, and universally quantified type laws", async () => {
  const kernel = `import Base

type Boxed<a, -A: Kind(a)> is Kind(a):
  Boxed{val: A}

def make(a, -A: Kind(a), x: A) -> Boxed<a, A>:
  Boxed{x}

def get(a, -A: Kind(a), b: Boxed<a, A>) -> A:
  match b:
    case Boxed{x}: x
`;
  const laws = "import Base\nimport ./input.bend as K\n\nlaw get_make:\n  for -a: Quant\n  for -A: Kind(a)\n  for x: A\n  {K.get(a, A, K.make(a, A, x)) == x : A}\n";
  const polySpec = `pub data Boxed (A : Type 0) : Type 0 where
  MkBoxed : A → Boxed A
unfoldable pub make : (A : Type 0) → A → Boxed A
make A x = (MkBoxed x)
unfoldable pub get : (A : Type 0) → Boxed A → A
get A b = (elim b [ MkBoxed x ↦ x ])`;
  const polyRt = `#[derive(Clone, Drop)]
pub struct Boxed<A> {
    pub val: A,
}
impl<A: Model> Model for Boxed<A> {
    ghost Value = { specs.Boxed A::Value };
    ghost Boxed = { λ val. specs.MkBoxed val };
}
#[total]
pub fn make<A>(x: A) -> Boxed<A>
    ensures def_eq { result ≡ specs.make A::Value (x) }
{ Boxed { val: x } }
#[total]
pub fn get<A>(b: Boxed<A>) -> A
    ensures def_eq { result ≡ specs.get A::Value (b) }
{ match b { Boxed { val } => val } }`;
  const { report } = await check(polySpec, kernel, polyRt, [row("make"), row("get")],
    laws, { get_make: "(A : Type 0) → (x : A) → specs.get A (specs.make A x) ≡ x" });
  expect(report).toMatchObject({ functions: 2, equations: 2, confirmed: 2, laws: 1, outside: [], unread: [] });
  const forged = await check(polySpec, kernel, polyRt, [row("make"), row("get")],
    laws, { get_make: "(A : Type 0) → (x : Bool) → specs.get A (specs.make A x) ≡ x" });
  expect(forged.report.laws).toBe(0);
  expect(forged.report.unread[0]?.reason).toContain("no variable for x: A");
});

test("confirms laws with recursive Type-level predicates", async () => {
  const kernel = `import Base

def sum(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{h, t}: Nat.add(h, sum(t))

def all_zero(xs: List<&2, Nat>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{h, t}: {h == 0n : Nat} & all_zero(t)
`;
  const laws = "import Base\nimport ./input.bend as K\n\nlaw sum_zero:\n  for xs: List<&2, Nat>\n  for ok: K.all_zero(xs)\n  {K.sum(xs) == 0n : Nat}\n";
  const predSpec = `pub data ListNat : Type 0 where
  NilNat : ListNat
  ConNat : ℕ → ListNat → ListNat
unfoldable pub sum : ListNat → ℕ
sum NilNat = 0
sum (ConNat h t) = (h + (sum t))
unfoldable pub all_zero : ListNat → Type 0
all_zero NilNat = Unit
all_zero (ConNat h t) = ((h ≡ 0) × (all_zero t))`;
  const predRt = `#[derive(Clone, Drop)]
pub enum ListNat {
    NilNat,
    ConNat(u64, Box<ListNat>),
}
impl Model for ListNat {
    ghost Value = { specs.ListNat };
    ghost NilNat = { specs.NilNat };
    ghost ConNat = { λ head tail. specs.ConNat head tail };
}
#[total]
pub fn sum(xs: ListNat) -> u64
    ensures def_eq { result ≡ specs.sum (xs) }
{ match xs { ListNat::NilNat => 0u64, ListNat::ConNat(h, t) => h + sum(*t) } }`;
  const { report } = await check(predSpec, kernel, predRt, [row("sum")],
    laws, { sum_zero: "(xs : specs.ListNat) → specs.all_zero xs → specs.sum xs ≡ 0" });
  expect(report).toMatchObject({ functions: 1, equations: 2, confirmed: 2, laws: 1, outside: [], unread: [] });
});

test("confirms defunctionalized closures in arrays, pairs, lists, and records and refuses forged specs", async () => {
  const applyRt = `#[total]\npub fn apply_fn_u32_to_u32(b2r_fn: FnU32ToU32, b2r_arg0: u32) -> u32\n    ensures def_eq { result ≡ specs.apply_FnU32ToU32 (b2r_fn) (b2r_arg0) }\n{ todo!() }`;
  const applyLink = { bend_name: "apply.FnU32ToU32", antt_name: "apply_FnU32ToU32", rust_name: "apply_fn_u32_to_u32" };
  const fnAdt = `pub data FnU32ToU32 : Type 0 where\n  FnU32ToU321 : ℕ → FnU32ToU32\n  FnU32ToU322 : FnU32ToU32\nunfoldable pub apply_FnU32ToU32 : FnU32ToU32 → ℕ → ℕ\napply_FnU32ToU32 b2r_fn b2r_arg0 = (elim b2r_fn [ FnU32ToU321 x ↦ ((x + b2r_arg0) % 4294967296) | FnU32ToU322 ↦ ((b2r_arg0 * 2) % 4294967296) ])`;
  const oneFnAdt = `pub data FnU32ToU32 : Type 0 where\n  FnU32ToU321 : ℕ → FnU32ToU32\nunfoldable pub apply_FnU32ToU32 : FnU32ToU32 → ℕ → ℕ\napply_FnU32ToU32 b2r_fn b2r_arg0 = (elim b2r_fn [ FnU32ToU321 x ↦ ((x + b2r_arg0) % 4294967296) ])`;

  // 1. Closure in an array (exact shape of `closure in an array`: `first (ALeaf f) n = apply f n`).
  const arrKernel = `import Base\ndef first(a: Array<(U32 -> U32)>, n: U32) -> U32:\n  match a:\n    case ALeaf{f}: f(n)\n    case ANode{l, r}: first(l, n)\ndef probe(x: U32, n: U32) -> U32:\n  first(ALeaf{y => U32.add(x, y)}, n)\n`;
  const arrSpec = `${oneFnAdt}\npub data ArrayFnU32ToU32 : Type 0 where\n  ALeafFnU32ToU32 : FnU32ToU32 → ArrayFnU32ToU32\n  ANodeFnU32ToU32 : ArrayFnU32ToU32 → ArrayFnU32ToU32 → ArrayFnU32ToU32\nunfoldable pub first : ArrayFnU32ToU32 → ℕ → ℕ\nfirst (ALeafFnU32ToU32 f) n = (apply_FnU32ToU32 f n)\nfirst (ANodeFnU32ToU32 l r) n = (first l n)\nunfoldable pub probe : ℕ → ℕ → ℕ\nprobe x n = (first (ALeafFnU32ToU32 (FnU32ToU321 x)) n)`;
  const fnModel = `pub enum FnU32ToU32 { FnU32ToU321(u32), }
impl Model for FnU32ToU32 { ghost Value = { specs.FnU32ToU32 }; ghost FnU32ToU321 = { λ x. specs.FnU32ToU321 x }; }`;
  const probe = signature("probe", [["x", "u32"], ["n", "u32"]], "u32");
  const arrRt = [fnModel, `pub enum ArrayFnU32ToU32 { ALeafFnU32ToU32(FnU32ToU32), ANodeFnU32ToU32(Box<ArrayFnU32ToU32>, Box<ArrayFnU32ToU32>), }
impl Model for ArrayFnU32ToU32 { ghost Value = { specs.ArrayFnU32ToU32 }; ghost ALeafFnU32ToU32 = { λ f. specs.ALeafFnU32ToU32 f }; ghost ANodeFnU32ToU32 = { λ l r. specs.ANodeFnU32ToU32 l r }; }`,
    applyRt, signature("first", [["a", "ArrayFnU32ToU32"], ["n", "u32"]], "u32"), probe].join("\n");
  const arrLinks = [applyLink, row("first"), row("probe")];
  const renamed = await check(arrSpec, arrKernel, arrRt.replace("apply_fn_u32_to_u32", "apply_fn"),
    [{ ...applyLink, rust_name: "apply_fn" }, row("first"), row("probe")]);
  expect(renamed.report.unread).toEqual([{ name: "crate", reason: "wrong contract for apply.FnU32ToU32" }]);
  expect((await check(arrSpec, arrKernel, arrRt, arrLinks)).report).toMatchObject({ functions: 2, equations: 3, confirmed: 3, unread: [], outside: [] });
  expect((await check(arrSpec.replace("x + b2r_arg0", "x + 1"), arrKernel, arrRt, arrLinks)).report.unread[0]?.reason).toContain("Bend rejected back_probe_1");
  expect((await check(arrSpec.replace("apply_FnU32ToU32 f n", "apply_FnU32ToU32 f 0"), arrKernel, arrRt, arrLinks)).report.unread[0]?.reason).toContain("Bend rejected back_first_1");

  // 2. Closure in a pair (`run (Tuple f x) = apply f x`).
  const pairKernel = `import Base\ndef run(p: Sigma<&1, &2, U32 -> U32, _ => U32>) -> U32:\n  Tuple{f, x} = p\n  f(x)\ndef probe(x: U32, n: U32) -> U32:\n  run(Tuple{y => U32.add(x, y), n})\n`;
  const pairSpec = `${oneFnAdt}\npub data PairFnU32ToU32U32 : Type 0 where\n  TupleFnU32ToU32U32 : FnU32ToU32 → ℕ → PairFnU32ToU32U32\nunfoldable pub run : PairFnU32ToU32U32 → ℕ\nrun (TupleFnU32ToU32U32 f x) = (apply_FnU32ToU32 f x)\nunfoldable pub probe : ℕ → ℕ → ℕ\nprobe x n = (run (TupleFnU32ToU32U32 (FnU32ToU321 x) n))`;
  const pairRt = [fnModel, `pub enum PairFnU32ToU32U32 { TupleFnU32ToU32U32(FnU32ToU32, u32), }
impl Model for PairFnU32ToU32U32 { ghost Value = { specs.PairFnU32ToU32U32 }; ghost TupleFnU32ToU32U32 = { λ f x. specs.TupleFnU32ToU32U32 f x }; }`,
    applyRt, signature("run", [["p", "PairFnU32ToU32U32"]], "u32"), probe].join("\n");
  const pairLinks = [applyLink, row("run"), row("probe")];
  expect((await check(pairSpec, pairKernel, pairRt, pairLinks)).report).toMatchObject({ functions: 2, equations: 2, confirmed: 2, unread: [], outside: [] });
  expect((await check(pairSpec.replace("x + b2r_arg0", "b2r_arg0"), pairKernel, pairRt, pairLinks)).report.unread[0]?.reason).toContain("Bend rejected back_probe_1");

  // 3. Closures in a multi-element list (tail type `List<&1, (@_:U32 -> U32)>` has parenthesized arrow).
  const listKernel = `import Base\ndef run(xs: List<&1, U32 -> U32>, n: U32) -> U32:\n  match xs:\n    case Nil{}: n\n    case Con{f, t}: run(t, f(n))\ndef probe(x: U32, n: U32) -> U32:\n  run(Con{y => U32.add(x, y), Con{y => U32.mul(y, 2), Nil{}}}, n)\n`;
  const listSpec = `${fnAdt}\npub data ListFnU32ToU32 : Type 0 where\n  NilFnU32ToU32 : ListFnU32ToU32\n  ConFnU32ToU32 : FnU32ToU32 → ListFnU32ToU32 → ListFnU32ToU32\nunfoldable pub run : ListFnU32ToU32 → ℕ → ℕ\nrun NilFnU32ToU32 n = n\nrun (ConFnU32ToU32 f t) n = (run t (apply_FnU32ToU32 f n))\nunfoldable pub probe : ℕ → ℕ → ℕ\nprobe x n = (run (ConFnU32ToU32 (FnU32ToU321 x) (ConFnU32ToU32 FnU32ToU322 NilFnU32ToU32)) n)`;
  const listRt = [`pub enum FnU32ToU32 { FnU32ToU321(u32), FnU32ToU322, }
impl Model for FnU32ToU32 { ghost Value = { specs.FnU32ToU32 }; ghost FnU32ToU321 = { λ x. specs.FnU32ToU321 x }; ghost FnU32ToU322 = { specs.FnU32ToU322 }; }
pub enum ListFnU32ToU32 { NilFnU32ToU32, ConFnU32ToU32(FnU32ToU32, Box<ListFnU32ToU32>), }
impl Model for ListFnU32ToU32 { ghost Value = { specs.ListFnU32ToU32 }; ghost NilFnU32ToU32 = { specs.NilFnU32ToU32 }; ghost ConFnU32ToU32 = { λ f t. specs.ConFnU32ToU32 f t }; }`,
    applyRt, signature("run", [["xs", "ListFnU32ToU32"], ["n", "u32"]], "u32"), probe].join("\n");
  const listLinks = [applyLink, row("run"), row("probe")];
  expect((await check(listSpec, listKernel, listRt, listLinks)).report).toMatchObject({ functions: 2, equations: 3, confirmed: 3, unread: [], outside: [] });
  expect((await check(listSpec.replace("b2r_arg0 * 2", "b2r_arg0 * 3"), listKernel, listRt, listLinks)).report.unread[0]?.reason).toContain("Bend rejected back_probe_1");

  // 4. Closure in a user record (`run (MkFnBox f) n = apply f n`).
  const recKernel = `import Base\ntype FnBox is Type:\n  FnBox{f: U32 -> U32}\ndef run(box: FnBox, n: U32) -> U32:\n  FnBox{f} = box\n  f(n)\ndef probe(x: U32, n: U32) -> U32:\n  run(FnBox{y => U32.add(x, y)}, n)\n`;
  const recSpec = `${oneFnAdt}\npub data FnBox : Type 0 where\n  MkFnBox : FnU32ToU32 → FnBox\nunfoldable pub run : FnBox → ℕ → ℕ\nrun (MkFnBox f) n = (apply_FnU32ToU32 f n)\nunfoldable pub probe : ℕ → ℕ → ℕ\nprobe x n = (run (MkFnBox (FnU32ToU321 x)) n)`;
  const recRt = [fnModel, `pub struct FnBox { pub f: FnU32ToU32, }
impl Model for FnBox { ghost Value = { specs.FnBox }; ghost FnBox = { λ f. specs.MkFnBox f }; }`,
    applyRt, signature("run", [["box", "FnBox"], ["n", "u32"]], "u32"), probe].join("\n");
  const recLinks = [applyLink, row("run"), row("probe")];
  expect((await check(recSpec, recKernel, recRt, recLinks)).report).toMatchObject({ functions: 2, equations: 2, confirmed: 2, unread: [], outside: [] });
  expect((await check(recSpec.replace("x + b2r_arg0", "x"), recKernel, recRt, recLinks)).report.unread[0]?.reason).toContain("Bend rejected back_probe_1");
});

test("confirms polymorphic functions with live Type/Quant params, 1 or 2 type params, and 0/1/2 concrete callers, refusing forged specs", async () => {
  const polyId = signature("id", [["x", "A"]], "A", ["A"]);

  // 1. Live (non-erased) `A: Type` parameter, called at zero concrete types (`type_param_match` shape).
  const liveTypeKernel = `import Base\ndef main(A: Type, b: Bool, n: Nat) -> Nat:\n  match b:\n    case True{}: n\n    case False{}: 0n\n`;
  const liveTypeSpec = `unfoldable pub main : (A : Type 0) → Bool → ℕ → ℕ\nmain A b n = (elim b [ true ↦ n | false ↦ 0 ])`;
  const liveTypeRt = signature("main", [["b", "bool"], ["n", "u64"]], "u64", ["A"]);
  expect((await check(liveTypeSpec, liveTypeKernel, liveTypeRt, [row("main")])).report).toMatchObject({ functions: 1, equations: 2, confirmed: 2, unread: [], outside: [] });
  expect((await check(liveTypeSpec.replace("false ↦ 0", "false ↦ 1"), liveTypeKernel, liveTypeRt, [row("main")])).report.unread[0]?.reason).toContain("Bend rejected back_main_2");
  expect((await check(`unfoldable pub main : (A : Type 0) → (B : Type 0) → Bool → ℕ → ℕ\nmain A B b n = (elim b [ true ↦ n | false ↦ 0 ])`, liveTypeKernel, signature("main", [["b", "bool"], ["n", "u64"]], "u64", ["A", "B"]), [row("main")])).report.unread[0]?.reason).toContain("type parameter arity of K:main");
  const liveIdKernel = `import Base\ndef id(A: Type, x: A) -> A:\n  x\n`;
  expect((await check(`unfoldable pub id : (A : Type 0) → A → A\nid A x = x`, liveIdKernel, polyId, [row("id")])).report).toMatchObject({ functions: 1, equations: 1, confirmed: 1, unread: [], outside: [] });
  expect((await check(`unfoldable pub id : ℕ → ℕ\nid x = x`, liveIdKernel, signature("id", [["x", "u64"]], "u64"), [row("id")])).report.unread[0]?.reason).toContain("unknown target type ℕ for A");

  // 2. Non-erased `Quant` parameters with both polymorphic `f` and 1 concrete caller `f_Nat`, plus static helper `m` (`meet_at_run_time` shape).
  const quantKernel = `import Base\ndef m(a: Quant, b: Quant) -> Quant:\n  a <&> b\ndef f(a: Quant, b: Quant, -A: Kind(a <&> b), x: A) -> A:\n  x\ndef g(a: Quant, b: Quant, -A: Kind(m(a, b)), x: A) -> A:\n  f(a, b, A, x)\ndef main() -> Nat:\n  g(&2, &2, Nat, 3n)\n`;
  const quantSpec = `unfoldable pub f_Nat : ℕ → ℕ\nf_Nat x = x\nunfoldable pub g_Nat : ℕ → ℕ\ng_Nat x = (f_Nat x)\nunfoldable pub main : ℕ\nmain = (g_Nat 3)\nunfoldable pub f : (A : Type 0) → A → A\nf A x = x`;
  const quantRt = [signature("f_Nat", [["x", "u64"]], "u64"), signature("g_Nat", [["x", "u64"]], "u64"), signature("main", [], "u64"), signature("f", [["x", "A"]], "A", ["A"])].join("\n");
  const quantLinks = [
    { bend_name: "f.Nat", antt_name: "f_Nat", rust_name: "f_nat" },
    { bend_name: "g.Nat", antt_name: "g_Nat", rust_name: "g_nat" },
    row("main"),
    row("f"),
  ];
  expect((await check(quantSpec, quantKernel, quantRt, quantLinks)).report).toMatchObject({ functions: 4, equations: 4, confirmed: 4, unread: [], outside: [] });
  const quantForgedMono = (await check(quantSpec.replace("f_Nat x = x", "f_Nat x = 0"), quantKernel, quantRt, quantLinks)).report;
  expect(quantForgedMono.unread.map((p) => p.name)).toContain("back_f_Nat_1");
  expect(quantForgedMono.unread.find((p) => p.name === "back_f_Nat_1")?.reason).toContain("Bend rejected back_f_Nat_1");
  const quantForgedPoly = (await check(quantSpec.replace("f A x = x", "f A x = 0"), quantKernel, quantRt, quantLinks)).report;
  expect(quantForgedPoly.unread[0]?.reason).toContain("numeral 0 at A");
  const quantWrongSig = (await check(quantSpec.replace("f : (A : Type 0) → A → A", "f : (A : Type 0) → ℕ → A"), quantKernel, quantRt, quantLinks)).report;
  expect(quantWrongSig.unread[0]?.reason).toContain("unknown target type ℕ for A");

  // 3. One type parameter called at two concrete types (`Nat` and `Bool`) alongside generic `id`.
  const twoCallsKernel = `import Base\ndef id(-A: Data, x: A) -> A:\n  x\ndef use_n(n: Nat) -> Nat:\n  id(Nat, n)\ndef use_b(b: Bool) -> Bool:\n  id(Bool, b)\n`;
  const twoCallsSpec = `unfoldable pub id_Nat : ℕ → ℕ\nid_Nat x = x\nunfoldable pub id_Bool : Bool → Bool\nid_Bool x = x\nunfoldable pub use_n : ℕ → ℕ\nuse_n n = (id_Nat n)\nunfoldable pub use_b : Bool → Bool\nuse_b b = (id_Bool b)\nunfoldable pub id : (A : Type 0) → A → A\nid A x = x`;
  const twoCallsRt = [signature("id_Nat", [["x", "u64"]], "u64"), signature("id_Bool", [["x", "bool"]], "bool"), signature("use_n", [["n", "u64"]], "u64"), signature("use_b", [["b", "bool"]], "bool"), polyId].join("\n");
  const twoCallsLinks = [
    { bend_name: "id.Nat", antt_name: "id_Nat", rust_name: "id_nat" },
    { bend_name: "id.Bool", antt_name: "id_Bool", rust_name: "id_bool" },
    row("use_n"), row("use_b"), row("id"),
  ];
  expect((await check(twoCallsSpec, twoCallsKernel, twoCallsRt, twoCallsLinks)).report).toMatchObject({ functions: 5, equations: 5, confirmed: 5, unread: [], outside: [] });
  expect((await check(twoCallsSpec.replace("id_Bool x = x", "id_Bool x = false"), twoCallsKernel, twoCallsRt, twoCallsLinks)).report.unread[0]?.reason).toContain("Bend rejected back_id_Bool_1");

  // 4. Two type parameters: uncalled `swap<A, B>` + partially specialized `mk_Nat<A>` + `tag_right<A>`.
  const twoTpKernel = `import Base\ndef swap(-A: Data, -B: Data, p: Pair(A, B)) -> Pair(B, A):\n  (a, b) = p\n  (b, a)\ndef mk(-A: Data, -B: Data, a: A, b: B) -> Pair(A, B):\n  (a, b)\ndef tag_right(-A: Data, a: A) -> Pair(A, Nat):\n  mk(A, Nat, a, 1n)\n`;
  const twoTpSpec = `pub data Pair (A : Type 0) (B : Type 0) : Type 0 where\n  Tuple : A → B → Pair A B\nunfoldable pub swap : (A : Type 0) → (B : Type 0) → Pair A B → Pair B A\nswap A B p = (elim p [ Tuple a b ↦ (Tuple b a) ])\nunfoldable pub mk_Nat : (A : Type 0) → A → ℕ → Pair A ℕ\nmk_Nat A a b = (Tuple a b)\nunfoldable pub tag_right : (A : Type 0) → A → Pair A ℕ\ntag_right A a = (mk_Nat A a 1)`;
  const twoTpRt = [`pub struct Pair<A, B> { pub fst: A, pub snd: B, }
impl<A: Model, B: Model> Model for Pair<A, B> { ghost Value = { specs.Pair A::Value B::Value }; ghost Pair = { λ fst snd. specs.Tuple fst snd }; }`,
    signature("swap", [["p", "Pair<A, B>"]], "Pair<B, A>", ["A", "B"]),
    signature("mk_Nat", [["a", "A"], ["b", "u64"]], "Pair<A, u64>", ["A"]),
    signature("tag_right", [["a", "A"]], "Pair<A, u64>", ["A"])].join("\n");
  const twoTpLinks = [row("swap"), { bend_name: "mk.Nat", antt_name: "mk_Nat", rust_name: "mk_nat" }, row("tag_right")];
  expect((await check(twoTpSpec, twoTpKernel, twoTpRt, twoTpLinks)).report).toMatchObject({ functions: 3, equations: 3, confirmed: 3, unread: [], outside: [] });
  expect((await check(twoTpSpec, twoTpKernel, twoTpRt.replace("Pair<A, u64>", "Pair<A, u32>"), twoTpLinks)).report.unread[0]?.reason).toContain("Rust type u32 does not match Bend Nat");
  expect((await check(twoTpSpec, twoTpKernel, twoTpRt.replace("pub fst: A", "pub fst: B"), twoTpLinks)).report.unread[0]?.reason).toContain("Pair in src/kernel.rt is not Pair in the specs");
  // Forged swapped return type in polymorphic signature (`Pair A B` instead of `Pair B A`):
  expect((await check(twoTpSpec.replace("Pair A B → Pair B A", "Pair A B → Pair A B"), twoTpKernel, twoTpRt, twoTpLinks)).report.unread[0]?.reason).toContain("unknown target type A for B");
  // Forged constructor swap in body (`Tuple a b` instead of `Tuple b a`):
  expect((await check(twoTpSpec.replace("Tuple b a", "Tuple a b"), twoTpKernel, twoTpRt, twoTpLinks)).report.unread[0]?.reason).toContain("Bend rejected back_swap_1");
  // Forged constant in partially specialized generic call (`0` instead of `1`):
  expect((await check(twoTpSpec.replace("mk_Nat A a 1", "mk_Nat A a 0"), twoTpKernel, twoTpRt, twoTpLinks)).report.unread[0]?.reason).toContain("Bend rejected back_tag_right_1");
});

test("roundtrip with laws refuses @unsafe sources, outside laws, and forged skipped_laws manifests", async () => {
  const kernelSrc = `import Base

def pick_first(xs: List<Nat>) -> Nat:
  match xs:
    case []: 0n
    case h <> _: h
`;
  const lawsSrc = `import Base
import ./input.bend as K

law pick_nil:
  {K.pick_first([]) == 0n : Nat}
`;
  const { dir, kernel, crate, laws: lawsPath, cleanup } = await translateCrate(kernelSrc, undefined, lawsSrc);
  try {
    // Positive control: unmodified crate passes roundtrip with core attribution.
    const honest = await roundtrip(engine, kernel, crate, { laws: lawsPath });
    expect(honest.unread).toEqual([]);
    expect(honest.lawsCheckedBy).toEqual({ pick_nil: "core" });

    // 1. Forged skipped_laws entry hiding a normal equational law must be refused.
    writeFileSync(lawsPath, `${lawsSrc}\nlaw hidden_eq:\n  {K.pick_first([1n]) == 2n : Nat}\n`);
    const manifestPath = join(crate, "bend2rattle.manifest.json");
    const manifest = JSON.parse(readFileSync(manifestPath, "utf8"));
    manifest.skipped_laws = [{ name: "hidden_eq", reason: "forged skip" }];
    writeFileSync(manifestPath, JSON.stringify(manifest, null, 2));
    const forged = await roundtrip(engine, kernel, crate, { laws: lawsPath });
    expect(forged.unread.some((p) => p.name === "law hidden_eq")).toBe(true);

    // 2. @unsafe in kernel must be refused directly by roundtrip when laws are checked.
    const unsafeKernel = join(dir, "unsafe_input.bend");
    writeFileSync(unsafeKernel, `${kernelSrc}\n@unsafe def lie() -> {0n == 1n : Nat}:\n  lie()\n`);
    writeFileSync(lawsPath, "import Base\nimport ./unsafe_input.bend as K\n\nlaw pick_nil:\n  {K.pick_first([]) == 0n : Nat}\n");
    const unsafeReport = await roundtrip(engine, unsafeKernel, crate, { laws: lawsPath });
    expect(unsafeReport.unread.some((p) => p.reason.includes("@unsafe"))).toBe(true);

    // 3. Law declared outside LAWS.bend must be refused directly by roundtrip.
    const outsideKernel = join(dir, "outside_input.bend");
    writeFileSync(outsideKernel, `${kernelSrc}\nlaw sneak:\n  {0n == 0n : Nat}\ndef sneak():\n  {==}\n`);
    writeFileSync(lawsPath, "import Base\nimport ./outside_input.bend as K\n\nlaw pick_nil:\n  {K.pick_first([]) == 0n : Nat}\n");
    const outsideReport = await roundtrip(engine, outsideKernel, crate, { laws: lawsPath });
    expect(outsideReport.unread.some((p) => p.reason.includes("outside LAWS.bend"))).toBe(true);
  } finally {
    cleanup();
  }
}, 30_000);
