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
const contract = `pub fn pick(b: bool, n: u64) -> u64
    ensures def_eq { result ≡ specs.pick (b) (n) }`;
const link = { bend_name: "pick", antt_name: "pick", rust_name: "pick" };

async function check(equations: string, kernel = source, rt = contract, links = [link], lawsSource?: string, statements: Record<string, string> = {}) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-rt-test-"));
  try {
    const path = join(dir, "input.bend");
    writeFileSync(path, kernel);
    for (const sub of ["src", "specs"]) mkdirSync(join(dir, sub));
    writeFileSync(join(dir, "src/kernel.rt"), rt);
    writeFileSync(join(dir, "specs/Lib.antt"), equations);
    writeFileSync(join(dir, "src/lib.rt"), "pub mod kernel;\npub mod laws;\n");
    writeFileSync(join(dir, "src/laws.rt"), Object.entries(statements).map(([name, text]) => `#[total]\npub fn ${name}()\n    ensures {\n        ${text}\n    }\n{}\n`).join("\n"));
    const laws = Object.keys(statements).map((name) => ({ name, placement: "laws_module", rattle_fn: `laws::${name}` }));
    writeFileSync(join(dir, "bend2rattle.manifest.json"), JSON.stringify({ runtime_defs: links, laws }));
    const lawsPath = lawsSource && join(dir, "LAWS.bend");
    if (lawsPath) writeFileSync(lawsPath, lawsSource);
    const report = await roundtrip(engine, path, dir, { laws: lawsPath });
    return { report, back: readFileSync(join(dir, "roundtrip/Back.bend"), "utf8") };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("checks both branches across comments and line breaks", async () => {
  const { report, back } = await check(spec.replace("= n", "= -- answer\n  n"));
  expect(report).toEqual({ functions: 1, equations: 2, confirmed: 2, unread: [], outside: [] });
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
});

test("checks the actual argument order in the contract", async () => {
  const { report } = await check(spec, source, contract.replace("(b) (n)", "(n) (b)"));
  expect(report.unread[0]?.reason).toContain("wrong contract arguments");
});

test("a definition cannot use a name of its caller", async () => {
  const { report } = await check(`abbrev pub lit_n : ℕ\nlit_n = n\n${spec.replace("true n = n", "true n = lit_n")}`);
  expect(report.unread[0]?.reason).toContain("unbound name n");
  const both = await check(`abbrev pub n : ℕ\nn = 0\n${spec}`);
  expect(both.report.unread[0]?.reason).toContain("n is bound and defined");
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
  const names = { keep: ["w", "b"], low: ["w"], pick: ["b", "w", "n"] };
  const rt = Object.entries(names).map(([name, xs]) =>
    `pub fn ${name}(${xs.map((x) => `${x}: T`).join(", ")}) -> T ensures def_eq { result ≡ specs.${name} ${xs.map((x) => `(${x})`).join(" ")} }`).join("\n");
  const rows = Object.keys(names).map((name) => ({ bend_name: name, antt_name: name, rust_name: name }));
  expect((await check(equations("c"), kernel, rt, rows)).report.unread).toEqual([]);
  expect((await check(equations("true"), kernel, rt, rows)).report.unread.map((p) => p.name)).toEqual(["back_pick_2"]);
});

test("a function of LAWS.bend has to say the same too", async () => {
  const laws = "import Base\nimport ./input.bend as K\n\ndef none(b: Bool) -> Nat:\n  K.pick(b, 0n)\n\nlaw open:\n  for b: Bool\n  {none(b) == 0n : Nat}\n";
  const none = { bend_name: "none", antt_name: "none", rust_name: "none" };
  const rt = `${contract}\npub fn none(b: bool) -> u64 ensures def_eq { result ≡ specs.none (b) }`;
  const read = (answer: number) => check(`${spec}\nabbrev pub none : Bool → ℕ\nnone b = pick b ${answer}`, source, rt, [link, none], laws, { open: "(b : Bool) → specs.none b ≡ 0" });
  const { report, back } = await read(0);
  expect(report).toEqual({ functions: 2, equations: 3, confirmed: 3, laws: 1, unread: [], outside: [] });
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
  const { report, back } = await readLaws({ named, inside, computed });
  expect(report.unread).toEqual([]);
  expect(report.laws).toBe(3);
  // The pair and the record of LAWS.bend, from what Rattle has instead.
  expect(back).toContain("given(b, n, Tuple{small_fst, small_snd})");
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

test("a nested let cannot capture a free argument", async () => {
  const body = "(let x = n in (let n = 1 in x))";
  const { report } = await check(spec.replace("= n", `= ${body}`));
  expect(report.confirmed).toBe(2);
  expect(report.unread).toEqual([]);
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
