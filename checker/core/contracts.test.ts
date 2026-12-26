import { expect, test } from "bun:test";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkSpecCore } from "./spec.ts";

const REPO = resolve(import.meta.dir, "../..");
const engine = await compiler();

const kernelCode = `import Base

type Side is Data:
  Left{n: Nat}
  Right{}

type Two is Data:
  Two{a: Nat, b: Nat}

def less(a: Nat, b: Nat) -> Nat:
  Nat.sub(a, b)

def more(a: Nat, b: Nat) -> Nat:
  Nat.add(a, b)

def side(s: Side) -> Nat:
  match s:
    case Left{n}: n
    case Right{}: 0n

def sum(t: Two) -> Nat:
  match t:
    case Two{a, b}: less(a, b)
`;

test("Bend reads src/kernel.rt in full, and refuses a contract that the specification does not have", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-core-contracts-"));
  try {
    const [kernel, crate, workDir] = [join(root, "kernel.bend"), join(root, "crate"), join(root, "work")];
    mkdirSync(workDir);
    writeFileSync(kernel, kernelCode);
    const made = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "contracts", "--kernel", kernel, "--out", crate], { cwd: REPO, stderr: "pipe" });
    if (made.exitCode) throw new Error(made.stderr.toString());
    const honest = await checkSpecCore(engine, kernel, crate, { workDir });
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    const proof = readFileSync(honest.proofFile!, "utf8");
    const items = /def kernel_0\(\) -> List<&2, KItem>:\n {2}\[\n([\s\S]*?)\n {2}\]\n/.exec(proof)![1]!;

    // Each item is wrong in itself, whatever text the file has. No generator is asked.
    const asked = (name: string, list: string, answer: boolean) => `def asked_${name}() -> {kernel_ok([\n${list}\n  ], spec()) == ${answer ? "True" : "False"}{} : Bool}:\n  {==}\n`;
    const changes: [string, string, string][] = [
      ["a_function_twice", 'None{}, "less"', 'None{}, "more"'],
      ["an_unknown_function", 'None{}, "less"', 'None{}, "unknown"'],
      ["the_guard_of_another", 'Some{"more_fits"}, "more"', 'Some{"more_fits"}, "less"'],
      ["an_unknown_guard", 'Some{"more_fits"}', 'Some{"any_fits"}'],
      ["one_input_too_few", 'Member{"a", [], ["u64"], ""}, Member{"b", [], ["u64"], ""}', 'Member{"a", [], ["u64"], ""}'],
      ["swapped_constructors", 'Member{"Left", ["n"], ["u64"], "Left"}, Member{"Right", [], [], "Right"}', 'Member{"Left", ["n"], ["u64"], "Right"}, Member{"Right", [], [], "Left"}'],
      ["a_missing_constructor", ', Member{"Right", [], [], "Right"}', ""],
      ["a_type_that_opens_an_item", '"u64", None{}, "less"', '"u64 { 0 } fn x() -> u64", None{}, "less"'],
      ["an_attribute", '#[derive(Clone, Copy)]', "#[cfg(any())]"],
      ["another_use", "use core::marker::Model;", "use crate::marker::Model;"],
    ];
    const bodies: [string, string[]][] = [
      ["leaves_its_function", ["    0u64 } pub fn x() -> u64 { 0u64"]], ["closes_on_a_line_of_its_own", ["    0u64", "}", "fn x() -> u64 {", "    0u64"]],
      ["has_a_line_comment", ["    0u64 // }"]], ["has_a_block_comment", ["    /* } */ 0u64"]], ["has_a_text", ['    let s = "}"; 0u64']], ["has_an_attribute", ["    #[cfg(any())] 0u64"]],
      ["leaves_a_brace_open", ["    { 0u64"]],
    ];
    const asks = [asked("honest", items, true)];
    for (const [name, from, to] of changes) {
      const changed = items.replace(from, to);
      expect(changed, name).not.toBe(items);
      asks.push(asked(name, changed, false));
    }
    asks.push(...bodies.map(([name, lines]) => `def body_${name}() -> {body_ok(${JSON.stringify(lines)}, Some{0n}) == False{} : Bool}:\n  {==}\n`));
    const path = join(workDir, "Asked.bend");
    writeFileSync(path, `${proof}\n${asks.join("\n")}`);
    await new Source(engine, kernel).checkFile(path);

    const file = join(crate, "src/kernel.rt");
    const text = readFileSync(file, "utf8");
    for (const [label, from, to] of [
      ["swapped inputs", "specs.less (a) (b)", "specs.less (b) (a)"],
      ["the contract of another function", "≡ specs.less (a) (b)", "≡ specs.more (a) (b)"],
      ["another guard", "specs.more_fits (a) (b) ≡ true", "specs.less_fits (a) (b) ≡ true"],
      ["swapped fields", "λ a b. specs.MkTwo a b", "λ a b. specs.MkTwo b a"],
    ] as const) {
      const changed = text.replace(from, to);
      expect(changed, label).not.toBe(text);
      const other = proof.replaceAll(JSON.stringify(text.split("\n").find((l) => l.includes(from))!), JSON.stringify(changed.split("\n").find((l) => l.includes(to))!));
      expect(other, label).not.toBe(proof);
      writeFileSync(path, other);
      await expect(new Source(engine, kernel).checkFile(path), label).rejects.toThrow();
    }
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 120_000);

test("Bend reads a law in src/kernel.rt, and lets none hold another item", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-core-contracts-"));
  try {
    const [kernel, laws, crate, workDir] = [join(root, "kernel.bend"), join(root, "LAWS.bend"), join(root, "crate"), join(root, "work")];
    mkdirSync(workDir);
    writeFileSync(kernel, kernelCode);
    writeFileSync(laws, "import Base\nimport ./kernel.bend as K\n\nlaw side_of_right:\n  {K.side(K.Right{}) == 0n : Nat}\n");
    const made = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--allow-unproved-laws", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "contracts", "--kernel", kernel, "--laws", laws, "--out", crate], { cwd: REPO, stderr: "pipe" });
    if (made.exitCode) throw new Error(made.stderr.toString());
    const honest = await checkSpecCore(engine, kernel, crate, { workDir, lawsPath: laws });
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    const proof = readFileSync(honest.proofFile!, "utf8");
    const item = /KLaw\{\[\], "law_side_of_right", Some\{"side_of_right"\}, \["([^"]*)"\]\}/.exec(proof)!;
    const asked = (name: string, law: string, answer: boolean) => `def asked_${name}() -> {item_closed(${law}) == ${answer ? "True" : "False"}{} : Bool}:\n  {==}\n`;
    const claims = (claim: string) => item[0].replace(item[1]!, claim);
    const path = join(workDir, "Asked.bend");
    writeFileSync(path, [proof,
      asked("honest", item[0], true),
      asked("another_item", claims(" true ≡ true } {} pub fn less(a: u64, b: u64) -> u64 { b "), false),
      asked("a_comment", claims(" true ≡ true // "), false),
      asked("a_note_with_another_line", item[0].replace("KLaw{[]", 'KLaw{["// a note\\nfn x() {}"]'), false),
      asked("a_note", item[0].replace("KLaw{[]", 'KLaw{["// a note"]'), true),
      asked("no_claim", item[0].replace(`["${item[1]}"]`, "[]"), false),
      asked("a_label_with_a_clause", item[0].replace('Some{"side_of_right"}', 'Some{"a requires b"}'), false),
      `def asked_the_name_of_a_function() -> {no_dups(rust_names(${item[0].replace("law_side_of_right", "less")} <> kernel())) == False{} : Bool}:\n  {==}\n`,
    ].join("\n"));
    await new Source(engine, kernel, laws).checkFile(path);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 120_000);

test("contracts.bend refuses swapped Rust names, non-Infallible Never, duplicate binders, and injected types", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-core-contracts-hard-"));
  try {
    const [kernel, crate, workDir] = [join(root, "kernel.bend"), join(root, "crate"), join(root, "work")];
    mkdirSync(workDir);
    writeFileSync(kernel, `import Base

type Box is Data:
  Two{a: Nat, b: Nat}
  Unit2{}

type Tag is Data:
  Tag{}

def less(a: Nat, b: Nat) -> Nat:
  Nat.sub(a, b)

def more(a: Nat, b: Nat) -> Nat:
  Nat.add(a, b)

def fst(x: Box) -> Nat:
  match x:
    case Two{a, b}: a
    case Unit2{}: 0n

def tag(t: Tag) -> Nat:
  match t:
    case Tag{}: 0n
`);
    const made = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "hard", "--kernel", kernel, "--out", crate], { cwd: REPO, stderr: "pipe" });
    if (made.exitCode) throw new Error(made.stderr.toString());

    const honest = await checkSpecCore(engine, kernel, crate, { workDir });
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    const proof = readFileSync(honest.proofFile!, "utf8");
    const items = /def kernel_0\(\) -> List<&2, KItem>:\n {2}\[\n([\s\S]*?)\n {2}\]\n/.exec(proof)![1]!;
    const asked = (name: string, list: string, answer: boolean) =>
      `def asked_${name}() -> {kernel_ok([\n${list}\n  ], spec()) == ${answer ? "True" : "False"}{} : Bool}:\n  {==}\n`;

    const badItems: [string, string, string][] = [
      ["narrowed_parameter", 'Member{"a", [], ["u64"], ""}', 'Member{"a", [], ["u32"], ""}'],
      ["narrowed_result", '"u64", None{}, "less"', '"u32", None{}, "less"'],
      ["narrowed_field", 'Member{"Two", ["a", "b"], ["u64", "u64"], "Two"}',
        'Member{"Two", ["a", "b"], ["u64", "u32"], "Two"}'],
      ["swapped_rust_name", 'KFn{True{}, [], "less", [Member{"a", [], ["u64"], ""}, Member{"b", [], ["u64"], ""}], "u64", None{}, "less"',
        'KFn{True{}, [], "other", [Member{"a", [], ["u64"], ""}, Member{"b", [], ["u64"], ""}], "u64", None{}, "less"'],
      ["never_without_infallible", 'KType{["#[derive(Clone, Copy)]"], Enum{}, "Tag", [Member{"MkTag", [], [], "MkTag"}], False{}}',
        'KType{["#[derive(Clone, Copy)]"], Never{}, "Tag", [Member{"Tag", ["x"], ["u64"], "MkTag"}], False{}}'],
      ["dup_model_binder", 'Member{"Two", ["a", "b"], ["u64", "u64"], "Two"}',
        'Member{"Two", ["a", "a"], ["u64", "u64"], "Two"}'],
      ["enum_comma_type", 'Member{"Two", ["a", "b"], ["u64", "u64"], "Two"}',
        'Member{"Two", ["a", "b"], ["u64, u64", "u64"], "Two"}'],
      ["fn_extra_param_in_type", 'Member{"a", [], ["u64"], ""}, Member{"b", [], ["u64"], ""}',
        'Member{"a", [], ["u64, c: u64"], ""}, Member{"b", [], ["u64"], ""}'],
      ["fn_empty_param_type", 'Member{"a", [], ["u64"], ""}, Member{"b", [], ["u64"], ""}',
        'Member{"a", [], [], ""}, Member{"b", [], ["u64"], ""}'],
      ["fn_dup_param_name", 'Member{"a", [], ["u64"], ""}, Member{"b", [], ["u64"], ""}',
        'Member{"a", [], ["u64"], ""}, Member{"a", [], ["u64"], ""}'],
    ];
    const asks = [asked("honest", items, true)];
    for (const [name, from, to] of badItems) {
      const changed = items.replace(from, to);
      expect(changed, name).not.toBe(items);
      asks.push(asked(name, changed, false));
    }
    const path = join(workDir, "HardAsked.bend");
    writeFileSync(path, `${proof}\n${asks.join("\n")}`);
    await new Source(engine, kernel).checkFile(path);

    // End-to-end crate forgery 1: swap pub fn less and pub fn more in src/kernel.rt + manifest.
    const swapCrate = join(root, "crate-swap");
    cpSync(crate, swapCrate, { recursive: true });
    const swapRt = readFileSync(join(swapCrate, "src/kernel.rt"), "utf8")
      .replace("pub fn less(", "pub fn __tmp__(")
      .replace("pub fn more(", "pub fn less(")
      .replace("pub fn __tmp__(", "pub fn more(");
    writeFileSync(join(swapCrate, "src/kernel.rt"), swapRt);
    const swapMf = JSON.parse(readFileSync(join(swapCrate, "bend2rattle.manifest.json"), "utf8"));
    for (const r of swapMf.runtime_defs) {
      if (r.rust_name === "less") r.rust_name = "more";
      else if (r.rust_name === "more") r.rust_name = "less";
    }
    writeFileSync(join(swapCrate, "bend2rattle.manifest.json"), JSON.stringify(swapMf, null, 2));
    const swapRep = await roundtrip(engine, kernel, swapCrate);
    expect(swapRep.unread.length, "swapped Rust names must be refused").toBeGreaterThan(0);

    // End-to-end crate forgery 2: duplicate lambda binder in enum impl Model.
    const dupCrate = join(root, "crate-dup");
    cpSync(crate, dupCrate, { recursive: true });
    const dupRt = readFileSync(join(dupCrate, "src/kernel.rt"), "utf8")
      .replace(/ghost Two = \{ λ \w+ \w+\. specs\.Two \w+ \w+ \};/, "ghost Two = { λ a a. specs.Two a a };")
      .replace(/Box::Two\((\w+), _\) => \1,/, "Box::Two(_, b) => b,");
    writeFileSync(join(dupCrate, "src/kernel.rt"), dupRt);
    const dupRep = await roundtrip(engine, kernel, dupCrate);
    expect(dupRep.unread.length, "duplicate model binder must be refused").toBeGreaterThan(0);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 120_000);

test("accepts Rust/AnTT reserved-name disambiguation while refusing sibling swaps", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-contracts-disambig-"));
  try {
    const kernel = join(root, "kernel.bend");
    const crate = join(root, "crate");
    writeFileSync(kernel, `import Base

def max(n: Nat) -> Nat:
  Nat.add(n, 1n)

def k_max(n: Nat) -> Nat:
  Nat.min(n, 8n)

def Uses(n: Nat) -> Nat:
  n

def probe(n: Nat) -> Nat:
  Uses(max(k_max(n)))
`);
    const made = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "disambig", "--kernel", kernel, "--out", crate], { cwd: REPO, stderr: "pipe" });
    if (made.exitCode) throw new Error(made.stderr.toString());

    const rep = await roundtrip(engine, kernel, crate);
    expect(rep.unread).toEqual([]);
    expect(rep.outside).toEqual([]);
    expect(rep.checkedBy).toEqual({ k_max: "core", k_max_2: "core", Uses: "core", probe: "core" });

    // Swapping sibling names `foo` <-> `foo_2` where both exist must still be refused.
    const sibKernel = join(root, "sib.bend");
    const sibCrate = join(root, "sib-crate");
    writeFileSync(sibKernel, `import Base

def foo(n: Nat) -> Nat:
  Nat.add(n, 1n)

def foo_2(n: Nat) -> Nat:
  Nat.add(n, 2n)
`);
    const made2 = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "sib", "--kernel", sibKernel, "--out", sibCrate], { cwd: REPO, stderr: "pipe" });
    if (made2.exitCode) throw new Error(made2.stderr.toString());
    const rt = readFileSync(join(sibCrate, "src/kernel.rt"), "utf8")
      .replace("pub fn foo(", "pub fn __tmp__(")
      .replace("pub fn foo_2(", "pub fn foo(")
      .replace("pub fn __tmp__(", "pub fn foo_2(");
    writeFileSync(join(sibCrate, "src/kernel.rt"), rt);
    const mf = JSON.parse(readFileSync(join(sibCrate, "bend2rattle.manifest.json"), "utf8"));
    for (const r of mf.runtime_defs) {
      if (r.rust_name === "foo") r.rust_name = "foo_2";
      else if (r.rust_name === "foo_2") r.rust_name = "foo";
    }
    writeFileSync(join(sibCrate, "bend2rattle.manifest.json"), JSON.stringify(mf, null, 2));
    const swapRep = await roundtrip(engine, sibKernel, sibCrate);
    expect(swapRep.unread.length, "swapping foo and foo_2 must be refused").toBeGreaterThan(0);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 60_000);

test("no_dups stays fast at large arity and still catches duplicates", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-nodups-"));
  try {
    const n = 500;
    const distinct = Array.from({ length: n }, (_, i) => `"p${i}"`).join(", ");
    const withDup = Array.from({ length: n }, (_, i) => `"p${i === n - 1 ? 0 : i}"`).join(", ");
    const syntax = readFileSync(join(import.meta.dir, "syntax.bend"), "utf8");
    const file = join(root, "Check.bend");
    writeFileSync(file, `${syntax}
def ok_distinct() -> {no_dups([${distinct}]) == True{} : Bool}:
  {==}
def bad_dup() -> {no_dups([${withDup}]) == False{} : Bool}:
  {==}
`);
    const t0 = performance.now();
    const { bend, base, seen } = engine;
    const book = { ...base, order: [...base.order], ctrs: { ...base.ctrs }, tlds: { ...base.tlds }, tmps: {} };
    await bend.book_load(book, file, "", new Map(seen));
    bend.book_valid(book, base.order.length);
    expect(book.hols).toBe(0);
    expect(performance.now() - t0).toBeLessThan(4_000);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 30_000);
