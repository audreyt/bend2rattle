import { expect, onTestFinished, test } from "bun:test";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { extractIrModule, type IrDef, type IrModule } from "./ir.ts";
import { emitLean } from "./lean.ts";
import { checkLean } from "./lean_check.ts";
import { defaultLock, loadVerifiedBendBundle } from "./loader.ts";
import { mentions } from "./mentions.ts";

const root = resolve(import.meta.dir, "..");
const fixture = join(root, "scripts/lean-fixtures/colors");
const hasLean = Bun.which("lean") !== null;
const domainError = /String\.eq.*domain limits/i;

function scratch(): string {
  const dir = mkdtempSync(join(tmpdir(), "colors-test-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

async function load(kernelPath = join(fixture, "colors.bend"), lawsPath?: string) {
  const bundle = await loadVerifiedBendBundle({
    compilerLockPath: defaultLock, kernelPath, lawsPath, allowUnprovedLaws: Boolean(lawsPath), structural: true,
  });
  return extractIrModule(bundle, { structural: true });
}

function run(args: string[]) {
  return Bun.spawnSync(args, {
    cwd: root, env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000,
  });
}

function cli(out: string, laws: string, check = false) {
  const p = run([process.execPath, "src/cli.ts", "lean", "--kernel", join(fixture, "colors.bend"),
    "--laws", join(fixture, laws), "--out", out, "--json", ...(check ? ["--check"] : [])]);
  const receipt: unknown = JSON.parse(p.stdout.toString());
  return { code: p.exitCode, receipt };
}

function checkClient(source: string, examples: string): void {
  const client = join(scratch(), "Client.lean");
  writeFileSync(client, `${source}\nopen B2R\ndef words (xs : List UInt32) : Text := xs.foldr Text.SCon Text.SNil\n${examples}`);
  const p = run(["lean", "-j1", client]);
  expect(p.exitCode, p.stdout.toString() + p.stderr.toString()).toBe(0);
}

test.if(hasLean)("an unknown tag may leave two constructors with the same classification", async () => {
  const kernel = join(fixture, "paint.bend");
  const source = emitLean(await load(kernel, join(fixture, "paint-law.bend")));
  expect((await checkLean(source, 1)).checked).toBe(1);
  checkClient(source, `
def red := words [114, 101, 100]
def blue := words [98, 108, 117, 101]
example : ∀ s, String_eq s red = false → String_eq s blue = false → vivid (hue s) = false := law_muted
example : String_eq blue red = false ∧ vivid (hue blue) = true := ⟨rfl, rfl⟩
example : vivid (hue (words [103, 114, 97, 121])) = false := rfl
example : vivid (hue (words [])) = false := rfl
`);
  const missing = emitLean(await load(kernel, join(fixture, "paint-missing.bend")));
  await expect(checkLean(missing, 1)).rejects.toThrow(/law_muted.*unsolved goals[\s\S]*⊢ False/);
}, 30_000);

test.if(hasLean)("the published reader has both (and only both) exclusions; blue refutes the one-premise law", () => {
  const out = join(scratch(), "published");
  expect(cli(out, "laws.bend")).toMatchObject({
    code: 0, receipt: { check: { expectedLaws: 3, checkedLaws: 3, axioms: [] } },
  });
  const source = readFileSync(join(out, "B2R.lean"), "utf8");
  checkClient(source, `
def red := words [114, 101, 100]
def blue := words [98, 108, 117, 101]
example : hue red = Hue.Red := law_known
example : cold (words [66, 108, 117, 101]) = false := law_exact
example : ∀ s, String_eq s red = false → String_eq s blue = false → hue s = Hue.Other := law_unknown
example : String_eq blue red = false ∧ hue blue ≠ Hue.Other := ⟨rfl, by intro h; cases h⟩
example : String_eq red blue = false ∧ hue red ≠ Hue.Other := ⟨rfl, by intro h; cases h⟩
`);
  // A previous successful audit is not a receipt for a different law.
  expect(cli(out, "no-blue.bend", true)).toMatchObject({ code: 1, receipt: { ok: false, stage: "compare" } });
  expect(readFileSync(join(out, "B2R.lean"), "utf8")).toBe(source);
}, 60_000);

test.if(hasLean)("Lean rejects the missing blue exclusion without publishing", () => {
  const out = join(scratch(), "unpublished");
  expect(cli(out, "no-blue.bend")).toMatchObject({ code: 1, receipt: { ok: false, stage: "lean_check" } });
  expect(existsSync(out)).toBe(false);
}, 40_000);

test.if(hasLean)("literal contents are word data, across chunk boundaries and outside ASCII", async () => {
  const text = '"\\\n-- #check Nat /- sorry -/ 🦀é水';
  const kernel = join(scratch(), "tag.bend");
  writeFileSync(kernel, `import Base\n\ndef tag(+s: String) -> Bool:\n  String.eq(s, ${JSON.stringify(text)})\n`);
  const source = emitLean(await load(kernel));
  await checkLean(source, 0);
  const codes = (s: string) => [...s].map((ch) => ch.codePointAt(0)).join(", ");
  checkClient(source, `
example : tag (words [${codes(text)}]) = true := rfl
example : tag (words [${codes(text.normalize("NFD"))}]) = false := rfl
example : tag (words [${codes(text.slice(0, -1))}]) = false := rfl
example : String_eq (words []) (words []) = true := rfl
example : String_eq (words [0, 55296, 4294967295]) (words [0, 55296, 4294967295]) = true := rfl
example : String_eq (words [55296]) (words [65533]) = false := rfl
example : String_eq (words [4294967295]) (words [1114111]) = false := rfl
`);
}, 60_000);

const tag = `import Base\n\ndef tag(+s: String) -> Bool:\n  String.eq(s, "a")\n`;
test.each([
  "def size(+s: String) -> Nat:\n  String.length(s)",
  "def cat(+s: String) -> String:\n  String.append(s, s)",
  "def keep(xs: List<&2, String>) -> List<&2, String>:\n  xs",
  "def bump(n: U32) -> U32:\n  U32.add(n, 1)",
  "def keep_char(c: Char) -> Char:\n  c",
])("a supported reader does not admit an unrelated operation: %s", async (other) => {
  const kernel = join(scratch(), "reader.bend");
  writeFileSync(kernel, `${tag}\n${other}\n`);
  const ir = await load(kernel);
  expect(() => emitLean(ir)).toThrow(domainError);
});

test("a String bound does not discharge an independent U32 law binder", async () => {
  const ir = await load(join(fixture, "colors.bend"), join(fixture, "mixed.bend"));
  expect(() => emitLean(ir)).toThrow(domainError);
});

test("only the registered full-width bound applied to its own String binder is intrinsic", async () => {
  const ir = await load(join(fixture, "colors.bend"), join(fixture, "laws.bend"));
  const bound = ir.limitDefs?.[0];
  const law = ir.laws.find((l) => l.limits?.length);
  const limit = law?.limits?.[0];
  if (!bound || !law || !limit || limit.lhs.kind !== "Call") throw new Error("expected a checked String binder limit");
  const narrower = structuredClone(bound);
  const changed = mentions(narrower.body, (e) => {
    if (e.kind !== "U32Lit" || e.value !== 0xffff_ffff) return false;
    e.value = 127;
    return true;
  });
  expect(changed).toBe(true);
  expect(() => emitLean({ ...ir, limitDefs: [narrower], limitDefByName: new Map([[bound.shortName, narrower]]) })).toThrow(domainError);
  expect(() => emitLean({ ...ir, limitDefByName: new Map([[bound.shortName, narrower]]) })).toThrow(domainError);
  for (const limits of [[], [{ ...limit, differs: true }], [{ ...limit, lhs: { ...limit.lhs, args: [] } }],
    [{ ...limit, lhs: { ...limit.lhs, args: [{ kind: "Var" as const, name: "other" }] } }]]) {
    expect(() => emitLean({ ...ir, laws: [{ ...law, limits }] })).toThrow(domainError);
  }
  expect(() => emitLean({ ...ir, laws: [{ ...law, hypotheses: [limit, ...law.hypotheses] }] })).toThrow(domainError);
});

function replaceDef(ir: IrModule, def: IrDef): IrModule {
  return { ...ir, defs: ir.defs.map((d) => d.shortName === def.shortName ? def : d),
    defByName: new Map(ir.defByName).set(def.shortName, def) };
}

test.if(hasLean)("the emitted comparison uses the checked equality body, not its name", async () => {
  const ir = await load(join(fixture, "colors.bend"), join(fixture, "laws.bend"));
  const eq = ir.defs.find((d) => d.fullName === "Char.is_eq");
  if (!eq) throw new Error("expected checked character equality");
  const changed = replaceDef(ir, { ...eq, body: { kind: "BoolLit", value: false } });
  await expect(checkLean(emitLean(changed), ir.laws.length)).rejects.toThrow();
}, 40_000);

test("a literal outside the word domain is rejected rather than wrapped", async () => {
  const ir = await load();
  const d = ir.defs.find((d) => d.literal !== undefined);
  if (!d || d.body.kind !== "Ctor") throw new Error("expected checked literal constructors");
  for (const value of [-1, 2 ** 32, 0.5]) {
    const changed = replaceDef(ir, { ...d, body: { ...d.body, args: [{ kind: "U32Lit", value }, ...d.body.args.slice(1)] } });
    expect(() => emitLean(changed)).toThrow(domainError);
  }
});
