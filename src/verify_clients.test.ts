import { expect, onTestFinished, test } from "bun:test";
import { mkdirSync, mkdtempSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, relative } from "node:path";
import { resolveAnTT } from "./antt_lock.ts";
import { linkFixture } from "./link-fixture.test.ts";
import { sha256Hex } from "./loader.ts";
import { proveCrate, type ProveResult, type TheoremOutcome } from "./prove.ts";
import { auditClients, clientOutcome, loadClients } from "./verify_clients.ts";

const hasAnTT = Boolean(resolveAnTT());
const imports = `from Prim.Native.Nat use ℕ
from std.Path use refl, ◌≡◌
`;
const reserve = `${imports}from specs use value

pub exactDeclName : (n : ℕ) → value n ≡ n
unfolding value
exactDeclName n = grind

extra : ℕ
extra = 0
`;
const other = `${imports}pub exactDeclName : (n : ℕ) → n ≡ n
exactDeclName n = refl
`;
const file = "Reserve.antt";
const theorem = "exactDeclName";
const single = { file, theorems: [theorem] } as const;
const manifest = { format: "b2r-clients-v1", modules: [single] } as const;

function fixture() {
  const root = mkdtempSync(join(tmpdir(), "b2r-clients-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const dir = join(root, "clients");
  mkdirSync(dir);
  const json = join(dir, "clients.json");
  const source = join(dir, file);
  function setup(data: unknown = manifest, text = other) {
    writeFileSync(json, JSON.stringify(data));
    writeFileSync(source, text);
  }
  return { root, dir, json, source, setup };
}

async function check(value: string, modules: readonly { readonly file: string; readonly theorems: readonly string[] }[]) {
  const { root, dir, setup } = fixture();
  setup({ ...manifest, modules }, reserve);
  writeFileSync(join(dir, "Other.antt"), other);
  mkdirSync(join(root, "specs"));
  writeFileSync(join(root, "specs/Lib.antt"), `from Prim.Native.Nat use ℕ, ◌+◌
unfoldable pub value : ℕ → ℕ
value n = ${value}
`);
  const clients = loadClients(dir);
  const result = await proveCrate({ dir: root, proofs: clients.paths, bindings: clients.bindings, noCache: true });
  return { clients, result };
}

const pair = [{ ...single, file: "Other.antt" }, { file, theorems: ["extra", theorem] }] as const;

const binding = { file, theorem, law: "Value.unchanged" } as const;
test("only proof paths are absolute; bindings retain the exact manifest labels", () => {
  const { dir, source, setup } = fixture();
  const bindings = [binding, { ...binding, law: "another" }];
  setup({ ...manifest, bindings });
  const clients = loadClients(relative(process.cwd(), dir));
  expect(clients.paths).toEqual([source]);
  expect(clients.bindings).toEqual(bindings);
});

test("no binding request is made when bindings are omitted", () => {
  const { dir, setup } = fixture();
  setup();
  expect(loadClients(dir).bindings).toBeUndefined();
});

for (const [problem, bindings] of [
  ["empty", []], ["null", null], ["not a list", binding], ["malformed row", [null]],
  ["unexpected field", [{ ...binding, path: file }]], ["missing law", [{ file, theorem }]],
  ["unlisted file", [{ ...binding, file: "Wrong.antt" }]], ["path", [{ ...binding, file: "./" + file }]],
  ["wrong file for a listed theorem", [{ ...binding, file: "Other.antt", theorem: "extra" }]],
  ["name prefix", [{ ...binding, theorem: "exact" }]], ["blank law", [{ ...binding, law: " " }]],
  ["law path", [{ ...binding, law: "../LAWS.bend" }]], ["duplicate law", [binding, { ...binding, theorem: "extra" }]],
] as const) {
  test(`rejects invalid bindings: ${problem}`, () => {
    const { dir, setup } = fixture();
    setup({ ...manifest, modules: pair, bindings }, reserve);
    writeFileSync(join(dir, "Other.antt"), other);
    expect(() => loadClients(dir)).toThrow(/binding/i);
  });
}

test.if(hasAnTT)("attests every reported definition, including private helpers, by file and not report order", async () => {
  const { clients, result } = await check("n", pair);
  expect(auditClients(clients, result)).toEqual([
    { ...pair[0], sha256: sha256Hex(other) },
    { ...pair[1], sha256: sha256Hex(reserve) },
  ]);
});

test.if(hasAnTT)("an otherwise successful check cannot omit a helper from clients.json", async () => {
  const { clients, result } = await check("n", [pair[0], single]);
  expect(result.exitCode).toBe(0);
  expect(() => auditClients(clients, result)).toThrow(/Reserve\.antt.*extra/);
});

test.if(hasAnTT)("a mutant refutes only the named file's declaration even when another has the same name", async () => {
  const { result } = await check("n + 1", pair);
  expect(result.exitCode).toBe(1);
  expect(clientOutcome(result, file, theorem).status).toBe("refuted");
  expect(clientOutcome(result, "Other.antt", theorem).status).toBe("proved");
});

test.if(hasAnTT)("a comment-only client cannot satisfy a declaration even when AnTT exits successfully", async () => {
  const { dir, root, setup } = fixture();
  setup(manifest, "-- no definitions\n");
  mkdirSync(join(root, "specs"));
  writeFileSync(join(root, "specs/Lib.antt"), "-- empty\n");
  const clients = loadClients(dir);
  const result = await proveCrate({ dir: root, proofs: clients.paths, noCache: true });
  expect(result.exitCode).toBe(0);
  expect(() => auditClients(clients, result)).toThrow(/Reserve\.antt.*exactDeclName/);
});

const proved: TheoremOutcome = { file, name: theorem, declName: theorem, status: "proved" };
const clean: ProveResult = {
  exitCode: 0, dir: "crate", crateName: "crate", note: "", elapsedSec: 0,
  source: { checkedSpec: true, checkedLaws: false, summary: "" },
  spec: { ok: true, declarations: 1, verdict: "accepted" },
  trust: { nativeExtensions: ["nat"], nativeUsed: [], cacheUsed: false, axioms: [], holes: 0 },
  laws: [], theorems: [proved],
};

for (const [why, patch] of [
  ["unsuccessful exit", { exitCode: 3 }],
  ["bad spec", { spec: { ...clean.spec, ok: false } }],
  ["a law failure", { laws: [{ ...proved, status: "unproved" }] }],
  ["a hole", { trust: { ...clean.trust, holes: 1 } }],
  ["an axiom", { trust: { ...clean.trust, axioms: ["assumed"] } }],
  ["cached trust", { trust: { ...clean.trust, cacheUsed: true } }],
  ["a failed client", { theorems: [{ ...proved, status: "refuted" }] }],
  ["a prefix instead of the declaration name", { theorems: [{ ...proved, declName: theorem + "_extra" }] }],
  ["a different file with the same basename", { theorems: [{ ...proved, file: "theorems/" + file }] }],
  ["an unlisted file", { theorems: [proved, { ...proved, file: "Other.antt" }] }],
  ["a repeated outcome", { theorems: [proved, proved] }],
] as const) {
  test(`refuses a client report with ${why}`, () => {
    const { setup, dir } = fixture();
    setup();
    const clients = loadClients(dir);
    expect(() => auditClients(clients, { ...clean, ...patch })).toThrow();
  });
}

test("duplicate rows cannot substitute for a missing declaration with the same total count", () => {
  const { setup, dir } = fixture();
  setup({ ...manifest, modules: [pair[1]] }, reserve);
  const clients = loadClients(dir);
  expect(() => auditClients(clients, { ...clean, theorems: [proved, proved] })).toThrow();
});

for (const [reason, rows] of [
  ["ambiguous", [proved, { ...proved, status: "refuted" }]],
  ["missing", [{ ...proved, declName: `${theorem}_extra` }]],
  ["file-level error", [{ ...proved, name: "(file)", declName: "", status: "unproved" }]],
] as const) {
  test(`a mutant's ${reason} outcome is not a unique match`, () => {
    const result = { ...clean, exitCode: 1, theorems: rows } as const;
    expect(() => clientOutcome(result, file, theorem)).toThrow(/Reserve\.antt.*exactDeclName/);
  });
}

for (const [reason, data] of [
  ["wrong version", { ...manifest, format: "v2" }],
  ["unknown key", { ...manifest, sha256: "not a pin" }],
  ["empty list", { ...manifest, modules: [] }],
  ["non-array modules", { ...manifest, modules: single }],
  ["invalid module", { ...manifest, modules: [null] }],
  ["unexpected module key", { ...manifest, modules: [{ ...single, path: file }] }],
  ["duplicate file", { ...manifest, modules: [single, single] }],
  ["case collision", { ...manifest, modules: [single, { ...single, file: "reserve.antt" }] }],
  ["empty declarations", { ...manifest, modules: [{ file, theorems: [] }] }],
  ["repeated declaration", { ...manifest, modules: [{ file, theorems: [theorem, theorem] }] }],
  ["blank name", { ...manifest, modules: [{ file, theorems: [" "] }] }],
  ["number as name", { ...manifest, modules: [{ file, theorems: [1] }] }],
] as const) {
  test(`rejects invalid clients.json: ${reason}`, () => {
    const { setup, dir } = fixture();
    setup(data);
    expect(() => loadClients(dir)).toThrow(/clients\.json|duplicate|collision/i);
  });
}

test("refuses a shadowed manifest key even if its last value is valid", () => {
  const { setup, dir, json } = fixture();
  setup();
  writeFileSync(json, `{"mod\\u0075les":[],${JSON.stringify(manifest).slice(1)}`);
  expect(() => loadClients(dir)).toThrow(/duplicate/i);
});

test.each(["../A.antt", "/A.antt", "A/B.antt", "A\\B.antt", "C:A.antt", "Lib.antt", "NUL.antt",
  "A-B.antt", "1.antt", "A.ANTT", "A.antt\0"])("rejects unsafe or remapped module name %p", (bad) => {
  const { setup, dir } = fixture();
  setup({ ...manifest, modules: [{ ...single, file: bad }] });
  expect(() => loadClients(dir)).toThrow(/unsafe|invalid.*file/i);
});

test("an empty client directory cannot satisfy verification", () => {
  const { dir } = fixture();
  expect(() => loadClients(dir)).toThrow(/clients\.json/);
});

test("every declared client must be present", () => {
  const { dir, json } = fixture();
  writeFileSync(json, JSON.stringify(manifest));
  expect(() => loadClients(dir)).toThrow(/Reserve\.antt/);
});

test("refuses an unlisted client already present at load time", () => {
  const { dir, setup } = fixture();
  setup();
  writeFileSync(join(dir, "Extra.antt"), other);
  expect(() => loadClients(dir)).toThrow(/Unexpected.*Extra\.antt/);
});

test("refuses a replacement file even when its bytes are restored", () => {
  const { dir, setup, root, source } = fixture();
  setup();
  const clients = loadClients(dir);
  renameSync(source, join(root, "original"));
  writeFileSync(source, other);
  expect(() => auditClients(clients, clean)).toThrow(/changed/);
});

for (const target of ["clients.json", file, "directory"]) {
  test(`refuses a symbolic link in place of ${target}`, () => {
    const { root, dir, setup, source } = fixture();
    setup();
    const alias = join(root, "alias");
    const path = join(dir, target);
    if (target === "directory") linkFixture(source, alias, "dir");
    else {
      renameSync(path, alias);
      linkFixture(alias, path);
    }
    expect(() => loadClients(target === "directory" ? alias : dir)).toThrow(/regular|link|directory/i);
  });
}

for (const [name, text] of [
  [file, other + "-- changed\n"],
  ["clients.json", JSON.stringify(manifest, null, 2)],
  ["Extra.antt", other],
] as const) {
  test(`refuses changed inputs after load: ${name}`, () => {
    const { dir, setup } = fixture();
    setup();
    const clients = loadClients(dir);
    writeFileSync(join(dir, name), text);
    expect(() => auditClients(clients, clean)).toThrow(/changed|unexpected|extra/i);
  });
}
