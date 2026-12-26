import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source, type Engine } from "../book.ts";
import { contracts } from "../contracts.ts";
import { roundtrip } from "../roundtrip.ts";

const REPO = resolve(import.meta.dir, "../..");
const FLOAT = "ghost { use RattleIeee.Float as b2r_float };";
const COMPARE = "ghost { use RattleIeee.Compare as b2r_compare };";

test("reads the canonical IEEE import for inline F32 laws and preserves module read-back", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-inline-ieee-"));
  try {
    const kernel = join(root, "kernel.bend");
    const laws = join(root, "LAWS.bend");
    const proof = join(root, "PROOF.bend");
    writeFileSync(kernel, "import Base\n\ndef gt_zero(x: F32) -> Bool:\n  F32.is_gt(x, 0.0)\n");
    writeFileSync(laws, "import Base\nimport ./kernel.bend as K\n\nlaw gt_zero_refl:\n  for +x: F32\n  {K.gt_zero(x) == K.gt_zero(x) : Bool}\n");
    writeFileSync(proof, "import Base\nimport ./LAWS.bend as L\n\ndef L.gt_zero_refl(x):\n  {==}\n");

    for (const module of [false, true]) {
      for (const proved of [true, false]) {
        const label = `${module ? "module" : "inline"}-${proved ? "proved" : "unproved"}`;
        const crate = join(root, label);
        const out = Bun.spawnSync([process.execPath, join(REPO, "src/cli.ts"), "--structural", "--read-back", "--require-core",
          "--crate-name", "inline_ieee", "--kernel", kernel, "--laws", laws, "--out", crate,
          ...(module ? ["--laws-module"] : []), ...(proved ? ["--proof", proof] : ["--allow-unproved-laws"])],
        { cwd: REPO, env: process.env, stdout: "pipe", stderr: "pipe" });
        expect(out.exitCode, `${label}:\n${out.stderr}`).toBe(0);
        expect(out.stdout.toString(), label).toMatch(/ROUNDTRIP functions=1 equations=1 confirmed=1 core=1 reader=0 laws=1\b/);
        expect(out.stdout.toString(), label).toContain("outside=0 unread=0");
        const manifest = JSON.parse(readFileSync(join(crate, "bend2rattle.manifest.json"), "utf8"));
        expect(manifest.bend_proof_verified, label).toBe(proved);
        expect(manifest.laws, label).toMatchObject([{ name: "gt_zero_refl", placement: module ? "laws_module" : "pure_lemma_witness" }]);
        expect(readFileSync(join(crate, module ? "src/laws.rt" : "src/kernel.rt"), "utf8"), label).toContain(FLOAT);
      }
    }

    const crate = join(root, "inline-proved");
    const path = join(crate, "src/kernel.rt");
    const original = readFileSync(path, "utf8");
    const engine = await compiler();
    const check = () => roundtrip(engine, kernel, crate, { laws, proved: true });
    expect((await check()).lawsCheckedBy).toEqual({ gt_zero_refl: "core" });
    await checkGhostItems(engine, kernel, laws, join(crate, "roundtrip"));
    const changes = [
      ["wrong module", original.replace("RattleIeee.Float as", "RattleIeee.Bits as")],
      ["wrong alias", original.replace("as b2r_float", "as b2r_other")],
      ["unrelated ghost import", original.replace(FLOAT, "ghost { from RattleGenerated.Prelude use Bool };")],
      ["nested extra import", original.replace(FLOAT, FLOAT.replace(" };", "; use other as intruder };"))],
      ["duplicate", original.replace(FLOAT, `${FLOAT}\n${FLOAT}`)],
      ["too soon", `${FLOAT}\n${original.replace(`${FLOAT}\n`, "")}`],
      ["too late", `${original.replace(`${FLOAT}\n`, "")}\n${FLOAT}\n`],
      ["missing import", original.replace(`${FLOAT}\n`, "")],
      ["model qualified through specs", original.replace(`${FLOAT}\n`, "").replace("b2r_float.Float", "specs.b2r_float.Float")],
      ["unused pinned import", original.replace(FLOAT, `${COMPARE}\n${FLOAT}`)],
    ] as const;
    for (const [label, changed] of changes) {
      expect(changed, label).not.toBe(original);
      writeFileSync(path, changed);
      const bad = await check();
      expect(bad.laws ?? 0, label).toBe(0);
      expect(bad.unread[0], label).toMatchObject({ name: "crate", reason: expect.stringContaining("in src/kernel.rt") });
    }

    // Exercise import order with both aliases referenced, independently of which float laws the core supports.
    const both = original.replace("≡ (specs.gt_zero (x)))", "≡ (b2r_compare.lt (x) (x)))").replace(FLOAT, `${COMPARE}\n${FLOAT}`);
    expect(() => contracts(both)).not.toThrow();
    expect(() => contracts(both.replace(`${COMPARE}\n${FLOAT}`, `${FLOAT}\n${COMPARE}`))).toThrow("wrong ghost imports in src/kernel.rt");
    expect(() => contracts(original.replace("ensures gt_zero_refl", "ensures def_eq"))).toThrow("cannot read the contract");

    writeFileSync(path, original.replace("≡ (specs.gt_zero (x))", "≡ false"));
    const wrongLaw = await check();
    expect(wrongLaw.laws).toBe(0);
    expect(wrongLaw.unread.map(({ name }) => name)).toContain("law gt_zero_refl");
    writeFileSync(path, original);
    const specPath = join(crate, "specs/Lib.antt");
    const spec = readFileSync(specPath, "utf8");
    expect(spec).toContain("b2r_compare.lt ");
    writeFileSync(specPath, spec.replace("b2r_compare.lt ", "b2r_compare.le "));
    const wrongSpec = await check();
    expect(wrongSpec.confirmed).toBe(0);
    expect(wrongSpec.unread.length).toBeGreaterThan(0);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 120_000);

// Ask Bend directly, bypassing the TypeScript import parser that would reject the bad items first.
async function checkGhostItems(engine: Engine, kernel: string, laws: string, work: string) {
  const path = join(work, "Check.bend");
  const float = 'KGhost{"RattleIeee.Float", "b2r_float"}';
  const compare = 'KGhost{"RattleIeee.Compare", "b2r_compare"}';
  const rust = 'KLine{"use core::num::MaybeNan;"}';
  const law = 'KLaw{[], "law_gt_zero_refl", None{}, [" (x : b2r_float.Float) → true ≡ true "]}';
  const cases = [
    ["honest", [rust, compare, float, law], true],
    ["wrong_module", [rust, 'KGhost{"RattleIeee.Compare", "b2r_float"}', law], false],
    ["wrong_alias", [rust, 'KGhost{"RattleIeee.Float", "float"}', law], false],
    ["raw_line", [rust, `KLine{${JSON.stringify(FLOAT)}}`, law], false],
    ["swapped", [rust, float, compare, law], false],
    ["twice", [rust, float, float, law], false],
    ["before_rust", [float, rust, law], false],
    ["after_law", [rust, law, float], false],
  ] as const;
  // An all-core read-back promotes the spec proof to Back.bend.
  const proof = readFileSync(join(work, "Back.bend"), "utf8");
  writeFileSync(path, [proof, ...cases.map(([name, items, ok]) =>
    `def check_${name}() -> {items_closed([${items.join(", ")}]) == ${ok ? "True" : "False"}{} : Bool}:\n  {==}\n`,
  )].join("\n"));
  await new Source(engine, kernel, laws).checkFile(path);
}
