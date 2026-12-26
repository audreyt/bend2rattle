import { expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { sha256Hex } from "../src/loader.ts";
import { repo } from "./bendhub-corpus.ts";
import { readCohort, type Origin } from "./bendhub-origin.ts";
import { prepareOrigin } from "./bendhub-packages.ts";
import { invoke } from "./bendhub-process.ts";

function put(store: string, files: Readonly<Record<string, string>>): Origin {
  const names = Object.keys(files).sort();
  const manifest = names.map(n => `${sha256Hex(files[n] ?? "")} ${n}\n`).join("");
  const hash = `0x${sha256Hex(manifest).slice(0, 32)}`, root = join(store, hash);
  mkdirSync(root, { recursive: true });
  writeFileSync(join(root, ".manifest"), manifest);
  for (const [name, text] of Object.entries(files)) {
    mkdirSync(dirname(join(root, name)), { recursive: true });
    writeFileSync(join(root, name), text);
  }
  return { hash, name: null, version: null, entry: "", laws: 0, ts: 1 };
}
const example = (path: string) => readFileSync(join(repo, "examples", path), "utf8");

test("one row per origin: real nested entry, open laws independent of source proof, failed pin kept in denominator", async () => {
  const work = mkdtempSync(join(tmpdir(), "hub-origins-test-"));
  try {
    const store = join(work, "store");
    const law = put(store, { "nested/kernel.bend": example("laws/kernel.bend"), "nested/LAWS.bend": example("laws/LAWS.bend"),
      "nested/PROOF.bend": "import Base\nimport ./LAWS.bend as L\n" });
    const plain = put(store, { "some/decorate.bend": example("brackets/kernel.bend"), "README.md": "public fixture\n" });
    const broken = put(store, { "k.bend": example("transfer/kernel.bend") });
    // The first two are original public source bytes. Deliberate damage is confined to the third synthetic package.
    rmSync(join(store, plain.hash, "README.md"));
    writeFileSync(join(store, broken.hash, "k.bend"), "# no longer the pinned bytes\n");
    const path = join(work, "origins.json");
    writeFileSync(path, JSON.stringify([{ ...law, entry: "nested/kernel.bend" },
      { ...plain, name: "fixture-name", version: "1.0.0.0", entry: "some/decorate.bend", laws: 99 }, { ...broken, entry: "k.bend" }]));
    const args = [join(repo, "scripts/bendhub.ts"), "--cohort", path, "--store", store];
    const pre = await invoke(work, [...args, "--verify-inputs"], 10_000);
    expect(pre.exit).toBe(1);
    expect(pre.stdout).toContain("ready=2 blocked=1 total=3");

    const run = await invoke(work, [...args, "--out", join(work, "out")], 60_000);
    expect(run.exit, run.stderr).toBe(0);
    const [withLaws, empty, refused] = readFileSync(join(work, "out/rows.jsonl"), "utf8").trim().split("\n").map(s => JSON.parse(s));
    expect(withLaws).toMatchObject({ group: "hub-package", declaredLaws: 5, package: { origin: { hash: law.hash, laws: 0 } },
      stages: { translate: { status: "pass" }, source: { status: "fail" }, readback: { status: "pass" } } });
    expect(empty).toMatchObject({ kernel: `inputs/${plain.hash}/some/decorate.bend`, declaredLaws: 0,
      stages: { translate: { status: "pass" }, source: { status: "not-run" }, antt: { status: "not-run" } } });
    expect(refused).toMatchObject({ declaredLaws: null, package: { input: { status: "integrity" } }, stages: { translate: { status: "not-run" } } });
    const summary = JSON.parse(readFileSync(join(work, "out/summary.json"), "utf8"));
    expect(summary["hub-package"]).toMatchObject({ rows: 3, unknownSourceInventories: 1, stages: { translate: { passed: 2, attempted: 2, total: 3 } } });
  } finally { rmSync(work, { recursive: true, force: true }); }
}, 80_000);

test("a versioned dependency needs an explicit alias and its complete authenticated tree", () => {
  const work = mkdtempSync(join(tmpdir(), "hub-named-test-"));
  try {
    const store = join(work, "store");
    const dep = put(store, { "types/id.bend": "import Base\ndef ident(n: Nat) -> Nat: n\n", "README.md": "original metadata\n" });
    const root = put(store, { "app/start.bend": "import Base\nimport dep@1.0.0.0/types/id.bend as D\ndef same(n: Nat) -> Nat: D.ident(n)\n" });
    const origin = { ...root, kernel: "app/start.bend" };
    const prep = (tag: string, aliases: Map<string, string>) => prepareOrigin(origin, { store, work: join(work, tag), aliases });
    expect(prep("none", new Map())).toMatchObject({ package: { input: { status: "missing" } } });
    const aliases = new Map([["dep@1.0.0.0", dep.hash]]);
    rmSync(join(store, dep.hash, "README.md"));
    expect(prep("partial", aliases)).toMatchObject({ package: { input: { status: "missing" } } });
    writeFileSync(join(store, dep.hash, "README.md"), "original metadata\n");
    expect(prep("full", aliases)).toMatchObject({ package: { input: { status: "ready" }, kernelRule: "explicit kernel" } });
    expect(readFileSync(join(work, "full/lib/names/dep@1.0.0.0"), "utf8")).toBe(dep.hash + "\n");
  } finally { rmSync(work, { recursive: true, force: true }); }
});

test("an anonymous origin uses the unique original LAWS import; unrelated laws and bad explicit paths never substitute a kernel", () => {
  const work = mkdtempSync(join(tmpdir(), "hub-entry-test-"));
  try {
    const store = join(work, "store");
    const o = put(store, { "app/entry.bend": "import Base\ndef keep(x: Nat) -> Nat: x\n",
      "lib.bend": "import Base\ndef ident(x: Nat) -> Nat: x\n", "LAWS.bend": "import Base\nimport ./app/entry.bend as K\nlaw t:\n  {K.keep(0n) == 0n : Nat}\n" });
    const prepare = (origin: Origin, k: string) => prepareOrigin(origin, { store, work: join(work, k), aliases: new Map() });
    expect(prepare(o, "auto")).toMatchObject({ kernel: `inputs/${o.hash}/app/entry.bend`,
      laws: `inputs/${o.hash}/LAWS.bend`, package: { kernelRule: "sole local LAWS.bend import" } });
    const unrelated = prepare({ ...o, entry: "lib.bend" }, "registry");
    expect(unrelated).toMatchObject({ kernel: `inputs/${o.hash}/lib.bend`, declared: [], package: { lawRule: "no applicable LAWS.bend" } });
    expect(prepare({ ...o, entry: "absent.bend" }, "bad")).toMatchObject({ package: { input: { status: "entry" } } });
    const list = join(work, "list.json");
    writeFileSync(list, JSON.stringify([o, o]));
    expect(() => readCohort(list)).toThrow("Duplicate package origin");
  } finally { rmSync(work, { recursive: true, force: true }); }
});

test("hash-only CLI records observed/expected bytes without a compiler, and never trusts a bad manifest or a symlink", () => {
  const work = mkdtempSync(join(tmpdir(), "hub-hashes-test-"));
  try {
    const store = join(work, "store"), out = join(work, "ledger");
    const src = { "app/source.bend": "not a program\n", "CASE.md": "case", "changed.bend": "expected", "link.bend": "bytes" };
    const root = put(store, src), dep = put(store, { "dep.bend": "still not a program" });
    const bad = put(store, { "do-not-trust.bend": "not part of an authenticated inventory" });
    writeFileSync(join(store, root.hash, "changed.bend"), "observed");
    rmSync(join(store, root.hash, "CASE.md"));
    writeFileSync(join(store, root.hash, "case.md"), "case"); // exact spelling matters even on macOS
    rmSync(join(store, root.hash, "link.bend"));
    symlinkSync(join(store, root.hash, "changed.bend"), join(store, root.hash, "link.bend"));
    writeFileSync(join(store, bad.hash, ".manifest"), "untrusted manifest");
    const origins = join(work, "origins.json"), allow = join(work, "allow.json");
    writeFileSync(origins, JSON.stringify([root, bad]));
    writeFileSync(allow, JSON.stringify([dep.hash]));
    const proc = Bun.spawnSync([process.execPath, "--no-env-file", join(repo, "scripts/bendhub.ts"), "--cohort", origins,
      "--store", store, "--hashes", out, "--allow-hashes", allow], { cwd: work, timeout: 5000,
      env: { ...process.env, XDG_CACHE_HOME: join(work, "no-compiler"), BEND_HUB: "disabled:" }, stdout: "pipe", stderr: "pipe" });
    expect(proc.exitCode).toBe(1);
    const lines = (name: string) => readFileSync(join(out, name), "utf8").trim().split("\n").map(s => JSON.parse(s));
    const files = lines("files.jsonl");
    expect(files).toHaveLength(5);
    expect(files.find(r => r.path === "app/source.bend")).toMatchObject({ status: "verified",
      observedSha256: sha256Hex(src["app/source.bend"]), expectedSha256: sha256Hex(src["app/source.bend"]) });
    expect(files.find(r => r.path === "changed.bend")).toMatchObject({ status: "mismatch",
      observedSha256: sha256Hex("observed"), expectedSha256: sha256Hex("expected") });
    expect(files.find(r => r.path === "CASE.md")).toMatchObject({ status: "missing", observedSha256: null });
    expect(files.find(r => r.path === "link.bend")).toMatchObject({ status: "unsafe", observedSha256: null });
    expect(files.find(r => r.hash === dep.hash)).toMatchObject({ status: "verified", kind: "staged-dependency" });
    expect(lines("objects.jsonl").find(r => r.hash === bad.hash)).toMatchObject({ status: "mismatch", declaredFiles: null });
  } finally { rmSync(work, { recursive: true, force: true }); }
});
