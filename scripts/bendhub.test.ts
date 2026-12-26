import { expect, test } from "bun:test";
import { spawnSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { defaultLock, sha256Hex } from "../src/loader.ts";
import { isRecord } from "../src/prove_input.ts";
import { inspectSource, loadPackage, repo } from "./bendhub-corpus.ts";
import { invoke } from "./bendhub-process.ts";
import { anttVerdict, emission, readbackVerdict } from "./bendhub-verdict.ts";

test("the complete Hub manifest, not a directory name, authenticates the package", () => {
  const store = mkdtempSync(join(tmpdir(), "hub-pin-"));
  try {
    const original = "import Base\n";
    const files = { "k.bend": sha256Hex(original) };
    const manifestSha256 = sha256Hex(`${files["k.bend"]} k.bend\n`);
    const pin = { id: `0x${manifestSha256.slice(0, 32)}`, manifestSha256, files };
    const dir = join(store, pin.id);
    mkdirSync(dir);
    const file = join(dir, "k.bend");
    writeFileSync(file, original);
    expect(loadPackage(store, pin).get("k.bend")?.toString()).toBe(original);
    writeFileSync(file, "import Base\n# different\n");
    expect(() => loadPackage(store, pin)).toThrow("SHA-256 mismatch");
    rmSync(file);
    writeFileSync(join(store, "other"), original);
    symlinkSync(join(store, "other"), file);
    expect(() => loadPackage(store, pin)).toThrow("Not a regular file");
    writeFileSync(join(dir, "install.js"), "");
    expect(() => loadPackage(store, pin)).toThrow("Unexpected file inventory");
  } finally { rmSync(store, { recursive: true, force: true }); }
});

test.each([
  'import ../other.bend as O', 'import /root/kernel.bend as K', 'import mutable@0.0.1.0/x.bend as X',
  'def f(x: Nat) -> Nat: import "body.js"', 'def f(x: Nat) -> Nat:\n  import "body.c"',
  '@unsafe\ndef f(x: Nat) -> Nat: x', 'def f?(x: Nat) -> Nat: x',
])("preflight refuses out-of-corpus or native input: %s", text => {
  expect(() => inspectSource(`import Base\n${text}\n`, "k.bend")).toThrow("Refused");
});

test.each([
  ["core=2 reader=0 laws=1 core_laws=1 reader_laws=0 outside=0 unread=0", "pass", "pass"],
  ["core=1 reader=1 laws=1 core_laws=1 reader_laws=0 outside=0 unread=0", "pass", "reader"],
  ["core=2 reader=0 laws=1 core_laws=0 reader_laws=1 outside=0 unread=0", "pass", "reader"],
  ["core=2 reader=0 laws=1 outside=0 unread=0", "pass", "unattributed"],
  ["core=2 reader=0 laws=1 core_laws=1 reader_laws=0 outside=1 unread=0", "fail", "not-run"],
  ["core=2 reader=0 laws=0 outside=0 unread=0", "fail", "not-run"],
] as const)("complete read-back and all-core are distinct: %s", (fields, all, core) => {
  const r = readbackVerdict(`ROUNDTRIP functions=2 equations=3 confirmed=3 ${fields}`, 1);
  expect([r.all.status, r.core.status]).toEqual([all, core]);
});

test("AnTT credit requires all the same nonempty laws, both source checks and clean trust", () => {
  const laws = [{ name: "a", status: "proved" }, { name: "b", status: "proved" }];
  const receipt = { exitCode: 0, spec: { ok: true }, source: { checkedSpec: true, checkedLaws: true },
    trust: { nativeExtensions: ["nat"], cacheUsed: false, holes: 0, axioms: [] }, laws };
  const names = ["a", "b"];
  expect(anttVerdict(receipt, names).status).toBe("pass");
  expect(anttVerdict({ ...receipt, laws: [] }, []).status).toBe("not-run");
  for (const changed of [
    { source: { checkedSpec: true, checkedLaws: false } }, { source: { checkedSpec: false, checkedLaws: true } },
    { laws: [laws[0], laws[0]] }, { laws: [laws[0]] }, { laws: [laws[0], { name: "b", status: "unproved" }] },
    { trust: { ...receipt.trust, holes: 1 } }, { trust: { ...receipt.trust, axioms: ["unverified"] } },
    { exitCode: 1 },
  ]) expect(anttVerdict({ ...receipt, ...changed }, names).status).toBe("fail");
});

test("a strict source check rejects the same public transfer law without its proof file", async () => {
  const work = mkdtempSync(join(tmpdir(), "hub-source-test-"));
  try {
    const args = [join(repo, "scripts/bendhub-source.ts"), join(repo, "examples/transfer/kernel.bend"), join(repo, "examples/transfer/LAWS.bend")];
    const absent = await invoke(work, args, 10_000);
    expect(absent.exit).toBe(1);
    expect(absent.stderr).toContain("open laws without --proof");
    const present = await invoke(work, [...args, join(repo, "examples/transfer/PROOF.bend")], 10_000);
    expect(present.exit).toBe(0);
    expect(JSON.parse(present.stdout)).toMatchObject({ fileProof: true, laws: ["transfer_keeps_total"] });
  } finally { rmSync(work, { recursive: true, force: true }); }
}, 25_000);

test("read-back may add receipts, but even a rehashed change to a target file changes the comparison", async () => {
  const work = mkdtempSync(join(tmpdir(), "hub-target-test-"));
  try {
    const args = [join(repo, "src/cli.ts"), "--structural", "--kernel", join(repo, "examples/transfer/kernel.bend"),
      "--laws", join(repo, "examples/transfer/LAWS.bend"), "--laws-module", "--proof", join(repo, "examples/transfer/PROOF.bend")];
    const plain = await invoke(work, [...args, "--out", "plain"], 10_000);
    const back = await invoke(work, [...args, "--read-back", "--out", "back"], 10_000);
    expect([plain.exit, back.exit]).toEqual([0, 0]);
    const lock = sha256Hex(readFileSync(defaultLock));
    const target = emission(join(work, "plain"), lock);
    const measured = () => emission(join(work, "back"), lock, true);
    expect(measured().manifestSha256).not.toBe(target.manifestSha256);
    expect(measured().targetManifestSha256).toBe(target.targetManifestSha256);
    const path = join(work, "back/bend2rattle.manifest.json");
    const m: unknown = JSON.parse(readFileSync(path, "utf8"));
    if (!isRecord(m) || !isRecord(m.generated_files)) throw new Error("Test requires an emitted inventory");
    const name = "src/lib.rt", changed = "// changed target\n" + readFileSync(join(work, "back", name), "utf8");
    writeFileSync(join(work, "back", name), changed);
    expect(measured).toThrow("Wrong generated digest");
    m.generated_files[name] = sha256Hex(changed);
    writeFileSync(path, JSON.stringify(m));
    expect(measured().targetManifestSha256).not.toBe(target.targetManifestSha256);
  } finally { rmSync(work, { recursive: true, force: true }); }
}, 25_000);

test("a stage timeout stops its descendant and leaves the next stage runnable", async () => {
  const work = mkdtempSync(join(tmpdir(), "hub-timeout-test-"));
  try {
    // This trusted timer is the test harness, never a corpus program.
    const script = `const child = Bun.spawn([process.execPath, "-e", "setInterval(() => {}, 1000)"],
      {stdio: ["ignore", "inherit", "inherit"]}); console.log(child.pid); await child.exited;`;
    const first = await invoke(work, ["-e", script], 750);
    expect(first.stopped).toBe("timeout");
    expect(first.stdout.trim()).toMatch(/^[1-9][0-9]*$/);
    const ps = spawnSync("/bin/ps", ["-p", first.stdout.trim(), "-o", "stat="], { encoding: "utf8" });
    expect(ps.status === 1 || (ps.status === 0 && ps.stdout.trim().startsWith("Z"))).toBe(true);
    const next = await invoke(work, ["-e", "console.log(42)"], 3000);
    expect([next.exit, next.stopped, next.stdout.trim()]).toEqual([0, null, "42"]);
  } finally { rmSync(work, { recursive: true, force: true }); }
}, 7000);
