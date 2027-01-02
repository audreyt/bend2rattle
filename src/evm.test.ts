// not Bend: drive the CLI, corrupt output files, and call a local eth-rattle EVM.
import { expect, test } from "bun:test";
import { existsSync, mkdirSync, mkdtempDisposableSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { checkMemory, checkRuntime, evmPath } from "./evm.ts";
import policy from "./policy/evm/opcodes.mjs";
import cases from "../examples/plural-stake/cases.json";

const root = join(import.meta.dir, "..", "examples", "plural-stake");
const stake = ["--kernel", join(root, "kernel.bend"), "--laws", join(root, "LAWS.bend"), "--proof", join(root, "PROOF.bend")];
function run(dir: string, ...args: string[]) {
  return Bun.spawnSync([process.execPath, join(import.meta.dir, "cli.ts"), ...args, "--evm", "--out", dir],
    { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
}
interface Contract { name: string; runtime: string; init: string; memory: number }
function emit(dir: string, args = stake): Contract[] {
  const result = run(dir, "--structural", ...args);
  if (!result.success) throw new Error(result.stderr.toString());
  const artifact = JSON.parse(readFileSync(join(dir, evmPath), "utf8"));
  expect(artifact.format).toBe("b2r-evm-raw-v1");
  return artifact.contracts;
}

test("Bend runtime policy: enumerate every opcode; skip immediate data only", () => {
  const plain = [1,2,3,4,6,16,17,20,21,22,23,52,53,54,81,82,86,87,91,243,253];
  for (let op = 0; op <= 255; op++) {
    const push = op >= 96 && op <= 101;
    expect(policy.width(op)).toBe(push ? op - 94 : Number(plain.includes(op)));
    if (push || !plain.includes(op)) expect(() => checkRuntime(Uint8Array.of(op))).toThrow();
  }
  checkRuntime(Uint8Array.of(0x60, 0x55, 0xf3));
  expect(() => checkRuntime(Uint8Array.of(0x60, 0xff, 0x55))).toThrow();
  expect(() => checkRuntime(new Uint8Array(24577).fill(1))).toThrow();
});

test("EVM requires structural IR and refuses an unsupported entry without partial output", () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-evm-"));
  const dir = join(work.path, "crate");
  const file = join(work.path, "sample.bend");
  writeFileSync(file, "import Base\n\ndef id(n: Nat) -> Nat:\n  n\n\ndef another(x: F32) -> F32:\n  x\n");
  expect(run(dir, "--kernel", file).stderr.toString()).toContain("--evm requires --structural");
  expect(run(dir, "--structural", "--kernel", file).stderr.toString()).toMatch(/Bend2Rattle unsupported.*EVM.*F32/);
  expect(existsSync(dir)).toBe(false);
}, 30000);

test("the artifact names every memory word that a runtime touches", () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-evm-"));
  for (const { runtime, memory } of emit(join(work.path, "crate"))) {
    const code = Buffer.from(runtime.slice(2), "hex");
    // Found again here without checkMemory: the highest word stored or loaded.
    let top = 0;
    for (let pc = 0; pc < code.length; pc += policy.width(code[pc]!)) {
      const width = policy.width(code[pc]!);
      if (width > 1 && [0x51, 0x52].includes(code[pc + width]!)) top = Math.max(top, code.readUIntBE(pc + 1, width - 1) + 32);
    }
    expect(memory).toBe(top);
    checkMemory(code, memory);
    expect(() => checkMemory(code, memory - 32)).toThrow(/outside the declared/);
  }
  // An offset that is not a constant cannot be bounded, so it is refused.
  expect(() => checkMemory(Uint8Array.of(0x60, 0, 0x60, 0, 0x01, 0x51), 1024)).toThrow(/outside the declared/);
}, 30000);

test("EVM receipt compares init and runtime bytes, not just a list of entry names", () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-evm-"));
  const dir = join(work.path, "crate");
  const contracts = emit(dir, [...stake, "--read-back", "--require-core"]);
  expect(contracts.map(c => c.name)).toEqual(["mint", "redeem", "remaining"]);
  const receipt = () => run(dir, "receipt", ...stake, "--require-core", "--json");
  expect(JSON.parse(receipt().stdout.toString()).translation.files).toContain(evmPath);
  const file = join(dir, evmPath);
  const text = readFileSync(file, "utf8");
  for (const field of ["init", "runtime"] as const) {
    const code = contracts[0]![field];
    writeFileSync(file, text.replace(`"${code}"`, `"0x00${code.slice(4)}"`));
    expect(receipt().stderr.toString()).toContain("differs from emitted bytes: evm/kernel.json");
  }
}, 60000);

const client = process.env.ETH_RATTLE_CLIENT;
const genesis = process.env.ETH_RATTLE_GENESIS;
const word = (n: number) => BigInt(n).toString(16).padStart(64, "0");
const sender = "0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f"; // funded test-genesis account

test.if(Boolean(client || genesis))("eth-rattle: run exact creation code and call runtime on a fresh private genesis", async () => {
  if (!client || !genesis) throw new Error("set both ETH_RATTLE_CLIENT and ETH_RATTLE_GENESIS");
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-evm-exec-"));
  const file = join(work.path, "probe.bend");
  writeFileSync(file, `import Base

def shrink(n: Nat, m: Nat) -> Nat:
  Nat.sub(n, m)

def mod(n: Nat, m: Nat) -> Nat:
  Nat.mod(n, m)

def flag(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

def lazy(b: Bool, x: Nat) -> Nat:
  match b:
    case True{}:
      x
    case False{}:
      Nat.add(x, 1n)

def strict(b: Bool, +x: Nat) -> Nat:
  Bool.pick(Nat, b, x, Nat.add(x, 1n))
`);
  const contracts = [...emit(join(work.path, "stake")), ...emit(join(work.path, "probe"), ["--kernel", file])];
  const chain = JSON.parse(readFileSync(genesis, "utf8"));
  const addresses = new Map<string,string>();
  contracts.forEach(({ name, runtime }, i) => {
    const address = "0x" + (0x20000 + i).toString(16).padStart(40, "0");
    chain.alloc[address] = { balance: "0x0", code: runtime };
    addresses.set(name, address);
  });
  const path = join(work.path, "genesis.json");
  writeFileSync(path, JSON.stringify(chain));
  const data = join(work.path, "data");
  mkdirSync(data);
  const node = Bun.spawn([client, "--genesis", path, "--data", data, "--engine", "127.0.0.1:0", "--rpc", "127.0.0.1:0"],
    { stdout: "pipe", stderr: "inherit", timeout: 45_000 });
  try {
    const reader = node.stdout.getReader();
    let log = "";
    let found;
    while (!(found = /and users to (127\.0\.0\.1:\d+)\s/.exec(log))) {
      const next = await reader.read();
      if (next.done) throw new Error("eth-rattle stopped before RPC was ready");
      log += new TextDecoder().decode(next.value);
    }
    const url = "http://" + found[1];
    async function call(to: string | undefined, data: string, value = "0x0") {
      const response = await fetch(url, { method: "POST", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_call", params: [{ from: sender, to, data, value }, "latest"] }),
        signal: AbortSignal.timeout(3000) });
      return await response.json() as { result?: string; error?: { code: number } };
    }
    for (const { init, runtime } of contracts) {
      expect((await call(undefined, init)).result).toBe(runtime);
      expect((await call(undefined, init, "0x1")).error?.code).toBe(3);
    }
    for (const { fn, args, expected } of [...cases,
      { fn: "shrink", args: [1, 2], expected: 0 }, { fn: "mod", args: [13, 5], expected: 3 },
      { fn: "mod", args: [13, 0], expected: 13 }, { fn: "flag", args: [0, 0], expected: 1 },
      { fn: "lazy", args: [1, 2 ** 48 - 1], expected: 2 ** 48 - 1 }]) {
      const answer = await call(addresses.get(fn), "0x" + args.map(word).join(""));
      expect(answer.result).toBe("0x" + word(expected));
    }
    for (const [fn, data, value] of [
      ["mint", "0x"], ["mint", "0x" + word(0).repeat(3) + "00"], ["mint", "0x" + word(0).repeat(3), "0x1"],
      ["redeem", "0x" + word(2 ** 48) + word(1).repeat(2)], ["flag", "0x" + word(2) + word(0)],
      ["strict", "0x" + word(1) + word(2 ** 48 - 1)], ["mint", "0x" + word(2 ** 24).repeat(3)],
    ] as const) expect((await call(addresses.get(fn), data, value)).error?.code).toBe(3);
  } finally {
    node.kill();
    await node.exited;
  }
}, 60000);
