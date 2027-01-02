// not Bend: drive the CLI, alter emitted bytes, and call a contract on a local Anvil chain.
import { expect, test } from "bun:test";
import { existsSync, mkdtempDisposableSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { checkMemory, checkRuntime, checkStorage, evmPath } from "./evm.ts";
import { defaultLock, resolveCompilerCache } from "./loader.ts";
import policy from "./policy/evm/opcodes.mjs";

const root = join(import.meta.dir, "..", "examples", "escrow");
const kernel = join(root, "kernel.bend");
const proved = ["--laws", join(root, "LAWS.bend"), "--proof", join(root, "PROOF.bend")];
const strict = ["--structural", "--read-back", "--require-core"];
function run(dir: string, ...args: string[]) {
  return Bun.spawnSync([process.execPath, join(import.meta.dir, "cli.ts"), ...args, "--evm-state", "--out", dir],
    { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
}
interface Contract { name: string; chainId: number; people: string[]; inputs: string[]; storage: string[]; memory: number; init: string; runtime: string }
function emit(dir: string): Contract {
  const result = run(dir, ...strict, "--kernel", kernel, ...proved);
  if (!result.success) throw new Error(result.stderr.toString());
  const artifact = JSON.parse(readFileSync(join(dir, evmPath), "utf8"));
  expect(artifact.format).toBe("b2r-evm-state-v1");
  expect(artifact.contracts.length).toBe(1);
  return artifact.contracts[0];
}

test("Bend policy with state: enumerate every opcode", () => {
  const more = [51, 66, 70, 84, 85, 90, 241]; // who, when, chain, read, write, gas, pay
  for (let op = 0; op <= 255; op++) {
    const push = op >= 96 && op <= 110;
    expect(policy.state_width(op)).toBe(push ? op - 94 : more.includes(op) ? 1 : policy.width(op));
  }
  // Creation, delegation, callcode, static calls, logs and destruction.
  for (const op of [240, 245, 244, 242, 250, 160, 164, 255]) expect(() => checkRuntime(Uint8Array.of(op), true)).toThrow();
});

test("a write keeps to the lock and the fields, a payment to the people", () => {
  const check = (...code: number[]) => checkStorage(Uint8Array.from(code), 2, 2);
  for (const word of [0, 3, 4]) check(0x60, word, 0x55);
  for (const word of [1, 2, 5]) expect(() => check(0x60, word, 0x55)).toThrow(/storage write/);
  expect(() => check(0x60, 0, 0x60, 3, 0x01, 0x55)).toThrow(/storage write/); // a word computed while running
  expect(() => check(0x60, 3, 0x5b, 0x55)).toThrow(/storage write/); // a jump lands in between
  for (const word of [1, 2]) check(0x60, word, 0x54, 0x5a, 0xf1);
  for (const word of [0, 3, 5]) expect(() => check(0x60, word, 0x54, 0x5a, 0xf1)).toThrow(/payment/);
  expect(() => check(0x33, 0x5a, 0xf1)).toThrow(/payment/); // the caller
  expect(() => check(0x60, 1, 0x54, 0x5b, 0x5a, 0xf1)).toThrow(/payment/);
});

test("state needs read-back, laws and a step that names its people and fields", () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-state-"));
  const dir = join(work.path, "crate");
  const refusal = (...args: string[]) => {
    const text = run(dir, ...args).stderr.toString();
    expect(existsSync(dir)).toBe(false);
    return text;
  };
  expect(refusal("--structural", "--kernel", kernel, ...proved)).toContain("--evm-state requires");
  expect(refusal(...strict, "--kernel", kernel)).toContain("--evm-state requires");
  expect(refusal(...strict, "--evm", "--kernel", kernel, ...proved)).toContain("not both");
  const file = join(work.path, "kernel.bend");
  const laws = join(work.path, "LAWS.bend");
  const proof = join(work.path, "PROOF.bend");
  writeFileSync(laws, "import Base\nimport ./kernel.bend as K\n\nlaw same:\n  {K.one() == 1n : Nat}\n");
  writeFileSync(proof, "import Base\nimport ./kernel.bend as K\nimport ./LAWS.bend as L\n\ndef L.same():\n  {==}\n");
  const record = (fields: string) => `import Base\n\ntype Step is Data:\n  Step{${fields}}\n\ndef one() -> Nat:\n  1n\n\n`;
  for (const [source, reason] of [
    [record("ok: Bool"), /no function named step/],
    [`${record("ok: Bool, to_owner: Nat, count: Nat")}def step(owner: Bool, now: Nat, value: Nat, n: Nat, total: Nat) -> Step:\n  Step{owner, value, total}\n`, /step\(PERSON/],
    [`${record("ok: Bool, to_other: Nat, count: Nat")}def step(owner: Bool, now: Nat, value: Nat, n: Nat, count: Nat) -> Step:\n  Step{owner, value, count}\n`, /step\(PERSON/],
  ] as const) {
    writeFileSync(file, source);
    expect(refusal(...strict, "--kernel", file, "--laws", laws, "--proof", proof)).toMatch(reason);
  }
}, 60_000);

test("the emitted contract passes its checks, and an altered write or payment does not", () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-state-"));
  const dir = join(work.path, "crate");
  const { init, runtime, memory, ...shape } = emit(dir);
  expect(shape).toEqual({ name: "step", chainId: 31337, people: ["buyer", "seller"], inputs: ["action", "until"],
    storage: ["$lock", "$buyer", "$seller", "held", "deadline"] });
  const code = Buffer.from(runtime.slice(2), "hex");
  checkRuntime(code, true);
  checkStorage(code, 2, 2);
  checkMemory(code, memory, true);
  expect(() => checkMemory(code, memory - 32, true)).toThrow(/outside the declared/);
  expect(() => checkRuntime(code)).toThrow(/forbidden/); // not a stateless contract
  let writes = 0;
  let payments = 0;
  for (let pc = 0; pc < code.length; pc += policy.state_width(code[pc]!)) {
    const write = code[pc] === 0x55;
    const pay = code[pc] === 0xf1;
    if (!write && !pay) continue;
    const altered = Buffer.from(code);
    altered[pc - (write ? 1 : 3)] = write ? 1 : 3;
    expect(() => checkStorage(altered, 2, 2)).toThrow();
    writes += Number(write);
    payments += Number(pay);
  }
  expect([writes, payments]).toEqual([4, 2]); // lock, two fields, unlock; one payment for each person
  const receipt = () => run(dir, "receipt", "--kernel", kernel, ...proved, "--require-core", "--json");
  expect(JSON.parse(receipt().stdout.toString()).translation.files).toContain(evmPath);
  const file = join(dir, evmPath);
  writeFileSync(file, readFileSync(file, "utf8").replace(`"${init}"`, `"0x00${init.slice(4)}"`));
  expect(receipt().stderr.toString()).toContain("differs from emitted bytes: evm/kernel.json");
}, 60_000);

// Bend's own JavaScript of the same kernel says what each call has to do.
interface Step { ok: boolean; to_buyer: number; to_seller: number; held: number; deadline: number }
async function bendStep(dir: string): Promise<(buyer: boolean, seller: boolean, ...rest: number[]) => Step> {
  const { compilerDir } = resolveCompilerCache(defaultLock);
  const compiler = await import(pathToFileURL(join(compilerDir, "bend2/main.ts")).href);
  const { source } = await compiler.load(pathToFileURL(kernel).href, {}, () => { throw new Error("delegated import"); });
  const file = join(dir, "kernel.mjs");
  writeFileSync(file, source);
  return (await import(pathToFileURL(file).href)).default.step;
}

const word = (n: number | bigint | string) => BigInt(n).toString(16).padStart(64, "0");
const hex = (n: number | bigint) => `0x${n.toString(16)}`;
const anvil = process.env.ANVIL;

test.if(Boolean(anvil))("Anvil: create, lock, release, return, refuse, roll back, and agree with Bend", async () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-state-"));
  const contract = emit(join(work.path, "crate"));
  const step = await bendStep(work.path);
  const node = Bun.spawn([anvil!, "--host", "127.0.0.1", "--port", "0", "--chain-id", "31337"], { stdout: "pipe", stderr: "inherit", timeout: 110_000 });
  try {
    const reader = node.stdout.getReader();
    let log = "";
    let found;
    while (!(found = /Listening on (127\.0\.0\.1:\d+)/.exec(log))) {
      const next = await reader.read();
      if (next.done) throw new Error("Anvil stopped before it was ready");
      log += new TextDecoder().decode(next.value);
    }
    // Anvil logs each call and stops when nobody reads the pipe.
    void (async () => { while (!(await reader.read()).done); })();
    const url = `http://${found[1]}`;
    async function rpc(method: string, ...params: unknown[]): Promise<any> {
      const response = await fetch(url, { method: "POST", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }), signal: AbortSignal.timeout(5000) });
      const { result, error } = await response.json() as { result?: unknown; error?: { message: string } };
      if (error) throw new Error(`${method}: ${error.message}`);
      return result;
    }
    const [buyer, seller, stranger] = await rpc("eth_accounts") as [string, string, string];
    // A fixed gas limit, so that a refusal is a failed transaction and not a failed estimate.
    async function send(from: string, to: string | undefined, data: string, value: number | bigint = 0, gas = 3_000_000) {
      const hash = await rpc("eth_sendTransaction", { from, to, data, value: hex(value), gas: hex(gas) });
      let receipt;
      for (let i = 0; i < 400 && !(receipt = await rpc("eth_getTransactionReceipt", hash)); i++) await Bun.sleep(5);
      if (!receipt) throw new Error(`no receipt for ${hash}`);
      return { ok: receipt.status === "0x1", address: receipt.contractAddress as string, fee: BigInt(receipt.gasUsed) * BigInt(receipt.effectiveGasPrice) };
    }
    const create = (names: (string | bigint)[], value = 0, tail = "") => send(stranger, undefined, contract.init + names.map(word).join("") + tail, value);
    const balance = async (who: string) => BigInt(await rpc("eth_getBalance", who, "latest"));
    const storage = (at: string) => Promise.all(contract.storage.map(async (_, i) => BigInt(await rpc("eth_getStorageAt", at, hex(i), "latest"))));
    const later = async (seconds: number) => {
      const now = Number((await rpc("eth_getBlockByNumber", "latest", false)).timestamp) + seconds;
      await rpc("evm_setNextBlockTimestamp", now);
      return now;
    };
    // The same call works here and not on chain 1.
    async function onlyHere(call: object) {
      await rpc("eth_call", call, "latest");
      await rpc("anvil_setChainId", 1);
      await expect(rpc("eth_call", call, "latest")).rejects.toThrow(/revert/);
      await rpc("anvil_setChainId", 31337);
    }
    const ask = (action: number | bigint, until: number | bigint = 0) => `0x${word(action)}${word(until)}`;

    // Creation: both people named, different, real addresses; no money; this chain only.
    for (const names of [[], [buyer], [buyer, buyer], [buyer, 0n], [0n, seller], [buyer, 1n << 160n], [buyer, seller, stranger]])
      expect((await create(names)).ok).toBe(false);
    expect((await create([buyer, seller], 1)).ok).toBe(false);
    expect((await create([buyer, seller], 0, "00")).ok).toBe(false);
    await onlyHere({ from: stranger, data: contract.init + word(buyer) + word(seller) });
    const made = await create([buyer, seller]);
    expect(made.ok).toBe(true);
    const at = made.address;
    expect(await rpc("eth_getCode", at, "latest")).toBe(contract.runtime);
    expect(await storage(at)).toEqual([0n, BigInt(buyer), BigInt(seller), 0n, 0n]);

    // Malformed calls, and another chain after creation.
    const soon = BigInt(await later(10)) + 1000n;
    for (const data of ["0x", `0x${word(1)}`, `${ask(1, soon)}00`, ask(1, 1n << 120n), ask((1n << 255n) + 1n, soon)])
      expect((await send(buyer, at, data, 5)).ok).toBe(false);
    await onlyHere({ from: buyer, to: at, data: ask(1, soon), value: "0x5" });

    // Random calls by three senders. Bend decides, the chain has to agree.
    let seed = 20270102;
    const pick = (n: number) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 8) % n; };
    let held = 0;
    let deadline = 0;
    const seen = { refused: 0, locked: 0, released: 0, returned: 0, late: 0 };
    for (let i = 0; i < 1500; i++) {
      const who = [buyer, seller, stranger][pick(3)]!;
      const action = pick(8) ? 1 + pick(3) : 4 * pick(2);
      const value = (action === 1) === Boolean(pick(8)) ? 1 + pick(2 ** 24) * 2 ** 16 : 0;
      const now = await later(1 + pick(40));
      const until = now - 2 + pick(90);
      const want = step(who === buyer, who === seller, now, value, action, until, held, deadline);
      const before = await Promise.all([buyer, seller, at].map(balance));
      const got = await send(who, at, ask(action, until), value);
      const after = await Promise.all([buyer, seller, at].map(balance));
      expect(got.ok).toBe(want.ok);
      const paid = (person: string) => (who === person ? -got.fee - (got.ok ? BigInt(value) : 0n) : 0n);
      expect(after[0]! - before[0]!).toBe(paid(buyer) + BigInt(got.ok ? want.to_buyer : 0));
      expect(after[1]! - before[1]!).toBe(paid(seller) + BigInt(got.ok ? want.to_seller : 0));
      if (got.ok) {
        ({ held, deadline } = want);
        if (action === 1) seen.locked++;
        if (want.to_seller) seen.released++;
        if (want.to_buyer) { seen.returned++; seen.late += Number(who === stranger); }
      } else seen.refused++;
      expect(after[2]).toBe(BigInt(held));
      expect(await storage(at)).toEqual([0n, BigInt(buyer), BigInt(seller), BigInt(held), BigInt(deadline)]);
    }
    for (const count of Object.values(seen)) expect(count).toBeGreaterThan(10);
    console.log(`ANVIL random calls=1500 ${Object.entries(seen).map(([k, n]) => `${k}=${n}`).join(" ")}`);

    // Three ether, more than 48 bits.
    const ether = 10n ** 18n;
    const big = (await create([buyer, seller])).address;
    expect((await send(buyer, big, ask(1, await later(1) + 50), 3n * ether)).ok).toBe(true);
    const had = await balance(seller);
    expect((await send(buyer, big, ask(2))).ok).toBe(true);
    expect(await balance(seller) - had).toBe(3n * ether);

    // People that are contracts. One refuses money, one calls back with a lock that only the guard can stop.
    const refuses = `0x${"11".repeat(20)}`;
    const returns = `0x${"22".repeat(20)}`;
    await rpc("anvil_setCode", refuses, "0x60006000fd");
    // mstore(0, 1); mstore(32, 2^40); sstore(0, 1 + call(gas, caller, 1, 0, 64, 0, 0))
    await rpc("anvil_setCode", returns, "0x6001600052650100000000006020526000600060406000600133" + "5af1600101600055" + "00");
    for (const who of [refuses, returns]) {
      await rpc("anvil_setBalance", who, hex(ether));
      await rpc("anvil_impersonateAccount", who);
    }
    const stuck = (await create([buyer, refuses])).address;
    const end = await later(1) + 50;
    expect((await send(buyer, stuck, ask(1, end), 9)).ok).toBe(true);
    const full = await storage(stuck);
    expect((await send(buyer, stuck, ask(2))).ok).toBe(false);
    expect(await storage(stuck)).toEqual(full); // nothing was written
    expect(await balance(stuck)).toBe(9n);
    await later(60);
    expect((await send(stranger, stuck, ask(3))).ok).toBe(true); // the buyer still gets it back
    expect(await balance(stuck)).toBe(0n);

    const again = (await create([returns, seller])).address;
    expect((await send(returns, again, ask(1, await later(1) + 50), 9)).ok).toBe(true);
    expect((await send(seller, again, ask(3))).ok).toBe(true);
    expect(BigInt(await rpc("eth_getStorageAt", returns, "0x0", "latest"))).toBe(1n); // its call failed
    expect(await storage(again)).toEqual([0n, BigInt(returns), BigInt(seller), 0n, 0n]);
    expect((await send(returns, again, ask(1, 1n << 40n), 1)).ok).toBe(true); // the same call, by itself, is fine
  } finally {
    node.kill();
    await node.exited;
  }
}, 120_000);
