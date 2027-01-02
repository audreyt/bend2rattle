// not Bend: independent decoder and SMT-LIB printer for the emitted EVM bytes.
// No emitter imports. Compare against the quote specification, not a second emission.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { strict as assert } from "node:assert";

const modulus = 1n << 256n;
const max = (1n << 48n) - 1n;
const args = ["quantity", "assets", "supply"];
const names = ["mint", "redeem", "remaining"] as const;
type Entry = typeof names[number];

// EVM words are integers modulo 2^256. Symbolic paths return -1 only on
// REVERT. Gas exhaustion and contract creation are outside this model.
function query(code: Buffer, contract: Entry) {
  const dest = new Set<number>();
  for (let i = 0; i < code.length; i++) {
    const op = code[i]!;
    if (op === 0x5b) dest.add(i);
    if (op >= 0x60 && op <= 0x7f) i += op - 0x5f;
    assert(i < code.length, "truncated PUSH");
  }
  const declarations: string[] = [];
  const intern = new Map<string, string>();
  function term(expr: string) {
    if (intern.has(expr)) return intern.get(expr)!;
    const id = `v${intern.size}`;
    intern.set(expr, id);
    declarations.push(`(define-fun ${id} () Int ${expr})`);
    return id;
  }
  let steps = 0;
  function run(pc: number, stack: string[], mem: Map<number,string>): string {
    const pop = () => { const a = stack.pop(); assert(a !== undefined, "stack underflow"); return a; };
    function offset() {
      const word = pop();
      assert(/^\d+$/.test(word) && Number.isSafeInteger(Number(word)), "dynamic offset");
      return Number(word);
    }
    function address() {
      const n = offset();
      assert(n % 32 === 0, "unaligned memory");
      return n;
    }
    while (pc < code.length) {
      assert(++steps <= 100000 && stack.length <= 1024, "model bound");
      const op = code[pc++]!;
      if (op >= 0x60 && op <= 0x7f) {
        const end = pc + op - 0x5f;
        stack.push(String(BigInt("0x" + code.subarray(pc, end).toString("hex"))));
        pc = end;
      } else if (op === 0x34) stack.push("value");
      else if (op === 0x36) stack.push("size");
      else if (op === 0x35) {
        const i = address() / 32;
        assert(i < args.length);
        // Overapproximate short calldata with an arbitrary full word.
        stack.push(args[i]!);
      } else if (op === 0x51) stack.push(mem.get(address()) ?? "0");
      else if (op === 0x52) mem.set(address(), pop());
      else if (op === 0x5b) continue;
      else if (op === 0x56 || op === 0x57) {
        const target = offset();
        assert(target >= pc && dest.has(target), "only forward jumps to JUMPDEST");
        if (op === 0x57) {
          const c = pop();
          const taken = run(target, [...stack], new Map(mem));
          const fall = run(pc, stack, mem);
          return term(`(ite (= ${c} 0) ${fall} ${taken})`);
        }
        pc = target;
      } else if (op === 0xf3 || op === 0xfd) {
        const addr = address();
        assert.equal(offset(), op === 0xf3 ? 32 : 0);
        return op === 0xf3 ? mem.get(addr) ?? "0" : "(- 1)";
      } else if (op === 0x15) stack.push(term(`(ite (= ${pop()} 0) 1 0)`));
      else {
        const x = pop(), y = pop();
        const expr = (symbol: string) => `(${symbol} ${x} ${y})`;
        switch (op) {
          case 1: case 2: case 3:
            stack.push(term(`(mod ${expr(op === 1 ? "+" : op === 2 ? "*" : "-")} ${modulus})`)); break;
          case 4: case 6:
            stack.push(term(`(ite (= ${y} 0) 0 ${expr(op === 4 ? "div" : "mod")})`)); break;
          case 16: case 17: case 20:
            stack.push(term(`(ite ${expr(op === 16 ? "<" : op === 17 ? ">" : "=")} 1 0)`)); break;
          case 22: case 23:
            stack.push(term(`(ubv_to_int (${op === 22 ? "bvand" : "bvor"} ((_ int_to_bv 256) ${x}) ((_ int_to_bv 256) ${y})))`)); break;
          default: throw new Error(`unmodelled opcode ${op}`);
        }
      }
    }
    throw new Error("fell off the end");
  }
  const result = run(0, [], new Map());
  const product = contract === "mint" ? "(* quantity supply)" : "(* quantity assets)";
  // The reference uses integer arithmetic, not the instruction stream. A strict
  // intermediate multiply must also fit, even when the final quotient is small.
  return `(set-option :timeout 25000)
${[...args, "value", "size"].map(x => `(declare-const ${x} Int)\n(assert (and (<= 0 ${x}) (< ${x} ${modulus})))`).join("\n")}
(define-fun valid () Bool (and (= value 0) (= size 96) (<= quantity ${max}) (<= assets ${max}) (<= supply ${max}) (<= ${product} ${max})))
(define-fun mint () Int (ite (= assets 0) (ite (= supply 0) quantity 0) (div (* quantity supply) assets)))
(define-fun redeem () Int (ite (or (= supply 0) (> quantity supply)) 0 (div (* quantity assets) supply)))
(define-fun remaining () Int (- assets redeem))
${declarations.join("\n")}
(assert (not (= ${result} (ite valid ${contract} (- 1)))))
(check-sat)`;
}

function check(code: Buffer, name: Entry, want: "sat" | "unsat") {
  const input = query(code, name);
  const r = Bun.spawnSync([process.env.Z3 ?? "z3", "-in"], { stdin: Buffer.from(input), timeout: 35000 });
  const answer = r.stdout.toString().trim();
  console.log(`${name} sha256=${createHash("sha256").update(code).digest("hex")} expected=${want} actual=${answer}`);
  assert(r.success, r.stderr.toString());
  assert.equal(answer, want);
}

const artifact = JSON.parse(readFileSync(process.argv[2]!, "utf8"));
assert.equal(artifact.format, "b2r-evm-raw-v1");
assert.equal(artifact.contracts.length, names.length);
for (const [i, name] of names.entries()) {
  const item = artifact.contracts[i];
  assert.equal(item.name, name);
  assert.deepEqual(item.inputs, ["Nat", "Nat", "Nat"]);
  assert.equal(item.output, "Nat");
  assert(/^0x(?:[a-f0-9]{2})+$/.test(item.runtime));
  const code = Buffer.from(item.runtime.slice(2), "hex");
  check(code, name, "unsat");
  if (name === "remaining") {
    const bad = Buffer.from(code);
    let changed = 0;
    for (let pc = 0; pc < bad.length; pc++) {
      const op = bad[pc]!;
      if (op >= 0x60 && op <= 0x7f) pc += op - 0x5f;
      if (op === 3) { bad[pc] = 1; changed++; }
    }
    assert.equal(changed, 1);
    check(bad, name, "sat");
  }
}
