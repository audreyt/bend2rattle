// not Bend: b2r structural IR traversal, EVM byte serialization and label fixups.
// Bend owns the runtime opcode policy. No assembler, Solidity or Yul dependency.
import type { IrDef, IrExpr, IrModule, IrPrimitiveOp, IrType } from "./ir.ts";
import policy from "./policy/evm/opcodes.mjs";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

export const evmPath = "evm/kernel.json";
const maxNat = (1n << 48n) - 1n;
const limit = 24576; // EIP-170
function reject(feature: string): never {
  throw new Bend2RattleUnsupportedError("EVM", feature);
}

// Walk instructions, not bytes: PUSH data may contain any byte, including 0x5b.
export function checkRuntime(code: Uint8Array) {
  if (!code.length || code.length > limit) reject("runtime size outside 1..24576 bytes");
  for (let pc = 0; pc < code.length;) {
    const width = policy.width(code[pc]!);
    if (!width || pc + width > code.length) reject(`forbidden or truncated instruction at ${pc}`);
    pc += width;
  }
}

// A contract owns its memory, but somebody may inline a runtime body in a
// larger one. So name the words it touches, and check the claim on the bytes:
// every load, store and return takes its offset from the push just before it.
export function checkMemory(code: Uint8Array, memory: number) {
  let pushed: number | undefined;
  for (let pc = 0; pc < code.length;) {
    const op = code[pc]!;
    const width = policy.width(op);
    if (!width || pc + width > code.length) reject(`forbidden or truncated instruction at ${pc}`);
    if (op === 0x51 || op === 0x52 || op === 0xf3) {
      if (pushed === undefined || pushed + 32 > memory) reject(`memory word at ${pc} outside the declared ${memory} bytes`);
    }
    pushed = op >= 0x60 && op <= 0x65 ? code.subarray(pc + 1, pc + width).reduce((n, b) => n * 256 + b, 0) : undefined;
    pc += width;
  }
}

// Each scalar has a fresh memory word. Internal products are a flat sequence
// of words; after every expression the EVM stack is empty. Only forward jumps.
type Value = readonly number[];
type Scope = ReadonlyMap<string, Value>;
function scalar(v: Value): number {
  return v.length === 1 ? v[0]! : reject("expected a scalar");
}
function signature(t: IrType) {
  if (t.kind === "Nat" || t.kind === "Bool") return t.kind;
  return reject(`external type ${t.kind}`);
}

class Code {
  bytes: number[] = [];
  private next = 0;
  private steps = 0;
  private op(...bytes: number[]) {
    this.bytes.push(...bytes);
    if (this.bytes.length > limit) reject("runtime exceeds EIP-170");
  }
  private push(x: number | bigint) {
    if (x < 0 || x > maxNat) reject("constant outside Nat48");
    let hex = x.toString(16);
    if (hex.length % 2) hex = "0" + hex;
    this.op(0x5f + hex.length / 2, ...Buffer.from(hex, "hex"));
  }
  private save(): number {
    const slot = this.next;
    this.next += 32;
    this.push(slot);
    this.op(0x52); // MSTORE
    return slot;
  }
  private load(slot: number) { this.push(slot); this.op(0x51); }
  private jump(conditional: boolean) {
    const at = this.bytes.length;
    this.op(0x61, 0, 0, conditional ? 0x57 : 0x56);
    return () => {
      this.bytes[at + 1] = this.bytes.length >> 8;
      this.bytes[at + 2] = this.bytes.length & 255;
      this.op(0x5b);
    };
  }
  private require() {
    const ok = this.jump(true);
    this.push(0); this.push(0); this.op(0xfd);
    ok();
  }
  private bounded(slot: number, max = maxNat) {
    this.push(max); this.load(slot); this.op(0x11, 0x15); // !(slot > max)
    this.require();
    return slot;
  }
  private branch(cond: number, yes: () => Value, no: () => Value): Value {
    this.load(cond); this.op(0x15);
    const otherwise = this.jump(true);
    const result = yes().map(word => { this.load(word); return this.save(); });
    const end = this.jump(false);
    otherwise();
    const other = no();
    if (other.length !== result.length) reject("branch shape mismatch");
    other.forEach((word, i) => { this.load(word); this.push(result[i]!); this.op(0x52); });
    end();
    return result;
  }
  private primitive(op: IrPrimitiveOp, args: Value[]): Value {
    const x = scalar(args[0]!);
    if (op === "Bool.not") { this.load(x); this.op(0x15); return [this.save()]; }
    if (op === "Bool.pick") return this.branch(x, () => args[1]!, () => args[2]!);
    const y = scalar(args[1] ?? []);
    // Arithmetic takes the top word as the LEFT operand. Inputs are canonical
    // Nat48, so the largest intermediate product fits in 96 bits before checks.
    const binary = (...ops: number[]) => {
      this.load(y); this.load(x); this.op(...ops); return this.save();
    };
    switch (op) {
      case "Bool.and": return [binary(0x16)];
      case "Bool.or": return [binary(0x17)];
      case "Nat.is_eq": return [binary(0x14)];
      case "Nat.is_lt": return [binary(0x10)];
      case "Nat.is_gt": return [binary(0x11)];
      case "Nat.is_le": return [binary(0x11, 0x15)];
      case "Nat.is_ge": return [binary(0x10, 0x15)];
      case "Nat.add": return [this.bounded(binary(0x01))];
      case "Nat.mul": return [this.bounded(binary(0x02))];
      case "Nat.sub": return this.branch(binary(0x10), () => {
        this.push(0); return [this.save()];
      }, () => [binary(0x03)]);
      case "Nat.min": case "Nat.max":
        return this.branch(binary(op === "Nat.min" ? 0x10 : 0x11), () => [x], () => [y]);
      // Base's Nat.divmod already handles zero before reaching these primitives.
      case "Nat.div": case "Nat.mod":
        this.load(y); this.require(); return [binary(op === "Nat.div" ? 0x04 : 0x06)];
      default: return reject(op);
    }
  }
  constructor(private readonly ir: IrModule) {}
  private fields(name: string) {
    const type = this.ir.adtByName.get(name);
    if (!type || type.ctors.length !== 1 || type.handle || type.empty) return reject(`type ${name}`);
    const ctor = type.ctors[0]!;
    for (const field of ctor.fields) signature(field.type);
    return ctor;
  }
  private expr(e: IrExpr, env: Scope, depth = 0): Value {
    if (depth > 256 || ++this.steps > 65536) reject("inline expansion limit");
    const visit = (child: IrExpr, local = env) => this.expr(child, local, depth + 1);
    switch (e.kind) {
      case "NatLit": this.push(e.value); return [this.save()];
      case "BoolLit": this.push(Number(e.value)); return [this.save()];
      case "Var": return env.get(e.name) ?? reject(`unbound ${e.name}`);
      case "Prim": return this.primitive(e.op, e.args.map(arg => visit(arg)));
      case "Let": {
        const local = new Map(env);
        for (const b of e.bindings) local.set(b.name, visit(b.value, e.parallel ? env : local));
        return visit(e.body, local);
      }
      case "Call": {
        const fn = this.ir.defByName.get(e.fn);
        if (!fn || fn.recursive || fn.params.length !== e.args.length) return reject(`call ${e.fn}`);
        const local = new Map(fn.params.map((p, i) => [p.rustName, visit(e.args[i]!)]));
        return visit(fn.body, local);
      }
      case "If": {
        const cond = scalar(visit(e.cond));
        if (e.strict) {
          const a = visit(e.thenBranch), b = visit(e.elseBranch);
          return this.branch(cond, () => a, () => b);
        }
        return this.branch(cond, () => visit(e.thenBranch), () => visit(e.elseBranch));
      }
      case "Ctor": {
        const ctor = this.fields(e.adt);
        if (ctor.shortName !== e.ctor || ctor.fields.length !== e.args.length) return reject(e.ctor);
        return e.args.map(arg => scalar(visit(arg)));
      }
      case "Match": {
        const p = e.arms[0]?.pattern;
        const q = e.arms[1]?.pattern;
        if (e.arms.length === 2 && p?.kind === "Bool" && q?.kind === "Bool" && p.value !== q.value) {
          const yes = e.arms[p.value ? 0 : 1]!;
          const no = e.arms[p.value ? 1 : 0]!;
          return this.branch(scalar(visit(e.scrutinee)), () => visit(yes.body), () => visit(no.body));
        }
        if (e.arms.length !== 1 || p?.kind !== "Ctor" || this.fields(p.adt).shortName !== p.ctor)
          return reject("non-product match");
        const words = visit(e.scrutinee);
        if (words.length !== p.binds.length) return reject("product arity");
        const local = new Map(env);
        p.binds.forEach((name, i) => local.set(name, [words[i]!]));
        return visit(e.arms[0]!.body, local);
      }
      default: return reject(e.kind);
    }
  }
  compile(fn: IrDef) {
    if (fn.recursive) reject(`recursive entry ${fn.shortName}`);
    const inputs = fn.params.map(p => signature(p.type));
    const output = signature(fn.returnType);
    this.op(0x34, 0x15); this.require(); // nonpayable
    this.op(0x36); this.push(32 * inputs.length); this.op(0x14); this.require();
    const env = new Map<string, Value>();
    fn.params.forEach((p, i) => {
      this.push(32 * i); this.op(0x35);
      env.set(p.rustName, [this.bounded(this.save(), inputs[i] === "Bool" ? 1n : maxNat)]);
    });
    const answer = scalar(this.expr(fn.body, env));
    this.push(32); this.push(answer); this.op(0xf3);
    const code = Buffer.from(this.bytes);
    checkRuntime(code);
    checkMemory(code, this.next);
    // Fixed nonpayable init: require(!CALLVALUE); CODECOPY(0,27,n); RETURN(0,n).
    const n = code.length.toString(16).padStart(4, "0");
    const runtime = code.toString("hex");
    const init = `341561000b5760006000fd5b61${n}61001b60003961${n}6000f3${runtime}`;
    return { name: fn.shortName, inputs, output, memory: this.next, init: `0x${init}`, runtime: `0x${runtime}` };
  }
}

export function evmModule(ir: IrModule, library: ReadonlySet<string>): string {
  if (!ir.structural || ir.programs?.length || ir.cellStore) reject("requires pure structural IR");
  const entries = ir.defs.filter(d => d.literal === undefined && !library.has(d.fullName));
  if (!entries.length) reject("no runtime definitions");
  const contracts = entries.map(fn => new Code(ir).compile(fn));
  return JSON.stringify({ format: "b2r-evm-raw-v1", contracts }, null, 2) + "\n";
}
