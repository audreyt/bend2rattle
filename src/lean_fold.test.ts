import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { extractIrModule } from "./ir.ts";
import { emitLean } from "./lean.ts";
import { ALLOWED_LEAN_AXIOMS, checkLean } from "./lean_check.ts";
import { defaultLock, loadVerifiedBendBundle } from "./loader.ts";

async function translate(kernel: string, laws: string) {
  const dir = mkdtempSync(join(tmpdir(), "fold-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernelPath = join(dir, "kernel.bend");
  const lawsPath = join(dir, "LAWS.bend");
  writeFileSync(kernelPath, kernel);
  writeFileSync(lawsPath, laws);
  const bundle = await loadVerifiedBendBundle({
    compilerLockPath: defaultLock, kernelPath, lawsPath, structural: true, allowUnprovedLaws: true,
  });
  return emitLean(extractIrModule(bundle, { structural: true }));
}

const instrument = `import Base

type Pulse is Data:
  Pulse{width: Nat}

type Dial is Data:
  Dial{value: Nat, limit: Nat}

type Reading is Data:
  Reading{after: Dial, high: Bool}

type Trace is Data:
  Trace{values: List<&2, Reading>, final: Dial}

def measure(s: Dial, p: Pulse) -> Reading:
  match s:
    case Dial{+v, +bound}:
      match p:
        case Pulse{+w}:
          +n = Nat.mod(Nat.add(Nat.mul(v, v), Nat.mul(w, w)), 1n+bound)
          Reading{Dial{n, bound}, Nat.is_lt(w, n)}

def advance(r: Reading) -> Dial:
  match r:
    case Reading{s, flag}:
      s

def values(t: Trace) -> List<&2, Reading>:
  match t:
    case Trace{rs, s}:
      rs

def finish(t: Trace) -> Dial:
  match t:
    case Trace{rs, s}:
      s

def push(r: Reading, +t: Trace) -> Trace:
  Trace{r <> values(t), finish(t)}

def scan(ps: List<&2, Pulse>, s: Dial) -> Trace:
  match ps:
    case Nil{}:
      Trace{Nil{}, s}
    case p <> tail:
      +r = measure(s, p)
      push(r, scan(tail, advance(r)))

def chain(xs: List<&2, Pulse>, ys: List<&2, Pulse>) -> List<&2, Pulse>:
  match xs:
    case Nil{}:
      ys
    case x <> rest:
      x <> chain(rest, ys)

def link(xs: List<&2, Reading>, ys: List<&2, Reading>) -> List<&2, Reading>:
  match xs:
    case Nil{}:
      ys
    case x <> rest:
      x <> link(rest, ys)

def combine(a: Trace, +b: Trace) -> Trace:
  Trace{link(values(a), values(b)), finish(b)}

def pulses(xs: List<&2, Pulse>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case x <> rest:
      1n+pulses(rest)

def readings(xs: List<&2, Reading>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case x <> rest:
      1n+readings(rest)
`;

const laws = `import Base
import ./kernel.bend as K

law split_stream:
  for +s: K.Dial
  for +xs: List<&2, K.Pulse>
  for +ys: List<&2, K.Pulse>
  {K.scan(K.chain(xs, ys), s) == K.combine(K.scan(xs, s), K.scan(ys, K.finish(K.scan(xs, s)))) : K.Trace}

law same_size:
  for +s: K.Dial
  for +xs: List<&2, K.Pulse>
  {K.readings(K.values(K.scan(xs, s))) == K.pulses(xs) : Nat}
`;

test("record fold composes and preserves length without unfolding the measurement", async () => {
  const lean = await translate(instrument, laws);
  const result = await checkLean(lean, 2);
  expect(result.checked).toBe(2);
  for (const axiom of result.axioms) expect(ALLOWED_LEAN_AXIOMS).toContain(axiom);
  // The step belongs in the program but not in the generated proof's unfold set.
  expect(lean.slice(lean.indexOf("theorem "))).not.toMatch(/\b(measure|advance|Nat_mod)\b/);
}, 30_000);

test("Lean rejects restarting the suffix from the initial state", async () => {
  const stale = laws.replace("K.scan(ys, K.finish(K.scan(xs, s)))", "K.scan(ys, s)");
  const lean = await translate(instrument, stale);
  await expect(checkLean(lean, 2)).rejects.toThrow(/law_split_stream.*sorryAx|unsolved goals/);
}, 30_000);

const fixture = join(import.meta.dir, "..", "scripts", "lean-fixtures", "stateful");
const requests = readFileSync(join(fixture, "kernel.bend"), "utf8");
const [imports, ...clauses] = readFileSync(join(fixture, "LAWS.bend"), "utf8").split(/(?=^law )/m);
const split = "law_split_requests";
const length = "law_one_reply_per_request";
const pair = clauses.slice(-2);

for (const [label, selected, count, expected] of [
  ["append alone", pair.slice(0, 1), 1, [split]],
  ["length alone", pair.slice(1), 1, [length]],
  ["append then length", pair, 2, [split, length]],
  ["both after seven scalar laws", clauses, 9, [split, length]],
] as const) {
  test(`Request to Reply history: ${label}`, async () => {
    const lean = await translate(requests, [imports, ...selected].join(""));
    const result = await checkLean(lean, count);
    expect(result.checked).toBe(count);
    const theorems = [...lean.matchAll(/^theorem (\w+)/gm)].map((m) => m[1]);
    expect(theorems.slice(-2)).toEqual([...expected]);
    const proofs = lean.slice(lean.indexOf(`theorem ${expected[0]} `));
    expect(proofs).not.toMatch(/\b(step|outcomeAfter|bonus|Nat_mod)\b/);
  }, 30_000);
}

test("Request to Reply history rejects using the original state for the suffix", async () => {
  const stale = [imports, ...pair].join("").replace("K.last(K.walk(xs, start))", "start");
  const lean = await translate(requests, stale);
  await expect(checkLean(lean, 2)).rejects.toThrow(/law_split_requests.*sorryAx|unsolved goals/);
}, 30_000);

test("a wrapper hiding recursion on the only list still generalizes scalar state", async () => {
  const lean = await translate(`import Base

def mix(+n: Nat, b: Bool) -> Nat:
  Bool.pick(Nat, b, Nat.mul(n, 3n), 1n+n)

def encode(bits: List<&2, Bool>, +n: Nat) -> List<&2, Bool>:
  match bits:
    case Nil{}:
      Nil{}
    case bit <> more:
      Nat.is_lt(n, 4n) <> encode(more, mix(n, bit))

def size(xs: List<&2, Bool>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case x <> rest:
      1n+size(rest)

def width(n: Nat, bits: List<&2, Bool>) -> Nat:
  size(encode(bits, n))
`, `import Base
import ./kernel.bend as K

law width_preserved:
  for +bits: List<&2, Bool>
  for n: Nat
  {K.width(n, bits) == K.size(bits) : Nat}
`);
  expect((await checkLean(lean, 1)).checked).toBe(1);
}, 30_000);
