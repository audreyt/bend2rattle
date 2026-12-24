import { expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";

const REPO = resolve(import.meta.dir, "../..");
const engine = await compiler();

type Shape = {
  name: string;
  /** Why the reader checks it. Without a reason, the core has to prove it. */
  reason?: string;
  kernel: string;
  /** A change in the specification that gives another program. */
  change: [string, string];
};

const shapes: Shape[] = [
  {
    name: "more requests than kinds of continuation",
    kernel: `def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("1")
    IO.print("2")
    IO.print("3")
    IO.print("4")
    IO.print("5")
`,
    change: ["SCon (53)", "SCon (54)"],
  },
  {
    name: "a character that no call gets",
    kernel: `def text() -> String:
  "hi" ++ "!"

def main() -> IO(Unit):
  IO.print(text())
`,
    change: ["(SCon (b2r_local1) ((String_append (b2r_local2) (b))))", "(SCon (b2r_local1) (b))"],
  },
  {
    name: "arithmetic in an argument",
    kernel: `def pick(b: Bool, x: Nat, y: Nat) -> Nat:
  match b:
    case True{}: x
    case False{}: y

def down(+y: Nat) -> Nat:
  pick(Nat.is_eq(1n+y, 8n), 0n, 1n+y)

def main() -> IO(Unit):
  IO.print(Bool.show(Nat.is_eq(down(3n), 4n)))
`,
    change: ["((y) + (1))", "((y) + (2))"],
  },
  {
    name: "a pattern after a parameter that the proof splits",
    kernel: `type Side is Data:
  Left{}
  Right{}

def pick(a: Side, b: Side, c: Side) -> Nat:
  match a, b, c:
    case Left{}, Left{}, x: 1n
    case Left{}, Right{}, x: 2n
    case Right{}, x, Left{}: 3n
    case Right{}, x, Right{}: 4n
`,
    change: ["3", "5"],
  },
  {
    name: "a constructor with a function that a function value gives",
    kernel: `type Eff is Type:
  Stop{value: Nat}
  Say{text: Nat, next: @k:Nat -> Eff}

def main() -> Eff:
  Say{1n, x => Stop{1n+x}}
`,
    change: ["((b2r_arg0) + (1))", "((b2r_arg0) + (2))"],
  },
  {
    name: "a last parameter that an earlier equation compares first",
    kernel: `def lines(s: String, count: U32, last: Bool) -> U32:
  match s:
    case SNil{}:
      match last:
        case True{}: count
        case False{}: U32.add(count, 1)
    case SCon{c, rest}:
      match c:
        case '\\n': lines(rest, U32.add(count, 1), True{})
        case _: lines(rest, count, False{})
`,
    change: ["((count) + (1))", "((count) + (2))"],
  },
  {
    name: "an action next to a file that stays open",
    kernel: `def keep(f: File) -> IO(Unit):
  do IO<Unit>:
    IO.spawn(Unit, IO.print("a"))
    File.close(f)
`,
    change: ["SCon (97)", "SCon (98)"],
  },
  {
    name: "a proof of Empty",
    kernel: `law false_law:
  {1n == 0n : Nat}

@unsafe def false_law():
  false_law()

def disc(n: Nat) -> Type:
  match n:
    case 0n: Empty
    case 1n+p: Unit

def boom() -> Empty:
  %false_law() : disc(_)
  Unit{}

def two() -> Nat:
  2n
`,
    change: ["two = 2", "two = 3"],
  },
  {
    name: "a value that depends on an answer",
    reason: "a value that depends on an answer in main",
    kernel: `def late(c: Cmp) -> String:
  match c:
    case LT{}: "early"
    case EQ{}: "ok"
    case GT{}: "ok"

def main() -> IO(Unit):
  do IO<Unit>:
    t : Nat <- IO.now()
    IO.print(late(Nat.cmp(t, 1n)))
`,
    change: ["LT ↦ lit_early", "LT ↦ lit_ok"],
  },
  {
    name: "a call with an erased argument",
    reason: "the table cannot express a call of keep",
    kernel: `def keep(-p: Nat, x: Nat) -> Nat:
  x

def two(n: Nat) -> Nat:
  keep(7n, 1n+n)

def main() -> IO(Unit):
  IO.print(Bool.show(Nat.is_eq(two(1n), 2n)))
`,
    change: ["keep x = x", "keep x = 0"],
  },
  {
    name: "a numeral of five digits",
    reason: "large numeral (10049 in main)",
    kernel: `def main() -> IO(Unit):
  IO.die(Unit, 7, SCon{Chr{10049}, SNil{}})
`,
    change: ["10049", "10050"],
  },
  {
    name: "a match on an answer after another request",
    reason: "a match on an answer after another request",
    kernel: `def main() -> IO(U32):
  do IO<U32>:
    IO.print("a")
    x : String <- IO.try(String, IO.get_env("B2R"))
    IO.print("b")
    return 0
`,
    change: ["SCon (98)", "SCon (99)"],
  },
  {
    name: "a name that starts with _",
    reason: "the core reads no name that starts with _ (_one)",
    kernel: `def _one() -> Nat:
  1n

def two() -> Nat:
  1n+_one()
`,
    change: ["_one = 1", "_one = 2"],
  },
  {
    name: "an answer with a handle that nobody opens",
    reason: "cannot encode the answer ResultPairU32TextAudio",
    kernel: `def main() -> IO(Unit):
  do IO<Unit>:
    a : Result<&1, &1, U32 & String, Audio> <- Audio.open(3)
    IO.print("open")
`,
    change: ["AudioOpenUnit (3)", "AudioOpenUnit (4)"],
  },
  {
    name: "an answer that can be a file, after a request with an action",
    reason: "cannot encode the answer ResultPairU32TextFile",
    kernel: `def main() -> IO(Unit):
  do IO<Unit>:
    file : File <- IO.try(File, File.open("/dev/stdout", "a"))
    IO.spawn(Unit, IO.print("a"))
    IO.print("b")
    File.close(file)
`,
    change: ["SCon (98)", "SCon (99)"],
  },
  {
    name: "a value in several parts",
    reason: "a value in several parts (calls_part1)",
    kernel: `def same(a: Nat, b: Nat) -> Bool:
  Nat.is_eq(a, b)

def calls() -> List<Bool>:
  [${Array.from({ length: 40 }, (_, i) => `same(${i}n, ${i % 7}n)`).join(", ")}]

def main() -> List<Bool>:
  calls()
`,
    change: ["(same (39) (4))", "(same (39) (39))"],
  },
  {
    name: "arithmetic on what a match gives",
    reason: "arithmetic on what a match gives in sums",
    kernel: `def step(n: U32) -> Result<&2, &2, String, U32>:
  Done{1}

def sums(n: Nat, +acc: U32) -> Result<&2, &2, String, U32>:
  match n:
    case 0n: Done{acc}
    case 1n+p:
      do Result<&2, &2, String, U32>:
        x : U32 <- step(acc)
        sums(p, U32.add(acc, x))
`,
    change: ["step n = (DoneTextU32 (1))", "step n = (DoneTextU32 (2))"],
  },
  {
    name: "a quotient and remainder as an argument",
    reason: "a quotient and remainder as an argument in rest",
    kernel: `def second(p: Nat & Nat) -> Nat:
  (a, b) = p
  b

def rest(+a: Nat, +b: Nat) -> Nat:
  second(Nat.divmod(a, b))

def main() -> IO(Unit):
  IO.print(Bool.show(Nat.is_eq(rest(7n, 2n), 1n)))
`,
    change: ["(a) % (b)", "(a) / (b)"],
  },
  {
    name: "a function value that takes Empty",
    reason: "a function value that takes Empty (FnEmptyToBool)",
    kernel: `def two() -> Nat:
  2n

def main() -> (@e:Empty -> Bool) & Nat:
  (e => Empty.absurd(Bool, e), two())
`,
    change: ["two = 2", "two = 3"],
  },
  {
    name: "a function value applied to the answer of another",
    reason: "a function value applied to the answer of another in main",
    kernel: `def two() -> Nat:
  2n

def main(f: U32 -> U32, g: U32 -> U32, x: U32) -> U32:
  g(f(x))
`,
    change: ["two = 2", "two = 3"],
  },
  {
    name: "a branch that waits for a computed value",
    reason: "a branch that waits for a computed value in List_all_0",
    kernel: `def main() -> IO(Unit):
  IO.print(Bool.show(List.all(~&1, ~Nat, ~(n => Nat.is_le(n, 3n)), [5n, 1n])))
`,
    change: ["(leb (b2r_local1) (3))", "(leb (b2r_local1) (4))"],
  },
];

for (const shape of shapes) {
  test(`${shape.name}: ${shape.reason ? "the reader checks it" : "the core proves it"}, and a changed copy is refused`, async () => {
    const root = mkdtempSync(join(tmpdir(), "b2r-core-shape-"));
    try {
      const [kernel, crate] = [join(root, "shape.bend"), join(root, "crate")];
      mkdirSync(crate);
      writeFileSync(kernel, `import Base\n\n${shape.kernel}`);
      const made = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
        "--crate-name", "shape", "--kernel", kernel, "--out", crate], { cwd: REPO, stderr: "pipe" });
      if (made.exitCode) throw new Error(made.stderr.toString());

      const honest = await roundtrip(engine, kernel, crate);
      expect(honest.unread).toEqual([]);
      expect(honest.equations).toBeGreaterThan(0);
      expect(honest.confirmed).toBe(honest.equations);
      expect(new Set(Object.values(honest.checkedBy!))).toEqual(new Set([shape.reason ? "reader" : "core"]));
      if (shape.reason) expect(honest.fallback!.map((p) => p.reason)).toContain(shape.reason);

      const path = join(crate, "specs/Lib.antt");
      const spec = readFileSync(path, "utf8");
      const changed = spec.replace(shape.change[0], shape.change[1]);
      expect(changed).not.toBe(spec);
      writeFileSync(path, changed);
      expect((await roundtrip(engine, kernel, crate)).unread.length).toBeGreaterThan(0);
    } finally {
      rmSync(root, { recursive: true, force: true });
    }
  }, 60_000);
}
