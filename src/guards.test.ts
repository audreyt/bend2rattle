import { describe, expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { GUARDS_DIR, PASS, verifyGuardsProof } from "../scripts/build-guards.ts";
import type { IrDef, IrExpr } from "./ir.ts";
import { defaultLock, importBend, resolveCompilerCache } from "./loader.ts";
import { callCount, guardedDefs, preconditions } from "./preconditions.ts";

const source = readFileSync(join(GUARDS_DIR, PASS), "utf8");

function mutateOnce(find: string, replace: string): string {
  const first = source.indexOf(find);
  if (first === -1) throw new Error(`mutation target not found: ${find}`);
  if (source.indexOf(find, first + 1) !== -1) throw new Error(`mutation target is ambiguous: ${find}`);
  return source.slice(0, first) + replace + source.slice(first + find.length);
}

async function assertPassAloneValid(mutated: string): Promise<void> {
  const { compilerDir } = resolveCompilerCache(defaultLock);
  const checker = await importBend(compilerDir);
  const dir = mkdtempSync(join(tmpdir(), "b2r-guards-mut-"));
  try {
    const file = join(dir, PASS);
    writeFileSync(file, mutated);
    const book = checker.book_nil();
    await checker.book_load(book, file, "", new Map());
    checker.book_valid(book);
    expect(book.hols).toBe(0);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const MUTATIONS: readonly { name: string; find: string; replace: string }[] = [
  {
    name: "vacuous guard: Leaf returns False instead of tail",
    find: "    case Leaf{_}:\n      tail\n    case Add{id, +a, +b}:",
    replace: "    case Leaf{_}:\n      BoolVal{False{}}\n    case Add{id, +a, +b}:",
  },
  {
    name: "missing Nat.mul overflow check",
    find: [
      "    case Mul{id, +a, +b}:",
      "      combine_and(fits_go(a, needed, BoolVal{True{}}, SeqNil{}),",
      "        combine_and(fits_go(b, needed, BoolVal{True{}}, SeqNil{}),",
      "          combine_and(Lt{Mul{id, a, b}, Pow2{64n}}, tail)))",
    ].join("\n"),
    replace: [
      "    case Mul{id, +a, +b}:",
      "      combine_and(fits_go(a, needed, BoolVal{True{}}, SeqNil{}),",
      "        combine_and(fits_go(b, needed, BoolVal{True{}}, SeqNil{}), tail))",
    ].join("\n"),
  },
  {
    name: "wrong overflow bound: 2^63 instead of 2^64 on Nat.add",
    find: "combine_and(Lt{Add{id, a, b}, Pow2{64n}}, tail)",
    replace: "combine_and(Lt{Add{id, a, b}, Pow2{63n}}, tail)",
  },
  {
    name: "eager If: checks both branches even when only one runs",
    find: [
      "      combine_and(fits_go(cond, needed, BoolVal{True{}}, SeqNil{}),",
      "        combine_and(Bool.pick(Expr, Bool.and(is_true(fy), is_true(fn_br)), BoolVal{True{}}, If{id, cond, fy, fn_br}), tail))",
    ].join("\n"),
    replace: [
      "      combine_and(fits_go(cond, needed, BoolVal{True{}}, SeqNil{}),",
      "        combine_and(combine_and(fy, fn_br), tail))",
    ].join("\n"),
  },
  {
    name: "incomplete transitive needed fixed point (stops after 0 iterations)",
    find: [
      "    case _ <> rest StepState{cur, True{}}:",
      "      needed_go(rest, needed_step(defs, StepState{cur, False{}}), defs)",
    ].join("\n"),
    replace: [
      "    case _ <> rest StepState{cur, True{}}:",
      "      cur",
    ].join("\n"),
  },
  {
    name: "guard naming ignores taken collisions",
    find: [
      "def fresh_fits_name(+taken: List<&2, String>, base: String) -> String:",
      "  fresh_fits_name.in(sset_from_list(taken, STip{}), taken, base)",
    ].join("\n"),
    replace: [
      "def fresh_fits_name(+taken: List<&2, String>, base: String) -> String:",
      "  String.append(base, \"_fits\")",
    ].join("\n"),
  },
  {
    name: "red-black tree balance drops right subtree",
    find: "              NNode{Red{}, NNode{Blk{}, a, x, b}, y, NNode{Blk{}, lr, k, r}}",
    replace: "              NNode{Red{}, NNode{Blk{}, a, x, b}, y, NNode{Blk{}, lr, k, NTip{}}}",
  },
  {
    name: "hashed StrSet drops existing bucket on hash collision",
    find: "      SNode{col, l, k, s <> vs, r}",
    replace: "      SNode{col, l, k, s <> Nil{}, r}",
  },
  {
    name: "call_count_body omits the +1 for the current call",
    find: [
      "def call_count_body(body: Expr, target: Nat) -> Expr:",
      "  Add{0n, NatVal{1n}, count_expr(body, target)}",
    ].join("\n"),
    replace: [
      "def call_count_body(body: Expr, target: Nat) -> Expr:",
      "  count_expr(body, target)",
    ].join("\n"),
  },
];

describe("guards pass Bend proofs", () => {
  test("unmodified preconditions.bend passes all universal laws with zero holes and zero @unsafe", async () => {
    const { result } = await verifyGuardsProof();
    expect(result.hols).toBe(0);
    expect(result.files).toBe(4);
    expect(result.defs).toBeGreaterThan(200);
  });

  for (const m of MUTATIONS) {
    test(`proof rejects mutation: ${m.name}`, async () => {
      const mutated = mutateOnce(m.find, m.replace);
      // Confirm the mutated pass itself is still a valid, well-typed Bend module:
      await assertPassAloneValid(mutated);
      // Confirm Bend rejects PROOF.bend against the mutated pass:
      let rejected = false;
      try {
        await verifyGuardsProof({ [PASS]: mutated });
      } catch (error) {
        rejected = true;
        expect(String(error)).toContain("Bend proof rejected");
      }
      expect(rejected).toBe(true);
    }, 30_000);
  }
});

function freeVars(e: IrExpr, bound: ReadonlySet<string>): Set<string> {
  const out = new Set<string>();
  const add = (s: Set<string>) => { for (const v of s) out.add(v); };
  switch (e.kind) {
    case "Var":
      if (!bound.has(e.name)) out.add(e.name);
      break;
    case "Prim":
    case "Call":
    case "Ctor":
      for (const a of e.args) add(freeVars(a, bound));
      break;
    case "SomeLit":
      add(freeVars(e.value, bound));
      break;
    case "ListCons":
      add(freeVars(e.head, bound));
      add(freeVars(e.tail, bound));
      break;
    case "ListLit":
      for (const item of e.items) add(freeVars(item, bound));
      break;
    case "If":
      add(freeVars(e.cond, bound));
      add(freeVars(e.thenBranch, bound));
      add(freeVars(e.elseBranch, bound));
      break;
    case "Let": {
      const inner = new Set(bound);
      for (const b of e.bindings) {
        add(freeVars(b.value, e.parallel ? bound : inner));
        inner.add(b.name);
      }
      add(freeVars(e.body, inner));
      break;
    }
    case "Match":
      add(freeVars(e.scrutinee, bound));
      for (const arm of e.arms) {
        const inner = new Set(bound);
        if (arm.pattern.kind === "Wildcard" && arm.pattern.bind) inner.add(arm.pattern.bind);
        if (arm.pattern.kind === "Some") inner.add(arm.pattern.bind);
        if (arm.pattern.kind === "NatSucc") inner.add(arm.pattern.bind);
        if (arm.pattern.kind === "ListCons") { inner.add(arm.pattern.head); inner.add(arm.pattern.tail); }
        if (arm.pattern.kind === "Ctor") for (const b of arm.pattern.binds) inner.add(b);
        add(freeVars(arm.body, inner));
      }
      break;
    case "Impossible":
    case "NatLit":
    case "BoolLit":
    case "U32Lit":
    case "F32Lit":
    case "StrLit":
    case "NoneLit":
    case "ListNil":
      break;
    default: e satisfies never;
  }
  return out;
}

describe("preconditions and callCount runtime", () => {
  test("guards products inside containers and refuses a missing operand", () => {
    const product: IrExpr = { kind: "Prim", op: "Nat.mul", args: [{ kind: "Var", name: "n" }, { kind: "NatLit", value: 2n }] };
    const elem = { kind: "Nat" } as const;
    const def: IrDef = {
      fullName: "nested", shortName: "nested", rustName: "nested", anttName: "nested",
      params: [{ name: "n", rustName: "n", quant: "Many", type: elem }],
      returnType: { kind: "Maybe", inner: { kind: "List", inner: elem } },
      body: { kind: "SomeLit", value: {
        kind: "ListCons", elem, head: { kind: "NatLit", value: 0n }, tail: { kind: "ListLit", items: [product] },
      } },
      calls: new Set(), recursive: false,
    };
    const ir = { adts: [], defs: [def] };
    expect(preconditions(ir).get("nested")?.body).toEqual({
      kind: "Prim", op: "Nat.is_lt", args: [product, { kind: "NatLit", value: 18446744073709551616n }],
    });
    product.args.pop();
    expect(() => preconditions(ir)).toThrow("expected two operands for Nat.mul");
  });

  test("sequential multi-binding Let keeps later binding guards in scope of earlier binders", () => {
    const def: IrDef = {
      fullName: "seq_let",
      shortName: "seq_let",
      rustName: "seq_let",
      anttName: "seq_let",
      params: [{ name: "x", rustName: "x", quant: "Many", type: { kind: "Nat" } }],
      returnType: { kind: "Nat" },
      body: {
        kind: "Let",
        bindings: [
          { name: "a", value: { kind: "Prim", op: "Nat.add", args: [{ kind: "Var", name: "x" }, { kind: "NatLit", value: 1n }] } },
          { name: "b", value: { kind: "Prim", op: "Nat.add", args: [{ kind: "Var", name: "a" }, { kind: "NatLit", value: 2n }] } },
        ],
        body: { kind: "Var", name: "b" },
      },
      calls: new Set(),
      recursive: false,
    };
    const cond = preconditions({ adts: [], defs: [def] }).get("seq_let");
    expect(cond).toBeDefined();
    if (!cond) throw new Error("Missing guard for seq_let");
    expect([...freeVars(cond.body, new Set(["x"]))]).toEqual([]);
  });

  test("guard names avoid collisions with existing names and earlier guards", () => {
    const f: IrDef = {
      fullName: "f",
      shortName: "f",
      rustName: "f",
      anttName: "f",
      params: [{ name: "x", rustName: "x", quant: "Many", type: { kind: "Nat" } }],
      returnType: { kind: "Nat" },
      body: { kind: "Prim", op: "Nat.add", args: [{ kind: "Var", name: "x" }, { kind: "NatLit", value: 1n }] },
      calls: new Set(),
      recursive: false,
    };
    const taken: IrDef = {
      ...f,
      fullName: "f_fits",
      shortName: "f_fits",
      rustName: "f_fits",
      anttName: "f_fits",
      body: { kind: "Var", name: "x" },
    };
    const caller: IrDef = {
      ...f,
      fullName: "g",
      shortName: "g",
      rustName: "g",
      anttName: "g",
      body: { kind: "Call", fn: "f", args: [{ kind: "Var", name: "x" }] },
      calls: new Set(["f"]),
    };
    const ir = { adts: [], defs: [f, taken, caller] };
    const conds = preconditions(ir);
    expect(conds.get("f")?.anttName).toBe("f_fits_here");
    expect(conds.get("f_fits")).toBeUndefined();
    expect(conds.get("g")?.anttName).toBe("g_fits");
    expect(guardedDefs({ defs: [caller, taken, f] })).toEqual(new Set(["g", "f"]));

    // A spec-only domain helper reserves its name without becoming a guard target.
    const withLimit = preconditions({ adts: [], defs: [f, caller], limitDefs: [taken] });
    expect(withLimit.get("f")?.anttName).toBe("f_fits_here");
    expect([...withLimit.keys()].sort()).toEqual(["f", "g"]);
  });

  test("callCount produces 1 + recursive self-calls along taken branches", () => {
    const rec: IrDef = {
      fullName: "loop",
      shortName: "loop",
      rustName: "loop",
      anttName: "loop",
      params: [{ name: "n", rustName: "n", quant: "Many", type: { kind: "Nat" } }],
      returnType: { kind: "Nat" },
      body: {
        kind: "If",
        resultType: { kind: "Nat" },
        cond: { kind: "Prim", op: "Nat.is_eq", args: [{ kind: "Var", name: "n" }, { kind: "NatLit", value: 0n }] },
        thenBranch: { kind: "NatLit", value: 0n },
        elseBranch: {
          kind: "Call",
          fn: "loop",
          args: [{ kind: "Prim", op: "Nat.sub", args: [{ kind: "Var", name: "n" }, { kind: "NatLit", value: 1n }] }],
        },
      },
      calls: new Set(["loop"]),
      recursive: true,
    };
    const cc = callCount(rec);
    expect(cc.anttName).toBe("loop-calls");
    expect(cc.returnType).toEqual({ kind: "Nat" });
    expect(cc.body).toEqual({
      kind: "Prim",
      op: "Nat.add",
      args: [
        { kind: "NatLit", value: 1n },
        {
          kind: "If",
          resultType: { kind: "Nat" },
          cond: rec.body.kind === "If" ? rec.body.cond : { kind: "BoolLit", value: false },
          thenBranch: { kind: "NatLit", value: 0n },
          elseBranch: {
            kind: "Call",
            fn: "loop calls",
            args: [{ kind: "Prim", op: "Nat.sub", args: [{ kind: "Var", name: "n" }, { kind: "NatLit", value: 1n }] }],
          },
        },
      ],
    });
  });

  test("callCount keeps the mutual callee and excludes calls outside the group", () => {
    const n: IrExpr = { kind: "Var", name: "n" };
    const worker: IrDef = {
      fullName: "even", shortName: "even", rustName: "even", anttName: "even",
      params: [{ name: "n", rustName: "n", quant: "Many", type: { kind: "Nat" } }],
      returnType: { kind: "Bool" },
      body: { kind: "Call", fn: "other", args: [{ kind: "Call", fn: "odd", args: [n] }] },
      calls: new Set(["other", "odd"]), recursive: true,
    };
    expect(callCount(worker, new Set(["even", "odd"])).body).toEqual({
      kind: "Prim", op: "Nat.add", args: [
        { kind: "NatLit", value: 1n },
        { kind: "Call", fn: "odd calls", args: [n] },
      ],
    });
  });

  test("rejects unknown IrExpr kinds instead of treating them as harmless leaves", () => {
    const def: IrDef = {
      fullName: "f",
      shortName: "f",
      rustName: "f",
      anttName: "f",
      params: [],
      returnType: { kind: "Nat" },
      body: { kind: "SomeLit", value: { kind: "NatLit", value: 1n } },
      calls: new Set(),
      recursive: false,
    };
    // Simulate an untyped JS caller introducing a new tag at runtime.
    Object.defineProperty(def.body, "kind", { value: "UnknownFutureExpr" });
    const ir = { adts: [], defs: [def] };

    expect(() => preconditions(ir)).toThrow("unsupported IR expression UnknownFutureExpr");
    expect(() => callCount(def)).toThrow("unsupported IR expression UnknownFutureExpr");
    expect(() => guardedDefs(ir)).toThrow("unsupported IR expression UnknownFutureExpr");
  });

  test("handles 50,000 definitions without stack overflow and scales past quadratic lookups", () => {
    // 50,000 pure definitions (mirrors generics_3200's 46,401 defs):
    const pureDefs: IrDef[] = [];
    for (let i = 0; i < 50_000; i++) {
      const name = `f_${i}`;
      pureDefs.push({
        fullName: name,
        shortName: name,
        rustName: name,
        anttName: name,
        params: [{ name: "x", rustName: "x", quant: "Many", type: { kind: "Nat" } }],
        returnType: { kind: "Nat" },
        body: { kind: "Var", name: "x" },
        calls: new Set(),
        recursive: false,
      });
    }
    const pureIr = { adts: [], defs: pureDefs };
    expect(preconditions(pureIr).size).toBe(0);

    // 5,000 guarded definitions + 5,000 colliding taken names:
    const guardedDefs: IrDef[] = [];
    for (let i = 0; i < 5_000; i++) {
      const name = `g_${i}`;
      guardedDefs.push({
        fullName: name,
        shortName: name,
        rustName: name,
        anttName: name,
        params: [{ name: "x", rustName: "x", quant: "Many", type: { kind: "Nat" } }],
        returnType: { kind: "Nat" },
        body: { kind: "Prim", op: "Nat.add", args: [{ kind: "Var", name: "x" }, { kind: "NatLit", value: 1n }] },
        calls: new Set(),
        recursive: false,
      });
      const clash = `${name}_fits`;
      guardedDefs.push({
        fullName: clash,
        shortName: clash,
        rustName: clash,
        anttName: clash,
        params: [{ name: "x", rustName: "x", quant: "Many", type: { kind: "Nat" } }],
        returnType: { kind: "Nat" },
        body: { kind: "Var", name: "x" },
        calls: new Set(),
        recursive: false,
      });
    }
    const guardedIr = { adts: [], defs: guardedDefs };
    const conds = preconditions(guardedIr);
    expect(conds.size).toBe(5_000);
    expect(conds.get("g_0")?.anttName).toBe("g_0_fits_here");
    expect(conds.get("g_4999")?.anttName).toBe("g_4999_fits_here");
  });

  test("handles 50,000-element sequences, parallel bindings, and match arms without stack overflow", () => {
    const N = 50_000;
    const addExpr: IrExpr = { kind: "Prim", op: "Nat.add", args: [{ kind: "Var", name: "x" }, { kind: "NatLit", value: 1n }] };
    const leaf: IrExpr = { kind: "Var", name: "x" };

    const items: IrExpr[] = Array.from({ length: N }, (_, i) => (i === N - 1 ? addExpr : leaf));
    const binds = Array.from({ length: N }, (_, i) => ({ name: `v${i}`, value: i === N - 1 ? addExpr : leaf }));
    const arms = Array.from({ length: N }, (_, i) => ({
      pattern: { kind: "Ctor" as const, adt: "Big", ctor: `C${i}`, binds: [] },
      body: i === N - 1 ? { kind: "Call" as const, fn: "wide", args: [leaf] } : leaf,
    }));

    const wide: IrDef = {
      fullName: "wide",
      shortName: "wide",
      rustName: "wide",
      anttName: "wide",
      params: [{ name: "x", rustName: "x", quant: "Many", type: { kind: "Nat" } }],
      returnType: { kind: "Nat" },
      body: {
        kind: "Let",
        parallel: true,
        bindings: binds,
        body: {
          kind: "Match",
          scrutinee: { kind: "ListLit", items },
          arms,
        },
      },
      calls: new Set(["wide"]),
      recursive: true,
    };
    const ir = { adts: [], defs: [wide] };

    const conds = preconditions(ir);
    expect(conds.has("wide")).toBe(true);
    const cc = callCount(wide);
    expect(cc.anttName).toBe("wide-calls");
    expect(cc.body.kind).toBe("Prim");
  });
});
