// not Bend: reads the translator's IR in memory and writes hints. AnTT checks each of them.
//
// A law about a text, a character or a 32-bit number holds for values in the range of its
// type, and says so in a premise. A proof by induction, or by an earlier law, then has to
// show that premise for a computed value, e.g. for `escape t ""`. The lemmas here say it:
// if what a function gets is in range, so is what it returns.
//
// Each lemma is a `law-` of its own, with a hyphen that no name from Bend has. If one is not
// proved, `b2r prove` takes it out of the hints of the others, as it does with any law.
import type { IrDef, IrExpr, IrLaw, IrModule, IrPrimitiveOp, IrProp, IrType } from "./ir.ts";
import { calledDefs, someExpression, type LawTerm } from "./laws_unfold.ts";

const TRUE: IrExpr = { kind: "BoolLit", value: true };
const MAX = 0xffffffff;
/** A long table costs grind more than so small a fact is worth. */
const MOST_CASES = 12;

/** A definition that stands in proofs/Lib.antt itself, so its name takes no `specs.` in front. */
export interface ProofDef extends IrDef {
  readonly inProofs: true;
}

/** A declaration as text. */
interface ReadyLemma {
  readonly name: string;
  readonly lines: readonly string[];
}

/** Stated as a law, so that it gets the same induction as any other. */
interface FunctionLemma {
  readonly name: string;
  readonly law: IrLaw;
  readonly def: IrDef;
  /** The lemmas that its own proof needs. */
  readonly uses: readonly DomainLemma[];
  /** Definitions that its statement needs, each after those that it names. */
  readonly predicates: readonly ReadyLemma[];
}

export type DomainLemma = ReadyLemma | FunctionLemma;

export interface DomainLemmas {
  /** What a proof about these terms can need, each lemma after those that it uses. */
  forTerms(terms: LawTerm): readonly DomainLemma[];
  /** The module with the predicates that only the proofs have. */
  readonly scope: IrModule;
}

/**
 * Which arguments of a 32-bit operation have to be in range for its result to be. An operation
 * that ends in a remainder by 2^32 needs none. `grind` knows all this but for the bit operations.
 */
const NEEDS: Readonly<Partial<Record<IrPrimitiveOp, "none" | "first" | "one" | "both">>> = {
  "U32.add": "none", "U32.sub": "none", "U32.mul": "none", "U32.inc": "none", "U32.not": "none",
  "U32.shl": "none", "U32.shln": "none", "U32.from_nat": "none",
  "U32.div": "first", "U32.mod": "first", "U32.shr": "first", "U32.shrn": "first",
  "U32.and": "one", "U32.or": "both", "U32.xor": "both",
};

export const BIT_LEMMA_IMPORT = "from native.Bits use bit_and-le_left, bit_and-le_right, bit_or-lt-two-pow, bit_xor-lt-two-pow";

/** What AnTT's library says of a bit operation, said of the range. */
function bitLemma(name: string, op: string, inside: readonly string[], fact: string): ReadyLemma {
  const small = (value: string) => `leb ${value} ${MAX} \u2261 true`;
  return { name, lines: [
    `${name} : (b2r_a b2r_b : \u2115) \u2192 ${[...inside, `(${op} b2r_a b2r_b)`].map(small).join(" \u2192 ")}`,
    `${name} b2r_a b2r_b ${inside.map((_, i) => (i ? "given_2" : "given")).join(" ")} = grind (default_tactic, ${fact} b2r_a b2r_b)`,
    "",
  ] };
}

const BIT_LEMMAS: Readonly<Partial<Record<IrPrimitiveOp, readonly ReadyLemma[]>>> = {
  "U32.and": [
    bitLemma("law-word_range-and_left", "bit_and", ["b2r_a"], "bit_and-le_left"),
    bitLemma("law-word_range-and_right", "bit_and", ["b2r_b"], "bit_and-le_right"),
  ],
  "U32.or": [bitLemma("law-word_range-or", "bit_or", ["b2r_a", "b2r_b"], "bit_or-lt-two-pow 32")],
  "U32.xor": [bitLemma("law-word_range-xor", "bit_xor", ["b2r_a", "b2r_b"], "bit_xor-lt-two-pow 32")],
};

const isWord = (type: IrType) => type.kind === "U32" || type.kind === "Char";

/**
 * The predicates of the specs that say no more than that each field is in range. Another one can
 * tie a field to a second one, e.g. a length to a count, and then fields in range are not enough.
 */
function fieldwise(ir: IrModule): Map<string, IrDef | "other"> {
  const defs = ir.limitDefs ?? [];
  const plain = new Set(defs.filter((d) => d.params.length === 1 && !d.typeParams?.length && d.returnType.kind === "Bool"));
  const checksFields = (e: IrExpr): boolean => {
    if (e.kind === "BoolLit") return e.value;
    if (e.kind === "Prim" && e.op === "Bool.and") return e.args.every(checksFields);
    const [x, most] = e.kind === "Prim" || e.kind === "Call" ? e.args : [];
    if (x?.kind !== "Var") return false;
    if (e.kind === "Prim") return e.op === "U32.is_le" && most?.kind === "U32Lit" && most.value === MAX;
    const callee = e.kind === "Call" ? ir.limitDefByName?.get(e.fn) : undefined;
    return Boolean(callee && plain.has(callee));
  };
  for (let before = -1; before !== plain.size;) {
    before = plain.size;
    for (const def of plain) {
      const { body } = def;
      if (body.kind !== "Match" || body.scrutinee.kind !== "Var" || !body.arms.every((a) => a.pattern.kind === "Ctor" && checksFields(a.body))) {
        plain.delete(def);
      }
    }
  }
  const out = new Map<string, IrDef | "other">();
  for (const def of defs) {
    const type = def.params.at(-1)?.type;
    if (type?.kind === "Adt") out.set(type.name, plain.has(def) && !out.has(type.name) ? def : "other");
  }
  return out;
}

/** How a type says that a value is in range: `free` if it need not, undefined if not told here. */
type Kind = "free" | IrDef | undefined;

/**
 * The specs have a predicate for each type that a law binds. A record that only passes from one
 * function to another has none, and gets one of the same form in the proofs.
 */
function ranges(ir: IrModule) {
  const specified = fieldwise(ir);
  const own = new Map<string, { readonly def: ProofDef; readonly text: ReadyLemma; readonly needs: readonly string[] }>();
  const known = new Map<string, Kind>();
  const open = new Set<string>();

  const holdsWords = (type: IrType, seen = new Set<string>()): boolean => {
    if (type.kind !== "Adt") return type.kind !== "Nat" && type.kind !== "Bool" && type.kind !== "F32";
    if (seen.has(type.name)) return false;
    seen.add(type.name);
    const adt = ir.adtByName.get(type.name);
    if (!adt || adt.typeParams?.length || adt.union || adt.handle || adt.empty || adt.given) return true;
    return adt.ctors.some((c) => c.fields.some((f) => holdsWords(f.type, seen)));
  };

  const state = (name: string): Kind => {
    const adt = ir.adtByName.get(name);
    if (!adt || adt.typeParams?.length || adt.union || adt.handle || adt.empty || adt.given) return undefined;
    const fn = `b2r_range_of_${name}`;
    const needs = new Set<string>();
    const clauses: string[] = [];
    for (const ctor of adt.ctors) {
      const checks: string[] = [];
      for (const [i, { type }] of ctor.fields.entries()) {
        const kind = type.kind === "Adt" && type.name === name ? "itself" : kindOf(type);
        if (kind === "free") continue;
        if (kind === "itself") checks.push(`(${fn} v${i})`);
        else if (isWord(type)) checks.push(`(leb v${i} ${MAX})`);
        else if (!kind || type.kind !== "Adt") return undefined;
        else {
          if (own.has(type.name)) needs.add(type.name);
          checks.push(`(${own.has(type.name) ? "" : "specs."}${kind.anttName} v${i})`);
        }
      }
      const left = [`specs.${ctor.shortName}`, ...ctor.fields.map((_, i) => `v${i}`)].join(" ");
      clauses.push(`${fn} ${ctor.fields.length ? `(${left})` : left} = ${checks.length ? checks.reduceRight((rest, check) => `(${check} && ${rest})`) : "true"}`);
    }
    const def: ProofDef = {
      fullName: fn, shortName: `${fn} limit`, rustName: fn, anttName: fn, inProofs: true,
      params: [{ name: "x", rustName: "x", quant: "Many", type: { kind: "Adt", name } }],
      returnType: { kind: "Bool" }, body: TRUE, calls: new Set(), recursive: true,
    };
    own.set(name, { def, needs: [...needs], text: { name: fn, lines: [`abbrev ${fn} : specs.${name} \u2192 Bool`, ...clauses, ""] } });
    return def;
  };

  const kindOf = (type: IrType): Kind => {
    if (type.kind !== "Adt") return holdsWords(type) ? undefined : "free";
    const { name } = type;
    if (known.has(name)) return known.get(name);
    const given = specified.get(name);
    if (given) return given === "other" ? undefined : given;
    if (!holdsWords(type)) return "free";
    // Types that lead back to each other would need a joint definition.
    if (open.has(name)) return undefined;
    open.add(name);
    const kind = state(name);
    open.delete(name);
    known.set(name, kind);
    return kind;
  };

  const holds = (lhs: IrExpr): IrProp => ({ kind: "Eq", lhs, rhs: TRUE, eqType: { kind: "Bool" } });
  return {
    own,
    /** The premise that a value of the type carries. */
    of(type: IrType): ((value: IrExpr) => IrProp) | "free" | undefined {
      if (isWord(type)) return (value) => holds({ kind: "Prim", op: "U32.is_le", args: [value, { kind: "U32Lit", value: MAX }] });
      const kind = kindOf(type);
      if (!kind || kind === "free") return kind;
      return (value) => holds({ kind: "Call", fn: kind.shortName, args: [value] });
    },
    /** The predicates among these types' that only the proofs have. */
    predicates(types: readonly IrType[]): readonly ReadyLemma[] {
      const out = new Set<ReadyLemma>();
      const add = (name: string): void => {
        const found = own.get(name);
        if (!found) return;
        found.needs.forEach(add);
        out.add(found.text);
      };
      for (const type of types) if (type.kind === "Adt") add(type.name);
      return [...out];
    },
  };
}

/**
 * The lemma is stated only for a function whose every result is put together from what it gets
 * (parts, constructors, literals, calls of such functions) or is one of the operations above.
 * Then each case is one step, and the lemma is true as soon as it is stated.
 */
export function domainLemmas(ir: IrModule): DomainLemmas {
  if (!ir.laws.some((l) => l.limits?.length)) return { forTerms: () => [], scope: ir };
  const range = ranges(ir);
  const cache = new Map<IrDef, FunctionLemma | undefined>();

  const lemmaOf = (def: IrDef): FunctionLemma | undefined => {
    if (cache.has(def)) return cache.get(def);
    // A cycle through another function finds none here: it would need a joint induction.
    cache.set(def, undefined);
    const result = range.of(def.returnType);
    const params = def.params.map((p) => range.of(p.type));
    if (def.typeParams?.length || typeof result !== "function" || params.includes(undefined)) return;
    const uses = new Set<DomainLemma>();
    let cases = 0;

    // `inside` holds the variables whose value is in range.
    const keeps = (e: IrExpr, inside: ReadonlySet<string>): boolean => {
      const inRange = (args: readonly IrExpr[], types: readonly IrType[]) =>
        args.every((a, i) => range.of(types[i]!) === "free" || keeps(a, inside));
      const bound = (names: readonly string[], known: boolean) => {
        const inner = new Set(inside);
        for (const name of names) {
          if (known) inner.add(name);
          else inner.delete(name);
        }
        return inner;
      };
      switch (e.kind) {
        case "Var": return inside.has(e.name);
        case "U32Lit": return true;
        case "NatLit": return e.value <= BigInt(MAX);
        case "Impossible": return keeps(e.value, inside);
        case "Ctor": {
          const ctor = ir.adtByName.get(e.adt)?.ctors.find((c) => c.shortName === e.ctor);
          return Boolean(ctor) && inRange(e.args, ctor!.fields.map((f) => f.type));
        }
        case "If": return keeps(e.thenBranch, inside) && keeps(e.elseBranch, inside);
        case "Let": {
          const [first, ...rest] = e.bindings;
          if (!first) return keeps(e.body, inside);
          return keeps({ ...e, bindings: rest }, bound([first.name], keeps(first.value, inside)));
        }
        case "Match": {
          const known = keeps(e.scrutinee, inside);
          cases += e.arms.length;
          return e.arms.every(({ pattern, body }) => {
            const names = pattern.kind === "Ctor" ? pattern.binds : "bind" in pattern && pattern.bind ? [pattern.bind] : [];
            return keeps(body, bound(names, known));
          });
        }
        case "Call": {
          const callee = ir.defByName.get(e.fn);
          if (!callee || !inRange(e.args, callee.params.map((p) => p.type))) return false;
          if (callee === def) return true;
          const lemma = lemmaOf(callee);
          if (lemma) uses.add(lemma);
          return Boolean(lemma);
        }
        case "Prim": {
          const [first, second] = e.args;
          BIT_LEMMAS[e.op]?.forEach((lemma) => uses.add(lemma));
          switch (NEEDS[e.op]) {
            case "none": return true;
            case "first": return keeps(first!, inside);
            case "one": return keeps(first!, inside) || keeps(second!, inside);
            case "both": return keeps(first!, inside) && keeps(second!, inside);
            default: return false;
          }
        }
        default: return false;
      }
    };
    if (!keeps(def.body, new Set(def.params.map((p) => p.rustName))) || cases > MOST_CASES) return;

    const name = `law-in_range-${def.anttName}`;
    const args = def.params.map((p): IrExpr => ({ kind: "Var", name: p.rustName }));
    const law: IrLaw = {
      fullName: name,
      shortName: name,
      binders: def.params.map((p) => ({ name: p.rustName, type: p.type })),
      hypotheses: params.flatMap((premise, i) => (typeof premise === "function" ? [premise(args[i]!)] : [])),
      conclusion: result({ kind: "Call", fn: def.shortName, args }),
    };
    const lemma = { name, law, def, uses: [...uses], predicates: range.predicates([...def.params.map((p) => p.type), def.returnType]) };
    cache.set(def, lemma);
    return lemma;
  };

  return {
    get scope() {
      const own = [...range.own.values()].map(({ def }): [string, IrDef] => [def.shortName, def]);
      return { ...ir, limitDefByName: new Map([...(ir.limitDefByName ?? []), ...own]) };
    },
    forTerms(terms) {
      const { defs, ops } = passedOn(terms, ir);
      const out = new Set<DomainLemma>();
      const add = (lemma: DomainLemma): void => {
        if ("uses" in lemma && !out.has(lemma)) lemma.uses.forEach(add);
        out.add(lemma);
      };
      for (const op of ops) BIT_LEMMAS[op]?.forEach(add);
      for (const def of ir.defs) {
        const lemma = defs.has(def) && !computes(def, ir) ? lemmaOf(def) : undefined;
        if (lemma) add(lemma);
      }
      return [...out];
    },
  };
}

/** The functions and operations whose result goes on to a function, a name or a match. */
function passedOn(terms: LawTerm, ir: IrModule) {
  const defs = new Set<IrDef>();
  const ops = new Set<IrPrimitiveOp>();
  someExpression(terms, (e) => {
    const values = e.kind === "Call" ? e.args : e.kind === "Let" ? e.bindings.map((b) => b.value) : e.kind === "Match" ? [e.scrutinee] : [];
    calledDefs(values, ir, defs);
    someExpression(values, (x) => {
      if (x.kind === "Prim") ops.add(x.op);
      return false;
    });
    return false;
  });
  return { defs, ops };
}

/** Whether it is enough to open a function: no recursion, and no operation that needs a lemma. */
function computes(def: IrDef, ir: IrModule): boolean {
  const reached = calledDefs(def.body, ir, new Set([def]));
  for (const d of reached) calledDefs(d.body, ir, reached);
  return ![...reached].some((d) => d.recursive || someExpression(d.body, (e) => e.kind === "Prim" && e.op in BIT_LEMMAS));
}
