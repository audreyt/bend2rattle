// not Bend: b2r's own proof generator; Bend checks the indexed encoding and the actual spec equations.
import type { Catalog } from "../catalog.ts";
import type { links } from "../contracts.ts";
import { reject } from "../source.ts";
import { args, root } from "../types.ts";
import { quote } from "./spec_common.ts";

export interface FixedSpine {
  readonly outer: string;
  readonly inner: string;
  readonly leaf: string;
  readonly step: string;
  readonly pair: string;
  readonly family: string;
  readonly build: string;
  readonly depth: string;
}

// Only producers. The two result indices share a target type, but neither is
// a representative index at which we can decode arbitrary target arguments.
export function fixedSpine(c: Catalog, types: readonly string[], fields: ReturnType<typeof links>["adtFields"]): FixedSpine | undefined {
  if (types.length !== 2 || c.functions.size !== 2 || c.generated.size || c.omitted.size) return;
  const fns = [...c.functions.values()];
  for (const f of fns) {
    const d = c.source.book.tlds[f.key];
    if (d?.$ !== "Def" || d.u || d.i || !d.v || f.fixed.size || f.prefix.length || f.frame || f.caseWrap ||
        f.params.some(p => p.proof || p.erased)) return;
  }
  const build = fns.find(f => f.params.length === 2);
  const entry = fns.find(f => f.params.length === 1);
  if (!build || !entry || build.params[0]?.type !== "Nat" ||
      build.params[1]?.type !== "U32" || entry.params[0]?.type !== "U32") return;
  const family = root(build.result);
  const decl = c.source.book.tlds[c.byName.get(family) ?? ""];
  if (decl?.$ !== "Def" || decl.u || decl.i || !decl.v || build.result !== `${family}(${build.params[0].name})`) return;
  const [depth] = args(entry.result);
  if (!depth || entry.result !== `${family}(${depth})` || !/^[1-9]\d{0,2}n$/.test(depth) || Number(depth.slice(0, -1)) > 256) return;

  const outer = build.def.types.at(-1);
  const inner = types.find(t => t !== outer);
  if (!outer || !inner || !types.includes(outer) || entry.def.types.at(-1) !== outer) return;
  const tags = c.data.get(outer);
  const pairs = c.data.get(inner);
  if (tags?.size !== 2 || pairs?.size !== 1) return;
  const leaf = [...tags].find(([, fs]) => fs.length === 1 && fs[0] === "ℕ")?.[0];
  const step = [...tags].find(([, fs]) => fs.length === 1 && fs[0] === inner)?.[0];
  const [tuple] = pairs;
  if (!tuple) return;
  const [pair, payload] = tuple;
  if (!leaf || !step || payload.length !== 2 || payload[0] !== "ℕ" || payload[1] !== outer ||
      fields.get(outer)?.get(leaf)?.[0] !== "u32" || fields.get(inner)?.get(pair)?.[0] !== "u32") return;

  // These are search hints only. Keep discoverFnLaws and both run proofs.
  const hint = (n: string, lhs: string, rhs: string, pred = false) => c.source.tryLaw(
    `law spine_hint:\n${pred ? "  for +p: Nat\n" : ""}  for +x: U32\n` +
    `  {${lhs} == ${rhs} : ${family}(${n})}\ndef spine_hint(${pred ? "p, " : ""}x):\n  {==}\n`);
  const b = build.callee;
  if (hint("0n", `${b}(0n, x)`, "x") ||
      hint("1n+p", `${b}(1n+p, x)`, `(x, ${b}(p, x))`, true) ||
      hint(depth, `${entry.callee}(x)`, `${b}(${depth}, x)`)) return;
  return { outer, inner, leaf, step, pair, family, build: b, depth };
}

export function spineVariants(c: Catalog, name: string, head: "U32" | "Nat" = "U32") {
  const schema = c.data.get(name) ?? reject(`missing indexed carrier ${name}`);
  return [...schema].map(([antt, fields]) => {
    const liveFieldBends = fields.map(t => t === "ℕ" ? head : head === "Nat" && t === "Unit" ? t : `M_${t}`);
    return { antt, bend: `M_${antt}`, liveFieldAnTTs: fields, liveFieldBends,
      allFields: liveFieldBends.map((type, i) => ({ name: `f${i}`, type })) };
  });
}

// Fuse the two constructors in one step. Only the Nat index decreases.
// The decoder's mismatched cases are total extensions, never a source of
// inputs. The inverse law goes from source to target and back, not vice versa.
export function spineTable({ outer, inner, leaf, step, pair, family: F }: FixedSpine): string {
  return `type M_${outer} is Data:
  M_${leaf}{value: B.Bin}
  M_${step}{body: M_${inner}}
type M_${inner} is Data:
  M_${pair}{head: B.Bin, tail: M_${outer}}

def enc_${outer}(n: Nat, x: ${F}(n)) -> M_${outer}:
  match n:
    case 0n: M_${leaf}{B.u32_to_bin(x)}
    case 1n+p:
      match x:
        case Tuple{h, t}: M_${step}{M_${pair}{B.u32_to_bin(h), enc_${outer}(p, t)}}

def dec_${outer}(n: Nat, m: M_${outer}) -> ${F}(n):
  match n m:
    case 0n M_${leaf}{b}: B.u32_from_bin(b)
    case 0n M_${step}{_}: 0
    case 1n+p M_${leaf}{b}: (0, dec_${outer}(p, M_${leaf}{b}))
    case 1n+p M_${step}{M_${pair}{h, t}}: (B.u32_from_bin(h), dec_${outer}(p, t))

law dec_enc_${outer}:
  for +n: Nat
  for x: ${F}(n)
  {dec_${outer}(n, enc_${outer}(n, x)) == x : ${F}(n)}
def dec_enc_${outer}(n, x):
  match n:
    case 0n: UL.u32_from_to_bin(x)
    case 1n+p:
      match x:
        case Tuple{h, t}:
          Equal.trans(${F}(1n+p),
            (B.u32_from_bin(B.u32_to_bin(h)), dec_${outer}(p, enc_${outer}(p, t))),
            (h, dec_${outer}(p, enc_${outer}(p, t))), (h, t),
            Equal.cong(U32, ${F}(1n+p), z => (z, dec_${outer}(p, enc_${outer}(p, t))),
              B.u32_from_bin(B.u32_to_bin(h)), h, UL.u32_from_to_bin(h)),
            Equal.cong(${F}(p), ${F}(1n+p), z => (h, z),
              dec_${outer}(p, enc_${outer}(p, t)), t, dec_enc_${outer}(p, t)))
`;
}

// The native carriers store Bin. Tie the two numeric ranges to the actual
// source fields, rather than type-checking the carrier constructors at U32.
export function spineFields({ leaf, pair, family: F }: FixedSpine): string {
  const field = (tag: string) => `rg_type(rg_at(rg_fields(${quote(tag)}), 0n), U32)`;
  return `def typed_${leaf}(x: ${field(leaf)}) -> ${F}(0n):
  x
def typed_${pair}(p: Nat, x: ${field(pair)}, t: ${F}(p)) -> ${F}(1n+p):
  (x, t)
`;
}

export function spineSignature(s: FixedSpine, name: string, callee: string): string {
  const body = callee === s.build
    ? `a0 => a1 =>\n    +n = {a0 : Nat}\n    enc_${s.outer}(n, ${callee}(n, a1))`
    : `a0 => enc_${s.outer}(${s.depth}, ${callee}(a0))`;
  return `def sig_type_${name}() -> fn_type(sig_${name}()):\n  ${body}\n`;
}

export function spineMeaning(s: FixedSpine, name: string, callee: string): string {
  const open = callee === s.build;
  const n = open ? "p" : s.depth;
  const x = open ? "a1" : "a0";
  const tail = `enc_${s.outer}(${n}, ${s.build}(${n}, z))`;
  const value = open ? `M_${s.step}{M_${s.pair}{B.u32_to_bin(a1), ${tail}}}` : tail;
  const proof = `Equal.cong(U32, Val, z => Ok{T_${s.outer}{}, ${value}}, B.u32_from_bin(B.u32_to_bin(${x})), ${x}, UL.u32_from_to_bin(${x}))`;
  return open
    ? `def mean_${name}(a0, a1):\n  match a0:\n    case 0n: {==}\n    case 1n+p:\n      ${proof}\n`
    : `def mean_${name}(a0):\n  ${proof}\n`;
}
