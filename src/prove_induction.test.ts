// not Bend: Bun integration tests of the generated AnTT proof and independent Bend read-back.
import { describe, expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler } from "../checker/book.ts";
import { roundtrip } from "../checker/roundtrip.ts";
import { ANTT_LOCK_PATH, resolveAnTT } from "./antt_lock.ts";
import { runBend2Rattle } from "./cli.ts";
import { proveCrate } from "./prove.ts";

const REPO = resolve(import.meta.dir, "..");
const LOCK = join(REPO, "bend-compiler.lock.json");

async function translateAndProve(name: string, kernelSrc: string, lawsSrc: string) {
  const dir = mkdtempSync(join(tmpdir(), `b2r-ind-${name}-`));
  try {
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const out = join(dir, "out");
    writeFileSync(kernel, kernelSrc);
    writeFileSync(laws, lawsSrc);
    await runBend2Rattle({
      compilerLock: LOCK,
      kernel,
      laws,
      out,
      crateName: name,
      allowUnprovedLaws: true,
      check: false,
      structural: true,
      lawsModule: true,
    });
    const proofsText = readFileSync(join(out, "proofs", "Lib.antt"), "utf8");
    const result = await proveCrate({ dir: out });
    return { ...result, proofsText };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

describe("general induction improvements in the proof writer", () => {
  const hasAnTT = Boolean(resolveAnTT(ANTT_LOCK_PATH));

  test("traces non-recursive wrappers around recursive Base and user functions", async () => {
    if (!hasAnTT) return;
    const res = await translateAndProve(
      "wrappers",
      `import Base
def str_app(a: String, b: String) -> String:
  a ++ b
def str_len(s: String) -> Nat:
  String.length(s)
def same_str(a: String, b: String) -> Bool:
  String.eq(a, b)
def list_filter_true(xs: List<&2, Nat>) -> List<&2, Nat>:
  List.filter(~Nat, ~(_ => True{}), xs)
`,
      `import Base
import ./kernel.bend as K
law str_app_nil:
  for +s: String
  {K.str_app(s, "") == s : String}
law str_app_assoc:
  for +a: String
  for +b: String
  for +c: String
  {K.str_app(K.str_app(a, b), c) == K.str_app(a, K.str_app(b, c)) : String}
law str_len_app:
  for +a: String
  for +b: String
  {K.str_len(K.str_app(a, b)) == Nat.add(K.str_len(a), K.str_len(b)) : Nat}
law same_str_refl:
  for +s: String
  {K.same_str(s, s) == True{} : Bool}
law same_str_sym:
  for +a: String
  for +b: String
  {K.same_str(a, b) == K.same_str(b, a) : Bool}
law filter_true:
  for +xs: List<&2, Nat>
  {K.list_filter_true(xs) == xs : List<&2, Nat>}
`,
    );
    expect(res.exitCode).toBe(0);
    expect(res.laws.length).toBe(6);
    expect(res.laws.every((l) => l.status === "proved")).toBe(true);
  });

  test("picks the blocking variable in the conclusion over a hypothesis tie (earlier sentence hides nothing)", async () => {
    if (!hasAnTT) return;
    const res = await translateAndProve(
      "sentence",
      `import Base
def has_dot(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{c, rest}:
      Bool.pick(Bool, Char.is_eq(c, '.'), True{}, has_dot(rest))
`,
      `import Base
import ./kernel.bend as K
law earlier_sentence_hides_nothing:
  for +a: String
  for +b: String
  for hb: {K.has_dot(b) == True{} : Bool}
  {K.has_dot(a ++ b) == True{} : Bool}
`,
    );
    expect(res.exitCode).toBe(0);
    expect(res.laws[0]?.status).toBe("proved");
  });

  test("never emits Nat zero/suc patterns on non-inductive Bool parameters of lexicographic functions", async () => {
    if (!hasAnTT) return;
    const res = await translateAndProve(
      "lex_bool",
      `import Base
def lex_bool_first(flag: Bool, a: Nat, b: Nat) -> Nat:
  match a b:
    case 0n _: 0n
    case 1n+p 0n: lex_bool_first(flag, p, 1n)
    case 1n+p 1n+q: 1n+lex_bool_first(flag, 1n+p, q)
`,
      `import Base
import ./kernel.bend as K
law lex_bool_zero:
  for +f: Bool
  for +b: Nat
  {K.lex_bool_first(f, 0n, b) == 0n : Nat}
`,
    );
    expect(res.exitCode).toBe(0);
    expect(res.laws[0]?.status).toBe("proved");
  });

  test("unpacks a single-constructor record to induct on its recursive field", async () => {
    if (!hasAnTT) return;
    const res = await translateAndProve(
      "struct_field",
      `import Base
type Doc is Data:
  Doc{title: String, lines: List<&2, String>}
def count_lines(d: Doc) -> Nat:
  match d:
    case Doc{title, lines}: List.length(&2, String, lines)
def add_empty(d: Doc) -> Doc:
  match d:
    case Doc{title, lines}: Doc{title, List.append(&2, String, lines, "" <> Nil{})}
`,
      `import Base
import ./kernel.bend as K
law add_empty_adds_one:
  for +d: K.Doc
  {K.count_lines(K.add_empty(d)) == 1n+K.count_lines(d) : Nat}
`,
    );
    expect(res.exitCode).toBe(0);
    expect(res.laws[0]?.status).toBe("proved");
  });

  test("generalizes pure accumulator wrappers for equalities (blanks do not change a table)", async () => {
    if (!hasAnTT) return;
    const res = await translateAndProve(
      "acc_table",
      `import Base
def is_blank(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c, rest}:
      Bool.pick(Bool, Char.is_eq(c, ' '), is_blank(rest), False{})
def parse_go(lines: List<&2, String>, +acc: List<&2, String>) -> List<&2, String>:
  match lines:
    case Nil{}: List.reverse(&2, String, acc)
    case +l <> +rest:
      Bool.pick(List<&2, String>, is_blank(l), parse_go(rest, acc), parse_go(rest, l <> acc))
def parse_acc(lines: List<&2, String>) -> List<&2, String>:
  parse_go(lines, Nil{})
`,
      `import Base
import ./kernel.bend as K
law blanks_do_not_change_a_table:
  for +a: List<&2, String>
  for +s: String
  for +b: List<&2, String>
  for hb: {K.is_blank(s) == True{} : Bool}
  {K.parse_acc(List.append(&2, String, a, s <> b)) == K.parse_acc(List.append(&2, String, a, b)) : List<&2, String>}
`,
    );
    expect(res.exitCode).toBe(0);
    expect(res.laws[0]?.status).toBe("proved");
  });

  test("proves laws needing Base String.eq reflexivity/soundness, String.order transitivity/irreflexivity, and ground IH instantiation", async () => {
    if (!hasAnTT) return;
    const res = await translateAndProve(
      "base_string_and_ih",
      `import Base
type Tag is Data:
  Tag{key: String, label: String}
def dup(x: Tag, xs: List<&2, Tag>) -> Bool:
  match x xs:
    case Tag{xk, xt} Nil{}: False{}
    case Tag{+xk, +xt} Con{Tag{k, t}, more}:
      Bool.or(Bool.and(String.eq(xk, k), Bool.not(String.eq(xt, t))), dup(Tag{xk, xt}, more))
def same_tag(a: Tag, b: Tag) -> Bool:
  match a b:
    case Tag{ak, at} Tag{bk, bt}:
      Bool.and(String.eq(ak, bk), String.eq(at, bt))
def has_later(rows: List<&2, Tag>, +day: String, +told: String) -> Bool:
  match rows:
    case Nil{}: False{}
    case Con{Tag{+d, s}, more}:
      Bool.or(Bool.and(String.is_lt(day, d), String.contains(told, d)), has_later(more, day, told))
def rows_with(before: List<&2, Tag>, mid: Tag, after: List<&2, Tag>) -> List<&2, Tag>:
  List.append(&2, Tag, before, Con{mid, after})
`,
      `import Base
import ./kernel.bend as K
law same_tag_not_dup:
  for +k: String
  for +t: String
  {K.dup(K.Tag{k, t}, [K.Tag{k, t}, K.Tag{k, t}]) == False{} : Bool}
law same_tag_implies_eq:
  for +a: K.Tag
  for +b: K.Tag
  for +eq: {K.same_tag(a, b) == True{} : Bool}
  {a == b : K.Tag}
law str_le_transitive:
  for +a: String
  for +b: String
  for +c: String
  for +h1: {String.is_le(a, b) == True{} : Bool}
  for +h2: {String.is_le(b, c) == True{} : Bool}
  {String.is_le(a, c) == True{} : Bool}
law str_lt_irreflexive:
  for +s: String
  {String.is_lt(s, s) == False{} : Bool}
law later_found_anywhere:
  for +before: List<&2, K.Tag>
  for +after: List<&2, K.Tag>
  for +day: String
  for +told: String
  for +later: String
  for +label: String
  for +x1: String
  for +x2: String
  for +x3: String
  for +x4: String
  for +is_lt: {String.is_lt(day, later) == True{} : Bool}
  for +named: {String.contains(told, later) == True{} : Bool}
  {K.has_later(K.rows_with(before, K.Tag{later, label}, after), day, told) == True{} : Bool}
`,
    );
    expect(res.exitCode).toBe(0);
    expect(res.laws.map((l) => [l.name, l.status])).toEqual([
      ["same_tag_not_dup", "proved"],
      ["same_tag_implies_eq", "proved"],
      ["str_le_transitive", "proved"],
      ["str_lt_irreflexive", "proved"],
      ["later_found_anywhere", "proved"],
    ]);
  });

  test("focuses unfolding across need-chains, shared deep subterms, and Base order", async () => {
    if (!hasAnTT) return;
    const res = await translateAndProve(
      "focused_unfold",
      `import Base
type Res is Data:
  Ok{}
  Bad1{}
  Bad2{}
  Bad3{}
  Bad4{}
type When is Data:
  On{d: String}
  InMonth{m: String}
  Span{d: String, e: String}
  Undated{}
type Info is Data:
  Info{w: When, end: String, open: Bool}
type Row is Data:
  Row{en: String, zh: String}
type Stage is Data:
  Far{}
  Ahead{}
  Soon{}
  Past{}
def is_ok(r: Res) -> Bool:
  match r:
    case Ok{}: True{}
    case _: False{}
def need(ok: Bool, flaw: Res, rest: Res) -> Res:
  match ok:
    case True{}: rest
    case False{}: flaw
def same_when(a: When, b: When) -> Bool:
  match a b:
    case On{x} On{y}: String.eq(x, y)
    case InMonth{x} InMonth{y}: String.eq(x, y)
    case Span{x1, x2} Span{y1, y2}: Bool.and(String.eq(x1, y1), String.eq(x2, y2))
    case Undated{} Undated{}: True{}
    case _ _: False{}
def first_two(xs: List<&2, String>) -> When:
  match xs:
    case []: Undated{}
    case +a <> rest:
      match rest:
        case []: Bool.pick(When, String.contains(a, "-"), On{String.trim(a)}, InMonth{String.trim(a)})
        case b <> _: Span{String.trim(a), String.trim(b)}
def parse_when(+s: String) -> When:
  +t = String.trim(s)
  Bool.pick(When, String.starts_with(t, "20"),
    Bool.pick(When, String.contains(t, "/"),
      first_two(String.split(t, '/')),
      Bool.pick(When, String.contains(t, "-"),
        Bool.pick(When, String.is_le(String.take(t, 4n), "2099"),
          Bool.pick(When, String.is_le("2000", String.take(t, 4n)),
            Bool.pick(When, String.contains(String.drop(t, 5n), "-"),
              Bool.pick(When, String.is_le(String.take(String.drop(t, 5n), 2n), "12"),
                On{String.take(t, 10n)},
                Undated{}),
              InMonth{String.take(t, 7n)}),
            Undated{}),
          Undated{}),
        Undated{})),
    Undated{})
def when_end(w: When) -> String:
  match w:
    case On{d}: d
    case InMonth{m}: String.append(m, "-31")
    case Span{_, e}: e
    case Undated{}: ""
def parse_info(r: Row) -> Info:
  match r:
    case Row{+en, _}:
      +t = String.trim(en)
      +w = Bool.pick(When, String.starts_with(t, "20"), first_two(String.split(t, '/')), Undated{})
      +low = String.to_lower(t)
      +open = Bool.not(Bool.or(String.contains(low, "done"), String.contains(low, "closed")))
      Info{w, when_end(w), open}
def heavy_check(+s: String) -> Bool:
  Bool.and(String.contains(String.to_lower(s), "abc"),
    Bool.and(String.starts_with(String.trim(s), "|"),
      Bool.and(String.is_le(String.reverse(s), "zzz"),
        Bool.not(List.is_empty(&2, String, String.split(s, '|'))))))
def any_bad(seen: List<&2, String>) -> Bool:
  match seen:
    case []: False{}
    case h <> t: Bool.or(heavy_check(h), any_bad(t))
def has_bad(seen: List<&2, String>, +a: String) -> Bool:
  match seen:
    case []: False{}
    case +h <> t: Bool.or(Bool.and(heavy_check(h), String.eq(String.trim(h), String.trim(a))), has_bad(t, a))
def guard_seen(+seen: List<&2, String>, +a: String, +b: String) -> Bool:
  Bool.and(Bool.or(Bool.not(any_bad(seen)), has_bad(seen, a)),
    Bool.or(Bool.not(heavy_check(a)), heavy_check(b)))
def check_all(seen: List<&2, String>, +a: String, +b: String, +c: String, +d: String, +e: String, +f: String) -> Res:
  need(guard_seen(seen, a, b), Bad1{},
    need(Bool.and(heavy_check(c), heavy_check(d)), Bad2{},
      need(Bool.and(heavy_check(e), heavy_check(f)), Bad1{},
        need(Bool.and(String.is_le(c, e), String.is_le(e, f)), Bad2{},
          need(Bool.and(String.contains(String.to_lower(c), "x"), String.contains(String.to_lower(d), "y")), Bad4{},
            need(Bool.and(same_when(parse_when(a), parse_when(b)), Bool.not(String.contains(String.to_lower(a), "bad"))), Bad3{},
              need(Bool.and(String.is_lt(c, d), heavy_check(b)), Bad4{}, Ok{})))))))
def stage_num(st: Stage) -> Nat:
  match st:
    case Far{}: 0n
    case Ahead{}: 1n
    case Soon{}: 2n
    case Past{}: 3n
def panel_info(info: Info, +today: String, +soon: String, +later: String) -> Stage:
  match info:
    case Info{w, end, open}:
      match w open:
        case Undated{} _: Far{}
        case _ False{}: Far{}
        case On{+d} True{}:
          Bool.pick(Stage, String.is_lt(d, today), Past{},
            Bool.pick(Stage, String.is_le(d, soon), Soon{},
              Bool.pick(Stage, String.is_le(d, later), Ahead{}, Far{})))
        case InMonth{+m} True{}:
          Bool.pick(Stage, String.is_lt(end, today), Past{},
            Bool.pick(Stage, String.is_le(String.append(m, "-31"), later), Ahead{}, Far{}))
        case Span{+d, _} True{}:
          Bool.pick(Stage, String.is_lt(end, today), Past{},
            Bool.pick(Stage, String.is_le(d, soon), Soon{},
              Bool.pick(Stage, String.is_le(d, later), Ahead{}, Far{})))
def info_when(info: Info) -> When:
  match info:
    case Info{w, _, _}: w
def near_when(w: When, +today: String) -> String:
  match w:
    case On{d}: d
    case InMonth{m}: String.append(m, "-31")
    case Span{+d, +e}:
      Bool.pick(String, String.is_lt(e, today), e,
        Bool.pick(String, String.is_le(d, today), today, d))
    case Undated{}: ""
def is_past_when(w: When, +today: String) -> Bool:
  match w:
    case On{d}: String.is_lt(d, today)
    case InMonth{m}: String.is_lt(String.append(m, "-31"), today)
    case Span{_, e}: String.is_lt(e, today)
    case Undated{}: False{}
def panel(r: Row, +today: String, +soon: String, +later: String) -> Stage:
  panel_info(parse_info(r), today, soon, later)
`,
      `import Base
import ./kernel.bend as K
law ok_means_same_when:
  for +seen: List<&2, String>
  for +a: String
  for +b: String
  for +c: String
  for +d: String
  for +e: String
  for +f: String
  for +h: {K.is_ok(K.check_all(seen, a, b, c, d, e, f)) == True{} : Bool}
  {K.parse_when(a) == K.parse_when(b) : K.When}
law time_moves_one_way:
  for +r: K.Row
  for +today: String
  for +soon: String
  for +later: String
  for +day: String
  for +day_soon: String
  for +day_later: String
  for +h1: {String.is_le(today, day) == True{} : Bool}
  for +h2: {String.is_le(soon, day_soon) == True{} : Bool}
  for +h3: {String.is_le(later, day_later) == True{} : Bool}
  {Nat.is_le(K.stage_num(K.panel(r, today, soon, later)), K.stage_num(K.panel(r, day, day_soon, day_later))) == True{} : Bool}
law days_have_gone_by_when_past:
  for +r: K.Row
  for +today: String
  for +dated: {K.same_when(K.info_when(K.parse_info(r)), K.Undated{}) == False{} : Bool}
  {String.is_lt(K.near_when(K.info_when(K.parse_info(r)), today), today) == K.is_past_when(K.info_when(K.parse_info(r)), today) : Bool}
`,
    );
    expect(res.exitCode).toBe(0);
    expect(res.laws.map((l) => [l.name, l.status])).toEqual([
      ["ok_means_same_when", "proved"],
      ["time_moves_one_way", "proved"],
      ["days_have_gone_by_when_past", "proved"],
    ]);
    const lawBlock = (name: string) => {
      const start = res.proofsText.indexOf(`\nlaw-${name} :`);
      const end = res.proofsText.indexOf("\n\n", start + 1);
      return res.proofsText.slice(start + 1, end);
    };
    const unfoldingOf = (block: string) => block.split("\n").find((l) => l.startsWith("unfolding ")) ?? "";
    const okUnf = unfoldingOf(lawBlock("ok_means_same_when"));
    expect(okUnf).not.toContain("specs.parse_when");
    expect(okUnf).not.toContain("specs.guard_seen");
    expect(okUnf).not.toContain("specs.any_bad");
    expect(okUnf).not.toContain("specs.has_bad");
    expect(okUnf).not.toContain("specs.heavy_check");
    const timeBlock = lawBlock("time_moves_one_way");
    expect(unfoldingOf(timeBlock)).not.toContain("specs.String_order");
    expect(timeBlock).not.toContain("specs.SNil");
  });

  test("proves lockstep two-argument induction and guarded-update wrapper laws", async () => {
    if (!hasAnTT) return;
    const res = await translateAndProve(
      "lockstep_guarded",
      `import Base
type Rec is Data:
  Rec{a: String, b: String}
type Edit is Data:
  Edit{seen: List<&2, Rec>, rep: Rec, note: String}
def same_rec(x: Rec, y: Rec) -> Bool:
  match x y:
    case Rec{xa, xb} Rec{ya, yb}: Bool.and(String.eq(xa, ya), String.eq(xb, yb))
def in_list(+x: Rec, xs: List<&2, Rec>) -> Bool:
  match xs:
    case []: False{}
    case h <> t: Bool.or(same_rec(x, h), in_list(x, t))
def differ_only(xs: List<&2, Rec>, ys: List<&2, Rec>, +seen: List<&2, Rec>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case Nil{} Con{_, _}: False{}
    case Con{_, _} Nil{}: False{}
    case Con{+a, at} Con{+b, bt}:
      Bool.and(Bool.or(same_rec(a, b), Bool.and(in_list(a, seen), in_list(b, seen))), differ_only(at, bt, seen))
def replace_all(xs: List<&2, Rec>, +seen: List<&2, Rec>, +rep: Rec) -> List<&2, Rec>:
  match xs:
    case []: []
    case +h <> t:
      Bool.pick(Rec, in_list(h, seen), rep, h) <> replace_all(t, seen, rep)
def apply_edit(xs: List<&2, Rec>, e: Edit) -> List<&2, Rec>:
  match e:
    case Edit{seen, rep, _}: replace_all(xs, seen, rep)
def heavy_ok(+s: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(s)),
    Bool.and(String.starts_with(String.trim(s), "ok"),
      Bool.and(String.contains(String.to_lower(s), "ok"),
        Bool.and(String.is_le(String.reverse(s), "zzz"),
          Bool.not(List.is_empty(&2, String, String.split(s, '|')))))))
def guard_check(+xs: List<&2, Rec>, e: Edit) -> Bool:
  match e:
    case Edit{_, Rec{ra, _}, note}:
      Bool.and(heavy_ok(note), Bool.and(heavy_ok(ra), Bool.not(List.is_empty(&2, Rec, xs))))
def safe_write(+xs: List<&2, Rec>, +e: Edit) -> List<&2, Rec>:
  Bool.pick(List<&2, Rec>, guard_check(xs, e), apply_edit(xs, e), xs)
def len(xs: List<&2, Rec>) -> Nat:
  match xs:
    case []: 0n
    case _ <> t: 1n+len(t)
def at(xs: List<&2, Rec>, n: Nat) -> Maybe<&2, Rec>:
  List.get(&2, Rec, xs, n)
`,
      `import Base
import ./kernel.bend as K
law settled_same:
  for +xs: List<&2, K.Rec>
  for +ys: List<&2, K.Rec>
  for +seen: List<&2, K.Rec>
  for +rep: K.Rec
  for +h: {K.differ_only(xs, ys, seen) == True{} : Bool}
  {K.replace_all(xs, seen, rep) == K.replace_all(ys, seen, rep) : List<&2, K.Rec>}
law keeps_len:
  for +xs: List<&2, K.Rec>
  for +e: K.Edit
  {K.len(K.safe_write(xs, e)) == K.len(xs) : Nat}
law idempotent_write:
  for +xs: List<&2, K.Rec>
  for +e: K.Edit
  {K.safe_write(K.safe_write(xs, e), e) == K.safe_write(xs, e) : List<&2, K.Rec>}
law untouched_item_stands:
  for +xs: List<&2, K.Rec>
  for +seen: List<&2, K.Rec>
  for +rep: K.Rec
  for +note: String
  for +n: Nat
  for +item: K.Rec
  for +h1: {K.at(xs, n) == Some{item} : Maybe<&2, K.Rec>}
  for +h2: {K.in_list(item, seen) == False{} : Bool}
  {K.at(K.safe_write(xs, K.Edit{seen, rep, note}), n) == Some{item} : Maybe<&2, K.Rec>}
law matched_item_changes:
  for +xs: List<&2, K.Rec>
  for +seen: List<&2, K.Rec>
  for +rep: K.Rec
  for +note: String
  for +n: Nat
  for +item: K.Rec
  for +h0: {K.guard_check(xs, K.Edit{seen, rep, note}) == True{} : Bool}
  for +h1: {K.at(xs, n) == Some{item} : Maybe<&2, K.Rec>}
  for +h2: {K.in_list(item, seen) == True{} : Bool}
  {K.at(K.safe_write(xs, K.Edit{seen, rep, note}), n) == Some{rep} : Maybe<&2, K.Rec>}
law empty_note_refused:
  for +xs: List<&2, K.Rec>
  for +seen: List<&2, K.Rec>
  for +rep: K.Rec
  {K.safe_write(xs, K.Edit{seen, rep, ""}) == xs : List<&2, K.Rec>}
`,
    );
    expect(res.exitCode).toBe(0);
    expect(res.laws.map((l) => [l.name, l.status])).toEqual([
      ["settled_same", "proved"],
      ["keeps_len", "proved"],
      ["idempotent_write", "proved"],
      ["untouched_item_stands", "proved"],
      ["matched_item_changes", "proved"],
      ["empty_note_refused", "proved"],
    ]);
  });

  test("splits list-equality laws and generalizes modified state and dependent invariant parameters", async () => {
    if (!hasAnTT) return;
    const res = await translateAndProve(
      "state_gen",
      `import Base
type Mode is Data:
  Alpha{}
  Beta{}
type Tagged is Data:
  Tagged{m: Mode, s: String}
type Found is Data:
  Missing{}
  Hit{m: Mode}
type Answer is Data:
  Stale{}
  Ok{}
type Rule is Data:
  Rule{stop: Char, target: Char}
type Entry is Data:
  Entry{id: String, ok: Bool}
def flip_mode(m: Mode, +s: String) -> Mode:
  Bool.pick(Mode, String.starts_with(s, "#"), Beta{}, m)
def tag_all(xs: List<&2, String>, +m: Mode) -> List<&2, Tagged>:
  match xs:
    case []: []
    case +h <> t: Tagged{flip_mode(m, h), h} <> tag_all(t, flip_mode(m, h))
def has_item(xs: List<&2, String>, +target: String) -> Bool:
  match xs:
    case []: False{}
    case h <> t: Bool.or(String.eq(h, target), has_item(t, target))
def find_mode(ts: List<&2, Tagged>, +target: String) -> Found:
  match ts:
    case []: Missing{}
    case Tagged{m, h} <> ht:
      Bool.pick(Found, String.eq(h, target), Hit{m}, find_mode(ht, target))
def judge_at(f: Found, +extra: Nat) -> Answer:
  match f:
    case Missing{}: Stale{}
    case Hit{_}: Ok{}
def list_len(xs: List<&2, String>) -> Nat:
  match xs:
    case []: 0n
    case _ <> t: 1n+list_len(t)
def judge(+xs: List<&2, String>, +target: String) -> Answer:
  judge_at(find_mode(tag_all(xs, Alpha{}), target), list_len(xs))
def scan(s: String, found: Bool, +blocked: Bool, r: Rule) -> Bool:
  match s found r:
    case _ True{} _: True{}
    case SNil{} False{} _: False{}
    case SCon{+c, rest} False{} Rule{+stop, +target}:
      scan(rest,
        Bool.and(Bool.not(blocked), Char.is_eq(c, target)),
        Bool.pick(Bool, Char.is_eq(c, stop), False{}, Bool.or(blocked, Char.is_eq(c, '!'))),
        Rule{stop, target})
def claims(s: String, r: Rule) -> Bool:
  scan(s, False{}, False{}, r)
def entries_with(before: List<&2, Entry>, x: Entry, after: List<&2, Entry>) -> List<&2, Entry>:
  List.append(&2, Entry, before, Con{x, after})
def count_ok(xs: List<&2, Entry>) -> Nat:
  match xs:
    case []: 0n
    case Entry{_, b} <> +t: Bool.pick(Nat, b, 1n+count_ok(t), count_ok(t))
def check_entry(e: Entry, total: Nat) -> Bool:
  match e:
    case Entry{_, ok}: Bool.and(ok, Nat.is_lt(0n, total))
def each_entry(xs: List<&2, Entry>, +total: Nat, +rest: List<&2, String>) -> List<&2, String>:
  match xs:
    case []: rest
    case Entry{+id, +ok} <> +t:
      Bool.pick(List<&2, String>, check_entry(Entry{id, ok}, total),
        each_entry(t, total, rest),
        id <> each_entry(t, total, rest))
def judge_entries(+all: List<&2, Entry>) -> List<&2, String>:
  each_entry(all, count_ok(all), [])
def has_id(xs: List<&2, String>, +id: String) -> Bool:
  match xs:
    case []: False{}
    case h <> t: Bool.or(String.eq(h, id), has_id(t, id))
`,
      `import Base
import ./kernel.bend as K
law stop_resets_both:
  for +before: String
  for +after: String
  for +target: Char
  for +h: {K.claims(after, K.Rule{'.', target}) == True{} : Bool}
  {[K.claims(before ++ ("." ++ after), K.Rule{'.', target}), K.claims(before ++ (".." ++ after), K.Rule{'.', target})]
    == [True{}, True{}] : List<&2, Bool>}
law missing_is_stale:
  for +xs: List<&2, String>
  for +target: String
  for +h: {K.has_item(xs, target) == False{} : Bool}
  {K.judge(xs, target) == K.Stale{} : K.Answer}
law bad_entry_is_reported:
  for +before: List<&2, K.Entry>
  for +after: List<&2, K.Entry>
  for +id: String
  for +ok: Bool
  for +h: {K.check_entry(K.Entry{id, ok}, K.count_ok(K.entries_with(before, K.Entry{id, ok}, after))) == False{} : Bool}
  {K.has_id(K.judge_entries(K.entries_with(before, K.Entry{id, ok}, after)), id) == True{} : Bool}
`,
    );
    expect(res.exitCode).toBe(0);
    expect(res.laws.map((l) => [l.name, l.status])).toEqual([
      ["stop_resets_both", "proved"],
      ["missing_is_stale", "proved"],
      ["bad_entry_is_reported", "proved"],
    ]);
  });

  const u32Kernel = `import Base
def shrn16(a: U32) -> U32:
  U32.shrn(a, 16n)
def shrn32(a: U32) -> U32:
  U32.shrn(a, 32n)
def add_zero(a: U32) -> U32:
  U32.add(a, 0)
`;
  const u32Laws = `import Base
import ./kernel.bend as K
law shrn_compose:
  for a: U32
  {K.shrn16(K.shrn16(a)) == K.shrn32(a) : U32}
law add_zero_id:
  for a: U32
  {K.add_zero(a) == a : U32}
`;

  test("preserves 32-bit range bounds on U32 law binders so U32 laws are not refuted at 2^32", async () => {
    if (!hasAnTT) return;
    const res = await translateAndProve("u32_bounds", u32Kernel, u32Laws);
    expect(res.exitCode).toBe(0);
    expect(res.laws.map((l) => [l.name, l.status])).toEqual([
      ["shrn_compose", "proved"],
      ["add_zero_id", "proved"],
    ]);
  }, 20_000);

  test("Bend and source-checked AnTT agree on the U32 domain and reject a tighter cap", async () => {
    const dir = mkdtempSync(join(tmpdir(), "b2r-u32-domain-"));
    try {
      const kernel = join(dir, "kernel.bend");
      const laws = join(dir, "LAWS.bend");
      const out = join(dir, "out");
      writeFileSync(kernel, u32Kernel);
      writeFileSync(laws, u32Laws);
      await runBend2Rattle({
        compilerLock: LOCK, kernel, laws, out, crateName: "u32_domain",
        structural: true, lawsModule: true, allowUnprovedLaws: true, check: false, readBack: true, requireCore: true,
      });
      const back = readFileSync(join(out, "roundtrip/LawsCore.bend"), "utf8");
      // Word-mode proofs must eliminate both U32 binders, not silently fall
      // back to the reader. Check the exact cap below and mutate each target.
      expect(back.match(/x0 => on_word\(x0, /g)).toHaveLength(2);
      expect(back.match(/v0 => h0 => given\(B\.u32_from_bin\(B\.nat_to_bin\(v0\)\)\)/g)).toHaveLength(2);
      const contract = join(out, "src/laws.rt");
      const statements = readFileSync(contract, "utf8");
      expect(statements.match(/leb a 4294967295 ≡ true →/g)).toHaveLength(2);
      if (hasAnTT) {
        const result = await proveCrate({ dir: out, kernel, laws });
        expect(result.source.checkedLaws).toBe(true);
        expect(result.laws.map((l) => [l.name, l.status])).toEqual([
          ["shrn_compose", "proved"], ["add_zero_id", "proved"],
        ]);
        const proof = join(out, "proofs/Lib.antt");
        const text = readFileSync(proof, "utf8");
        expect(text.match(/leb \(a\) \(4294967295\)/g)).toHaveLength(2);
        writeFileSync(proof, text.replace("4294967295", "4294967294"));
        const forged = await proveCrate({ dir: out, kernel, laws });
        expect(forged.exitCode).toBe(1);
        expect(forged.laws.find((l) => l.name === "shrn_compose")?.detail).toContain("does not match law");
        expect(forged.laws.find((l) => l.name === "add_zero_id")?.status).toBe("proved");
      }
      writeFileSync(contract, statements.replace("4294967295", "4294967294"));
      const refused = await roundtrip(await compiler(), kernel, out, { laws });
      expect(refused.lawsCheckedBy).toEqual({ add_zero_id: "core" });
      expect(refused.unread.find((p) => p.name === "law shrn_compose")?.reason).toMatch(/Location:\s+from_rattle_shrn_compose\b/);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }, 20_000);

  test("permissions example preserves law statements while avoiding constructor-near-miss equation binders", async () => {
    const dir = mkdtempSync(join(tmpdir(), "b2r-permissions-binders-"));
    try {
      const kernel = join(REPO, "examples/permissions/kernel.bend");
      const laws = join(REPO, "examples/permissions/LAWS.bend");
      const proof = join(REPO, "examples/permissions/PROOF.bend");
      const out = join(dir, "permissions");
      await runBend2Rattle({
        compilerLock: LOCK,
        kernel,
        laws,
        proof,
        out,
        crateName: "permissions",
        allowUnprovedLaws: false,
        check: false,
        structural: true,
        lawsModule: true,
        readBack: true,
      });
      const proofsText = readFileSync(join(out, "proofs/Lib.antt"), "utf8");
      expect(proofsText).toContain(
        "law-no_send_without_approval : (proposal : specs.Proposal) → ((specs.decide (proposal) (specs.Pending)) ≡ specs.Hold)\n",
      );
      expect(proofsText).toContain(
        "law-wait_stays_put : (approval : specs.Approval) → ((specs.decide (specs.SuggestWait) (approval)) ≡ specs.Hold)\n",
      );
      expect(proofsText).toContain(
        "law-approved_send : ((specs.decide (specs.SuggestSend) (specs.Approved)) ≡ specs.PermitSend)\n",
      );
      expect(proofsText).toContain("law-no_send_without_approval b2r_arg0 = grind (default_tactic)\n");
      expect(proofsText).toContain("law-wait_stays_put b2r_arg0 = grind (default_tactic)\n");
      expect(proofsText).not.toMatch(/^law-wait_stays_put\s+approval\b/m);
      expect(proofsText).not.toMatch(/^law-no_send_without_approval\s+proposal\b/m);
      if (hasAnTT) {
        const res = await proveCrate({ dir: out, kernel, laws, noCache: true });
        expect(res.exitCode, JSON.stringify(res)).toBe(0);
        expect(res.source.checkedSpec).toBe(true);
        expect(res.source.checkedLaws).toBe(true);
        expect(res.laws.map((l) => [l.name, l.status])).toEqual([
          ["no_send_without_approval", "proved"],
          ["wait_stays_put", "proved"],
          ["approved_send", "proved"],
        ]);
      }
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }, 20_000);

  test("avoids constructor-near-miss pattern binders across all lawProof and induction paths", async () => {
    const dir = mkdtempSync(join(tmpdir(), "b2r-lawproof-binders-"));
    try {
      const kernel = join(dir, "kernel.bend");
      const laws = join(dir, "LAWS.bend");
      const out = join(dir, "out");
      writeFileSync(
        kernel,
        `import Base
type Approval is Data:
  Pending{}
  Approved{}
type Doc is Data:
  Doc{approval: Approval, items: List<&2, Nat>}
type Mode is Data:
  Alpha{}
  Beta{}
type Tagged is Data:
  Tagged{m: Mode, s: String}
type Found is Data:
  Missing{}
  Hit{m: Mode}
type Answer is Data:
  Stale{}
  Ok{}
type Rule is Data:
  Rule{stop: Char, target: Char}
type Rec is Data:
  Rec{a: String, b: String}
type Edit is Data:
  Edit{seen: List<&2, Rec>, rep: Rec, approval: Approval, note: String}

def keep_poly(-A: Data, x: A) -> A: x
def is_approved(a: Approval) -> Bool:
  match a:
    case Pending{}: False{}
    case Approved{}: True{}
def join_nat(xs: List<&2, Nat>, ys: List<&2, Nat>, a: Approval) -> List<&2, Nat>:
  match xs:
    case []: ys
    case h <> t: h <> join_nat(t, ys, a)
def count_items(xs: List<&2, Nat>) -> Nat:
  match xs:
    case []: 0n
    case _ <> t: 1n+count_items(t)
def append_nat(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case []: ys
    case h <> t: h <> append_nat(t, ys)
def approval_bonus(a: Approval) -> Nat:
  match a:
    case Pending{}: 0n
    case Approved{}: 1n
def count_lines(d: Doc, a: Approval) -> Nat:
  match d:
    case Doc{_, items}: Nat.add(count_items(items), approval_bonus(a))
def add_empty(d: Doc, a: Approval) -> Doc:
  match d:
    case Doc{orig, items}: Doc{orig, append_nat(items, 0n <> Nil{})}
def is_blank(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c, rest}: Bool.pick(Bool, Char.is_eq(c, ' '), is_blank(rest), False{})
def parse_go(lines: List<&2, String>, +acc: List<&2, String>) -> List<&2, String>:
  match lines:
    case Nil{}: List.reverse(&2, String, acc)
    case +l <> +rest:
      Bool.pick(List<&2, String>, is_blank(l), parse_go(rest, acc), parse_go(rest, l <> acc))
def parse_acc(lines: List<&2, String>, a: Approval) -> List<&2, String>:
  parse_go(lines, Nil{})
def flip_mode(m: Mode, +s: String) -> Mode:
  Bool.pick(Mode, String.starts_with(s, "#"), Beta{}, m)
def tag_all(xs: List<&2, String>, +m: Mode) -> List<&2, Tagged>:
  match xs:
    case []: []
    case +h <> t: Tagged{flip_mode(m, h), h} <> tag_all(t, flip_mode(m, h))
def has_item(xs: List<&2, String>, +target: String) -> Bool:
  match xs:
    case []: False{}
    case h <> t: Bool.or(String.eq(h, target), has_item(t, target))
def find_mode(ts: List<&2, Tagged>, +target: String) -> Found:
  match ts:
    case []: Missing{}
    case Tagged{m, h} <> ht:
      Bool.pick(Found, String.eq(h, target), Hit{m}, find_mode(ht, target))
def judge_at(f: Found, +extra: Nat) -> Answer:
  match f:
    case Missing{}: Stale{}
    case Hit{_}: Ok{}
def list_len(xs: List<&2, String>) -> Nat:
  match xs:
    case []: 0n
    case _ <> t: 1n+list_len(t)
def judge(+xs: List<&2, String>, +target: String, a: Approval) -> Answer:
  judge_at(find_mode(tag_all(xs, Alpha{}), target), list_len(xs))
def scan(s: String, found: Bool, +blocked: Bool, r: Rule) -> Bool:
  match s found r:
    case _ True{} _: True{}
    case SNil{} False{} _: False{}
    case SCon{+c, rest} False{} Rule{+stop, +target}:
      scan(rest,
        Bool.and(Bool.not(blocked), Char.is_eq(c, target)),
        Bool.pick(Bool, Char.is_eq(c, stop), False{}, Bool.or(blocked, Char.is_eq(c, '!'))),
        Rule{stop, target})
def claims(s: String, r: Rule, a: Approval) -> Bool:
  scan(s, False{}, False{}, r)
def same_rec(x: Rec, y: Rec) -> Bool:
  match x y:
    case Rec{xa, xb} Rec{ya, yb}: Bool.and(String.eq(xa, ya), String.eq(xb, yb))
def in_list(+x: Rec, xs: List<&2, Rec>) -> Bool:
  match xs:
    case []: False{}
    case h <> t: Bool.or(same_rec(x, h), in_list(x, t))
def differ_only(xs: List<&2, Rec>, ys: List<&2, Rec>, +seen: List<&2, Rec>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case Nil{} Con{_, _}: False{}
    case Con{_, _} Nil{}: False{}
    case Con{+a, at} Con{+b, bt}:
      Bool.and(Bool.or(same_rec(a, b), Bool.and(in_list(a, seen), in_list(b, seen))), differ_only(at, bt, seen))
def replace_all(xs: List<&2, Rec>, +seen: List<&2, Rec>, +rep: Rec) -> List<&2, Rec>:
  match xs:
    case []: []
    case +h <> t:
      Bool.pick(Rec, in_list(h, seen), rep, h) <> replace_all(t, seen, rep)
def apply_edit(xs: List<&2, Rec>, e: Edit) -> List<&2, Rec>:
  match e:
    case Edit{seen, rep, _, _}: replace_all(xs, seen, rep)
def heavy_ok(+s: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(s)),
    Bool.and(String.starts_with(String.trim(s), "ok"),
      Bool.and(String.contains(String.to_lower(s), "ok"),
        Bool.and(String.is_le(String.reverse(s), "zzz"),
          Bool.not(List.is_empty(&2, String, String.split(s, '|')))))))
def guard_check(+xs: List<&2, Rec>, e: Edit) -> Bool:
  match e:
    case Edit{_, Rec{ra, _}, a, note}:
      Bool.and(is_approved(a), Bool.and(heavy_ok(note), Bool.and(heavy_ok(ra), Bool.not(List.is_empty(&2, Rec, xs)))))
def safe_write(+xs: List<&2, Rec>, +e: Edit) -> List<&2, Rec>:
  Bool.pick(List<&2, Rec>, guard_check(xs, e), apply_edit(xs, e), xs)
def rec_len(xs: List<&2, Rec>) -> Nat:
  match xs:
    case []: 0n
    case _ <> t: 1n+rec_len(t)
`,
      );
      writeFileSync(
        laws,
        `import Base
import ./kernel.bend as K
law dep_approved:
  for +approval: K.Approval
  for h: {K.is_approved(approval) == True{} : Bool}
  {approval == K.Approved{} : K.Approval}
law poly_exs_witness:
  for -A: Data
  for a: A
  for approval: K.Approval
  exs b: A
  {K.keep_poly(Bool, True{}) == True{} : Bool}
law reordered_ind:
  for +approval: K.Approval
  for +xs: List<&2, Nat>
  {K.join_nat(xs, Nil{}, approval) == xs : List<&2, Nat>}
law struct_ind_law:
  for +doc: K.Doc
  for +approval: K.Approval
  {K.count_lines(K.add_empty(doc, approval), approval) == 1n+K.count_lines(doc, approval) : Nat}
law acc_gen_law:
  for +a: List<&2, String>
  for +s: String
  for +b: List<&2, String>
  for +approval: K.Approval
  for hb: {K.is_blank(s) == True{} : Bool}
  {K.parse_acc(List.append(&2, String, a, s <> b), approval) == K.parse_acc(List.append(&2, String, a, b), approval) : List<&2, String>}
law single_arm_state_gen_law:
  for +xs: List<&2, String>
  for +target: String
  for +approval: K.Approval
  for +h: {K.has_item(xs, target) == False{} : Bool}
  {K.judge(xs, target, approval) == K.Stale{} : K.Answer}
law split_list_law:
  for +before: String
  for +after: String
  for +target: Char
  for +approval: K.Approval
  for +h: {K.claims(after, K.Rule{'.', target}, approval) == True{} : Bool}
  {[K.claims(before ++ ("." ++ after), K.Rule{'.', target}, approval), K.claims(before ++ (".." ++ after), K.Rule{'.', target}, approval)]
    == [True{}, True{}] : List<&2, Bool>}
law lockstep_law:
  for +xs: List<&2, K.Rec>
  for +ys: List<&2, K.Rec>
  for +seen: List<&2, K.Rec>
  for +rep: K.Rec
  for +approval: K.Approval
  for +h: {K.differ_only(xs, ys, seen) == True{} : Bool}
  {K.replace_all(xs, seen, rep) == K.replace_all(ys, seen, rep) : List<&2, K.Rec>}
law guarded_wrapper_law:
  for +xs: List<&2, K.Rec>
  for +seen: List<&2, K.Rec>
  for +rep: K.Rec
  for +approval: K.Approval
  for +note: String
  {K.rec_len(K.safe_write(xs, K.Edit{seen, rep, approval, note})) == K.rec_len(xs) : Nat}
`,
      );
      await runBend2Rattle({
        compilerLock: LOCK,
        kernel,
        laws,
        out,
        crateName: "near_miss_paths",
        allowUnprovedLaws: true,
        check: false,
        structural: true,
        lawsModule: true,
      });
      const proofsText = readFileSync(join(out, "proofs/Lib.antt"), "utf8");
      // Confirm every distinct lawProof / emitLemmaDecl path actually fired.
      expect(proofsText).toContain("laws-reordered_ind-returns known = λ approval xs. law-reordered_ind xs approval");
      expect(proofsText).toContain("law-struct_ind_law (specs.MkDoc ");
      expect(proofsText).toContain("law-acc_gen_law ");
      expect(proofsText).toContain("  where\n    go : (a : specs.ListText)");
      expect(proofsText).toContain("b2r_law_single_arm_state_gen_law__gen_sgen :");
      expect(proofsText).toContain("b2r_law_split_list_law__part0 :");
      expect(proofsText).toContain("b2r_law_guarded_wrapper_law__ug :");
      // Inspect every equation LHS of every law, helper, and local `where` `go` definition.
      const forbiddenPatternVars = new Set(["approval", "doc", "edit", "seen", "rep", "note", "target", "before", "after", "xs", "ys"]);
      const eqLines = proofsText
        .split("\n")
        .filter((l) => /^\s*(?:law-|b2r_law_|go\b)/.test(l) && l.includes(" = "));
      expect(eqLines.length).toBeGreaterThan(15);
      for (const line of eqLines) {
        const lhs = line.slice(0, line.indexOf(" = ")).trim();
        const tokens = lhs.replace(/[()]/g, " ").split(/\s+/).slice(1);
        for (const tok of tokens) {
          if (tok.startsWith("specs.") || tok === "zero" || tok === "suc" || tok === "A" || /^given(?:_\d+)?$/.test(tok)) {
            continue;
          }
          expect(forbiddenPatternVars.has(tok), `unexpected user binder '${tok}' on equation LHS: ${line}`).toBe(false);
          expect(tok, `non-positional pattern binder '${tok}' on equation LHS: ${line}`).toMatch(/^b2r_/);
        }
      }
      if (hasAnTT) {
        const res = await proveCrate({ dir: out, kernel, laws, noCache: true });
        expect(res.exitCode, JSON.stringify(res)).toBe(0);
        expect(res.source.checkedSpec).toBe(true);
        expect(res.source.checkedLaws).toBe(true);
        expect(res.laws.map((l) => [l.name, l.status])).toEqual([
          ["dep_approved", "proved"],
          ["poly_exs_witness", "proved"],
          ["reordered_ind", "proved"],
          ["struct_ind_law", "proved"],
          ["acc_gen_law", "proved"],
          ["single_arm_state_gen_law", "proved"],
          ["split_list_law", "proved"],
          ["lockstep_law", "proved"],
          ["guarded_wrapper_law", "proved"],
        ]);
      }
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }, 60_000);
});
