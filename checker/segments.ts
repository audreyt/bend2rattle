// Bend's order is a sequence of events, not a set. In particular the
// declaration of a law and its proof are separate events with the same key.
import { join, resolve } from "node:path";
import { compiler, type Book, type Engine } from "./book.ts";
import { file, sha256 } from "./pins.ts";

interface Range { readonly start: number; readonly end: number; readonly owner: number | "all" }

/** A scheduling hint, not a trust decision. Every lane checks imports,
 * the prelude and likely template applications. If an exclusive range
 * actually instantiates anything, replay the whole book serially. */
function plan(book: Book, path: string, count: number): Range[] {
  const names = new Set(book.order.filter(k => {
    const d = book.tlds[k];
    return d?.$ === "Def" && d.x > 0;
  }));
  const common = new Set<string>();
  for (const part of file(path).toString().split(/^(?:def|law) /m)) {
    const key = /^[^\s:(]+/.exec(part)?.[0];
    if (key && [...names].some(name => part.includes(name))) common.add(key);
  }
  const order = book.order;
  const last = new Map(order.map((key, i) => [key, i]));
  const prefix = Math.max(order.findLastIndex(k => k.includes(":")) + 128, Math.floor(order.length / 2));
  const ranges: Range[] = [];
  let next = 0;
  for (let start = 0; start < order.length;) {
    let end = start + 1;
    let repeated = start < prefix;
    for (let i = start; i < end; i++) {
      const key = order[i];
      if (!key) throw new TypeError("Incomplete Bend order.");
      end = Math.max(end, (last.get(key) ?? i) + 1);
      repeated ||= common.has(key);
    }
    const prev = ranges.at(-1);
    const owner = repeated ? "all" : prev && prev.owner !== "all" && prev.end - prev.start < 24
      ? prev.owner : next++ % count;
    if (prev && prev.owner === owner) ranges.pop();
    ranges.push({ start: prev?.owner === owner ? prev.start : start, end, owner });
    start = end;
  }
  return ranges;
}

function stamp(loaded: Map<string, string | null>, book: Book, ranges: Range[]) {
  const modules = [...loaded].map(([path, ns]) => [path, ns, sha256(file(path))]);
  return sha256(JSON.stringify([modules, book.order, ranges]));
}

function templates(book: Book) {
  return JSON.stringify(Object.entries(book.tmps).map(([name, table]) => [name, [...table]]));
}

/** The pinned book_valid hides definitions in its order before checking
 * them. Explicitly hide the suffix too, so forward refs never see bodies
 * early. A skipped range is a premise checked by its owner before join. */
function check(engine: Engine, input: Book, ranges: Range[], lane: number): Book | undefined {
  const book: Book = { ...input, tlds: { ...input.tlds }, order: [],
    tmps: Object.fromEntries(Object.entries(input.tmps).map(([k, v]) => [k, new Map(v)])) };
  for (const key of input.order) {
    const d = input.tlds[key];
    if (d?.$ === "Def") book.tlds[key] = { ...d, v: null };
  }
  for (const { start, end, owner } of ranges) {
    for (const key of input.order.slice(start, end)) {
      const decl = input.tlds[key];
      if (!decl) return;
      book.order.push(key);
      book.tlds[key] = { ...decl };
    }
    if (owner !== "all" && owner !== lane) continue;
    const before = owner === "all" ? undefined : templates(book);
    engine.bend.book_valid(book, Math.max(start, engine.base.order.length));
    if (book.hols || (before !== undefined && before !== templates(book))) return;
  }
  return book;
}

export async function checkSegments(engine: Engine, book: Book, path: string, loaded: Map<string, string | null>) {
  const requested = Number(process.env.B2R_WORKERS);
  if (process.env.B2R_CHECKER === "legacy" || !Number.isSafeInteger(requested) || requested < 2 ||
      book.order.length < 2700 || book.hols || !process.env.BUN_JSC_maxPerThreadStackUsage) return false;
  const count = Math.min(requested, Math.floor(book.order.length / 700));
  const ranges = plan(book, path, count);
  if ((ranges[0]?.end ?? 0) < engine.base.order.length || ranges.length < count + 1) return false;
  const id = stamp(loaded, book, ranges);
  let checked: Book | undefined;
  const jobs = Array.from({ length: count }, async (_, lane) => {
    if (lane === count - 1) {
      checked = check(engine, book, ranges, lane);
      return checked && sha256(templates(checked));
    }
    await using p = Bun.spawn([process.execPath, join(import.meta.dir, "segments.ts"),
      resolve(path), String(count), String(lane)], {
      env: { ...process.env, B2R_WORKERS: "1" }, signal: engine.signal, stdin: "ignore", stdout: "pipe", stderr: "pipe",
    });
    const [code, result] = await Promise.all([p.exited, new Response(p.stdout).text(), new Response(p.stderr).text()]);
    const prefix = `${lane}:${id}:`;
    if (!code && !p.signalCode && result.startsWith(prefix)) return result.slice(prefix.length).trim();
    return undefined;
  });
  const results = await Promise.allSettled(jobs);
  engine.signal?.throwIfAborted();
  const expected = checked && sha256(templates(checked));
  const agree = results.every(r => r.status === "fulfilled" && r.value === expected);
  if (process.env.B2R_TRACE_CHECK) console.error(`SEGMENTS ${path} ${count} lanes ${checked && agree ? "checked" : "replay"}`);
  if (!checked || !agree || stamp(loaded, book, ranges) !== id) return false;
  book.tlds = checked.tlds;
  book.tmps = checked.tmps;
  return true;
}

if (import.meta.main) {
  const path = process.argv[2];
  const count = Number(process.argv[3]);
  const lane = Number(process.argv[4]);
  if (!path || !Number.isInteger(count) || count < 2 || !Number.isInteger(lane) || lane < 0 || lane >= count) {
    throw new TypeError("Invalid check range.");
  }
  const engine = await compiler();
  const { base, bend } = engine;
  const loaded = new Map(engine.seen);
  const book = { ...base, tlds: { ...base.tlds }, order: [...base.order], ctrs: { ...base.ctrs } };
  await bend.book_load(book, path, "", loaded);
  const ranges = plan(book, path, count);
  const checked = check(engine, book, ranges, lane);
  if (!checked) process.exitCode = 1;
  else console.log(`${lane}:${stamp(loaded, book, ranges)}:${sha256(templates(checked))}`);
}
