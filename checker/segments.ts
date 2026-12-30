// Bend's order is a sequence of events, not a set. In particular the
// declaration of a law and its proof are separate events with the same key.
import { join, resolve } from "node:path";
import { compiler, type Book, type Compiler, type Decl, type Engine } from "./book.ts";
import { file, sha256 } from "./pins.ts";

function givesType(bend: Compiler, d: Extract<Decl, { $: "Def" }>): boolean {
  let t = bend.term_lower(d.T);
  while (t.$ === "All") t = t.B;
  return t.$ === "Typ";
}

function collectRefs(root: unknown, out: Set<string>): void {
  const seen = new Set<object>();
  const stack: unknown[] = [root];
  while (stack.length) {
    const node = stack.pop();
    if (!node || typeof node !== "object" || seen.has(node)) continue;
    seen.add(node);
    if ("$" in node && node.$ === "Ref" && "k" in node && typeof node.k === "string") {
      out.add(node.k);
      continue;
    }
    if (Array.isArray(node)) {
      for (const item of node) stack.push(item);
    } else {
      for (const [key, value] of Object.entries(node)) {
        if (key !== "s") stack.push(value);
      }
    }
  }
}

/**
 * Validate `book.order[done..]` while keeping already-validated callee bodies opaque
 * (`v: null`) for compositional spec/law theorems. Any proof accepted with `v: null`
 * is strictly valid in the full book (conversion is monotone); on any error, retry
 * that range with full bodies so valid unfolding proofs pass and forged proofs fail.
 */
export function validateBookOpaque(
  bend: Compiler,
  book: Book,
  done: number,
  baseTlds: Readonly<Record<string, Decl>>,
): void {
  const origOrder = [...book.order];
  const origTlds: Record<string, Decl> = { ...book.tlds };
  const lastIdx = new Map<string, number>();
  for (let i = 0; i < origOrder.length; i++) lastIdx.set(origOrder[i]!, i);

  const specFns = new Set<string>();
  const fitsFns = new Set<string>();
  for (const [k, d] of Object.entries(origTlds)) {
    if (d.$ !== "Def") continue;
    if (k.startsWith("mean_") && !k.endsWith("_fits") && !k.startsWith("mean_fast_")) {
      const fn = k.slice(5);
      const orig = origTlds[`Original:${fn}`];
      if (orig?.$ === "Def" && orig.v !== null && !givesType(bend, orig)) specFns.add(fn);
    } else if (k.startsWith("fits_") && k.endsWith("_fits") && d.v !== null) {
      fitsFns.add(k);
    }
  }
  const opsFns = new Set<string>();
  const realOps = origTlds["real_ops"];
  if (realOps?.$ === "Def" && realOps.v !== null) {
    const refs = new Set<string>();
    collectRefs(bend.term_lower(realOps.v), refs);
    for (const ref of refs) {
      if (!ref.includes(":") || ref in baseTlds) continue;
      const d = origTlds[ref];
      if (d?.$ === "Def" && d.v !== null && !givesType(bend, d)) opsFns.add(ref);
    }
  }

  const hideListFor = (k: string): string[] => {
    if (opsFns.size && /^(?:real_from_rattle_|real_to_rattle_)/.test(k)) {
      return [...opsFns];
    }
    if (!specFns.size && !fitsFns.size) return [];
    let m = /^back_(.+?)_\d+(?:_(?:row|case)\d+)*$/.exec(k);
    if (m && specFns.has(m[1]!)) {
      const self = m[1]!;
      return [...specFns].filter((fn) => fn !== self).map((fn) => `Original:${fn}`);
    }
    m = /^mean_(.+_fits)$/.exec(k);
    if (m) {
      const selfFits = `fits_${m[1]!}`;
      return [
        ...[...fitsFns].filter((f) => f !== selfFits),
        ...[...specFns].map((fn) => `Original:${fn}`),
      ];
    }
    m = /^mean_(?:fast_)?(.+)$/.exec(k);
    if (m && specFns.has(m[1]!)) {
      const self = m[1]!;
      return [...specFns].filter((fn) => fn !== self).map((fn) => `Original:${fn}`);
    }
    m = /^split_(.+?)_\d+/.exec(k);
    if (m && specFns.has(m[1]!)) {
      const self = m[1]!;
      return [...specFns].filter((fn) => fn !== self).map((fn) => `Original:${fn}`);
    }
    return [];
  };

  let anyHidden = false;
  const hideByIdx: string[][] = [];
  for (let i = done; i < origOrder.length; i++) {
    const h = hideListFor(origOrder[i]!);
    hideByIdx.push(h);
    if (h.length) anyHidden = true;
  }
  if (!anyHidden) {
    bend.book_valid(book, done);
    return;
  }

  const ranges: { start: number; end: number; hide: string[] }[] = [];
  for (let i = done; i < origOrder.length; ) {
    let end = i + 1;
    const sig = hideByIdx[i - done]!.join("\0");
    const hideSet = new Set(hideByIdx[i - done]!);
    while (end < origOrder.length && hideByIdx[end - done]!.join("\0") === sig) end++;
    // Close over every key's last occurrence so no law/def pair is split across ranges
    // (splitting a key before its body would make book_valid count a phantom hole).
    for (let k = i; k < end; k++) {
      const last = lastIdx.get(origOrder[k]!) ?? k;
      if (last >= end) {
        for (let m = end; m <= last; m++) {
          const mh = new Set(hideByIdx[m - done]!);
          for (const h of hideSet) if (!mh.has(h)) hideSet.delete(h);
        }
        end = last + 1;
      }
    }
    ranges.push({ start: i, end, hide: [...hideSet] });
    i = end;
  }

  const cloneTmps = (tmps: Book["tmps"]) =>
    Object.fromEntries(Object.entries(tmps).map(([k, v]) => [k, new Map(v)]));
  const work: Book = {
    hols: book.hols,
    order: origOrder.slice(0, done),
    ctrs: { ...book.ctrs },
    tlds: { ...origTlds },
    tmps: cloneTmps(book.tmps),
  };
  for (let i = done; i < origOrder.length; i++) {
    const k = origOrder[i]!;
    const d = work.tlds[k];
    if (d?.$ === "Def" && (lastIdx.get(k) ?? -1) >= done) work.tlds[k] = { ...d, v: null };
  }

  for (const r of ranges) {
    const checkFrom = work.order.length;
    for (let i = r.start; i < r.end; i++) {
      const k = origOrder[i]!;
      work.order.push(k);
      const orig = origTlds[k]!;
      work.tlds[k] = lastIdx.get(k) === i ? orig : orig.$ === "Def" ? { ...orig, v: null } : orig;
    }
    const saved: [string, Decl][] = [];
    for (const h of r.hide) {
      if ((lastIdx.get(h) ?? Infinity) >= r.start) continue;
      const d = work.tlds[h];
      if (d?.$ === "Def" && d.v !== null) {
        saved.push([h, d]);
        work.tlds[h] = { ...d, v: null };
      }
    }
    if (!saved.length) {
      bend.book_valid(work, checkFrom);
      continue;
    }
    const snapTlds: Record<string, Decl> = { ...work.tlds };
    for (const [h, d] of saved) snapTlds[h] = d;
    const snapTmps = cloneTmps(work.tmps);
    const snapHols = work.hols;
    const snapOrder = [...work.order];
    try {
      bend.book_valid(work, checkFrom);
    } catch {
      saved.length = 0;
      work.tlds = snapTlds;
      work.tmps = snapTmps;
      work.hols = snapHols;
      work.order = snapOrder;
      bend.book_valid(work, checkFrom);
    }
    for (const [h, d] of saved) work.tlds[h] = d;
  }

  book.hols = work.hols;
  book.order = work.order;
  book.tlds = work.tlds;
  book.tmps = work.tmps;
}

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
 * early. A skipped range is a premise checked by its owner before join.
 * Without a lane this checks only what every lane checks. */
async function check(engine: Engine, input: Book, ranges: Range[], lane?: number, signal?: AbortSignal): Promise<Book | undefined> {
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
    // Let the news of another lane's failure arrive.
    if (signal) await Bun.sleep(0);
    if (signal?.aborted) return;
    const before = owner === "all" ? undefined : templates(book);
    validateBookOpaque(engine.bend, book, Math.max(start, engine.base.order.length), engine.base.tlds);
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
  // A serial check stops at the first error. Another lane does not see that error, and what comes
  // after it can take unbounded time and memory. So the first failure stops them all, and the
  // serial check then says what is wrong. Each lane is a process, because a check cannot be interrupted.
  const failed = new AbortController();
  const signal = engine.signal ? AbortSignal.any([engine.signal, failed.signal]) : failed.signal;
  const jobs = Array.from({ length: count }, async (_, lane) => {
    try {
      await using p = Bun.spawn([process.execPath, join(import.meta.dir, "segments.ts"),
        resolve(path), String(count), String(lane)], {
        env: { ...process.env, B2R_WORKERS: "1" }, signal, killSignal: "SIGKILL", stdin: "ignore", stdout: "pipe", stderr: "pipe",
      });
      const [code, result] = await Promise.all([p.exited, new Response(p.stdout).text(), new Response(p.stderr).text()]);
      const prefix = `${lane}:${id}:`;
      if (!code && !p.signalCode && result.startsWith(prefix)) return result.slice(prefix.length).trim();
    } catch { /* A lane that did not start or was stopped has checked nothing. */ }
    failed.abort();
    return undefined;
  });
  const checked = await check(engine, book, ranges, undefined, signal).catch(() => undefined);
  if (!checked) failed.abort();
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
  const checked = await check(engine, book, ranges, lane);
  if (!checked) process.exitCode = 1;
  else console.log(`${lane}:${stamp(loaded, book, ranges)}:${sha256(templates(checked))}`);
}
