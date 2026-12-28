import { availableParallelism, freemem } from "node:os";

export function capacity(request = process.env.B2R_WORKERS): number {
  const cores = availableParallelism();
  const room = Math.floor((freemem() / 2 ** 30 - 12) / 2.5);
  if (request === undefined || request === "all") {
    return Math.max(1, Math.min(cores - 4, room));
  }
  if (!/^[1-9][0-9]*$/.test(request) || !Number.isSafeInteger(Number(request))) {
    throw new TypeError("Expected a positive worker count or all.");
  }
  return Math.min(cores, Number(request));
}

// A CLI run takes one budget snapshot. Workload and evidence flags are separate.
export function configure(argv: string[]): string[] {
  const rest = [];
  const seen = new Set<string>();
  for (let i = 0; i < argv.length; i++) {
    const flag = argv[i];
    if (flag !== "--workers" && flag !== "--checker") {
      if (flag !== undefined) rest.push(flag);
      continue;
    }
    if (seen.has(flag)) throw new TypeError(`Repeated ${flag}`);
    seen.add(flag);
    const value = argv[++i];
    if (!value || value.startsWith("--")) throw new TypeError(`Missing value for ${flag}`);
    if (flag === "--workers") process.env.B2R_WORKERS = value;
    else process.env.B2R_CHECKER = value;
  }
  const checker = process.env.B2R_CHECKER ?? "parallel";
  if (checker !== "parallel" && checker !== "legacy") throw new TypeError("Expected --checker legacy or parallel.");
  process.env.B2R_WORKERS = String(capacity());
  return rest;
}

/** Each lane takes the next index synchronously. Drain started jobs even on
 * failure: no writer can outlive its scratch directory. Report in input order. */
export async function ordered<T, R>(
  items: readonly T[], work: (item: T, index: number) => Promise<R>, limit = capacity(),
): Promise<R[]> {
  if (!Number.isSafeInteger(limit) || limit < 1) throw new TypeError("Invalid job limit.");
  const jobs = items.entries();
  const results: R[] = [];
  let failure: { readonly index: number; readonly reason: unknown } | undefined;
  async function lane() {
    while (!failure) {
      const job = jobs.next();
      if (job.done) return;
      const [index, item] = job.value;
      try {
        results[index] = await work(item, index);
      } catch (reason) {
        fail(index, reason);
      }
    }
  }
  function fail(index: number, reason: unknown) {
    if (!failure || index < failure.index) failure = { index, reason };
  }
  await Promise.all(Array.from({ length: Math.min(items.length, limit) }, lane));
  if (failure) throw failure.reason;
  return results;
}

// Only leaf operations acquire permits. Nested batches (mutants with clients
// and three targets) therefore neither multiply the budget nor deadlock.
const waiting: (() => void)[] = [];
let active = 0;
const stop = new AbortController();
export const interrupted = stop.signal;

export function handleInterrupts() {
  const interrupt = (code: number) => {
    process.exitCode = code;
    stop.abort();
  };
  process.on("SIGINT", () => interrupt(130));
  process.on("SIGTERM", () => interrupt(143));
  process.on("SIGHUP", () => interrupt(129));
}

export async function slot<T>(work: (signal: AbortSignal) => Promise<T>): Promise<T> {
  if (active < capacity()) active++;
  else await new Promise<void>(resolve => waiting.push(resolve));
  try {
    stop.signal.throwIfAborted();
    return await work(stop.signal);
  } finally {
    const next = waiting.shift();
    if (next) next();
    else active--;
  }
}
