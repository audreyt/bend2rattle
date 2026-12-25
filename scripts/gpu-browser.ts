// A page in headless Chrome with WebGPU on SwiftShader, driven over the DevTools
// protocol. What src/gpu-host.js does can only be seen in a page, and this needs no
// GPU and no npm package.
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve, sep } from "node:path";

export interface Page {
  /** The value of a JavaScript expression in the page, after its promise if it is one. */
  evaluate(js: string): Promise<unknown>;
  readonly url: string;
}

/** WebGPU on the CPU. */
export const SWIFTSHADER: readonly string[] = ["--enable-unsafe-webgpu", "--enable-unsafe-swiftshader", "--use-webgpu-adapter=swiftshader", "--enable-features=Vulkan"];
/** Headless Chrome without a WebGPU adapter, on macOS as well as Linux. */
export const NO_GPU: readonly string[] = ["--disable-gpu"];

/** Chrome flags from `$CHROME_FLAGS` when set, else SwiftShader. */
export function defaultFlags(): readonly string[] {
  return process.env.CHROME_FLAGS === undefined ? SWIFTSHADER : process.env.CHROME_FLAGS.trim().split(/\s+/).filter(Boolean);
}

type Json = Record<string, unknown>;
interface Reply { readonly id?: number; readonly method?: string; readonly result?: Json; readonly error?: { readonly message: string } }
interface Evaluated { readonly result?: { readonly value?: unknown }; readonly exceptionDetails?: { readonly text: string; readonly exception?: { readonly description?: string } } }

/** Give up on an event that does not come. */
function within<T>(promise: Promise<T>, what: string, ms = 30_000): Promise<T> {
  let timer: Timer | undefined;
  const late = new Promise<never>((_, reject) => { timer = setTimeout(() => reject(new Error(`${what} took more than ${ms} ms`)), ms); });
  return Promise.race([promise, late]).finally(() => clearTimeout(timer));
}

function chrome(): string {
  const found = process.env.CHROME ?? ["chromium", "google-chrome-stable", "google-chrome"].map((name) => Bun.which(name)).find((path) => path !== null);
  if (!found) throw new Error("no Chrome: install chromium or google-chrome, or name one in $CHROME");
  return found;
}

/** Requests and events on one WebSocket of the DevTools protocol. */
async function devtools(url: string) {
  const socket = new WebSocket(url);
  await within(new Promise<void>((done, fail) => {
    socket.onopen = () => done();
    socket.onerror = () => fail(new Error(`no DevTools at ${url}`));
  }), "the DevTools socket");
  const calls = new Map<number, { done(result: Json): void; fail(error: Error): void }>();
  const events = new Map<string, () => void>();
  socket.onmessage = ({ data }) => {
    const reply = JSON.parse(String(data)) as Reply;
    if (reply.id === undefined) return events.get(reply.method ?? "")?.();
    const call = calls.get(reply.id);
    calls.delete(reply.id);
    if (reply.error) call?.fail(new Error(reply.error.message));
    else call?.done(reply.result ?? {});
  };
  socket.onclose = () => {
    for (const call of calls.values()) call.fail(new Error("Chrome closed the connection"));
    calls.clear();
  };
  let last = 0;
  return {
    send: (method: string, params: Json = {}, sessionId?: string) => new Promise<Json>((done, fail) => {
      calls.set(++last, { done, fail });
      socket.send(JSON.stringify({ id: last, method, params, sessionId }));
    }),
    /** Ask before the request that causes it. */
    event: (method: string) => new Promise<void>((done) => events.set(method, done)),
    close: () => socket.close(),
  };
}

/** Serve `dir` on 127.0.0.1, open a page there, and close all of it whatever `run` does. */
export async function withBrowser<T>(run: (page: Page) => Promise<T>, dir: string, flags: readonly string[] = defaultFlags()): Promise<T> {
  const root = resolve(dir);
  const server = Bun.serve({
    hostname: "127.0.0.1",
    port: 0,
    async fetch(request) {
      const path = resolve(root, `.${decodeURIComponent(new URL(request.url).pathname)}`);
      if (path === root) return new Response("<!doctype html><title>gpu</title>", { headers: { "content-type": "text/html" } });
      const file = Bun.file(path);
      return path.startsWith(root + sep) && await file.exists() ? new Response(file) : new Response("not found", { status: 404 });
    },
  });
  // The process id tells whose directory and whose Chrome these are.
  const profile = mkdtempSync(join(tmpdir(), `b2r-gpu-${process.pid}-`));
  // Chrome keeps its crash reports and reads the user's own flags where XDG_CONFIG_HOME says: not in the user's profile.
  const child = Bun.spawn([chrome(), "--headless=new", "--remote-debugging-port=0", `--user-data-dir=${profile}`, "--no-first-run", ...flags, "about:blank"],
    { env: { ...process.env, XDG_CONFIG_HOME: profile }, stdin: "ignore", stdout: "ignore", stderr: "pipe" });
  // Chrome names its port on stderr. Its helpers hold stderr too, so its end says that all of them are gone.
  const listening = Promise.withResolvers<string>();
  const gone = (async () => {
    const decoder = new TextDecoder();
    let said = "";
    for await (const chunk of child.stderr) {
      if (said.length < 65536) said += decoder.decode(chunk, { stream: true });
      const address = /DevTools listening on (ws:\S+)/.exec(said)?.[1];
      if (address) listening.resolve(address);
    }
    listening.reject(new Error(`Chrome stopped before it listened: ${said}`));
  })();
  let tools: Awaited<ReturnType<typeof devtools>> | undefined;
  try {
    const browser = tools = await devtools(await within(listening.promise, "the start of Chrome"));
    const { targetId } = await browser.send("Target.createTarget", { url: "about:blank" });
    const session = String((await browser.send("Target.attachToTarget", { targetId, flatten: true })).sessionId);
    await browser.send("Page.enable", {}, session);
    const loaded = browser.event("Page.loadEventFired");
    const url = `http://127.0.0.1:${server.port}/`;
    const { errorText } = await browser.send("Page.navigate", { url }, session);
    if (errorText) throw new Error(`${url}: ${String(errorText)}`);
    await within(loaded, "the page");
    return await run({
      url,
      async evaluate(js) {
        const { result, exceptionDetails: thrown }: Evaluated = await browser.send("Runtime.evaluate", { expression: js, awaitPromise: true, returnByValue: true }, session);
        if (thrown) throw new Error(thrown.exception?.description ?? thrown.text);
        return result?.value;
      },
    });
  } finally {
    const closed = (async () => {
      await tools?.send("Browser.close").catch(() => {});
      await Promise.all([child.exited, gone]);
    })();
    // A Chrome that does not answer is killed; its helpers end when it does.
    await within(closed, "the end of Chrome").catch(() => child.kill("SIGKILL"));
    await child.exited;
    tools?.close();
    await server.stop(true);
    rmSync(profile, { recursive: true, force: true });
  }
}
