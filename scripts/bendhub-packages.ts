import { posix } from "node:path";
import type { Entry } from "./bendhub-corpus.ts";
import { InputIssue, safePath, type Origin, type PackageInfo } from "./bendhub-origin.ts";
import { HubStore, type InputStore } from "./bendhub-store.ts";

export interface Blocked {
  readonly group: "hub-package";
  readonly id: string;
  readonly package: PackageInfo;
}

class PackageSelection {
  private readonly files: ReadonlyMap<string, string>;
  constructor(private readonly origin: Origin, private readonly hub: HubStore) {
    this.files = hub.inventory(origin.hash);
    if (origin.manifestSha256 && origin.manifestSha256 !== hub.manifests[origin.hash]) {
      throw new InputIssue("integrity", "full official manifest digest differs from frozen pin");
    }
  }
  private module(path: string) { return { hash: this.origin.hash, path }; }
  private require(path: string) {
    if (!safePath(path) || !path.endsWith(".bend")) throw new InputIssue("entry", `invalid Bend entry path: ${path}`);
    if (!this.files.has(path)) throw new InputIssue("entry", `selected entry missing from manifest: ${path}`);
    return path;
  }

  kernel() {
    const o = this.origin;
    if (o.kernel !== undefined) return { path: this.require(o.kernel), rule: "explicit kernel" };
    if (o.entry) return { path: this.require(o.entry), rule: "registry entry" };
    if (this.files.has("LAWS.bend")) {
      const local = this.hub.imports(this.module("LAWS.bend")).filter(i => !i.external && i.path !== "LAWS.bend");
      if (local.length === 1 && local[0]) return { path: this.require(local[0].path), rule: "sole local LAWS.bend import" };
    }
    for (const path of ["main.bend", "lib.bend", "kernel.bend", "package.bend"]) {
      if (this.files.has(path)) return { path, rule: "conventional entry" };
    }
    const first = [...this.files.keys()].sort().find(p => p.endsWith(".bend") && !/^(?:laws?|proofs?)(?:[._-]|$)/i.test(posix.basename(p)));
    if (!first) throw new InputIssue("entry", "no ordinary Bend entry");
    return { path: first, rule: "first ordinary Bend path" };
  }

  companion(target: string, filename: "LAWS.bend" | "PROOF.bend", override: string | null | undefined) {
    if (override === null) return { rule: "explicitly disabled" };
    const candidates = override === undefined ? new Set([posix.join(posix.dirname(target), filename), filename]) : [this.require(override)];
    for (const path of candidates) {
      if (path === target || !this.files.has(path)) continue;
      const graph = this.hub.graph(this.module(path));
      if (graph.has(`${this.origin.hash}/${target}`)) return { path, rule: override === undefined ? "original companion imports target" : "explicit companion imports target" };
    }
    if (override !== undefined) throw new InputIssue("entry", `${filename} does not import its distinct target ${target}`);
    return { rule: `no applicable ${filename}` };
  }

  job(): Entry {
    const kernel = this.kernel();
    this.hub.graph(this.module(kernel.path));
    const laws = this.companion(kernel.path, "LAWS.bend", this.origin.lawsPath);
    const declared = this.hub.source(this.module(laws.path ?? kernel.path)).declared;
    let proof: { path?: string; rule: string } = { rule: "no distinct laws file" };
    let sourceIssue: string | undefined;
    try {
      if (laws.path) proof = this.companion(laws.path, "PROOF.bend", this.origin.proofPath);
      else if (this.origin.proofPath) throw new InputIssue("entry", "a separate proof requires a separate laws file");
    } catch (e) {
      if (!(e instanceof InputIssue)) throw e;
      sourceIssue = `${e.kind}: ${e.message}`;
      proof = { rule: "proof preflight refused; translation is independent" };
    }
    const input = (path: string) => `inputs/${this.origin.hash}/${path}`;
    return { group: "hub-package", id: this.origin.hash, kernel: input(kernel.path), declared,
      ...(laws.path && { laws: input(laws.path) }), ...(proof.path && { proof: input(proof.path) }),
      package: { origin: this.origin, manifests: this.hub.manifests, input: { status: "ready" },
        kernelRule: kernel.rule, lawRule: laws.rule, proofRule: proof.rule, sourceIssue } };
  }
}

export function prepareOrigin(origin: Origin, context: InputStore): Entry | Blocked {
  const hub = new HubStore(context);
  try {
    return new PackageSelection(origin, hub).job();
  } catch (e) {
    if (!(e instanceof InputIssue)) throw e;
    return { group: "hub-package", id: origin.hash,
      package: { origin, manifests: hub.manifests, input: { status: e.kind, reason: e.message } } };
  }
}
