// Parse and audit `antt report FILE.antt` JSON with transitive axiom/hole/unproved taint checks.

export interface AnTTErrorMatter {
  readonly code?: string;
  readonly class?: string;
  readonly added?: readonly {
    readonly form?: string;
    readonly one?: { readonly computed?: boolean };
    readonly other?: { readonly computed?: boolean };
  }[];
}

export interface AnTTError {
  readonly kind: string;
  readonly finding?: string;
  readonly summary?: string;
  readonly message?: string;
  readonly matter?: AnTTErrorMatter;
}

export interface AnTTDeclReport {
  readonly name: string;
  readonly kind: string;
  readonly status: string;
  readonly assumed: boolean;
  readonly reused?: boolean;
  readonly kernel_checked: boolean;
  readonly clauses_unconfirmed: boolean;
  readonly depends_on: readonly string[];
  readonly depends_on_holes: readonly string[];
  readonly depends_on_unadmitted: readonly string[];
  readonly goals: readonly unknown[];
  readonly errors: readonly AnTTError[];
}

export interface AnTTModuleSummary {
  readonly library: string;
  readonly name?: string;
  readonly verdict: string;
  readonly kernel_checked: boolean;
  readonly holes: { readonly declarations: number; readonly goals: number };
  readonly stopped?: { readonly kind: string; readonly message: string } | null;
}

export interface AnTTTrust {
  readonly assumed: readonly string[];
  readonly clean: boolean;
  readonly native_extensions: readonly string[];
  readonly native_operations?: readonly string[];
  readonly native_answers?: readonly {
    readonly item: string;
    readonly literals: readonly string[];
    readonly operations: readonly string[];
  }[];
  readonly on_trust: readonly unknown[];
  readonly on_trust_elsewhere: number;
}

export interface AnTTReport {
  readonly verdict: string;
  readonly module: string | null;
  readonly stopped: { readonly kind: string; readonly message: string; readonly summary?: string } | null;
  readonly holes: { readonly declarations: number; readonly goals: number };
  readonly axioms?: readonly string[];
  readonly axioms_reached?: readonly string[];
  readonly declarations: readonly AnTTDeclReport[];
  readonly modules: readonly AnTTModuleSummary[];
  readonly trust: AnTTTrust;
}

export type LawVerdictStatus = "proved" | "refuted" | "not found" | "unproved" | "limit";

export interface LawOutcome {
  readonly name: string;
  readonly declName: string;
  readonly status: LawVerdictStatus;
  readonly detail?: string;
  readonly blockedBy?: { readonly file: string; readonly theorem: string };
  readonly diagnostic?:
    | { readonly kind: "missing-declaration" }
    | { readonly kind: "declaration-rejected"; readonly anttKind: string }
    | { readonly kind: "proof-not-found" };
}

export interface TaintInfo {
  readonly kind: "axiom" | "hole" | "unproved";
  readonly reason: string;
}

const INDETERMINATE_VERDICTS = new Set([
  "out-of-memory",
  "out-of-stack",
  "memory-limit",
  "step-limit",
  "rejected:elaborator-bug",
  "body-not-handed",
]);

export function isIndeterminateVerdict(verdict: string): boolean {
  return INDETERMINATE_VERDICTS.has(verdict);
}

function qualName(mod: string | null, name: string): string {
  return mod ? `${mod}.${name}` : name;
}

/**
 * Compute the transitive closure of every declaration that is, or rests on,
 * an axiom, a hole, an unproved declaration, unconfirmed clauses, or an unchecked item.
 */
export function computeTaintMap(reports: readonly AnTTReport[]): Map<string, TaintInfo> {
  const tainted = new Map<string, TaintInfo>();
  const allDecls: { readonly qname: string; readonly mod: string | null; readonly decl: AnTTDeclReport }[] = [];

  for (const rep of reports) {
    for (const ax of [...(rep.trust?.assumed ?? []), ...(rep.axioms ?? [])]) {
      tainted.set(ax, { kind: "axiom", reason: `axiom ${ax}` });
    }
    for (const decl of rep.declarations ?? []) {
      const qn = qualName(rep.module, decl.name);
      allDecls.push({ qname: qn, mod: rep.module, decl });
      if (decl.assumed || decl.status === "axiom" || decl.kind === "axiom") {
        tainted.set(qn, { kind: "axiom", reason: `axiom ${decl.name}` });
      } else if (decl.status === "has-holes" || decl.goals.length > 0 || decl.depends_on_holes.length > 0) {
        const why = decl.goals.length > 0
          ? `contains ${decl.goals.length} hole(s)`
          : `rests on hole in ${decl.depends_on_holes.join(", ")}`;
        tainted.set(qn, { kind: "hole", reason: why });
      } else if (decl.depends_on_unadmitted.length > 0) {
        tainted.set(qn, { kind: "unproved", reason: `rests on unproved ${decl.depends_on_unadmitted.join(", ")}` });
      } else if (decl.status !== "admitted") {
        tainted.set(qn, { kind: "unproved", reason: `status ${decl.status}` });
      }
    }
  }

  const propagate = () => {
    for (let changed = true; changed;) {
      changed = false;
      for (const { qname, mod, decl } of allDecls) {
        if (tainted.has(qname)) continue;
        for (const dep of decl.depends_on) {
          const hit = tainted.get(dep) ?? (mod ? tainted.get(qualName(mod, dep)) : undefined);
          if (hit) {
            tainted.set(qname, {
              kind: hit.kind,
              reason: hit.reason.startsWith("rests on ") ? hit.reason : `rests on ${hit.reason}`,
            });
            changed = true;
            break;
          }
        }
      }
    }
  };

  // Prefer the underlying axiom or hole to a generic unchecked flag.
  propagate();
  const beforeFlags = tainted.size;
  for (const { qname, decl } of allDecls) {
    if (tainted.has(qname)) continue;
    if (decl.clauses_unconfirmed) {
      tainted.set(qname, { kind: "unproved", reason: `${decl.name} (clauses unconfirmed)` });
    } else if (!decl.kernel_checked && !decl.reused) {
      tainted.set(qname, { kind: "unproved", reason: `${decl.name} (not kernel-checked)` });
    }
  }
  if (tainted.size > beforeFlags) propagate();

  return tainted;
}

function compactText(s: string | undefined): string | undefined {
  if (!s) return undefined;
  return s.replace(/\s+/g, " ").trim();
}

function isClosedRefutation(err: AnTTError): boolean {
  if (err.kind === "NoProofFound" && err.matter?.code === "grind-goal-fails") return true;
  if (err.kind === "TypeMismatch" && err.matter?.added) {
    return err.matter.added.some(
      (a) => a.form === "what-they-compute" && a.one?.computed === true && a.other?.computed === true,
    );
  }
  return false;
}

export function classifyDeclaration(
  displayName: string,
  report: AnTTReport,
  decl: AnTTDeclReport,
  tainted: ReadonlyMap<string, TaintInfo>,
  specClean: boolean,
  source: "law" | "theorem" = "law",
): LawOutcome {
  const qn = qualName(report.module, decl.name);
  const taint = tainted.get(qn);

  // Never say proved if spec failed or this declaration is directly or transitively tainted.
  if (
    specClean &&
    !taint &&
    decl.status === "admitted" &&
    (decl.kernel_checked || decl.reused === true) &&
    !decl.assumed &&
    !decl.clauses_unconfirmed &&
    decl.goals.length === 0 &&
    decl.depends_on_holes.length === 0 &&
    decl.depends_on_unadmitted.length === 0
  ) {
    return { name: displayName, declName: decl.name, status: "proved" };
  }

  if (taint && (taint.kind === "axiom" || taint.kind === "hole")) {
    return { name: displayName, declName: decl.name, status: "unproved", detail: taint.reason };
  }

  if (!specClean) {
    return { name: displayName, declName: decl.name, status: "unproved", detail: "specs/Lib.antt was not accepted" };
  }

  // A user can supply the wrong proof of a true statement. Even two computed
  // types in a TypeMismatch compare that proof with its goal, not the goal's sides.
  const limitErr = decl.errors.find((e) => e.kind === "ResourceLimit");
  if (source === "theorem" && decl.status === "rejected" && !limitErr) {
    const error = decl.errors.find((e) => e.kind !== "NoProofFound");
    if (error) {
      const reason = compactText(error.finding ?? error.summary ?? error.message);
      return {
        name: displayName,
        declName: decl.name,
        status: "unproved",
        diagnostic: { kind: "declaration-rejected", anttKind: error.kind },
        detail: `declaration rejected (${error.kind})${reason ? `: ${reason}` : ""}`,
      };
    }
  }

  const refuting = decl.errors.find((e) => (source === "law" || e.kind === "NoProofFound") && isClosedRefutation(e));
  if (refuting) {
    return {
      name: displayName,
      declName: decl.name,
      status: "refuted",
      detail: compactText(refuting.finding ?? refuting.summary ?? refuting.message),
    };
  }

  if (limitErr) {
    return {
      name: displayName,
      declName: decl.name,
      status: "limit",
      detail: compactText(limitErr.summary ?? limitErr.message),
    };
  }

  if (decl.status === "skipped" || decl.depends_on_unadmitted.length > 0) {
    // If a law only failed because its own private helper `b2r_law_<slug>__*` failed,
    // classify from the helper: exact conjunct parts (`__part*`) propagate refutations,
    // whereas stronger sufficient helpers (`__ug`, `__gen`) never refute the parent law.
    if (source === "law" && decl.name.startsWith("law-") && decl.depends_on_unadmitted.length > 0) {
      const ownPrefix = `b2r_law_${decl.name.slice("law-".length)}__`;
      if (decl.depends_on_unadmitted.every((u) => u.startsWith(ownPrefix))) {
        const helpers = decl.depends_on_unadmitted
          .map((u) => report.declarations.find((d) => d.name === u))
          .filter((d): d is AnTTDeclReport => Boolean(d));
        for (const h of helpers) {
          const isExactPart = /^part\d+$/.test(h.name.slice(ownPrefix.length));
          if (isExactPart) {
            const r = h.errors.find(isClosedRefutation);
            if (r) {
              return {
                name: displayName,
                declName: decl.name,
                status: "refuted",
                detail: compactText(r.finding ?? r.summary ?? r.message),
              };
            }
          }
          const lim = h.errors.find((e) => e.kind === "ResourceLimit");
          if (lim) {
            return {
              name: displayName,
              declName: decl.name,
              status: "limit",
              detail: compactText(lim.summary ?? lim.message),
            };
          }
        }
        const firstErr = helpers.flatMap((h) => h.errors)[0];
        return {
          name: displayName,
          declName: decl.name,
          status: "not found",
          detail: compactText(firstErr?.finding ?? firstErr?.summary ?? firstErr?.message ?? taint?.reason),
        };
      }
    }
    return {
      name: displayName,
      declName: decl.name,
      status: "unproved",
      detail: taint?.reason ?? compactText(decl.errors[0]?.summary ?? "depends on an unproved declaration"),
    };
  }

  if (taint && decl.errors.length === 0) {
    return { name: displayName, declName: decl.name, status: "unproved", detail: taint.reason };
  }

  const first = decl.errors[0];
  const detail = compactText(first?.finding ?? first?.summary ?? first?.message ?? taint?.reason);
  if (source === "theorem" && first?.kind === "NoProofFound") {
    return {
      name: displayName,
      declName: decl.name,
      status: "not found",
      diagnostic: { kind: "proof-not-found" },
      detail: `proof not found: ${detail ?? first.kind}`,
    };
  }
  return {
    name: displayName,
    declName: decl.name,
    status: "not found",
    detail,
  };
}

export function reportHasAxiomsOrHoles(report: AnTTReport): boolean {
  if ((report.trust?.assumed?.length ?? 0) > 0) return true;
  if ((report.axioms?.length ?? 0) > 0) return true;
  if ((report.holes?.declarations ?? 0) > 0 || (report.holes?.goals ?? 0) > 0) return true;
  for (const m of report.modules ?? []) {
    if ((m.holes?.declarations ?? 0) > 0 || (m.holes?.goals ?? 0) > 0) return true;
  }
  for (const d of report.declarations ?? []) {
    if (d.assumed || d.status === "axiom" || d.kind === "axiom") return true;
    if (d.status === "has-holes" || d.goals.length > 0 || d.depends_on_holes.length > 0) return true;
  }
  return false;
}

export function collectUsedNativeOps(reports: readonly AnTTReport[]): string[] {
  const used = new Set<string>();
  for (const rep of reports) {
    for (const ans of rep.trust?.native_answers ?? []) {
      for (const lit of ans.literals) used.add(lit);
      for (const op of ans.operations) used.add(op);
    }
  }
  return [...used].sort();
}
