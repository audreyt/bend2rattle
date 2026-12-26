type Report = import("../checker/roundtrip.ts").Report;

export class ReadBackRefusal extends Error {
  constructor(message: string, readonly report: Report) {
    super(message);
  }
}

/** Gate both writing a crate and issuing a receipt on the fresh checker's verdict. */
export function requireReadBack(report: Report, coreOnly: boolean): void {
  const { outside, unread, confirmed, equations } = report;
  if (unread.length || outside.length || confirmed !== equations) {
    const diagnostic = (p: { name: string; reason: string }) =>
      `${p.name}: ${p.reason.replace(/\s+/g, " ").slice(0, 300)}`;
    throw new ReadBackRefusal([
      "--read-back wrote nothing. Bend did not confirm:",
      ...unread.map(p => `  UNREAD ${diagnostic(p)}`),
      ...outside.map(p => `  OUTSIDE ${diagnostic(p)}`),
      ...(confirmed !== equations ? [`  confirmed ${confirmed} of ${equations} equations`] : []),
      "Re-run without --read-back to emit without Bend's check, or see docs/roundtrip.md.",
    ].join("\n"), report);
  }
  if (!coreOnly) return;
  const functions = Object.entries(report.checkedBy ?? {});
  const laws = Object.entries(report.lawsCheckedBy ?? {});
  const failures = [
    ...functions.filter(([, by]) => by !== "core").map(([name, by]) => `  function ${name}: ${by}`),
    ...laws.filter(([, by]) => by !== "core").map(([name, by]) => `  law ${name}: ${by}`),
  ];
  if (functions.length !== report.functions || laws.length !== (report.laws ?? 0)) {
    failures.push("  missing attribution for a function or law");
  }
  if (failures.length) {
    throw new ReadBackRefusal([
      "--require-core wrote nothing. Read-back requires core attribution for every function and law:",
      ...failures, ...(report.fallback ?? []).map(p => `  ${p.name}: ${p.reason}`),
    ].join("\n"), report);
  }
}
