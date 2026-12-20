// Synthetic differential vectors for the example press kernel.
import * as k from "./press_kernel";
import generated from "./press_kernel.generated.mjs";

const bits = [false, true];
const max = Number.MAX_SAFE_INTEGER;
const counts = [0, 1, 2, 3, k.QA_ROUNDS, k.QA_ROUNDS + 1, max - 1, max];
const routes = [
  "",
  "pass",
  "rewrite",
  "repair",
  "stop",
  "revise_assignment",
  "PASS",
  "封報",
  "pass ",
];
const verdicts = ["PASS", "FAIL", "", "pass", "PASS "];
const ids = ["", "A", "B", "版本甲", "A "];
const tags = { RUnknown: 0, RPass: 1, RRewrite: 2, RRepair: 3, RStop: 4, RRevise: 5 } as const;
type Field = string | number | boolean;

function stages(mask: number): k.PressStages {
  const set = (n: number) => (mask & (1 << n)) !== 0;
  return {
    opened: set(0),
    gathered: set(1),
    drafted: set(2),
    preflighted: set(3),
    reviewed: set(4),
    arted: set(5),
    qaPassed: set(6),
    finalReviewed: set(7),
  };
}

function code(value: string, labels: readonly string[]) {
  const tag = labels.indexOf(value);
  if (tag < 0) throw new RangeError(`Unknown Bend result: ${value}`);
  return tag;
}

const input: string[] = [];
const expected: string[] = [];
function row(answer: number | boolean, ...args: readonly Field[]) {
  input.push(args.map((x) => (typeof x === "boolean" ? Number(x) : x)).join("\t"));
  expected.push(`${input.length}\t${Number(answer)}`);
}

function reviews() {
  for (const route of routes) {
    row(k.isKnownRoute(route), "known", route);
    row(tags[generated["Route.read"](route).$], "roundtrip", route);
    for (const f of bits)
      for (const v of verdicts)
        for (const b of [0, 1, max])
          for (const a of counts)
            for (const m of [0, 4, max])
              for (const h of [0, 1, max]) {
                const decision = k.decideReviewStep(route, f, v, b, a, m, h);
                const tag = code(decision, ["fail", "accept", "advisory_accept", "repair"]);
                row(tag, "review", route, f, v, b, a, m, h);
              }
  }
}

function rounds() {
  for (const a of counts) {
    row(k.validBudget(a), "valid", a);
    for (const f of bits) row(k.hardBlockerCount(f, a), "hard", f, a);
    for (const m of counts) {
      row(k.attemptsExhausted(a, m), "exhausted", a, m);
      for (const f of bits) {
        row(k.repairPathUsable(f, a, m), "usable", f, a, m);
        const mode = code(k.decideRepairMode(a, f, m), ["refuse", "deterministic", "model"]);
        row(mode, "mode", a, f, m);
        for (const action of ["sanitize", "model", "", "SANITIZE"]) {
          const step = code(k.decideFinalCheck(f, action, a, m), ["fail", "pass", "run"]);
          row(step, "check", f, action, a, m);
        }
        for (const status of ["progress", "oscillation", "no-progress", ""])
          for (const changed of bits) {
            const step = k.decideQaRound(f, status, changed, a, m);
            row(
              code(step, ["fail", "pass", "sanitize", "repair"]),
              "round",
              f,
              status,
              changed,
              a,
              m,
            );
          }
      }
    }
  }
  for (const current of ids)
    for (const history of [[], ["A"], [""], ["A", "B"], ["B", "A", "B"], ["", "版本甲", "A "]]) {
      const step = k.repairLoopStatus(history, current);
      row(code(step, ["progress", "no-progress", "oscillation"]), "history", current, ...history);
    }
}

function finishing() {
  for (const v of verdicts) row(code(k.decideFinalReview(v), ["fail", "finish"]), "final", v);
  for (const e of counts)
    for (const c of counts) {
      for (const flag of bits) row(k.visionEvidenceComplete(e, c, flag), "vision", e, c, flag);
      for (const u of counts) row(k.qualityEvidenceComplete(e, c, u), "quality", e, c, u);
    }
  for (const e of ids)
    for (const a of ids) {
      row(k.identityMatches(e, a), "identity", e, a);
      for (let mask = 0; mask <= 255; mask++) {
        const raw = k.mayFinalize(stages(mask), e, a);
        row(raw, "finalize", mask, e, a);
        for (const evidence of ids) {
          const bound =
            e.length > 0 && raw && k.identityMatches(evidence, a) && k.identityMatches(evidence, e);
          row(bound, "attested", mask, e, a, evidence);
        }
      }
    }
}

reviews();
rounds();
finishing();
const mode = process.argv[2];
if (mode !== "input" && mode !== "expected") throw new RangeError("Choose input or expected");
console.log((mode === "input" ? input : expected).join("\n"));
