import { expect, test } from "bun:test";
import { checkLean, LeanCheckError } from "./lean_check.ts";

test("the first unsolved goal keeps its theorem and nearby hypotheses despite reversed embedded audits", async () => {
  // Push the first goal past a simple prefix cutoff.
  const context = Array.from({ length: 200 }, (_, i) => `(bound${i} : ${i} ≤ b)`).join(" ");
  const source = `import Std
namespace B2R
theorem converse (a b : Nat) ${context} (before : a ≤ b) :
    b ≤ a := by
  skip
theorem later (n : Nat) : n = 0 := by
  skip
end B2R
#print axioms B2R.later
#print axioms B2R.converse
`;

  try {
    await checkLean(source, 2);
    throw new Error("Lean accepted unsolved goals");
  } catch (error) {
    if (!(error instanceof LeanCheckError)) throw error;
    expect(error.message).toMatch(/^Lean elaboration failed:\n.*line 4\b.*B2R\.converse\b.*unsolved goals/);
    expect(error.message).toContain("before : a ≤ b");
    expect(error.message).toContain("⊢ b ≤ a");
    expect(error.message.length).toBeLessThan(4096);
  }
}, 30_000);

test("a definition's type error is not attributed to the preceding theorem", async () => {
  const source = `import Std
namespace B2R
theorem earlier : True := by trivial
def wrong : Nat := true
end B2R
#print axioms B2R.earlier
`;
  await expect(checkLean(source, 1)).rejects.toThrow(/line 4: Type mismatch/);
}, 30_000);
