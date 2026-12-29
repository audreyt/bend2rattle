// Private process. Paths are from the same invocation, not from a receipt.
import { compiler } from "./book.ts";
import { roundtrip } from "./roundtrip.ts";

const [kernel, out, laws, proved, rejectUnsafe] = process.argv.slice(2);
if (!kernel || !out || laws === undefined || !["yes", "no"].includes(proved ?? "")) {
  throw new TypeError("Missing read-back job arguments");
}
try {
  const report = await roundtrip(await compiler(), kernel, out, {
    laws: laws || undefined,
    proved: proved === "yes",
    rejectUnsafe: rejectUnsafe === "yes",
  });
  console.log(JSON.stringify(report));
} catch (error) {
  if (!(error instanceof Error)) throw error;
  console.error(error.message);
  process.exitCode = 1;
}
