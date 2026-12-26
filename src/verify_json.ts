// The three input formats have only string keys and unsigned integer
// literals. JSON.parse alone silently discards duplicate keys and can round
// a fractional input to a passing integer before the schema sees it.
export function planJson(text: string, label: string): unknown {
  let members = 0;
  const result: unknown = JSON.parse(text, (_key, value: unknown) => {
    if (value && typeof value === "object" && !Array.isArray(value)) members += Object.keys(value).length;
    return value;
  });
  const tokens = text.replace(/"(?:[^"\\]|\\.)*"/g, "");
  if (tokens.split(":").length - 1 !== members) throw new TypeError(`Duplicate key in ${label}.`);
  if (/[.-]|\d[eE]/.test(tokens)) {
    throw new TypeError(`${label}: expected unsigned integer literals for Nat values.`);
  }
  return result;
}
