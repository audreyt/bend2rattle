import K from "./kernel.bend";

const bits = [false, true];
for (const flag of bits) for (const left of bits) for (const right of bits) for (const x of bits) {
  const a = K.choose(flag, left, right);
  const b = K.choose(!flag, right, left);
  const [first, second] = x ? [a, b] : [b, a];
  console.log(K.apply_bit(first, x), K.apply_bit(second, x), K.routed(flag, left, right, x),
    K.apply_bit(K.branch(flag), x));
}
for (const low of [0n, 2n, 7n, 100n]) for (const high of [0n, 1n, 7n, 99n]) {
  console.log(K.compare(K.below(low), high), K.apply_bit(K.ordered(low, high), true),
    K.apply_bit(K.freeze(K.below(high), low), true),
    K.compare(K.bind_low(K.guarded(high !== 99n), low), high));
}
for (const x of [0n, 6n, 7n, 8n, 100n]) {
  const good = K.external_classify(n => n < 7n, x);
  const faulty = K.external_classify(n => n <= 7n, x);
  if (!K.requires_classify(x) || !K.ensures_classify(x, good)) throw new RangeError("invalid reference");
  console.log(String(x)); // One observation per invocation, including the failing postcondition.
  console.log(good, K.ensures_classify(x, faulty));
}
for (const callback of [x => x ? 3n : 0n, () => 10n, () => 11n]) {
  const y = K.external_clip(callback, false);
  const ok = K.requires_clip(true) && K.ensures_clip(true, y);
  console.log(ok, ok ? String(y) : "0");
}
