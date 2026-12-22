import K from "./kernel.bend";

const bits = [false, true];
for (const flag of bits) for (const left of bits) for (const right of bits) for (const x of bits) {
  const a = K.choose(flag, left, right);
  const b = K.choose(!flag, right, left);
  const [first, second] = x ? [a, b] : [b, a];
  console.log(K.apply_bit(first, x), K.apply_bit(second, x), K.routed(flag, left, right, x),
    K.apply_bit(K.branch(flag), x));
}
for (const low of [0, 2, 7, 100]) for (const high of [0, 1, 7, 99]) {
  console.log(K.compare(K.below(low), high), K.apply_bit(K.ordered(low, high), true),
    K.apply_bit(K.freeze(K.below(high), low), true),
    K.compare(K.bind_low(K.guarded(high !== 99), low), high));
}
for (const x of [0, 6, 7, 8, 100]) {
  const good = K.external_classify(n => n < 7, x);
  const faulty = K.external_classify(n => n <= 7, x);
  if (!K.requires_classify(x) || !K.ensures_classify(x, good)) throw new RangeError("invalid reference");
  console.log(String(x)); // One observation per invocation, including the failing postcondition.
  console.log(good, K.ensures_classify(x, faulty));
}
for (const callback of [x => x ? 3 : 0, () => 10, () => 11]) {
  const y = K.external_clip(callback, false);
  const ok = K.requires_clip(true) && K.ensures_clip(true, y);
  console.log(ok, ok ? String(y) : "0");
}
