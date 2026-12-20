import K from "./kernel.bend";

function row(actual, expected) {
  if (actual.join(" ") !== expected.join(" ")) {
    throw new RangeError(`Bend returned ${actual}; expected ${expected}`);
  }
  console.log(actual.join(" "));
}

function items(vector) {
  const result = [];
  let xs = vector.items;
  while (xs.$ === "Con") {
    result.push(xs.head);
    xs = xs.tail;
  }
  if (xs.$ !== "Nil") throw new TypeError("invalid Bend list");
  return result;
}

for (const flag of [false, true]) row([K.truth(flag)], [flag]);
for (let size = 0; size <= 6; size++) {
  const n = BigInt(size);
  for (let mask = 0; mask < 2 ** size; mask++) {
    const values = Array.from({ length: size }, (_, j) => (mask & (1 << j)) ? 17n : 3n);
    const xs = values.reduceRight((tail, head) => ({ $: "Con", head, tail }), { $: "Nil" });
    const vector = { $: "Pack", items: xs, size: null };
    row([K.bump(n).fst, K.erase(n), K.same(n, n, null) === null], [n + 1n, n * 2n, true]);
    row(items(K.prepend(n, 9n, vector)), [9n, ...values]);
    row([n, ...items(K.transport(n, n, null, vector))], [n, ...values]);
    for (const [j, value] of values.entries()) {
      const i = BigInt(j);
      const index = K.certify(n, i, null);
      const pair = K.witness(n, index);
      const refined = { $: "Tuple", fst: i, snd: null };
      row([
        K.seek(xs, i), K.lookup(n, vector, index), K.implicit(vector, index), K.offset(7n, n, vector, index),
        index.value, pair.fst, pair.snd.value, K.unpack(pair), K.refined(n, refined), K.keep(n, index).value,
      ], [value, value, value, value + 7n, i, n, i, n - i, n - i, i]);
    }
  }
}
