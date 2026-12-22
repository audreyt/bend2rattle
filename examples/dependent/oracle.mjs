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
for (let n = 0; n <= 6; n++) {
  for (let mask = 0; mask < 2 ** n; mask++) {
    const values = Array.from({ length: n }, (_, j) => (mask & (1 << j)) ? 17 : 3);
    const xs = values.reduceRight((tail, head) => ({ $: "Con", head, tail }), { $: "Nil" });
    const vector = { $: "Pack", items: xs, size: null };
    row([K.bump(n).fst, K.erase(n), K.same(n, n, null) === null], [n + 1, n * 2, true]);
    row(items(K.prepend(n, 9, vector)), [9, ...values]);
    row([n, ...items(K.transport(n, n, null, vector))], [n, ...values]);
    for (const [i, value] of values.entries()) {
      const index = K.certify(n, i, null);
      const pair = K.witness(n, index);
      const refined = { $: "Tuple", fst: i, snd: null };
      row([
        K.seek(xs, i), K.lookup(n, vector, index), K.implicit(vector, index), K.offset(7, n, vector, index),
        index.value, pair.fst, pair.snd.value, K.unpack(pair), K.refined(n, refined), K.keep(n, index).value,
      ], [value, value, value, value + 7, i, n, i, n - i, n - i, i]);
    }
  }
}
