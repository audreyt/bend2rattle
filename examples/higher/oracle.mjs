import K from "./kernel.bend";

function row(actual, expected) {
  if (actual.join(" ") !== expected.join(" ")) {
    throw new RangeError(`Bend: ${actual}, expected: ${expected}`);
  }
  console.log(actual.join(" "));
}

for (const x of [false, true]) {
  for (const y of [false, true]) {
    row(
      [K.nested(x, y), K.partial(x, y), K.select(x, y), K.shadow(x, y), K.choose(x, y)],
      [!(x && y), x || y, x !== y, x || y, x !== y],
    );
  }
}
for (const k of [0n, 7n, 10000n]) {
  for (const x of [0n, 1n, 42n]) row([K.plus(k, x)], [k + x]);
}

const list = xs => xs.reduceRight((tail, head) => ({ $: "Con", head, tail }), { $: "Nil" });
function values(xs) {
  const result = [];
  let node = xs;
  while (node.$ === "Con") {
    result.push(node.head);
    node = node.tail;
  }
  if (node.$ !== "Nil") throw new TypeError("invalid Bend list");
  return result;
}

const implies = (a, b) => !a || b;
for (const seed of [false, true]) {
  row([K.poly(seed), K.roundtrip(seed)], [!seed, seed]);
  for (let len = 0; len <= 6; len++) {
    for (let mask = 0; mask < 2 ** len; mask++) {
      const xs = Array.from({ length: len }, (_, i) => !!(mask & (1 << i)));
      row(
        [K.left(list(xs), seed), K.right(list(xs), seed)],
        [xs.reduce(implies, seed), xs.reduceRight((acc, x) => implies(x, acc), seed)],
      );
      const ys = values(K.inverted(list(xs)));
      row([ys.length], [xs.length]);
      ys.forEach((y, i) => row([y], [!xs[i]]));
    }
  }
}
for (const n of [0n, 1n, 2n, 3n, 4n, 5n, 9n]) row([K.poly_number(n)], [n > 2n]);
const data = [1n, 2n, 3n, 4n, 0n, 9n, 3n, 9n];
for (let i = 0; i <= data.length; i++) {
  const xs = data.slice(0, i);
  row([K.any_zero(list(xs)), K.all_small(list(xs))], [xs.includes(0n), xs.every(x => x < 4n)]);
  const filtered = xs.filter(x => x > 2n);
  const actual = [K.flags, K.kept, K.pipeline].map(f => values(f(list(xs))));
  const expected = [xs.map(x => x > 2n), filtered, filtered.map(x => x < 5n)];
  row(actual.map(v => v.length), expected.map(v => v.length));
  actual.flat().forEach((x, j) => row([x], [expected.flat()[j]]));
}
